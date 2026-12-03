use indexmap::IndexMap;
use std::collections::{BTreeSet, HashMap};
use std::fmt;

use crate::automata::multi_tape_transition::{MultiTapeTransitionsGroup, TransitionPriority};
use crate::automata::product_writes_map::ProductWritesMap;
use crate::automata::renderer::RenderFrame;
use crate::automata::rule_generator::{BidirectionalTape, VOID_STATE};
use crate::automata::rule_generator_multitape::{AutomataError, BiDirectionalMultiTape};
use crate::automata::terms::CellState;
use crate::automata::terms_multitape::{
    AbstractMultiTapeExpression, MultiTapeExpression, MultiTapeProduct, MultiTapeState, TapeNo,
};

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct WriteRecord {
    pub origin_product: MultiTapeProduct,
    /// `(tape_no, position)`
    pub write_target: (TapeNo, i64),
    pub tape_cell_state: CellState,
    /// for debugging purposes (to trace the originating product)
    pub annotation: String,
}

impl WriteRecord {
    pub fn log(&self) {
        println!("{}", self);
    }
}

impl fmt::Display for WriteRecord {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (tape_no, position) = self.write_target;
        write!(
            f,
            "{} | [tape {}, pos {}] -> {} [{}]",
            self.origin_product._to_string("D"),
            tape_no,
            position,
            self.tape_cell_state,
            self.annotation
        )
    }
}

#[derive(Debug, Clone)]
pub struct ProcessStepResult {
    pub prev_multi_tape: BiDirectionalMultiTape,
    pub new_multi_tape: BiDirectionalMultiTape,
    pub active_writes: Vec<WriteRecord>,
}

pub struct MultiTapeAutomata {
    multi_tape: BiDirectionalMultiTape,
    prod_to_state_map: ProductWritesMap,
    leftmost_extent: i64,
    rightmost_extent: i64,

    transitions_group: MultiTapeTransitionsGroup,
    /// `IndexMap` mirrors the insertion-ordered Python `dict`.
    state_eq_map: IndexMap<MultiTapeState, MultiTapeExpression>,
}

impl MultiTapeAutomata {
    pub fn new(
        transitions_group: MultiTapeTransitionsGroup,
        require_annotations: bool,
    ) -> Result<MultiTapeAutomata, AutomataError> {
        let state_eq_map = transitions_group.generate_equations(require_annotations)?;
        let prod_to_state_map = Self::reverse_state_eq_map(&state_eq_map, true)?;
        let (leftmost_extent, rightmost_extent) = Self::compute_rule_range(&prod_to_state_map);

        Ok(MultiTapeAutomata {
            multi_tape: BiDirectionalMultiTape::default(),
            prod_to_state_map,
            leftmost_extent,
            rightmost_extent,
            transitions_group,
            state_eq_map,
        })
    }

    pub fn get_transitions_group(&self) -> &MultiTapeTransitionsGroup {
        &self.transitions_group
    }

    pub fn get_prod_priority_map(&self) -> &IndexMap<MultiTapeProduct, TransitionPriority> {
        &self.transitions_group.prod_priority_map
    }

    /// Python `__getitem__`; `None` when the tape has not been allocated yet.
    pub fn get_tape(&self, tape_no: TapeNo) -> Option<&BidirectionalTape> {
        self.multi_tape.get_tape(tape_no)
    }

    pub fn get_tape_nos(&self) -> Vec<TapeNo> {
        self.multi_tape.get_tape_nos()
    }

    pub fn get_prod_to_state_map(&self) -> ProductWritesMap {
        self.prod_to_state_map.clone()
    }

    pub fn get_state_eq_map(&self) -> IndexMap<MultiTapeState, MultiTapeExpression> {
        self.state_eq_map.clone()
    }

    pub fn get_multi_tape(&self) -> &BiDirectionalMultiTape {
        &self.multi_tape
    }

    pub fn leftmost_extent(&self) -> i64 {
        self.leftmost_extent
    }

    pub fn rightmost_extent(&self) -> i64 {
        self.rightmost_extent
    }

    pub fn get_rule_range(&self) -> (i64, i64) {
        (self.leftmost_extent, self.rightmost_extent)
    }

    fn compute_rule_range(prod_to_state_map: &ProductWritesMap) -> (i64, i64) {
        let mut leftmost_extent: i64 = 0;
        let mut rightmost_extent: i64 = 0;

        for product in prod_to_state_map.products() {
            for term in product.to_flat_terms() {
                let offset = term.position;
                leftmost_extent = leftmost_extent.min(offset);
                rightmost_extent = rightmost_extent.max(offset);
            }
        }

        assert!(leftmost_extent <= 0);
        assert!(rightmost_extent >= 0);
        (leftmost_extent, rightmost_extent)
    }

    pub fn init_tapes(&mut self, tape_nos: &[TapeNo]) -> Result<(), AutomataError> {
        let transitions = &self.transitions_group.transitions;

        // NOTE: errors are accumulated instead of returned from inside the
        // nested loops, which Aeneas cannot translate yet
        let mut failure: Option<AutomataError> = None;

        for transition in transitions.iter() {
            if failure.is_none() {
                let output_tape: TapeNo = transition.output_state.tape_no;
                if !tape_nos.contains(&output_tape) {
                    failure = Some(AutomataError::InvalidInputOrOutputTape {
                        tape_no: output_tape,
                        transition: transition.clone(),
                    });
                }
            }

            if failure.is_none() {
                let input_terms = &transition.input_terms;
                for term in input_terms.iter() {
                    if failure.is_none() {
                        let input_tape_no = term.get_tape_no();
                        if !tape_nos.contains(&input_tape_no) {
                            failure = Some(AutomataError::InvalidInputOrOutputTape {
                                tape_no: input_tape_no,
                                transition: transition.clone(),
                            });
                        }
                    }
                }
            }
        }

        if let Some(err) = failure {
            return Err(err);
        }

        self.multi_tape.init_tapes(tape_nos, false)?;
        Ok(())
    }

    /// Populate the automata cells from `position` to `end_position`
    /// (inclusive) using `data` as a pattern.
    pub fn write_region(
        &mut self,
        position: i64,
        end_position: i64,
        data: &[MultiTapeState],
    ) -> Result<(), AutomataError> {
        self.multi_tape.write_region(position, end_position, data)?;
        Ok(())
    }

    /// `cell_width == None` is the `BLANK_INT` sentinel on the Python side.
    pub fn render_tapes(
        &self,
        start_position: i64,
        length: usize,
        cell_width: Option<usize>,
    ) -> Result<RenderFrame, AutomataError> {
        Ok(self
            .multi_tape
            .render_tapes(start_position, length, cell_width)?)
    }

    /// Given a mapping from output tape states to expressions over input tape
    /// states, create a mapping of tape state products to the `tape_no` and
    /// tape cell state they write to:
    ///
    /// `product -> tape_no -> output tape cell state`
    ///
    /// The reason this doesn't return `product -> MultiTapeState` is so that
    /// write collisions can be detected (given the same tape, a product should
    /// only ever write a single unique cell state, if at all).
    pub fn reverse_state_eq_map(
        state_eq_map: &IndexMap<MultiTapeState, MultiTapeExpression>,
        require_annotations: bool,
    ) -> Result<ProductWritesMap, AutomataError> {
        let mut prod_to_state_map = ProductWritesMap::new();
        // NOTE: Aeneas cannot translate `?` or `return` inside nested loops
        // ("Continue to outer loops are not supported yet"), so the error is
        // accumulated in `failure` and returned once, after the loops
        let mut failure: Option<AutomataError> = None;

        for (multi_tape_output, expr) in state_eq_map.iter() {
            for product in expr._get_products() {
                if failure.is_none() {
                    /*
                    Whether a product transitions a contiguous region of void
                    states into a non-void state. This can't be allowed because
                    it would make the simulation range infinite.
                    */
                    let product_is_void = product
                        .to_flat_terms()
                        .iter()
                        .all(|term| term.state.1 == VOID_STATE);

                    let annotation = product.get_annotation();
                    if product_is_void {
                        failure = Some(AutomataError::VoidProduct {
                            product: product.clone(),
                            output: *multi_tape_output,
                        });
                    } else if require_annotations && annotation.is_empty() {
                        failure = Some(AutomataError::EmptyAnnotation {
                            product: product.clone(),
                        });
                    } else {
                        match prod_to_state_map.insert(product.copy(), *multi_tape_output) {
                            Ok(_) => {}
                            Err(err) => {
                                failure = Some(AutomataError::from(err));
                            }
                        }
                    }
                }
            }
        }

        match failure {
            Some(err) => Err(err),
            None => Ok(prod_to_state_map),
        }
    }

    /// Check if the given product is satisfied at the given position
    /// on the tapes.
    pub fn product_satisfies(&self, product: &MultiTapeProduct, position: i64) -> bool {
        for term in product.to_flat_terms() {
            let term_offset = term.position;
            let (tape_no, tape_cell_state) = term.state;
            let term_position = position + term_offset;

            // a tape that has not been allocated reads as VOID_STATE
            // everywhere, matching `get_or_make_tape(...).read(...)`
            let read_state = self
                .multi_tape
                .get_tape(tape_no)
                .map(|tape| tape.read(term_position))
                .unwrap_or(VOID_STATE);

            if read_state != tape_cell_state {
                return false;
            }
        }
        true
    }

    pub fn process_step(
        &self,
        log_active_writes: bool,
    ) -> Result<ProcessStepResult, AutomataError> {
        // NOTE: Aeneas cannot translate `?` or `return` inside nested loops
        // ("Breaks to outer loops are not supported yet"), so every error is
        // accumulated in `failure` and returned once, after the loops
        let existing_tape_nos = self.multi_tape.get_tape_nos();
        let (min_pos, max_pos) = self.multi_tape.get_range();
        let mut new_multi_tape = self.multi_tape.clone();
        let scan_start = min_pos + self.leftmost_extent;
        let scan_end = max_pos + self.rightmost_extent + 1;

        // record all (tape_no, position) -> tape_cell_state writes
        let mut writes_map: HashMap<(TapeNo, i64), CellState> = HashMap::new();
        let mut annotations_map: HashMap<(TapeNo, i64), BTreeSet<String>> = HashMap::new();
        let mut active_writes: Vec<WriteRecord> = Vec::new();
        let mut failure: Option<AutomataError> = None;

        for position in scan_start..scan_end {
            let mut written_tape_nos: BTreeSet<TapeNo> = BTreeSet::new();

            // apply all matching rules at this position to get new tape states
            for (matching_product, product_writes) in self.prod_to_state_map.iter() {
                if failure.is_some() {
                    continue;
                }
                if !self.product_satisfies(matching_product, position) {
                    continue;
                }

                let annotation = matching_product.get_annotation().to_string();

                for (tape_no, tape_cell_state) in product_writes.iter() {
                    if failure.is_none() {
                        let tape_no = *tape_no;
                        let tape_cell_state = *tape_cell_state;
                        let write_target: (TapeNo, i64) = (tape_no, position);
                        // previously recorded write to this tape cell, if any
                        let prev_write: CellState = _lookup_prev_write(
                            &writes_map,
                            write_target,
                            tape_cell_state,
                        );

                        if prev_write != tape_cell_state {
                            let prev_annotations: Vec<String> =
                                _lookup_annotations(&annotations_map, write_target);

                            failure = Some(AutomataError::ConflictingWrite {
                                tape_no,
                                position,
                                product: matching_product.clone(),
                                annotation: annotation.clone(),
                                previous: prev_write,
                                incoming: tape_cell_state,
                                previous_annotations: prev_annotations,
                            });
                        } else {
                            let write_record = WriteRecord {
                                origin_product: matching_product.copy(),
                                write_target,
                                tape_cell_state,
                                annotation: annotation.clone(),
                            };
                            if log_active_writes {
                                write_record.log();
                            }
                            active_writes.push(write_record);

                            writes_map.insert(write_target, tape_cell_state);
                            _insert_annotation(
                                &mut annotations_map,
                                write_target,
                                annotation.clone(),
                            );

                            match new_multi_tape.get_or_make_tape(tape_no) {
                                Ok(output_tape) => {
                                    output_tape.write(position, tape_cell_state);
                                    written_tape_nos.insert(tape_no);
                                }
                                Err(err) => {
                                    failure = Some(AutomataError::from(err));
                                }
                            }
                        }
                    }
                }
            }

            // copy over unchanged tape cells for tapes that
            // were not written to at this position
            for tape_no in existing_tape_nos.iter() {
                let tape_no = *tape_no;
                if failure.is_none() && !written_tape_nos.contains(&tape_no) {
                    let previous_tape_val: CellState = match self.multi_tape.get_tape(tape_no) {
                        Some(tape) => tape.read(position),
                        None => VOID_STATE,
                    };

                    match new_multi_tape.get_or_make_tape(tape_no) {
                        Ok(new_tape) => {
                            new_tape.write(position, previous_tape_val);
                        }
                        Err(err) => {
                            failure = Some(AutomataError::from(err));
                        }
                    }
                }
            }
        }

        match failure {
            Some(err) => Err(err),
            None => Ok(ProcessStepResult {
                prev_multi_tape: self.multi_tape.clone(),
                new_multi_tape,
                active_writes,
            }),
        }
    }

    /// Set the new state of the multi-tape after going forward a single step.
    /// The returned result also carries the previous multi-tape state.
    pub fn step(&mut self, verbose: bool) -> Result<ProcessStepResult, AutomataError> {
        let process_result = self.process_step(verbose)?;
        self.multi_tape = process_result.new_multi_tape.clone();
        Ok(process_result)
    }
}

/// The state previously written to `target` by an earlier product (the incoming
/// state if there was no earlier write). Kept as a separate function because
/// Aeneas reports an internal error when the lookup is inlined in the nested
/// loops of `process_step`.
pub fn _lookup_prev_write(
    writes_map: &HashMap<(TapeNo, i64), CellState>,
    target: (TapeNo, i64),
    default: CellState,
) -> CellState {
    let found = writes_map.get(&target);
    match found {
        Some(x) => *x,
        None => default,
    }
}

/// The annotations of the products that wrote to `target` so far, in the order
/// of the `BTreeSet` iteration.
pub fn _lookup_annotations(
    annotations_map: &HashMap<(TapeNo, i64), BTreeSet<String>>,
    target: (TapeNo, i64),
) -> Vec<String> {
    let mut previous_annotations: Vec<String> = Vec::new();
    match annotations_map.get(&target) {
        Some(annotations) => {
            for previous in annotations.iter() {
                previous_annotations.push(previous.clone());
            }
        }
        None => {}
    }
    previous_annotations
}

/// Record `value` as an annotation of the write to `target`.
pub fn _insert_annotation(
    annotations_map: &mut HashMap<(TapeNo, i64), BTreeSet<String>>,
    target: (TapeNo, i64),
    value: String,
) {
    annotations_map.entry(target).or_default().insert(value);
}
