use indexmap::{IndexMap, IndexSet};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;

use crate::automata::rule_generator::{HALT_STATE, VOID_STATE};
use crate::automata::rule_generator_multitape::AutomataError;
use crate::automata::terms::CellState;
use crate::automata::terms_multitape::{
    AbstractMultiTapeExpression, MultiTapeExpression, MultiTapeProduct, MultiTapeProductFactory,
    MultiTapeState, MultiTapeTerm, TapeNo,
};

pub type TransitionPriority = u32;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MultiTapeTransition {
    pub input_terms: Vec<MultiTapeTerm>,
    pub output_state: MultiTapeState,
    pub annotation: String,
    pub priority: TransitionPriority,
}
impl MultiTapeTransition {
    pub fn new(
        input_terms: Vec<MultiTapeTerm>,
        output_state: MultiTapeState,
        annotation: String,
        priority: TransitionPriority,
    ) -> Self {
        Self {
            input_terms,
            output_state,
            annotation,
            priority,
        }
    }
    pub fn to_product(&self) -> MultiTapeProduct {
        MultiTapeProductFactory::new(self.input_terms.clone())
            .with_annotation(self.annotation.clone())
            .to_product()
    }
}

impl fmt::Display for MultiTapeTransition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "MultiTapeTransition {{ \
                input_terms: {}, output_state: {:?}, \
                annotation: {:?}, priority: {} }}",
            self.to_product()._to_string("D"),
            self.output_state,
            self.annotation,
            self.priority
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum AddTransitionError {
    AnnotationExpected,
    AllTermsAreVoid,
    HasHaltState,
    MultipleTransitionPriorities {
        existing_transitions: Vec<MultiTapeTransition>,
        existing_priority: TransitionPriority,
        new_transition: MultiTapeTransition,
    },
}

impl fmt::Display for AddTransitionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AddTransitionError::AnnotationExpected => {
                write!(f, "Cannot add transition without annotation")
            }
            AddTransitionError::AllTermsAreVoid => {
                write!(f, "Cannot add transition with void-only input terms")
            }
            AddTransitionError::HasHaltState => {
                write!(f, "Cannot add transition with halt state")
            }
            AddTransitionError::MultipleTransitionPriorities {
                existing_transitions,
                existing_priority,
                new_transition,
            } => {
                let existing_transitions_str = existing_transitions
                    .iter()
                    .map(|t| t.to_string())
                    .collect::<Vec<String>>()
                    .join(", ");

                let new_priority = new_transition.priority;
                write!(
                    f,
                    "Cannot add transition {new_transition} \
                    with priority {new_priority} because \
                    there are already transitions {} with priority {}",
                    existing_transitions_str, existing_priority
                )
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CombineTransitionsError {
    SelfRequiresAnnotation,
    OtherRequiresAnnotation,
    AddTransitionError(AddTransitionError),
}

impl fmt::Display for CombineTransitionsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CombineTransitionsError::SelfRequiresAnnotation => {
                write!(
                    f,
                    "Cannot combine transitions while other \
                    group does not require annotation"
                )
            }
            CombineTransitionsError::OtherRequiresAnnotation => {
                write!(
                    f,
                    "Cannot combine transitions while own \
                    group requires annotation"
                )
            }
            CombineTransitionsError::AddTransitionError(err) => {
                write!(f, "AddTransitionError: {}", err)
            }
        }
    }
}

#[derive(Clone, Debug)]
pub struct MultiTapeTransitionsGroup {
    /*
    contains a set of transitions for a multi-tape cellular automaton
    defined as a mapping from input states to output state
    map D[] -> (output tape_no, output state)
    */
    pub transitions: Vec<MultiTapeTransition>,
    pub prod_to_transitions: IndexMap<MultiTapeProduct, IndexSet<MultiTapeTransition>>,
    pub prod_priority_map: IndexMap<MultiTapeProduct, TransitionPriority>,
    pub require_annotation: bool,
}

impl MultiTapeTransitionsGroup {
    pub fn new(require_annotation: bool) -> Self {
        Self {
            transitions: Vec::new(),
            prod_to_transitions: Default::default(),
            prod_priority_map: Default::default(),
            require_annotation,
        }
    }

    pub fn iter_transitions(&self) -> impl Iterator<Item = &MultiTapeTransition> {
        self.transitions.iter()
    }

    pub fn len(&self) -> usize {
        self.transitions.len()
    }

    pub fn is_empty(&self) -> bool {
        self.transitions.is_empty()
    }

    pub fn get_transitions_for_product(
        &self,
        product: &MultiTapeProduct,
    ) -> Option<&IndexSet<MultiTapeTransition>> {
        self.prod_to_transitions.get(product)
    }

    pub fn get_all_states(&self) -> IndexSet<MultiTapeState> {
        let mut all_states: IndexSet<MultiTapeState> = IndexSet::new();

        for transition in self.transitions.iter() {
            for term in transition.input_terms.iter() {
                all_states.insert(MultiTapeState::from_term(term.clone()));
            }
            all_states.insert(transition.output_state.clone());
        }
        all_states
    }

    pub fn add_transition(
        &mut self,
        input_terms: Vec<MultiTapeTerm>,
        output_tape_no: TapeNo,
        output_cell_state: CellState,
        validate_void: bool,
        validate_halt: bool,
        annotation: String,
        priority: TransitionPriority,
    ) -> Result<(), AddTransitionError> {
        /*
        param input_terms:
        param output_tape_no:
        param output_cell_state:
        param validate_void:
        If true, check that the input terms do not all have a void state
        :param validate_halt:
        If true, check that the halt state is not within input terms
        :param annotation:
        :param priority:
        :return:

        TODO: priority is a bit of a hack to deal with products
            that are simultaneously satisfiable given some relevant
            combination of input terms - it might be possible to
            reduce / remove it being necessary by analyzing tape overlaps FSM
         */
        if self.require_annotation && annotation.is_empty() {
            return Err(AddTransitionError::AnnotationExpected);
        }
        if validate_void {
            let is_all_void = input_terms.iter().all(|term| {
                let (_, cell_state) = term.state;
                cell_state == VOID_STATE
            });
            if is_all_void {
                return Err(AddTransitionError::AllTermsAreVoid);
            }
        }
        if validate_halt {
            // NOTE: the `return` is hoisted out of the loop: Aeneas cannot
            // translate a `return` inside a `for` loop ("Breaks to outer loops
            // are not supported yet"), which made the whole `add_transition`
            // body a `sorry` stub
            let mut has_halt = false;
            for term in &input_terms {
                let (_, cell_state) = term.state;
                if cell_state == HALT_STATE {
                    has_halt = true;
                }
            }
            if has_halt {
                return Err(AddTransitionError::HasHaltState);
            }
        }
        let output_state = MultiTapeState::new(output_tape_no, output_cell_state);
        let transition = MultiTapeTransition::new(input_terms, output_state, annotation, priority);
        // println!("TRANSITION_ADD {:?}", transition);
        self._insert_transition(transition)?;
        Ok(())
    }

    pub fn _insert_transition(
        &mut self,
        transition: MultiTapeTransition,
    ) -> Result<(), AddTransitionError> {
        let transition_product = transition.priority;
        let product = transition.to_product();
        let existing_priority = *self
            .prod_priority_map
            .get(&product)
            .unwrap_or(&transition.priority);

        if (existing_priority != transition.priority) {
            let existing_transitions_set = &self.prod_to_transitions[&product];
            let existing_transitions: Vec<MultiTapeTransition> =
                existing_transitions_set.iter().map(|x| x.clone()).collect();

            return Err(AddTransitionError::MultipleTransitionPriorities {
                existing_transitions,
                existing_priority,
                new_transition: transition,
            });
        }
        self.transitions.push(transition.clone());
        self.prod_to_transitions
            .entry(product.clone())
            // NOTE: a closure instead of the function item `IndexSet::new`:
            // Aeneas cannot translate function-valued arguments ("Arrow types are
            // not supported yet"), which made the whole `_insert_transition` body
            // an axiom - i.e. the insertion of compiled single-tape rules was
            // opaque
            .or_insert_with(|| IndexSet::new())
            .insert(transition);
        self.prod_priority_map.insert(product, transition_product);
        Ok(())
    }

    pub fn _insert_transitions(
        &mut self,
        transitions: Vec<MultiTapeTransition>,
    ) -> Result<(), AddTransitionError> {
        for transition in transitions {
            self._insert_transition(transition)?;
        }
        Ok(())
    }

    pub fn or(
        &self,
        other: &MultiTapeTransitionsGroup,
    ) -> Result<MultiTapeTransitionsGroup, CombineTransitionsError> {
        let require_annotation = self.require_annotation || other.require_annotation;

        if require_annotation {
            if !self.require_annotation {
                return Err(CombineTransitionsError::SelfRequiresAnnotation);
            }
            if !other.require_annotation {
                return Err(CombineTransitionsError::OtherRequiresAnnotation);
            }
        }

        let mut combined = MultiTapeTransitionsGroup::new(require_annotation);
        match combined._insert_transitions(self.transitions.clone()) {
            Ok(_) => {}
            Err(err) => {
                return Err(CombineTransitionsError::AddTransitionError(err));
            }
        };
        match combined._insert_transitions(other.transitions.clone()) {
            Ok(_) => {}
            Err(err) => {
                return Err(CombineTransitionsError::AddTransitionError(err));
            }
        }
        Ok(combined)
    }

    pub fn generate_equations(
        &self,
        require_annotations: bool,
    ) -> Result<IndexMap<MultiTapeState, MultiTapeExpression>, AutomataError> {
        let mut state_eq_terms_map: IndexMap<MultiTapeState, Vec<MultiTapeProduct>> =
            IndexMap::new();

        // NOTE: errors are accumulated instead of returned from inside the
        // loops, which Aeneas cannot translate yet
        let mut failure: Option<AutomataError> = None;

        for transition in &self.transitions {
            if failure.is_none() {
                let input_terms = transition.input_terms.clone();
                let output_state = transition.output_state.clone();
                let annotation = transition.annotation.clone();

                let product = MultiTapeProductFactory::new(input_terms)
                    .with_annotation(annotation)
                    .to_product();

                state_eq_terms_map
                    .entry(output_state.clone())
                    .or_insert_with(|| Vec::new())
                    .push(product);

                if require_annotations {
                    // Assuming MultiTapeProduct has a method `get_annotation()`
                    if let Some(product) = state_eq_terms_map
                        .get(&output_state)
                        .and_then(|products| products.last())
                    {
                        if product.get_annotation().is_empty() {
                            failure = Some(AutomataError::EmptyAnnotation {
                                product: product.clone(),
                            });
                        }
                    }
                }
            }
        }

        if let Some(err) = failure {
            return Err(err);
        }

        let mut state_eq_map: IndexMap<MultiTapeState, MultiTapeExpression> = IndexMap::new();

        for next_state in state_eq_terms_map.keys() {
            let expr = MultiTapeExpression::new(state_eq_terms_map[next_state].clone());
            state_eq_map.insert(next_state.clone(), expr);
        }

        // Final validation of equations
        let mut failure: Option<AutomataError> = None;
        for (next_state, expr) in &state_eq_map {
            if failure.is_none() {
                let flat_products = expr._get_products(); // Assuming this method exists
                if flat_products.is_empty() {
                    failure = Some(AutomataError::NoProductsForState {
                        state: next_state.clone(),
                    });
                } else if require_annotations {
                    let mut invalid_annotation: Option<AutomataError> = None;
                    for product in flat_products.iter() {
                        // Assuming PyMultiTapeProduct has a method `get_annotation()`
                        if invalid_annotation.is_none() && product.get_annotation().is_empty() {
                            invalid_annotation = Some(AutomataError::EmptyAnnotation {
                                product: product.clone(),
                            });
                        }
                    }
                    failure = invalid_annotation;
                }
            }
        }

        if let Some(err) = failure {
            return Err(err);
        }

        Ok(state_eq_map)
    }
}

impl PartialEq for MultiTapeTransitionsGroup {
    fn eq(&self, other: &Self) -> bool {
        self.transitions == other.transitions
            && self.prod_to_transitions == other.prod_to_transitions
            && self.prod_priority_map == other.prod_priority_map
    }
}
