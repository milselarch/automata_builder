//! Lean formalization generation for multi-tape transition groups.
//!
//! `MultiTapeTransitionsGroup::generate_lean_formalization` renders the
//! *operative* rule table of a transition group (the same `product -> writes`
//! table the simulator iterates over, see
//! `MultiTapeAutomata::reverse_state_eq_map`) as a Lean 4 module.
//!
//! The generated module only contains data; the cellular automaton semantics
//! (`Rule`, `Term`, `step`, `run`, ...) live in the hand-written
//! `AutomataBuilder.CellularAutomata` module which the generated file imports.
//!
//! This module is a code-generation utility: it is excluded from the
//! Charon/Aeneas translation in `scripts/generate_lean.sh` (it is not part of
//! the automata runtime), so adding functions here does not change
//! `lean/AutomataBuilder/Funs.lean`.

use crate::automata::multi_tape_automata::MultiTapeAutomata;
use crate::automata::multi_tape_transition::MultiTapeTransitionsGroup;
use crate::automata::rule_generator_multitape::AutomataError;

/// Default import statement placed at the top of the generated module.
pub const DEFAULT_LEAN_IMPORT: &str = "AutomataBuilder.CellularAutomata";
/// Default name of the generated rule-table definition.
pub const DEFAULT_LEAN_DEFINITION_NAME: &str = "rules";

/// Options controlling the shape of the generated Lean module.
#[derive(Debug, Clone)]
pub struct LeanFormalizationConfig {
    /// `import` line emitted at the top of the file; `None` emits no import.
    pub import_path: Option<String>,
    /// `namespace` the rule table is declared in; `None` emits no namespace.
    pub namespace: Option<String>,
    /// Name of the generated `List Rule` definition.
    pub definition_name: String,
    /// Whether to emit explanatory doc comments.
    pub include_comments: bool,
}

impl Default for LeanFormalizationConfig {
    fn default() -> Self {
        Self {
            import_path: Some(DEFAULT_LEAN_IMPORT.to_string()),
            namespace: None,
            definition_name: DEFAULT_LEAN_DEFINITION_NAME.to_string(),
            include_comments: true,
        }
    }
}

/// A single input term of a rule: read cell `offset` (relative to the scan
/// position) of `tape` and require it to equal `state`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct LeanTerm {
    pub offset: i64,
    pub tape: u64,
    pub state: u64,
}

/// A single rule of the formalization: when every input term matches at scan
/// position `p`, each `(tape, state)` write is applied at position `p`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanRule {
    pub name: String,
    pub terms: Vec<LeanTerm>,
    pub writes: Vec<(u64, u64)>,
}

impl LeanRule {
    /// Render a term as `⟨offset, tape, state⟩`.
    fn render_term(term: &LeanTerm) -> String {
        let offset = if term.offset < 0 {
            format!("({})", term.offset)
        } else {
            term.offset.to_string()
        };
        format!("⟨{}, {}, {}⟩", offset, term.tape, term.state)
    }

    /// Render a write as `(tape, state)`.
    fn render_write(write: &(u64, u64)) -> String {
        format!("({}, {})", write.0, write.1)
    }

    /// Render the rule on a single Lean source line.
    pub fn to_lean(&self) -> String {
        let terms = self
            .terms
            .iter()
            .map(LeanRule::render_term)
            .collect::<Vec<String>>()
            .join(", ");
        let writes = self
            .writes
            .iter()
            .map(LeanRule::render_write)
            .collect::<Vec<String>>()
            .join(", ");
        format!(
            "  ⟨\"{}\", [{}], [{}]⟩",
            escape_lean_string(&self.name),
            terms,
            writes
        )
    }
}

/// Escape a string so it can be embedded in a Lean string literal.
fn escape_lean_string(value: &str) -> String {
    let mut escaped = String::with_capacity(value.len());
    for char in value.chars() {
        match char {
            '\\' => escaped.push_str("\\\\"),
            '"' => escaped.push_str("\\\""),
            '\n' => escaped.push_str("\\n"),
            '\r' => escaped.push_str("\\r"),
            '\t' => escaped.push_str("\\t"),
            _ => escaped.push(char),
        }
    }
    escaped
}

/// Canonical (deterministic) rule table of a transition group.
///
/// Terms of every rule are sorted by `(offset, tape, state)` and deduplicated,
/// writes are sorted by tape, and identical rules are collapsed. This mirrors
/// the matching semantics exactly: a product matches independently of the
/// order of its terms, and duplicate writes of the same value are idempotent.
pub fn build_lean_rules(
    transitions_group: &MultiTapeTransitionsGroup,
) -> Result<Vec<LeanRule>, AutomataError> {
    let state_eq_map = transitions_group.generate_equations(false)?;
    let prod_to_state_map = MultiTapeAutomata::reverse_state_eq_map(&state_eq_map, false)?;

    // Several transitions can share one product (e.g. a product which both
    // shifts a counter digit and cancels a carry cell). The annotations of all
    // of them are joined so that the generated rule name documents every
    // transition that contributes to it.
    let mut annotations_for_terms: Vec<(Vec<LeanTerm>, String)> = Vec::new();
    for transition in transitions_group.iter_transitions() {
        let mut terms: Vec<LeanTerm> = transition
            .input_terms
            .iter()
            .map(|term| LeanTerm {
                offset: term.position,
                tape: u64::from(term.get_tape_no()),
                state: u64::from(term.get_tape_cell_state()),
            })
            .collect();
        terms.sort();
        terms.dedup();
        let annotation = transition.annotation.trim().to_string();
        if !annotation.is_empty() {
            annotations_for_terms.push((terms, annotation));
        }
    }

    let mut lean_rules: Vec<LeanRule> = Vec::with_capacity(prod_to_state_map.len());
    for (product, tape_writes) in prod_to_state_map.iter() {
        let mut terms: Vec<LeanTerm> = product
            .to_flat_terms()
            .iter()
            .map(|term| LeanTerm {
                offset: term.position,
                tape: u64::from(term.get_tape_no()),
                state: u64::from(term.get_tape_cell_state()),
            })
            .collect();
        terms.sort();
        terms.dedup();

        let mut writes: Vec<(u64, u64)> = tape_writes
            .iter()
            .map(|(tape_no, cell_state)| (u64::from(*tape_no), u64::from(*cell_state)))
            .collect();
        writes.sort();

        let mut names: Vec<String> = Vec::new();
        for (annotation_terms, annotation) in annotations_for_terms.iter() {
            if annotation_terms == &terms && !names.contains(annotation) {
                names.push(annotation.clone());
            }
        }
        let name = if names.is_empty() {
            let annotation = product.get_annotation().trim().to_string();
            if annotation.is_empty() {
                format!("RULE_{}", lean_rules.len())
            } else {
                annotation
            }
        } else {
            names.join("+")
        };

        let rule = LeanRule {
            name,
            terms,
            writes,
        };
        if !lean_rules.contains(&rule) {
            lean_rules.push(rule);
        }
    }
    Ok(lean_rules)
}

impl MultiTapeTransitionsGroup {
    /// Generate a Lean 4 module containing the automata rules of this
    /// transition group (see [`LeanFormalizationConfig`] for the default
    /// module shape).
    pub fn generate_lean_formalization(&self) -> Result<String, AutomataError> {
        self.generate_lean_formalization_with(&LeanFormalizationConfig::default())
    }

    /// Generate a Lean 4 module containing the automata rules of this
    /// transition group.
    ///
    /// The rule table is the operative one used by the simulator:
    /// `product -> {tape_no: output tape cell state}`. Only data is emitted;
    /// the semantics of a `Rule` are defined once in the imported Lean module.
    pub fn generate_lean_formalization_with(
        &self,
        config: &LeanFormalizationConfig,
    ) -> Result<String, AutomataError> {
        let rules = build_lean_rules(self)?;

        let mut out = String::new();
        if config.include_comments {
            out.push_str(
                "/-\n  Automata rules generated by\n  \
                `MultiTapeTransitionsGroup::generate_lean_formalization`.\n\n  \
                Do not edit this file by hand; regenerate it instead (see\n  \
                `scripts/generate_lean_rules.py`).\n-/\n",
            );
        }
        if let Some(import_path) = &config.import_path {
            out.push_str(&format!("import {}\n", import_path.trim()));
            out.push('\n');
        }

        if let Some(namespace) = &config.namespace {
            out.push_str(&format!("namespace {}\n\n", namespace.trim()));
        }
        if let Some(import_path) = &config.import_path {
            out.push_str(&format!("open {}\n\n", import_path.trim()));
        }

        if config.include_comments {
            let num_terms: usize = rules.iter().map(|rule| rule.terms.len()).sum();
            let tapes = used_tapes(&rules);
            let states = used_states(&rules);
            out.push_str(&format!(
                "/-- The {} automata rules of this transition group.\n\n\
                * {} input terms in total\n\
                * tapes referenced: {}\n\
                * cell states referenced: {}\n-/\n",
                rules.len(),
                num_terms,
                join_numbers(&tapes),
                join_numbers(&states),
            ));
        }
        out.push_str(&format!(
            "def {} : List Rule := [\n",
            config.definition_name.trim()
        ));
        for rule in rules.iter() {
            out.push_str(&rule.to_lean());
            out.push_str(",\n");
        }
        out.push_str("]\n");
        if let Some(namespace) = &config.namespace {
            out.push_str(&format!("\nend {}\n", namespace.trim()));
        }
        Ok(out)
    }
}

fn join_numbers(numbers: &[u64]) -> String {
    numbers
        .iter()
        .map(|number| number.to_string())
        .collect::<Vec<String>>()
        .join(" ")
}

/// Sorted list of tape numbers referenced by the rules.
fn used_tapes(rules: &[LeanRule]) -> Vec<u64> {
    let mut tapes: Vec<u64> = Vec::new();
    for rule in rules {
        for term in &rule.terms {
            tapes.push(term.tape);
        }
        for (tape_no, _) in &rule.writes {
            tapes.push(*tape_no);
        }
    }
    tapes.sort();
    tapes.dedup();
    tapes
}

/// Sorted list of cell states referenced by the rules.
fn used_states(rules: &[LeanRule]) -> Vec<u64> {
    let mut states: Vec<u64> = Vec::new();
    for rule in rules {
        for term in &rule.terms {
            states.push(term.state);
        }
        for (_, cell_state) in &rule.writes {
            states.push(*cell_state);
        }
    }
    states.sort();
    states.dedup();
    states
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::automata::terms::CellState;
    use crate::automata::terms_multitape::{MultiTapeTerm, TapeNo};

    fn sample_group() -> MultiTapeTransitionsGroup {
        let mut group = MultiTapeTransitionsGroup::new(true);
        // move a counter digit one cell to the left and increment it
        group
            .add_transition(
                vec![
                    MultiTapeTerm::new(0, (1, 4), false),
                    MultiTapeTerm::new(0, (2, 0), false),
                    MultiTapeTerm::new(1, (1, 8), false),
                ],
                1 as TapeNo,
                4 as CellState,
                true,
                true,
                "SHIFT_AND_INC".to_string(),
                0,
            )
            .unwrap();
        // spawn a carry cell to the right
        group
            .add_transition(
                vec![
                    MultiTapeTerm::new(0, (1, 4), false),
                    MultiTapeTerm::new(0, (2, 2), false),
                    MultiTapeTerm::new(1, (1, 8), false),
                ],
                2 as TapeNo,
                2 as CellState,
                true,
                true,
                "SPAWN_CARRY".to_string(),
                0,
            )
            .unwrap();
        group
    }

    #[test]
    fn generates_lean_rules() {
        let group = sample_group();
        let rules = build_lean_rules(&group).unwrap();
        assert_eq!(rules.len(), 2);
        assert_eq!(rules[0].name, "SHIFT_AND_INC");
        assert_eq!(rules[0].writes, vec![(1, 4)]);
        assert_eq!(
            rules[0].terms,
            vec![
                LeanTerm {
                    offset: 0,
                    tape: 1,
                    state: 4
                },
                LeanTerm {
                    offset: 0,
                    tape: 2,
                    state: 0
                },
                LeanTerm {
                    offset: 1,
                    tape: 1,
                    state: 8
                },
            ]
        );
        assert_eq!(rules[1].writes, vec![(2, 2)]);
    }

    #[test]
    fn terms_are_sorted_and_deduplicated() {
        let mut group = MultiTapeTransitionsGroup::new(false);
        group
            .add_transition(
                vec![
                    MultiTapeTerm::new(1, (1, 8), false),
                    MultiTapeTerm::new(-1, (0, 2), false),
                    MultiTapeTerm::new(-1, (0, 2), false),
                ],
                1 as TapeNo,
                4 as CellState,
                true,
                true,
                String::new(),
                0,
            )
            .unwrap();
        let rules = build_lean_rules(&group).unwrap();
        assert_eq!(rules.len(), 1);
        assert_eq!(
            rules[0].terms,
            vec![
                LeanTerm {
                    offset: -1,
                    tape: 0,
                    state: 2
                },
                LeanTerm {
                    offset: 1,
                    tape: 1,
                    state: 8
                },
            ]
        );
        // unnamed rules get a deterministic synthetic name
        assert_eq!(rules[0].name, "RULE_0");
    }

    #[test]
    fn emits_module() {
        let group = sample_group();
        let config = LeanFormalizationConfig {
            import_path: Some("AutomataBuilder.CellularAutomata".to_string()),
            namespace: Some("Test.Namespace".to_string()),
            definition_name: "testRules".to_string(),
            include_comments: true,
        };
        let generated = group.generate_lean_formalization_with(&config).unwrap();
        assert!(generated.contains("import AutomataBuilder.CellularAutomata"));
        assert!(generated.contains("namespace Test.Namespace"));
        assert!(generated.contains("def testRules : List Rule := ["));
        assert!(generated
            .contains("  ⟨\"SHIFT_AND_INC\", [⟨0, 1, 4⟩, ⟨0, 2, 0⟩, ⟨1, 1, 8⟩], [(1, 4)]⟩,"));
        assert!(
            generated.contains("  ⟨\"SPAWN_CARRY\", [⟨0, 1, 4⟩, ⟨0, 2, 2⟩, ⟨1, 1, 8⟩], [(2, 2)]⟩,")
        );
        assert!(generated.trim_end().ends_with("end Test.Namespace"));
    }

    #[test]
    fn generation_is_deterministic() {
        let group = sample_group();
        let first = group.generate_lean_formalization().unwrap();
        let second = group.generate_lean_formalization().unwrap();
        assert_eq!(first, second);
    }

    #[test]
    fn string_escaping() {
        assert_eq!(escape_lean_string("A\"b\\c"), "A\\\"b\\\\c");
    }
}
