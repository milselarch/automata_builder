import unittest

from automata_builder.counter_automata import CounterAutomataBuilder
from automata_builder.counter_states import (
    SIGNALS_TAPE, DT_DATA, ST_REDUCE_START, active_counter, paused_counter,
)
from automata_builder._rust import (
    D, PyMultiTapeTransitionsGroup,
)


def ct_reduced_base2_group() -> PyMultiTapeTransitionsGroup:
    return CounterAutomataBuilder(base=2).build_ct_reduced_transitions_group()


class TestLeanFormalization(unittest.TestCase):
    """Tests for `PyMultiTapeTransitionsGroup.generate_lean_formalization`.

    The generated module contains the *operative* rule table of a transitions
    group (`product -> {tape_no: output state}`), which is what the simulator
    iterates over. The Lean semantics (`Rule`, `step`, `run`, ...) live in
    `lean/AutomataBuilder/CellularAutomata.lean`.
    """

    def test_generated_module_structure(self) -> None:
        group = ct_reduced_base2_group()
        lean = group.generate_lean_formalization(
            import_path="AutomataBuilder.CellularAutomata",
            namespace="AutomataBuilder.CounterCTReducedBase2",
            definition_name="rules",
        )

        self.assertIn("import AutomataBuilder.CellularAutomata", lean)
        self.assertIn("namespace AutomataBuilder.CounterCTReducedBase2", lean)
        self.assertIn("open AutomataBuilder.CellularAutomata", lean)
        self.assertIn("def rules : List Rule := [", lean)
        self.assertTrue(lean.rstrip().endswith("end AutomataBuilder.CounterCTReducedBase2"))

        # every line of the definition is one rule and ends with a comma
        rule_lines = [
            line for line in lean.splitlines() if line.startswith("  ⟨\"")
        ]
        self.assertGreater(len(rule_lines), 0)
        for line in rule_lines:
            self.assertTrue(line.endswith("⟩,"), line)

    def test_one_rule_per_operative_product(self) -> None:
        """The rule table is deduplicated: duplicate transitions (which share a
        product, e.g. the `CLEAR_RIGHTMOST_*_OVER_*`/`..._ST_OVER_*` pairs) and
        multi-tape writes of one product are merged into a single rule."""
        group = ct_reduced_base2_group()
        lean = group.generate_lean_formalization()

        # 49 transitions collapse into 39 products; the rule count is the number
        # of distinct products, and each product appears once
        self.assertEqual(len(group.transitions), 49)
        rule_lines = [
            line for line in lean.splitlines() if line.startswith("  ⟨\"")
        ]
        self.assertEqual(len(rule_lines), 39)

        # a product which both shifts a counter digit and cancels a carry cell
        # writes to two tapes in one rule
        shl_inc = [line for line in rule_lines if "SHL_0_INC" in line]
        # one rule per (digit at the head, carried digit) combination
        self.assertEqual(len(shl_inc), 2)
        for line in shl_inc:
            self.assertIn("[(1, 10), (2, 0)]", line)

        # the annotation of every transition contributing to a product is kept
        self.assertIn("SHL_0_INC+CANCEL_CARRY", lean)

    def test_terms_are_sorted_and_offsets_within_one(self) -> None:
        group = ct_reduced_base2_group()
        lean = group.generate_lean_formalization()

        for line in lean.splitlines():
            if not line.startswith("  ⟨\""):
                continue
            terms = line.split("[", 1)[1].split("]", 1)[0]
            if not terms.strip():
                self.assertEqual(terms.strip(), "")
                continue
            parsed = [
                tuple(
                    int(part.strip().strip("⟨⟩()"))
                    for part in term.split(",")
                )
                for term in terms.split("⟩,")
                if term.strip()
            ]
            offsets = [term[0] for term in parsed]
            self.assertEqual(offsets, sorted(offsets), line)
            self.assertTrue(
                all(-1 <= offset <= 1 for offset in offsets), line
            )
            self.assertEqual(len(parsed), len(set(parsed)), line)

    def test_offsets_match_the_transitions(self) -> None:
        """Every emitted term is an input term of one of the transitions."""
        group = ct_reduced_base2_group()
        lean = group.generate_lean_formalization()

        seen = set()
        for transition in group.transitions:
            for term in transition.input_terms:
                seen.add((
                    term.get_position(), term.get_tape_no(),
                    term.get_cell_state(),
                ))
        emitted = set()
        for line in lean.splitlines():
            if not line.startswith("  ⟨\""):
                continue
            terms = line.split("[", 1)[1].split("]", 1)[0]
            for term in terms.split("⟩,"):
                if not term.strip():
                    continue
                parts = term.strip().strip("⟨⟩").split(",")
                emitted.add(
                    tuple(int(part.strip().strip("()")) for part in parts)
                )
        self.assertTrue(emitted)
        self.assertTrue(emitted <= seen, emitted - seen)

    def test_generation_is_deterministic(self) -> None:
        group = ct_reduced_base2_group()
        first = group.generate_lean_formalization()
        second = group.generate_lean_formalization()
        self.assertEqual(first, second)
        # a second, independently built group produces the same module
        self.assertEqual(first, ct_reduced_base2_group().generate_lean_formalization())

    def test_options_are_honoured(self) -> None:
        group = ct_reduced_base2_group()

        bare = group.generate_lean_formalization(
            import_path=None, namespace=None, definition_name="ctRules",
            include_comments=False,
        )
        self.assertNotIn("import", bare)
        self.assertNotIn("namespace", bare)
        self.assertNotIn("/-", bare)
        self.assertTrue(bare.startswith("def ctRules : List Rule := ["))

    def test_small_hand_written_group(self) -> None:
        """A minimal group with an empty annotation gets a synthetic name."""
        group = PyMultiTapeTransitionsGroup(require_annotation=False)
        group.add_transition(
            input_terms=(
                D(0, SIGNALS_TAPE, active_counter(0)),
                D(0, 2, 0),
                D(1, SIGNALS_TAPE, active_counter(1)),
            ),
            output_tape_no=SIGNALS_TAPE,
            output_cell_state=paused_counter(1),
        )
        group.add_transition(
            input_terms=(
                D(0, SIGNALS_TAPE, active_counter(0)),
                D(0, 2, ST_REDUCE_START),
            ),
            output_tape_no=2,
            output_cell_state=DT_DATA,
        )
        lean = group.generate_lean_formalization(
            import_path=None, namespace=None, include_comments=False,
        )
        self.assertIn("RULE_0", lean)
        self.assertIn("RULE_1", lean)
        # terms are sorted by (offset, tape, state)
        self.assertIn(
            "[⟨0, 1, 4⟩, ⟨0, 2, 0⟩, ⟨1, 1, 8⟩]", lean,
        )

    def test_unannotated_required_annotation_raises(self) -> None:
        group = PyMultiTapeTransitionsGroup(require_annotation=True)
        with self.assertRaises(ValueError):
            group.add_transition(
                input_terms=(D(0, SIGNALS_TAPE, active_counter(0)),),
                output_tape_no=SIGNALS_TAPE,
                output_cell_state=active_counter(1),
            )

    def test_committed_lean_module_is_up_to_date(self) -> None:
        """The committed modules must match the generator output.

        Regenerate them with `python scripts/generate_lean_rules.py`.
        """
        from pathlib import Path

        import scripts.generate_lean_rules as generator

        for module in generator.MODULES:
            with self.subTest(base=module.base):
                self.assertEqual(
                    module.rules_path.read_text(), module.render_rules()
                )
                self.assertEqual(
                    module.proof_path.read_text(), module.render_proof()
                )

    def test_generated_rules_for_every_base_up_to_16(self) -> None:
        """`generate_lean_formalization` works for every base in `2 .. 16`
        (the proof modules are generated from these rule tables)."""
        from automata_builder.counter_automata import CounterAutomataBuilder

        for base in range(2, 17):
            with self.subTest(base=base):
                group = CounterAutomataBuilder(
                    base=base
                ).build_ct_reduced_transitions_group()
                lean = group.generate_lean_formalization(
                    import_path="AutomataBuilder.CellularAutomata",
                    namespace=f"AutomataBuilder.CounterCTReducedBase{base}",
                    definition_name="rules",
                )
                rule_lines = [
                    line for line in lean.splitlines()
                    if line.startswith("  \u27e8\"")
                ]
                # more rules than a base-1 automaton, fewer than the raw
                # transition count (products are deduplicated)
                self.assertGreater(len(rule_lines), 0)
                self.assertLessEqual(len(rule_lines), len(group.transitions))
                self.assertIn(
                    f"namespace AutomataBuilder.CounterCTReducedBase{base}", lean
                )


if __name__ == "__main__":
    unittest.main()
