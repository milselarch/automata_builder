#!/usr/bin/env python
"""Regenerate the Lean rule tables checked into `lean/AutomataBuilder/`.

The rule table of a `MultiTapeTransitionsGroup` is rendered by
`PyMultiTapeTransitionsGroup.generate_lean_formalization` (implemented in
`src/automata/lean_formalization.rs`). The generated modules only contain data;
the cellular automata semantics live in the hand-written
`AutomataBuilder/CellularAutomata.lean`.

Usage:
    python scripts/generate_lean_rules.py           # (re)write the modules
    python scripts/generate_lean_rules.py --check   # fail if they are stale
"""
from __future__ import annotations

import argparse
import sys
from dataclasses import dataclass
from pathlib import Path

from automata_builder.counter_automata import CounterAutomataBuilder

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean" / "AutomataBuilder"


@dataclass(frozen=True)
class GeneratedModule:
    """A Lean module generated from a transitions group."""

    filename: str
    namespace: str
    builder: str
    transitions_group: str

    def render(self) -> str:
        if self.builder == "CounterAutomataBuilder":
            builder = CounterAutomataBuilder(base=2)
            group = getattr(builder, self.transitions_group)()
        else:  # pragma: no cover - defensive
            raise ValueError(f"unknown builder {self.builder!r}")
        return group.generate_lean_formalization(
            import_path="AutomataBuilder.CellularAutomata",
            namespace=self.namespace,
            definition_name="rules",
        )

    @property
    def path(self) -> Path:
        return LEAN_DIR / self.filename


MODULES: tuple[GeneratedModule, ...] = (
    GeneratedModule(
        filename="CounterCTReducedBase2.lean",
        namespace="AutomataBuilder.CounterCTReducedBase2",
        builder="CounterAutomataBuilder",
        transitions_group="build_ct_reduced_transitions_group",
    ),
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="only check that the committed modules are up to date",
    )
    args = parser.parse_args(argv)

    stale: list[Path] = []
    for module in MODULES:
        rendered = module.render()
        path = module.path
        if args.check:
            existing = path.read_text() if path.exists() else ""
            if existing != rendered:
                stale.append(path)
            continue
        path.write_text(rendered)
        print(f"wrote {path}")

    if stale:
        for path in stale:
            print(
                f"error: {path} is out of date; run "
                f"`python scripts/generate_lean_rules.py`",
                file=sys.stderr,
            )
        return 1
    if args.check:
        print("Lean rule tables are up to date")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
