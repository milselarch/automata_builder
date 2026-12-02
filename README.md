# `automata_builder`

Tooling to construct and simulate 1D cellular automata.

The automata code is split into two importable libraries:
- a python package - `automata_builder` (pure Python code plus the
  compiled `automata_builder._rust` extension module)
- a rust crate - `automata_builder` (the `automata_builder::automata` module)

Goals of this project:
1. Compile multi-tape cellular automata down to single-tape cellular automata
2. Compose cellular automata together from smaller cellular automata
3. There should be a fixed position or range of positions from
   which it can be determined whether the simulated program has halted

# Setup
Rust is required to build the native extension module.
1. Create a Python 3.12 virtual environment - `python3.12 -m venv venv`
2. Activate the virtual environment - `source venv/bin/activate`
3. Install python dependencies - `python -m pip install -r requirements.txt`
4. Install this project as an editable package - `python -m pip install -e .`
   - This builds the rust extension module (`automata_builder._rust`) with
     [maturin](https://www.maturin.rs/) and installs the `automata_builder`
     python package
5. Regenerate the pyO3 type stubs (`automata_builder/_rust.pyi`) after changing
   any of the rust bindings - `cargo run --bin stub_gen`

## Usage

As a python package:
```python
from automata_builder.rule_generator import RuleGenerator
from automata_builder._rust import A, PyProduct, PyExpression
```

As a rust crate, add it as a dependency in `Cargo.toml`:
```toml
[dependencies]
automata_builder = { git = "https://github.com/milselarch/automata_builder" }
```
```rust
use automata_builder::automata::single_tape_automata::SingleTapeAutomata;
```

### Multi-tape to single-tape compiler
Transitions are declared in python (`counter_automata.py`) and the
compilation is orchestrated from python (`compiled_counter_automata.py`),
but the `compile_tapes` pipeline itself
(tape overlaps FSM, product extension, state path remapping and
transition generation) runs in rust:
```python
from automata_builder.rule_generator_multitape import (
    MultiTapeBuilder, MultiTapeState
)

builder = MultiTapeBuilder(multi_tape_automata=multi_tape_automata)
builder.declare_initial_group_overlaps(
    overlap_states={MultiTapeState(tape_no=1, tape_cell_state=2)}
)
result = builder.compile_tapes()  # python CompileTapesResult
raw_result = builder.compile_tapes_rust()  # rust PyCompileTapesResult
```
- `MultiTapeBuilder` wraps `automata_builder._rust.PyMultiTapeBuilder`
  (`src/automata/py_multi_tape_builder.rs`) and converts its result to the
  python `CompileTapesResult`. The rust implementation lives in
  `src/automata/multi_tape_builder.rs`, `tape_overlaps.rs`,
  `tape_overlaps_fsm.rs` and `multi_tape_product_trie.rs`
- `PythonMultiTapeBuilder` is the original pure python implementation,
  kept as a (much slower) reference

### Automata Builder
1. Run test scripts for automata builder like as follows
   - Make sure to run `python -m pip install -e .` to install 
     `automata_builder` as an editable package first
   - Run `python -m automata_builder.tests.compile_tapes_test` to
     execute `automata_builder/tests/compile_tapes_test.py`
2. Execute counter automata unittests with
   - `python -m unittest discover -s unittests`

### Lean formalization of a transitions group

Every `MultiTapeTransitionsGroup` can render the automata rules it contains as
a Lean 4 module (the operative `product -> {tape_no: output cell state}` table
the simulator iterates over):

```python
group = CounterAutomataBuilder(base=2).build_ct_reduced_transitions_group()
print(group.generate_lean_formalization(
    import_path="AutomataBuilder.CellularAutomata",
    namespace="AutomataBuilder.CounterCTReducedBase2",
    definition_name="rules",
))
```

The generated module only contains the rule table; the semantics (`Rule`,
`Term`, `step`, `run`), an executable windowed simulation with its agreement
theorem with `run`, and the shared part of the conversion proof are
hand-written in:
- `lean/AutomataBuilder/CellularAutomata.lean`
- `lean/AutomataBuilder/CellularAutomataReflect.lean`
- `lean/AutomataBuilder/CounterProofSupport.lean`

Committed modules (rule tables *and* proof modules) are regenerated with

```shell
python scripts/generate_lean_rules.py          # --check to verify in CI
```

For every base `b` in `2 .. 16` this writes
`lean/AutomataBuilder/CounterCTReducedBase{b}.lean` (the rule table of
`CounterAutomataBuilder(base=b).build_ct_reduced_transitions_group()`, 39 rules
for base 2 up to ~1150 for base 16) and
`lean/AutomataBuilder/CounterCTReducedBase{b}Proof.lean`, which proves that the
automaton converts `n` unary data cells into the base-`b` encoding of
`(n + 1) / 2` within `2 * n` timesteps. The proof is a reflection check
(`native_decide`) of the generated rules over a finite `n` range per base (see
`CHECKED_HI` in the script); the general induction is documented in
`findings/automata_counter_lean_formalization.md`.

### Lean definitions (Aeneas)
[Aeneas](https://github.com/AeneasVerif/aeneas) is used to translate the rust
crate into Lean definitions (in `lean/`) that can be used to reason about /
verify the automata code. The translation is done in two steps:
1. [Charon](https://github.com/AeneasVerif/charon) compiles the crate into
   LLBC (`target/aeneas/automata_builder.llbc`)
2. Aeneas translates the LLBC into Lean (`lean/AutomataBuilder/*.lean`)

To regenerate the Lean definitions after changing the rust code, run
```shell
./scripts/generate_lean.sh
```
and commit the changes in `lean/`. CI (`.github/workflows/lean-generation.yml`)
runs the same script and fails if it produces any git diff.

The script (Linux x86_64 / aarch64 or macOS arm64; needs `rustup` and `curl`):
- downloads the prebuilt Aeneas + Charon binaries of the pinned Aeneas
  release (`AENEAS_RELEASE` in the script) into `.aeneas/`. Set
  `AENEAS_DIR` to use an existing install instead
- installs the nightly rust toolchain Charon was built for (with the
  `rustc-dev`, `llvm-tools`, `rust-src` and `miri` components)
- runs Charon on the pure rust modules only - the pyo3 bindings (`py_*`
  modules), serde derives, `Iterator::{copied,cloned}` (which crash
  Aeneas) and rayon (whose mutually recursive traits Aeneas does not
  support) are excluded
- the handful of pure `map`/`reduce`s that the compiler parallelises with
  rayon go through `src/automata/par_iter.rs`, which has a rayon-backed and a
  sequential implementation (cargo feature `parallel`, enabled by default in
  the rust/python build). Aeneas cannot represent rayon's parallel iterators,
  so the script builds the crate with `--no-default-features`
  (`LEAN_SEQUENTIAL`, on by default) and translates the *sequential*
  implementation instead. Both implementations compute the same values (the
  closures are pure and order-preserving), so the formalization contains the
  actual bodies of e.g. `Expression::_expand` instead of axioms. Set
  `LEAN_SEQUENTIAL=0` to translate the rayon build instead (notes live outside
  this repo, in `findings/rayon_formalization.md` next to the checkout)
- runs Aeneas with the Lean backend, `-split-files`, `-loops-to-rec`
  (loops become recursive functions, which Lean can prove monotone inside
  mutually recursive definitions) and `-filter-trait-methods` (trait impls
  only fill in the methods modelled by the Aeneas Lean library)

Generated files in `lean/AutomataBuilder/`:
- `Types.lean`, `Funs.lean` - translated types and functions
- `TypesExternal_Template.lean`, `FunsExternal_Template.lean` - `axiom`s
  for definitions which are not part of the Aeneas standard library
  (e.g. `HashMap`, `IndexMap`, `BTreeMap`, `fmt`) and for functions whose
  bodies Aeneas could not translate
- `TypesExternal.lean`, `FunsExternal.lean` - hand-maintained models of the
  external definitions. They are only seeded from the templates when
  missing, so update them by hand when the templates change. `HashMap`,
  `IndexMap` and `Arc` are modelled as structures (instead of axioms) since
  recursive rust types such as `MultiTapeProductTrie` nest through them,
  which the Lean kernel only accepts for inductive types. The generation
  script runs `scripts/check_lean_external.py` afterwards: it fails if an
  axiom of the hand-maintained file is now a `def` in the generated files
  (Lean would reject the duplicate declaration) and lists template axioms
  that the file does not declare

### Aeneas-compatible rust style

Aeneas only translates a function body if every construct in it is supported, so
a few idioms have to be avoided in code that should end up in `Funs.lean`
(measured, see `findings/aeneas_pipeline_translatability.md` next to the
checkout):

- `.iter().copied()` / `.cloned()` -> `.map(|x| *x)` / `.map(|x| x.clone())`
  (the adapters make Aeneas report an internal error);
- no `break` in `for` loops (Aeneas bug) - use a flag and guards, or a
  `while`/`loop`; `continue` is fine;
- no `?`/`return` inside *nested* loops - hoist the inner loop into a helper
  function, or accumulate the error in an `Option` and return after the loop;
- no function values (`sort_by(f)`) - use a closure (`sort_by(|a, b| f(a, b))`);
- no closures that capture several borrows, and no `match`/`if let` that returns
  a reference (`unwrap_or(&empty)` etc.).

`scripts/pipeline_errors.py target/aeneas/aeneas.log` lists the functions whose
bodies were dropped, with the reason and file:line, which makes it easy to see
what still has to be rewritten.

Two scripts keep the multi-tape -> single-tape compiler honest (both are run by
CI after the generation step, and can be run locally at any time):

```shell
python3 scripts/lean_call_graph.py       # every declaration reachable from
                                         # compile_tapes must be a real `def`
                                         # (no axiom, no `sorry` body)
python3 scripts/pipeline_audit.py target/aeneas/aeneas.log
                                         # no Aeneas root-cause error may be
                                         # attributed to a function in that
                                         # call graph
```

`lean_call_graph.py` takes an optional entry point and Lean output directory, so
it can be pointed at any other pipeline too (e.g.
`python3 scripts/lean_call_graph.py automata.multi_tape_automata.MultiTapeAutomata.process_step`
currently reports the simulation step as `axiom`, which is the next target).

To type-check the generated definitions (needs
[elan](https://github.com/leanprover/elan); `lean/lake-manifest.json` pins
the Aeneas Lean library and its Mathlib dependency):
```shell
cd lean
lake exe cache get  # download prebuilt Mathlib
lake build AutomataBuilder.Types AutomataBuilder.FunsExternal  # types
lake build  # everything, including Funs.lean
```
CI requires the types and external models to build. `Funs.lean` does not
fully type-check yet, so CI builds it on a best-effort basis
(`continue-on-error`).

Aeneas only supports a subset of rust, so some functions are translated as
axioms (Aeneas reports them as errors in `target/aeneas/aeneas.log`). Notably
`break`/`continue` to outer loops and `return`s inside nested loops are not
supported yet. The remaining `Funs.lean` type errors come from the Aeneas
Lean backend / standard library, e.g. `?` inside loops (`ControlFlow`
projections), the missing `Iterator` instance for `slice::IterMut`,
`Option::Some` used as a function (`.map(Some)`), and local variables named
`automata` shadowing the generated `automata.*` namespace.

To upgrade Aeneas, update `AENEAS_RELEASE` in `scripts/generate_lean.sh`
(a tag from https://github.com/AeneasVerif/aeneas/releases), the `rev` in
`lean/lakefile.toml` (the script checks they match) and `lean/lean-toolchain`
(copy `backends/lean/lean-toolchain` from the release), then regenerate.

## TODO
- hand-model `core::iter::traits::iterator::Iterator::fold` (and the
  `*::fold` impls the sequential `map`/`reduce` helpers lower to) so that the
  bodies of `par_iter::map_reduce`/`map_collect` are no longer axiomatic
  (notes in `findings/rayon_formalization.md`, outside this repo)
- mechanize the general `(n + 1) / 2` conversion proof for all `n` (phase
  invariant; notes in `findings/automata_counter_lean_formalization.md`, outside
  this repo)
- make the counter value stationary after `2n` steps (currently it keeps moving
  for every base; see §4 of the same findings file)
- design counter automata that operates within data range
- add unittest for single-tape compiled automata
- implement web automata visualizer tool

# DONE
- interactive TUI automata player (`automata-tui`, run with `cargo run` inside
  `automata-tui/` - see [automata-tui/README.md](automata-tui/README.md))
- multi-tape to single-tape cellular automata compiler
- port cellular automata simulator to rust
- port multi-tape to single-tape compiler (`compile_tapes`) to rust
