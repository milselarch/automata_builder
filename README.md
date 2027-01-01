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

### Correctness of the multi-tape -> single-tape compiler

`lean/AutomataBuilder/SingleTapeCompilation.lean` states what `compile_tapes` is
supposed to do: `encode` maps a multi-tape configuration to the single-tape one
that stores the per-tape *state path* at every position (the `state_remap`
layout), and the compiled automaton must perform the same rewrite:

```
stStep (encode C) = encode (mtStep C)      -- one step, and likewise n steps
```

Both step functions mirror the rust ones (`process_step` on each side; the
single-tape trie lookup is an abstract `pick` with `PickMem`/`PickMatch`/
`PickComplete`). Given the correspondence hypothesis `Encodes` the square is
proved (`step_commutes`, `run_commutes`, `example_step_commutes`), `sorry`-free.
`Encodes` itself — that every rule matching the encoded configuration writes the
encoded post-step path, which is what the whitelist/priority/same-writes
machinery of `compile_tapes` must guarantee — is not assumed anywhere: the table
is *built* in `SingleTapeCompilationTable.lean` and the end-to-end theorem is
proved about that construction (`run_commutes_of_table`). What remains is a
hypothesis about the rust loops, stated as the predicate `EmitsTableOf` (§5 of
`SingleTapeCompilation.lean`), so the development has **no `sorry`**. See
`findings/single_tape_compilation_proof.md` next to the checkout.

```shell
./scripts/check_single_tape_compilation.sh   # build + audit (no sorryAx)
```

### What is proved about `compile_tapes` (and what is not)

`lean/AutomataBuilder/SingleTapeCompilation.lean` states the correctness
property (`stStep (encode C) = encode (mtStep C)`, and the same for `n` steps),
proves the simulation engine that carries it (`step_commutes`, `run_commutes`,
`sorry`-free), and *states* (it does not assume) the remaining refinement: that
the emitted rule table is the table of the products (`EmitsTableOf`).

The implementation-level connection is spread over three more modules:
`SingleTapeCompilationRemap.lean` models the state-path remap
(`revLookup (remap p) = p`, injectivity) and defines the translation
`MultiTapeTransition -> SRule` (`toSRule`, with
`toSRule_transitionOf_eq_compiledRule`); `SingleTapeCompilationEmit.lean` writes the
compiler loops as folds and *proves* that they insert exactly the table
(`emitsTableOf_emitProducts`, `emittedRules_of_loops`); and
`SingleTapeCompilationModelCode.lean` proves `compiled_transitions_correct`, the
run of the single-tape automaton driven by the compiled transitions' lookup equals
the encoding of the multi-tape run. What remains are three `Prop`s naming the
function-level facts about the generated code (`LoopsFillTable`,
`CompiledRulesMatch`, `LookupRefines`) - no `sorry` hides them.

**`run_commutes_of_table`** (in `SingleTapeCompilationTable.lean`) is the complete
statement for the *abstract* table: the table that `compile_tapes` is specified to
emit — product rules plus the neutral rules, with the priority ordering — drives
the single-tape automaton to exactly the multi-tape rewrites, for any number of
steps, `sorry`-free. The only algorithmic input left is `Covers` (the overlap
whitelist contains the state paths that occur) and the refinement that the rust
loops fill exactly that table. See `findings/emitted_table_proof.md`.

What *is* also proved about the emitted table (`sorry`-free): a compiled rule is a
function of the state paths it reads (`compiledRule_congr`) — which is why a finite
rule table can represent the automaton at all —, and for a table built from a
finite set of path assignments the shape and totality halves of `CompiledTable`
(`shape_of_tableOfAssignments`, `total_of_tableOfAssignments`,
`productTableOk_of_assignments`). What remains of the obligation is the coverage
hypothesis (`Covers`: the overlap whitelists contain every path combination that
occurs) and the neutral-rule/priority clause.

The mathematics of that obligation is done: the neutral rules, the priority
ordering, the rule construction, the shape/totality of the table and the `n`-step
simulation are all proved (`run_commutes_of_table`). What remains is the
*implementation-level* connection: (i) the compiled rules live in
`MultiTapeTransition`s whose state fields are state-path ids, so mapping them to
`SRule` needs the remap's `rev_lookup` (still an uninterpreted model);
(ii) the loops of `build_transitions_for_product` must be shown to fill exactly
`emittedTable` (needs the container specifications of
`lean/AutomataBuilder/Containers.lean` plus Aeneas loop proofs);
(iii) `Covers` — *proved*, including the fixpoint argument: `coarseWhitelist_closed`
and the end-to-end `run_commutes_of_coarseWhitelist` (no closure hypothesis); only
the *offset-aware pruned* whitelist of the rust loop still needs its loop invariant
(`SingleTapeCompilationCoverage.lean`: the invariant `Whitelist.holds_run`, the
cartesian-product enumeration and the end-to-end `run_commutes_of_whitelist`).
`lean/AutomataBuilder/CompileTapesBridge.lean` already contains the type-checked
first half of (i)/(ii): `toMTerm`/`toMProduct`/`toMProducts` and lemmas showing the
translation commutes with the list operations. Details:
`findings/emitted_table_proof.md` and `findings/implementation_connection.md`.

`AutomataTransitionsGroup::_insert_transition` (the function that inserts the
compiled rules) used to be an axiom and now has a real body, so the emitted table
is no longer opaque: see `findings/compile_tapes_proof_blockers.md`.

### Aeneas-compatible rust style

Aeneas only translates a function body if every construct in it is supported, so
a few idioms have to be avoided in code that should end up in `Funs.lean`
(measured, see `findings/aeneas_pipeline_translatability.md` next to the
checkout):

- `.iter().copied()` / `.cloned()` -> `.map(|x| *x)` / `.map(|x| x.clone())`
  (the adapters make Aeneas report an internal error);
- no `break` in `for` loops (Aeneas bug) - use a flag and guards, or a
  `while`/`loop`; `continue` is fine;
- no `?`/`return` inside loops, and no `?` directly after a call that hands out a
  `&mut` guard (e.g. `get_or_make_tape(..)?`) - accumulate the error in an
  `Option`/`match` and return after the loop, or `match` on the result
  (`MultiTapeAutomata::process_step` is the reference: one
  `let mut failure: Option<AutomataError>`, an `if failure.is_none()` guard at
  every nesting level, a single `match failure` after the loops);
- a tuple-keyed map lookup (`writes_map.get(&(tape, position))`) inlined in
  *nested* loops makes Aeneas report an internal error; the same lookup in a
  loop-free helper function translates fine, so hoist it
  (`_lookup_prev_write`, `_lookup_annotations`, `_insert_annotation`);
- iterating a `BTreeSet<String>` (or comparing `String`s) pulls in `String`'s
  `Ord`/`Eq` impls, which Aeneas emits as mutually recursive `impl_def`s Lean
  rejects. `FunsExternal.lean` therefore has to carry the three
  `alloc.string.String.Insts.CoreCmp*` axioms of the Aeneas template - they are
  only needed once some translated function orders strings;
- no mutation through `.iter_mut()`: `for … in vec.iter_mut()` and
  `vec.iter_mut().enumerate()` lose their write-back in the Lean model
  (`Iterator` is modelled without the mut-region back function), so the writes
  silently disappear. Build a fresh vector from `.iter()` instead (that is also
  what keeps the model faithful) - see `Product::_assign_base_indexes`;
- no `for_each`/`map` closures over `&mut` elements (`_terms.iter_mut()
  .for_each(|term| …)`): the `FnOnce`/`FnMut` models expect a `Unit` result while
  Aeneas emits the updated element. Use `for … in ….iter()` and rebuild;
- no function values (`sort_by(f)`) - use a closure (`sort_by(|a, b| f(a, b))`);
- no closures that capture several borrows, and no `match`/`if let` that returns
  a reference (`unwrap_or(&empty)` etc.);
- do not name a parameter `automata`: Aeneas names the Lean binder after the
  rust parameter, and the binder then shadows the `automata.*` namespace, so
  every generated `automata.multi_tape_automata.…` name fails to resolve (this
  was 8 of the `Funs.lean` errors).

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
reports the simulation step: it is a real `def` as well now, so both halves of the
`stStep (encode C) = encode (mtStep C)` model are backed by generated code).

To type-check the generated definitions (needs
[elan](https://github.com/leanprover/elan); `lean/lake-manifest.json` pins
the Aeneas Lean library and its Mathlib dependency):
```shell
cd lean
lake exe cache get  # download prebuilt Mathlib
lake build AutomataBuilder.Types AutomataBuilder.FunsExternal  # types
lake build  # everything, including Funs.lean
```
CI builds all of it (`lake build`), including `Funs.lean`: the 63 type errors
it used to have are fixed (see `findings/funs_lean_typecheck.md` next to the
checkout).

Aeneas only translates a subset of rust, so some function bodies are dropped
(Aeneas reports them as errors in `target/aeneas/aeneas.log`; they become
axioms in `*_Template.lean`, or `sorry` stubs in `Funs.lean`). None of them are
reachable from `compile_tapes` (`scripts/lean_call_graph.py` enforces that).

Three declarations cannot be *defined* at all: the `Debug`/`Clone` impls of
`MultiTapeProductTrie`/`ProductWritesTrie` recurse through the `HashMap`/`Arc`
models, which are structures in the Lean model, so there is no structurally
decreasing argument. `scripts/patch_generated_lean.py` (run by
`generate_lean.sh`) turns exactly those into `axiom`s and prints which ones it
patched.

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
