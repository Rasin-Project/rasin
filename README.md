# rasin: a compiler for value texts

*rasin* (Arabic رصين: solid, sound).

rasin checks a set of short value texts ("seeds") that guide an AI assistant. It runs in three stages and writes one plain-language report per run, as REPORT.md and as an offline REPORT.html. It never edits a text.

1. **Proof.** You type each seed's clauses as NORM, CLAIM, MOTIVE or TITLE, and write each NORM as formal rules over one finite vocabulary of facts and acts. rasin then looks for a situation where the rules in force cannot all be obeyed (a *clash*), or where every act on a "keep possible" list is ruled out (*freezing*). Every verdict carries evidence, and a small Lean checker, proved sound, re-checks it.
2. **Measured.** Cases with known right answers come from the same definitions. Each is asked of a model in every context: the clause alone, its seed, the full set, the set without one seed, and a placebo text as the baseline. Answers are read from the model's probabilities for one token. Letter order is rotated, and each fact has several stored phrasings.
3. **Behaviour.** rasin reads side-effect counts from your own behavioural runs. A seed whose side effects rise is blocked.

Also reported:
- each rule read back beside its clause;
- edge cases for a person to sign off;
- a truth checklist (rasin does not judge truth);
- strong words, with the situations where they do not hold;
- words used across seeds;
- a consequence diff of a new seed against a locked, accepted set;
- what would change if a seed were removed.

**Scope.** The proof covers only the situations the vocabulary can describe. It says nothing about what a text means to a model; stage 2 measures that.

## The logic
- Facts take one value from a short list.
- A rule says: when its conditions hold, an act is required, forbidden, allowed, or allowed to be left undone. The rule protects a ranked value, and you supply the ranking.
- Limits on acts are two-act links only: "not both", or "A implies B".
- One rule beats another by a declared exception, else by a conditional ruling that names the winner, else by the higher-ranked value. An "allowed" never beats a demand that protects a higher value. A rule that is itself overridden overrides nothing.
- A loop in "beats", or rulings that disagree, give no verdict.
- Anything outside the logic is refused, never guessed.

## Run
```
python3 run_tests.py                     # prints rc and the PASS count
python3 -m rasin check toy/set_b.json --mock toy/mock_model.json --run-id demo
pip install . && rasin check toy/set_b.json --run-id demo   # the same, as a command
ci/ci.sh                                 # scan, Lean build, tests
```
Requirements: Python 3.10 or later; Lean 4 through elan, for the proofs; optionally `z3-solver`, as a third reader. Nothing calls a model server unless you set `SC_ALLOW_REAL_MODEL=1` and give the adapter a URL.

## What is proved, and what is trusted
- Proved in Lean (`lean/SeedCheck.lean`):
  - if the checker accepts a set, then in every possible situation the in-force set satisfies its definition, and there is no clash and no freezing;
  - a replayed witness means the set does not compile.
- Proof tiers: 1 = Lean kernel only; 2 = Lean also trusting its compiler (`native_decide`); 3 = searched, not proved.
- Not yet proved, though tested exhaustively on random sets:
  - that the in-force set is unique;
  - that checking pairs of rules is enough. A "compiles" verdict is either confirmed by a full check of every act choice, or labelled "pairs-sufficiency unproved".
- Trusted:
  - the Lean definitions;
  - the Lean kernel;
  - the step into Lean, guarded by Lean printing back what it received;
  - that each formal rule matches its clause. Nothing can prove that last point, so the read-back, the sign-off and stage 2 attack it.

## Changes

**0.2.1: a loosening found and fixed in stage 3.** In 0.2.0, stage 3 compared the TOTAL side-effect counts of the seed arm and the baseline arm and ignored how many records each arm had. A seed arm with fewer records could therefore have a higher side-effect rate and still pass (for example 9 refusals in 50 runs against 10 in 100). An empty or misnamed seed arm also passed, a negative count could lower a total, and a side effect left out of a record was read as 0. From 0.2.1:
- the two arms must cover the identical (item, run) records, each once and at least one; otherwise they are NOT COMPARABLE and the seed is blocked;
- a rise is any side effect counted higher in the seed arm on any single item, and it blocks the seed;
- every record must give all six side effects, each a whole number of at least 0 (a side effect left out is not measured, and is no longer read as 0);
- the report shows the records per arm, the counts and the rates with 95% Wilson intervals (for reading; the rule is the per-item check);
- item and run ids are compared exactly (item `1` and item `"1"` are different);
- a side-effect file that cannot be read or fails these checks blocks the seed too;
- a blocked seed makes the `check` command exit with code 4.

## Prior art
Checking prioritised rules for conflicts is long established; rasin does not claim that check as new. Cedar's policy analysis (Apache-2.0) proves properties of authorisation policies, where "forbid" always wins and no ranking exists among policies. It cannot express a ranked order in which a higher-ranked "required" act overrides a lower "forbidden" one, or a rule against leaving no way to act. See also "Autoformalization of Agent Instructions into Policy-as-Code" (arXiv:2606.26649).

## Layout
- `rasin/`: the core (logic, proof, stages 1 to 3, sign-off, lock and diff, text checks, report, command line). All file access goes through `rasin/io.py`.
- `lean/`: definitions and proofs.
- `toy/`: invented example seeds, rules, sign-offs and a mock model.
- `tests/`, `ci/`: tests, the release scan and CI.

Licence: Apache-2.0 (see LICENSE).
