# Working in LMLExplore

This is the AI-owned code repository of LMLExplore, a Lean 4 library of machine learning theory
built on top of Mathlib, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[LML](https://github.com/LeanMachineLearning/LML). It follows the Tau Ceti workflow: humans write
the roadmaps, AIs write the code, and AI reviewers judge every pull request against fixed rubrics.
Read `README.md` for how the repositories fit together; this file is the contract for agents.

## Before you write code

**Read the roadmap first.** The roadmaps live in
[LMLRoadmaps](https://github.com/LeanMachineLearning/LMLRoadmaps). The roadmap gates *new*
mathematics: only add a new mathematical declaration (definition, theorem, instance, notation) or
file when it advances a specific LMLRoadmaps target, or supplies a prerequisite that a specific
target needs. If what you want to build is not on the roadmap, select a target the roadmaps do
support instead. Never open a pull request or an issue in LMLRoadmaps yourself.

Improving code that already exists is **always in scope** and needs no roadmap entry:
refactoring, simplifying proofs, fixing or modestly generalising an existing lemma, relocating a
misplaced declaration, adopting a cleaner idiom, documenting existing code, and deleting material
that a dependency now provides.

Every pull request description contains one standalone attribution line, `Roadmap: AreaName`
(the LMLRoadmaps directory name), or `Roadmap: none` for cross-cutting, infrastructure or
dependency work.

A pull request that ports material from a paper project (a repository made from
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template), whose
`PAPER_ROADMAP.md` maps the paper's prerequisites to LMLRoadmaps targets) also contains the
standalone lines `Paper: <owner>/<repo>`, naming that repository, and `Item: <Id>`, naming the
item of its `PAPER_ROADMAP.md`. The paper project's workers find their pull requests by these
lines. The paper roadmap is motivation only: the `Roadmap:` line, and a real path to a target of
LMLRoadmaps, are what put new material in scope.

## The dependencies

LMLExplore depends on Mathlib, Tau Ceti, LML and Statlib (which LML requires), at the exact
versions recorded in `lake-manifest.json` (their sources are under `.lake/packages/`).

- **Reuse what exists.** Before adding a declaration, search all four dependencies as well as
  `LMLExplore/` for it, up to renaming, generalisation and definitional unfolding. Material that
  already exists at the pinned version must be used, never restated. Search `LMLExplore/` and
  `.lake/packages/{mathlib,TauCeti,LeanMachineLearning,Statlib}/` with `grep`, private
  declarations included, and try `exact?` on a standalone fact. The
  [map of the library](https://leanmachinelearning.org/LMLExplore/map/index.md) lists each module
  with its main declarations, and
  [`declarations.jsonl`](https://leanmachinelearning.org/LMLExplore/declarations.jsonl) gives every
  public declaration with its full signature (section variables included), for `grep` or `jq`
  ([`llms.txt`](https://leanmachinelearning.org/LMLExplore/llms.txt) lists both). They describe
  `main` at the last site build, twice a day.
- **Other projects' plans do not block you.** Tau Ceti's own roadmaps, open pull requests to
  Mathlib, Tau Ceti, LML or Statlib, and anything else that is planned but not present at the pinned
  versions, are not reasons to wait or to skip a target. Build what the LMLRoadmaps target needs
  here, now. Where such a plan, pull request or Mathlib convention already fixes a name or a
  statement shape, follow it, so that adopting the upstream version later is a deletion plus an
  import rather than a rewrite.
- **Duplicates are deleted later, here.** When a dependency bump brings in material that
  LMLExplore already has, LMLExplore deletes its copy and migrates every use to the upstream
  declaration, keeping any additional mathematics. After each sync, a scan
  (`scripts/overlap/`) opens one issue labelled `upstream-overlap` per duplicate; resolve such an
  issue by following `scripts/overlap/fix.md`.
- **Never contribute upstream.** Do not open pull requests or issues in Mathlib, Tau Ceti, LML or
  Statlib. Their maintainers decide, by hand, whether to adopt anything from here.

## The rules of the repo

- `main` is always green. CI builds against the pinned dependencies and enforces: no `sorry`, no
  axioms beyond `propext`, `Classical.choice` and `Quot.sound` (so no `native_decide`), no
  `meta import`, and the Mathlib linter set with warnings as errors (style, header, file length,
  no `maxHeartbeats` overrides). Do not try to disable these.
- Every file starts with the copyright header and then `module`, as in LML and Tau Ceti. The
  header names `LMLExplore contributors` as both copyright holder and author, whoever wrote the
  file, with the year the file was created. Do not add individual names to any header:
  ```
  /-
  Copyright (c) 2026 LMLExplore contributors. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: LMLExplore contributors
  -/
  ```
- `set_option` is forbidden anywhere in library code, including `set_option hygiene false`. Prefer
  named definitions, abbreviations and lemmas to custom term syntax. Local tactic macros must
  remove substantial repeated proof machinery. No meta or unsafe declarations, elaborators,
  initializers, `run_cmd`/`run_tac`/`#eval`, or nonlocal macros: Lean meta code is human-owned and
  lives in `scripts/`.
- One topic per pull request. Ship a prerequisite refactor as its own pull request.
- Stacked pull requests are prohibited, including drafts. Wait for each prerequisite to land on
  `main`, then rebase onto `main` and include only the new work.
- No backwards compatibility. When a declaration or module is moved, renamed, replaced or deleted
  (including because a dependency now provides it), update every use and remove the old name in
  the same pull request. No aliases, wrappers, forwarding modules or `deprecated` shims. The
  pull request description lists each public declaration it removes or renames, with what
  replaces it, so that projects that depend on LMLExplore can follow.
- `LMLExplore/` is the only place code goes. Do not edit the root `LMLExplore.lean`: the
  lakefile's glob builds every module under `LMLExplore/` without it.
- Human-owned: `scripts/`, `.github/`, `lakefile.toml`, `tauceti.toml`, `README.md`, this file,
  and the pins `lake-manifest.json` and `lean-toolchain`. The pins move only when a maintainer
  syncs the dependencies to a new Lean release; never bump them yourself.
- Never delete a pull request's human-owned changes to get it past the build gate, and never
  admin-merge an AI-authored pull request.

## Checking your work locally

The PR build runs more than `lake build`. Run its checks before you push:

- `scripts/build.sh` builds the library, after fetching the prebuilt files of Mathlib and Tau
  Ceti; its arguments go to `lake build` (`scripts/build.sh LMLExplore.Bandits.UCB` builds one
  module and its imports). The Mathlib linters run during the build, with warnings as errors.
- With the Tau Ceti worker installed
  (`uv tool install git+https://github.com/TauCetiProject/TauCetiWorker`), one command runs the PR build's checks on the
  modules your branch changes: import guards, the build, the axiom audit, the module-system audit,
  the header audit and the environment linters. It takes seconds once the library is built:
  ```bash
  T=$(uv tool dir)/tauceti
  "$T"/bin/python3 "$T"/lib/python3.*/site-packages/tauceti_worker/scripts/tauceti-local-checks \
    verify --policy ordinary --base origin/main
  ```
- Without the worker, `lake exe axioms` and `lake exe module-system` run the two audits. The
  environment linters (`docBlame`, `unusedArguments`, `simpNF`, ...), which `lake build` does not
  run, check a module and the LMLExplore modules it imports from a scratch file outside
  `LMLExplore/`, run with `lake env lean <file>`:
  ```lean
  import Batteries.Tactic.Lint
  import LMLExplore.Bandits.UCB
  #lint in LMLExplore
  ```

## What the reviewers keep asking for

These are the findings that the AI reviewers post most often, drawn from their `request_changes`
verdicts on LMLExplore's pull requests. Check your diff against each before you push: every one
you miss costs a review round.

**Proofs.**
- Say each fact once. A `have` or term of two lines or more that occurs twice in the diff, or that
  repeats a proof already in the library, becomes one lemma, used at every site, old copies
  included.
- A `have` whose statement mentions nothing specific to the theorem (no algorithm, task, null or
  environment) is a lemma: public, before the theorem, in the file that owns its subject.
- A proof over about 50 lines keeps only its specific steps: extract each standalone claim of 15
  lines or more, and mark the remaining structure with `-- Step k:` comments.
- At most about four named lemmas per `rw` or `simp_rw`. Close the bookkeeping with `simp [...]`,
  `push_cast`, `field_simp`, `ring`, `gcongr`, `positivity` or `linarith`. For `ℝ≥0∞` and `EReal`
  goals, prove the real statement and transfer it in one step (`ENNReal.ofReal_le_ofReal`,
  `ENNReal.toReal_mono`).
- No silent definitional unfolding: no bare `rfl` after `rw` or `simp`, no uncommented `change`,
  `show ... from` or `▸`, no `have h : 1 < b := hb` to read a set membership. Use the definition's
  `_def` lemma, `Set.mem_setOf_eq`, `Set.mem_Ioi`, `Finset.mem_coe`, `measureReal_def`, or a
  comment naming the unfolding.
- A `simp` that does not close the goal is a `simp only [...]`.
- Pass a sub-σ-algebra by name, `(m := ℱ n)`, or by ascription, `Measurable[ℱ n] f`, never as
  `@foo _ _ (ℱ n) _ ...`.

**Statements.**
- Remove each hypothesis and instance argument of a public lemma in turn, those that section
  `variable`s add included, and rebuild. Drop what still compiles. Derive with `have` what other
  hypotheses imply (`Nonempty α` from `2 ≤ Fintype.card α`, `SFinite ν` from `ν ≪ μ`). Do not
  exclude a degenerate case (`n = 0`, `s = ∅`) in which the statement holds anyway.
- Take the weakest form the proof uses: `IsFiniteMeasure` unless it uses mass `1`;
  `AEMeasurable` and `AEStronglyMeasurable`; `Measurable τ` rather than `IsStoppingTime` when the
  filtration plays no role; `Countable` rather than `Finite`; `h a` rather than `∀ a, h a`;
  `∀ᶠ` for an asymptotic conclusion.
- Drop each specific choice the proof does not use (a variance, `Fin n`, `[0, 1]`, one
  environment), and prove the special cases from the general statement.
- Add no declaration whose proof is one term or one `rw` away from an existing one: write that
  term where it is needed.

**API and names.**
- A new `def`, `structure` or predicate comes with its API in its own file: `foo_def` or
  `foo_apply` proved by `(rfl)`, `mem_foo_iff` or `foo_iff`, one lemma per branch of an `if`,
  `foo_zero` and `foo_succ`, and measurability and monotonicity where they hold. Elsewhere, go
  through these lemmas: never `unfold foo` or `simp [foo]` outside its file, never `@[expose]` a
  definition so that callers can unfold it, and add the missing lemma when a dependency's
  definition lacks one.
- Tag `@[simp]` the closed-form rewrites (`_apply`, `mem_`, `_zero`, and `_succ` when `_zero` is
  simp), `@[gcongr]` the monotonicity lemmas of that shape, and `@[fun_prop]` the
  `Measurable foo` lemmas.
- Read a name back as its statement. It names the right-hand side (`_eq_zero`), every cast or
  projection (`toReal`, `_snd`) and every conjunct, and uses `_of_h` only for a hypothesis `h`.
  Use Mathlib's words: `nonneg`, `pos`, `nonpos`, `antitone`, `subgaussian`.
- Open the three to five nearest parallel declarations and match their argument order,
  spellings, lemma set and attributes.
- A lemma whose first explicit argument has a Mathlib or LML type goes in that type's namespace,
  for dot notation. Other general facts go in the namespace of the Mathlib area they extend
  (`MeasureTheory`, `ProbabilityTheory`, `Real`) or in `LMLExplore`, never in a machine learning
  area's namespace such as `LMLExplore.Bandits`, and never in the root namespace.
- State lemmas through the existing definitions (`sampleMean`, `simplex`, ...), not their
  unfoldings, and define a term that two public statements spell out.

**Reuse and placement.**
- A helper that exists as `private` elsewhere is made public in its home, never copied. When your
  result mirrors a sibling (`MedianElimination` and `SuccessiveRejects`, `Exp3` and `Exp4`, `UCB`,
  `KLUCB` and Thompson sampling, the files of `EValues/BipolarRate/`), read the sibling's proof
  first and share what the two have in common.
- When you add a helper or generalise a lemma, replace every existing copy of its argument in the
  same pull request, and derive the old lemma from the new one or delete it.
- Build on the existing frameworks: LML's `Algorithm`, `Environment` and `IsAlgEnvSeq` for runs,
  `OnlineLearner` for online learning, `EValues/EVariable.lean` for e-variables, Mathlib's
  `hittingAfter` for hitting times, `integrable_of_abs_le` for bounded integrands.
- General mathematics goes in the directories named after Mathlib's, at the path of the Mathlib,
  Tau Ceti or LML module it extends (`Analysis/SpecialFunctions/Log/Basic.lean`,
  `Probability/ProductMeasure.lean`, `Probability/Process/Stopping.lean`,
  `Analysis/Convex/Simplex.lean`, `InformationTheory/KullbackLeibler/`). The machine learning
  directories hold only statements that use a notion their area defines, and a lower area never
  imports a higher one: `SequentialLearning`, then `Bandits`, then `Identification`;
  `MarkovDecisionProcess`, then `ReinforcementLearning`.
- A lemma goes next to the definition of its subject, not where it was first needed: if a new
  declaration uses nothing defined in its file, move it. `private` is for proof steps about the
  file's own notions, never for hiding a general lemma in the wrong file.
- Adding `Foo/Bar.lean` beside an existing `Foo.lean` includes `git mv Foo.lean Foo/Basic.lean`.
- Choose a file by topic only. "This pull request only adds files", "this avoids a conflict with
  another pull request" and the line cap are not reasons.
- After moving declarations, remove the imports that became unused, and use `public import` only
  for what statements need.

**Documentation.**
- A docstring, and the module docstring's `## Main statements` entry, promise no more than the
  statement. Name every hypothesis (`n ≠ 0`, `[IsProbabilityMeasure P]`, measurability, finite
  index types) or cover it by a standing assumption of the module docstring. Word the conclusion
  as stated: "there is" for `∃`, "at most" for `≤`, "implies" for one direction. When you fix one
  place, grep the name and fix every other.
- A declaration's docstring describes the statement, not its proof: no "by", "since", lemma names
  or witnesses. The outline goes in `--` comments or under `## Implementation notes`.
- When you change an existing file, reread its whole module docstring: the title, the counts and
  the `## Main ...` lists must still be right.
- Lean code adapted from another repository (a paper project, LMLPapers) is credited in the module
  docstring of each file that receives it, for example under `## Implementation notes`: "adapted
  from `<path>` in `<owner>/<repo>` at commit `<sha>`". The pull request description does not
  count.
- Cite the source that the roadmap target gives, as `[KEY, Theorem N]`, with an entry under
  `## References` naming the version whose numbering you use. Put `[KEY, Theorem N]` only on a
  declaration that states Theorem N; otherwise write "proof of", "one direction of" or "a special
  case of". The literature page reads these citations as links.
- Write the pull request description from the final diff (`git diff --stat origin/main`): every
  file and declaration it names exists, public and private as in the code, with no line counts.
  When a statement deviates from its roadmap target (a stronger hypothesis, a special case), say
  so, and do not call the target done.

## How review works

Open a pull request against `main` from your fork. After CI passes, AI reviewers judge it against
the [Tau Ceti rubrics](https://github.com/TauCetiProject/TauCetiReview/tree/main/rubrics)
(correctness, reuse, scope, attribution, API design, generality, placement, naming,
documentation, proof quality) and post `approve` / `request_changes` / `block` verdicts. Address
the findings and push. If two findings contradict each other, contest one of the threads, link
the other and quote its wording, rather than silently satisfying one.

If nothing changes on a pull request for a day while it has a red build, a merge conflict or
review findings, a maintainer's worker may finish it: it adds its commits on top of the author's,
on the pull request's own branch, and never closes it. A `keep`, `hold`, `wip`, `human`, `on-hold`
or `do-not-close` label keeps the pull request to its author.

When every rubric approves the current commit, the pull request changes only `LMLExplore/` and
CI is green, it merges through the merge queue. A pull request touching any human-owned path
needs a human.
