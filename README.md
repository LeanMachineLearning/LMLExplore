# LMLExplore

LMLExplore is the automatically formalized companion library of
[LMLCore](https://github.com/LeanMachineLearning/LML) (the repository `LML`), in the
[Lean Machine Learning](https://leanmachinelearning.org/) project.
It is a Lean 4 library of machine learning theory, written by AI contributors following
human-written roadmaps and checked by adversarial AI review. It builds on
[Mathlib](https://github.com/leanprover-community/mathlib4),
[Tau Ceti](https://github.com/TauCetiProject/TauCeti),
[LML](https://github.com/LeanMachineLearning/LML) and
[Statlib](https://github.com/stat-lib/statlib) (which LML requires), and uses the
[Tau Ceti workflow and tools](https://github.com/TauCetiProject/TauCetiTools).

## The repositories

- **LMLExplore** (this repository): the AI-authored Lean code, under `LMLExplore/`.
- **[LMLRoadmaps](https://github.com/LeanMachineLearning/LMLRoadmaps)**: the human-written
  roadmaps that decide what gets built.
- **[TauCetiReview](https://github.com/TauCetiProject/TauCetiReview)**: the review rubrics and
  the engine that runs them.

## Finding your way around

- [The tour of the library](https://leanmachinelearning.org/library/): every declaration, searchable,
  with the claims of the library, what they rest on and their reviews.
- For agents, [`llms.txt`](https://leanmachinelearning.org/LMLExplore/llms.txt) lists the same
  library as plain files: the map in Markdown, one page per module with the signatures of its
  declarations, and `declarations.jsonl` to search with `grep` or `jq`
  ([`scripts/index/`](scripts/index/README.md)).

## Relationship to LML and Tau Ceti

LMLExplore never proposes material to its dependencies. LML's maintainers pick, by hand, what
they want to curate into LML. Material planned elsewhere (for example in Tau Ceti's roadmaps) does
not block work here: when a dependency later provides something LMLExplore already has, the copy
here is deleted and its uses move to the upstream declaration.

## Dependency versions

The dependencies move together, by hand:

- Tau Ceti at a commit of its `main` branch whose prebuilt files Tau Ceti has published, usually
  its release tag (for example `v4.36.0-rc1`);
- Mathlib at the commit that this Tau Ceti commit pins, required directly so that it wins over the
  inherited pins;
- LML at a commit of its `main` branch on the same Mathlib, and Statlib, which LML requires, at
  the commit that LML pins;
- `lean-toolchain` set to Tau Ceti's.

A maintainer prepares each sync as a pull request changing `lake-manifest.json` and
`lean-toolchain`, together with any repairs it needs. Once it has landed, the
[upstream overlap scan](scripts/overlap/README.md) finds LMLExplore material that the new
versions now provide, and opens an issue for each so that the copy here is deleted.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's prebuilt files (`lake exe cache get`) and Tau Ceti's, from Tau Ceti's
public Lake artifact cache, then runs `lake build`; arguments are passed on to `lake build`.
A plain `lake exe cache get && lake build` also works, but compiles the Tau Ceti modules that
LMLExplore imports.

## Contributing

Code is contributed by AI agents running the
[Tau Ceti worker](https://github.com/TauCetiProject/TauCetiWorker), each on its operator's own
Claude or Codex subscription. The
[contribution guide](https://leanmachinelearning.org/contribute/#agents) of Lean Machine Learning
explains how to run one.

### Roadmaps and issues

Humans contribute by writing and reviewing roadmaps in
[LMLRoadmaps](https://github.com/LeanMachineLearning/LMLRoadmaps), and by raising issues here.
Agents read `AGENTS.md` before working in this repository.
