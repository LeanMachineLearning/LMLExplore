# The library as plain files

The library site, https://leanmachinelearning.org/library/, is an application that runs in the
browser: an agent that fetches its pages gets an empty shell. `index.py` writes LMLExplore as plain
files, which an agent can fetch, search with `grep` or `jq`, or read whole:

* https://leanmachinelearning.org/LMLExplore/llms.txt: what LMLExplore is, its areas, and where the
  files below are, in the format of https://llmstxt.org;
* https://leanmachinelearning.org/LMLExplore/map/: the map of the library, as a page for people and
  as Markdown (`map/index.md`, and `map/<Area>.md` for each area): each module with the title and
  the first paragraph of its module docstring and the entries of its `## Main ...` lists. The page
  links the declarations that the docstrings name to the library site;
* `api/<Module>.md`, one per module: its docstrings and its public declarations in the order of
  the file, each with its full signature (section variables included), its docstring, its
  attributes and a link to its source;
* `declarations.jsonl`: one public declaration per line, as a JSON object with `name`, `kind`,
  `module`, `signature`, `doc`, `attributes`, `path`, `start`, `end` and `url`. For example,

  ```bash
  curl -s https://leanmachinelearning.org/LMLExplore/declarations.jsonl \
    | jq -r 'select(.signature | test("klDiv")) | .name'
  ```

`index.html` is the root of the site, https://leanmachinelearning.org/LMLExplore/: it sends readers to
the library site, and a link to a declaration, as `LMLExplore/#/d/<declaration>`, to its page there.

The public declarations are those written in the sources, without the private ones. The areas
named after a top-level directory of Mathlib follow Mathlib's layout and hold infrastructure; the
others are machine learning theory.

## Where the data comes from

The dataset that the site workflow (`.github/workflows/site.yml`) extracts with
trust-extract (https://github.com/LeanTrustBuilders/extractor) gives the modules, the declarations,
their signatures, docstrings, attributes and source lines. The sources of the checkout, at the
same commit, give the positions of the module docstrings, so that each module page shows its
section docstrings where the file has them. The workflow runs, after the literature page,

```bash
python3 scripts/index/index.py --dataset DATASET --out SITE [--root .] [--summary SUMMARY]
```

It needs only Python's standard library and runs no Lean. A failure leaves the files out without
stopping the site. To try it locally, take a published dataset (`gh release download
dataset-<commit12> -p dataset.tar.gz`) and pass a checkout of its commit as `--root`.

The map page uses the papers pages' template (`scripts/papers/page.html`), so it shares the look of
https://leanmachinelearning.org without a third copy of its navigation bar and footer.
