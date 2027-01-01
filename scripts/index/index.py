#!/usr/bin/env python3
"""The library map and the declaration index of LMLExplore: plain files of its site, for agents.

The library site (https://leanmachinelearning.org/library/) is an application that runs in the
browser, so an agent fetching its pages gets an empty shell. This script writes the same library as
plain files that an agent can fetch, search with grep or jq, or read whole:

* `llms.txt`: what LMLExplore is, and where the files below are (https://llmstxt.org);
* `map/index.md` and `map/index.html`: the areas of the library, and each module with the title and
  the summary of its module docstring and the declarations of its `## Main ...` lists; the page
  links each declaration to the library site;
* `map/<Area>.md`: the modules of one area, with their summaries and main declarations;
* `api/<Module>.md`: one module: its docstrings and its public declarations, in the order of the
  file, each with its full signature (section variables included), its docstring and a link to its
  source;
* `declarations.jsonl`: one public declaration per line, with its module, its kind, its signature,
  its docstring, its attributes and its source lines.

It reads the dataset that trust-extract extracts (https://github.com/LeanTrustBuilders/extractor,
`ltb-dataset/2`), and the sources of the checkout of the same commit, for the positions of the
module docstrings. It runs no Lean.

    index.py --dataset DATASET --out SITE [--root .] [--summary FILE]
"""

from __future__ import annotations

import argparse
import html
import json
import re
import sys
import urllib.parse
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

# The library site, where each declaration has its page.
LIBRARY = "https://leanmachinelearning.org/library/"

# The top-level directories of Mathlib. An area of LMLExplore with one of these names follows
# Mathlib's layout and holds mathematical infrastructure; the others are machine learning theory.
MATHLIB_AREAS = {
    "Algebra", "AlgebraicGeometry", "AlgebraicTopology", "Analysis", "Basic", "CategoryTheory",
    "Combinatorics", "Computability", "Condensed", "Control", "Data", "Dynamics", "FieldTheory",
    "Geometry", "GroupTheory", "InformationTheory", "LinearAlgebra", "Logic", "MeasureTheory",
    "ModelTheory", "NumberTheory", "Order", "Probability", "RepresentationTheory", "RingTheory",
    "SetTheory", "Topology",
}

DOC_BLOCK = re.compile(r"/-!(.*?)-/", re.S)
MAIN_HEADING = re.compile(r"^##\s+Main\b", re.I)


@dataclass
class Decl:
    name: str
    kind: str
    module: str
    path: str
    start: int
    end: int
    signature: str
    doc: str
    attributes: list[str]


@dataclass
class Module:
    name: str
    path: str
    imports: list[str]
    docs: list[tuple[int, str]]   # (line, text) of each module docstring, in the order of the file
    decls: list[Decl] = field(default_factory=list)

    @property
    def area(self) -> str:
        parts = self.name.split(".")
        return parts[1] if len(parts) > 2 else ""

    @property
    def header(self) -> str:
        return self.docs[0][1] if self.docs else ""

    @property
    def title(self) -> str:
        m = re.search(r"^#\s+(.+)$", self.header, re.M)
        return m.group(1).strip() if m else ""

    @property
    def summary(self) -> str:
        """The first paragraph of the header docstring after its title."""
        for para in re.split(r"\n\s*\n", self.header):
            para = para.strip()
            if para and not para.startswith("#"):
                return " ".join(para.split())
        return ""

    @property
    def main(self) -> list[tuple[str, list[str]]]:
        """The entries of the `## Main ...` lists: their text, and the names before their colon."""
        out: list[tuple[str, list[str]]] = []
        inside = False
        entry: list[str] = []

        def close() -> None:
            if entry:
                text = " ".join(" ".join(entry).split())
                head = text.split(":", 1)[0] if ":" in text else text
                out.append((text, re.findall(r"`([^`\s]+)`", head)))
                entry.clear()

        for line in self.header.splitlines():
            if line.startswith("#"):
                close()
                inside = bool(MAIN_HEADING.match(line))
            elif inside and re.match(r"^\s*[*-]\s+", line):
                close()
                entry.append(re.sub(r"^\s*[*-]\s+", "", line))
            elif inside and entry and line.strip():
                entry.append(line.strip())
            elif inside and not line.strip():
                close()
        close()
        return out


def plural(n: int, one: str, many: str | None = None) -> str:
    return f"{n} {one if n == 1 else (many or one + 's')}"


def read_jsonl(path: Path):
    with path.open(encoding="utf-8") as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def facet(dataset: Path, name: str) -> dict[str, dict]:
    path = dataset / "facets" / f"{name}.jsonl"
    return {r["decl"]: r for r in read_jsonl(path)} if path.exists() else {}


def doc_blocks(source: Path) -> list[tuple[int, str]]:
    """The module docstrings `/-! ... -/` of a source file, with the line each starts on."""
    try:
        text = source.read_text(encoding="utf-8")
    except OSError:
        return []
    return [(text.count("\n", 0, m.start()) + 1, m.group(1).strip()) for m in DOC_BLOCK.finditer(text)]


def load(dataset: Path, root: Path) -> tuple[dict, dict[str, Module]]:
    meta = json.loads((dataset / "meta.json").read_text(encoding="utf-8"))
    project = next(p["name"] for p in meta["packages"] if p.get("project"))
    modules: dict[str, Module] = {}
    for r in read_jsonl(dataset / "modules.jsonl"):
        if not r["name"].startswith(project + ".") or not r.get("path"):
            continue
        docs = doc_blocks(root / r["path"])
        if not docs:   # no checkout: the docstrings of the dataset, without their positions
            docs = [(0, d.strip()) for d in r.get("doc", [])]
        imports = [i for i in r.get("imports", []) if i.startswith(project + ".")]
        modules[r["name"]] = Module(r["name"], r["path"], imports, docs)
    source, signature = facet(dataset, "source"), facet(dataset, "signature")
    docstring, attributes = facet(dataset, "docstring"), facet(dataset, "attributes")
    for r in read_jsonl(dataset / "decls.jsonl"):
        name = r["name"]
        # Public declarations written in the sources: not private ones, nor generated ones.
        if r.get("scope") != "project" or name.startswith("_private.") or name not in source:
            continue
        mod = modules.get(r["module"])
        if mod is None:
            continue
        s = source[name]
        mod.decls.append(Decl(
            name=name, kind=r["kind"], module=r["module"], path=s["path"],
            start=s["start"][0], end=s["end"][0],
            signature=signature.get(name, {}).get("text", name),
            doc=docstring.get(name, {}).get("text", "").strip(),
            attributes=[a["name"] for a in attributes.get(name, {}).get("attributes", [])]))
    for mod in modules.values():
        mod.decls.sort(key=lambda d: (d.start, d.name))
    return meta, modules


# Links.

def source_url(repo: str, commit: str, path: str, start: int = 0, end: int = 0) -> str:
    url = f"https://github.com/{repo}/blob/{commit}/{urllib.parse.quote(path)}"
    return url + (f"#L{start}-L{end}" if start else "")


def api_file(module: str) -> str:
    return f"{module}.md"


def library_page(name: str) -> str:
    """A declaration's page on the library site."""
    return f"{LIBRARY}#/d/{urllib.parse.quote(name, safe='')}"


# Markdown.

def demote(text: str) -> str:
    """Headings one level down, so that a docstring's sit under the page's own."""
    return re.sub(r"^(#+)(\s)", r"#\1\2", text, flags=re.M)


def areas_of(modules: dict[str, Module]) -> dict[str, list[Module]]:
    by_area: dict[str, list[Module]] = defaultdict(list)
    for mod in sorted(modules.values(), key=lambda m: m.name):
        if mod.area:
            by_area[mod.area].append(mod)
    return dict(sorted(by_area.items()))


def ordered_areas(by_area: dict[str, list[Module]]) -> list[tuple[str, list[str]]]:
    learning = [a for a in by_area if a not in MATHLIB_AREAS]
    infra = [a for a in by_area if a in MATHLIB_AREAS]
    return [("Machine learning theory", learning), ("Mathematical infrastructure, in Mathlib's layout", infra)]


def module_entry_md(mod: Module, link: str) -> str:
    out = [f"### [{mod.name}]({link})", ""]
    if mod.title:
        out += [f"**{mod.title}**", ""]
    if mod.summary:
        out += [mod.summary, ""]
    main = mod.main
    if main:
        out += [f"- {text}" for text, _ in main] + [""]
    return "\n".join(out)


def map_index_md(meta: dict, by_area: dict[str, list[Module]], commit: str) -> str:
    out = [f"# The map of LMLExplore", "",
           f"The areas of LMLExplore at commit `{commit}`, with the title of each module's docstring. "
           "Each area's page gives the modules' summaries and main declarations, and each module's "
           "page (`../api/<Module>.md`) its declarations with their signatures.", ""]
    for group, areas in ordered_areas(by_area):
        out += [f"## {group}", ""]
        for area in areas:
            mods = by_area[area]
            n = sum(len(m.decls) for m in mods)
            out += [f"### [{area}]({area}.md)", "", f"{plural(len(mods), 'module')}, {plural(n, 'public declaration')}.", ""]
            out += [f"- [`{m.name}`](../api/{api_file(m.name)}): {m.title or '(no title)'}" for m in mods]
            out.append("")
    return "\n".join(out)


def area_md(area: str, mods: list[Module], commit: str) -> str:
    out = [f"# {area}", "",
           f"The {plural(len(mods), 'module')} of `LMLExplore.{area}` at commit `{commit}`: the title and the first "
           "paragraph of each module's docstring, and the entries of its `## Main ...` lists. "
           "[All areas](index.md).", ""]
    out += [module_entry_md(m, f"../api/{api_file(m.name)}") for m in mods]
    return "\n".join(out)


def api_md(mod: Module, repo: str, commit: str) -> str:
    out = [f"# {mod.name}", "",
           f"Source: [{mod.path}]({source_url(repo, commit, mod.path)}) at commit `{commit}`. "
           f"Area: [{mod.area}](../map/{mod.area}.md).", ""]
    if mod.imports:
        out += ["Imports from LMLExplore: " + ", ".join(f"[`{i}`]({api_file(i)})" for i in mod.imports) + ".", ""]
    items: list[tuple[int, int, object]] = [(line, 0, text) for line, text in mod.docs]
    items += [(d.start, 1, d) for d in mod.decls]
    for _, _, item in sorted(items, key=lambda t: (t[0], t[1])):
        if isinstance(item, str):
            out += [demote(item), ""]
            continue
        d: Decl = item   # type: ignore[assignment]
        tags = d.kind + "".join(f", @[{a}]" for a in d.attributes)
        out += [f"### `{d.name}`", "", f"*{tags}* · [source]({source_url(repo, commit, d.path, d.start, d.end)})",
                "", "```lean", d.signature, "```", ""]
        if d.doc:
            out += [d.doc, ""]
    return "\n".join(out)


def llms_txt(meta: dict, by_area: dict[str, list[Module]], repo: str, commit: str, n_decls: int) -> str:
    toolchain = meta.get("toolchain", "")
    n_mods = sum(len(v) for v in by_area.values())
    out = ["# LMLExplore", "",
           "> A Lean 4 library of machine learning theory: multi-armed and linear bandits, best-arm "
           "identification, online learning, Markov decision processes and reinforcement learning, "
           "e-values and sequential testing, with the probability, information theory and analysis "
           "they need. It is built on Mathlib, Tau Ceti and LML (Lean Machine Learning), and written "
           "by AI agents following human-written roadmaps, with every pull request judged by AI reviewers.",
           "",
           f"These files describe commit `{commit}` ({toolchain}): {n_mods} modules, "
           f"{n_decls} public declarations. They are plain text: fetch them, or search them with grep or jq. "
           "Before stating a lemma yourself, search `declarations.jsonl`: the signatures there include "
           "the section variables, which the sources leave out.",
           "",
           "## The library", "",
           "- [The map](map/index.md): the areas, and the title of each module",
           "- [Declarations](declarations.jsonl): one JSON object per public declaration: `name`, `kind`, "
           "`module`, `signature`, `doc`, `attributes`, `path`, `start`, `end`, `url`",
           "- Module pages, `api/<Module>.md` (for example "
           f"[api/{api_file('LMLExplore.Bandits.Regret')}](api/{api_file('LMLExplore.Bandits.Regret')})): "
           "a module's docstrings and declarations, with signatures, in the order of the file",
           ""]
    for group, areas in ordered_areas(by_area):
        out += [f"## {group}", ""]
        out += [f"- [{a}](map/{a}.md): {plural(len(by_area[a]), 'module')}" for a in areas]
        out.append("")
    out += ["## Using LMLExplore", "",
            f"- [Repository](https://github.com/{repo}): add it to a Lake project with "
            "`[[require]] name = \"LMLExplore\"`, `git = \"https://github.com/" + repo + "\"`, at a commit "
            "of `main`; Mathlib, Tau Ceti and LML then come at the versions that LMLExplore pins, and "
            "`scripts/build.sh` shows how to fetch their prebuilt files",
            "- [lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template): the "
            "repository to start from to formalize a research paper on top of LMLExplore",
            f"- [AGENTS.md](https://github.com/{repo}/blob/main/AGENTS.md): the rules for contributing to "
            "LMLExplore",
            "- [LMLRoadmaps](https://github.com/LeanMachineLearning/LMLRoadmaps): the roadmaps that decide "
            "what LMLExplore builds",
            "",
            "## Optional", "",
            "- [Literature links](literature/annotations.jsonl): the results of the literature that the "
            "declarations cite, in the Literature Links format",
            "- [Papers](papers/papers.json): the research papers formalized on top of LMLExplore, and what "
            "they bring to it",
            f"- [Library site]({LIBRARY}): the claims of LMLExplore, what they rest on, and their reviews, "
            "with LML's and Statlib's (an application for the browser)",
            ""]
    return "\n".join(out)


# HTML, in the look of the papers pages, with their template (scripts/papers/page.html).

MAP_STYLE = """<style>
  .papers details.area { border-top: 1px solid var(--p-border); padding: 0.5rem 0; }
  .papers details.area > summary { cursor: pointer; font-size: 1.05rem; }
  .papers .module { margin: 0.9rem 0 0.9rem 1rem; }
  .papers .module p { margin: 0.2rem 0 !important; text-align: left !important; padding: 0 !important;
                      border: none !important; color: var(--p-text) !important; line-height: 1.6; }
  .papers ul.main { margin: 0.3rem 0 0 1.2rem !important; padding: 0 !important; font-size: 0.92rem; }
  .papers ul.main li { margin: 0.15rem 0 !important; padding: 0 !important; border: none !important; }
</style>
"""

def esc(text: str) -> str:
    return html.escape(text, quote=True)


def inline(text: str, resolve) -> str:
    """Escaped docstring text, with its code spans; those naming a declaration link to it."""
    def code(m: re.Match) -> str:
        inner = m.group(1)
        name = resolve(inner) or resolve(inner.split()[0])   # also `f x y`, an application of `f`
        if name:
            return f'<a href="{esc(library_page(name))}"><code>{esc(inner)}</code></a>'
        return f"<code>{esc(inner)}</code>"
    def prose(t: str) -> str:
        return re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", esc(t))
    parts = re.split(r"(`[^`]+`)", text)
    return "".join(code(re.match(r"`([^`]+)`", p)) if p.startswith("`") and p.endswith("`") and len(p) > 1
                   else prose(p) for p in parts)


def resolver(mod: Module, names: set[str]):
    """The declaration that a code span of a module's docstring names: a full name, or the short
    name of one of the module's own declarations (its last components, when no other shares them)."""
    short: dict[str, set[str]] = defaultdict(set)
    for d in mod.decls:
        parts = d.name.split(".")
        for i in range(1, len(parts)):
            short[".".join(parts[i:])].add(d.name)
    return lambda text: text if text in names else (
        next(iter(short[text])) if len(short.get(text, ())) == 1 else None)


def map_html(by_area: dict[str, list[Module]], repo: str, commit: str, names: set[str]) -> str:
    n_mods = sum(len(v) for v in by_area.values())
    out = [f'<div class="library-section"><p>The {n_mods} modules of LMLExplore at commit '
           f'<a href="https://github.com/{esc(repo)}/tree/{esc(commit)}"><code>{esc(commit[:12])}</code></a>, by area: '
           "the title and the first paragraph of each module's docstring, and its main declarations, "
           'linked to their pages on the <a href="' + LIBRARY + '">library site</a>. The same map is in Markdown for '
           'agents, in <a href="index.md"><code>index.md</code></a> and one file per area; '
           '<a href="../llms.txt"><code>llms.txt</code></a> lists all the plain files.</p></div>']
    for group, areas in ordered_areas(by_area):
        out.append(f'<div class="library-section"><p><strong>{esc(group)}</strong></p>')
        for area in areas:
            mods = by_area[area]
            out.append(f'<details class="area" id="{esc(area)}"><summary><strong>{esc(area)}</strong> '
                       f'<span class="muted">· {plural(len(mods), "module")} · <a href="{esc(area)}.md">Markdown</a></span></summary>')
            for m in mods:
                local = resolver(m, names)
                out.append('<div class="module">')
                out.append(f'<div class="module-title"><a href="{esc(source_url(repo, commit, m.path))}">'
                           f'<code>{esc(m.name)}</code></a></div>')
                if m.title:
                    out.append(f'<div class="label">{inline(m.title, local)}</div>')
                if m.summary:
                    out.append(f'<p>{inline(m.summary, local)}</p>')
                if m.main:
                    out.append('<ul class="main">' + "".join(f"<li>{inline(t, local)}</li>" for t, _ in m.main) + "</ul>")
                out.append("</div>")
            out.append("</details>")
        out.append("</div>")
    return "\n".join(out)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--dataset", type=Path, required=True, help="the dataset's folder")
    p.add_argument("--out", type=Path, required=True, help="the site's folder")
    p.add_argument("--root", type=Path, default=Path("."), help="the checkout of the dataset's commit")
    p.add_argument("--summary", type=Path, help="a Markdown file to append the report to (the run summary)")
    args = p.parse_args()

    meta, modules = load(args.dataset, args.root)
    repo = meta["library"].get("repo") or "LeanMachineLearning/LMLExplore"
    commit = meta["library"]["commit"]
    by_area = areas_of(modules)
    decls = [d for m in modules.values() for d in m.decls]
    names = {d.name for d in decls}

    out = args.out
    (out / "map").mkdir(parents=True, exist_ok=True)
    (out / "api").mkdir(parents=True, exist_ok=True)
    (out / "llms.txt").write_text(llms_txt(meta, by_area, repo, commit, len(decls)), encoding="utf-8")
    (out / "map" / "index.md").write_text(map_index_md(meta, by_area, commit), encoding="utf-8")
    for area, mods in by_area.items():
        (out / "map" / f"{area}.md").write_text(area_md(area, mods, commit), encoding="utf-8")
    for mod in modules.values():
        (out / "api" / api_file(mod.name)).write_text(api_md(mod, repo, commit), encoding="utf-8")
    with (out / "declarations.jsonl").open("w", encoding="utf-8") as f:
        for d in sorted(decls, key=lambda d: (d.module, d.start)):
            f.write(json.dumps({"name": d.name, "kind": d.kind, "module": d.module, "signature": d.signature,
                                "doc": d.doc, "attributes": d.attributes, "path": d.path, "start": d.start,
                                "end": d.end, "url": source_url(repo, commit, d.path, d.start, d.end)},
                               ensure_ascii=False) + "\n")
    # The papers pages' template, so that the site's navigation bar and footer have no third copy.
    template = (Path(__file__).parent.parent / "papers" / "page.html").read_text(encoding="utf-8")
    page = template.replace("{{title}}", "Map of the library").replace("{{repo}}", esc(repo)) \
        .replace("{{content}}", MAP_STYLE + map_html(by_area, repo, commit, names))
    (out / "map" / "index.html").write_text(page, encoding="utf-8")

    untitled = [m.name for m in modules.values() if not m.title]
    no_main = [m.name for m in modules.values() if not m.main]
    report = (f"{len(modules)} modules in {len(by_area)} areas, {len(decls)} public declarations; "
              f"{len(untitled)} modules without a title, {len(no_main)} without a `## Main ...` list")
    print(report)
    if args.summary:
        with args.summary.open("a", encoding="utf-8") as f:
            f.write(f"\n### Library map and declaration index\n\n{report}\n"
                    + "".join(f"\n- no title: `{n}`" for n in untitled[:20]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
