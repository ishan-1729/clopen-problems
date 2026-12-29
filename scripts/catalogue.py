"""Generate the two indexes and the proof ledger from LEDGER.csv."""
import argparse
import csv
import datetime
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
START, END = "<!-- results:start -->", "<!-- results:end -->"
FIELDS = "ID,Problem,Field,Outcome,Lean,Last replay,Public deposit,Priority,Declaration,Directory".split(",")
REPORT = re.compile(r"^'([^']+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]$")


def proof_links(row, directory):
    """Find the endpoint in the complete proof, even if a base file has a separate report."""
    name = row["Declaration"]
    proof = directory / "lean"
    if (proof / "full").is_dir():
        proof /= "full"
    report = proof / "axioms.txt"
    targets = []
    for line in report.read_text().splitlines():
        match = REPORT.fullmatch(line)
        if not match:
            raise ValueError(f"Unexpected axiom record in {report}: {line}")
        targets.append(match[1])
    if targets.count(name) != 1:
        raise ValueError(f"Missing or duplicated target {name} in {report}")
    namespace, _, theorem = name.rpartition(".")
    matches = []
    for path in proof.glob("*.lean"):
        source = path.read_text().splitlines()
        if f"namespace {namespace}" not in source:
            continue
        for line, text in enumerate(source, 1):
            if re.match(rf"^(?:theorem|lemma) {re.escape(theorem)}\b", text):
                matches.append(f"{path}#L{line}")
    if len(matches) != 1:
        raise ValueError(f"Cannot locate a unique declaration for {name}")
    replay = proof / "replay.sh"
    for path in (replay, proof / "sources.sha256", directory / "lean" / "lean-toolchain",
                 directory / "lean" / "lakefile.toml", directory / "lean" / "lake-manifest.json"):
        if not path.is_file():
            raise ValueError(f"Missing {path}")
    return matches[0], report, replay


def read_ledger():
    with open("LEDGER.csv", newline="", encoding="utf-8") as ledger:
        reader = csv.DictReader(ledger)
        if reader.fieldnames != FIELDS:
            raise ValueError("Unexpected ledger schema")
        rows = list(reader)
    ids, slugs = set(), set()
    for row in rows:
        key, slug = row["ID"], row["Directory"]
        if not re.fullmatch(r"(CP|PP)-\d{3,}", key) or key in ids:
            raise ValueError(f"Invalid or repeated identifier {key}")
        if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", slug) or slug in slugs:
            raise ValueError(f"Invalid or repeated directory {slug}")
        ids.add(key)
        slugs.add(slug)
        if None in row or any(not row[f] or "|" in row[f] or "\n" in row[f]
                              for f in FIELDS if f not in ("Last replay", "Declaration")):
            raise ValueError(f"Malformed entry {key}")
        date = row["Last replay"]
        if key.startswith("CP-"):
            expected = "Verified" if date else "Saved report"
            if not row["Declaration"] or row["Lean"] != expected:
                raise ValueError(f"Check the replay date, declaration and status for {key}")
            if date:
                datetime.date.fromisoformat(date)
        elif date or row["Declaration"] or row["Lean"] != "Not formalized":
            raise ValueError(f"Unexpected formal claim for {key}")
    if not rows:
        raise ValueError("Empty ledger")
    return rows


def build(rows):
    formal = [r for r in rows if r["ID"].startswith("CP-")]
    written = [r for r in rows if r["ID"].startswith("PP-")]
    fresh = sum(bool(r["Last replay"]) for r in formal)
    index = [f"**{len(rows)} papers** · {len(formal)} with Lean proofs · "
             f"{len(written)} written preprints", ""]
    ledger = ["# Proof ledger", "",
              "[Home](README.md) · [Catalogue](CONTENTS.md) · [Search the CSV](LEDGER.csv) · "
              "[Verification](docs/verification.md) · [History](HISTORY.md)", "",
              "A replay date records a complete local Lean run. A saved report records the expected "
              "axioms without a documented date for a full replay. Formal checks concern the linked "
              "declarations. Priority and publication are separate fields.", ""]
    details = []
    for group, root, title in ((written, "preprints", "Written preprints"),
                               (formal, "results", "Papers with Lean proofs")):
        folders = sorted(p.name for p in Path(root).iterdir() if p.is_dir())
        if sorted(r["Directory"] for r in group) != folders:
            raise ValueError(f"Ledger and {root} directories disagree")
        index.extend([f"## {title}", ""])
        if root == "preprints":
            index.extend(["These papers present proposed proofs. Each guide identifies the scope and external inputs.", "",
                          "| Problem | Proposed result | Paper |", "|---|---|:---:|"])
        else:
            index.extend([f"Full replays are dated for {fresh} papers. The other {len(formal) - fresh} include "
                          "proof sources and saved axiom reports.", "",
                          "| Problem | Result | Lean | Paper |", "|---|---|---|:---:|"])
        ledger.extend([f"## {title}", "",
                       "| ID | Problem | Proof record | Public deposit | Priority |", "|---|---|---|---|---|"])
        for row in group:
            key, label, slug = row["ID"], row["Problem"], row["Directory"]
            anchor = key.lower()
            folder = Path(root) / slug
            pdf, tex = folder / f"{slug}.pdf", folder / "paper" / f"{slug}.tex"
            for file in (pdf, tex, folder / "README.md"):
                if not file.is_file():
                    raise ValueError(f"Missing {file}")
            guide = f"[{label}]({folder}/)"
            links = (f"[PDF]({pdf}) · [LaTeX]({tex}) · [Guide]({folder}/) · "
                     f"[Catalogue](CONTENTS.md#{anchor})")
            details.extend([f"## {key}", "", f"**{label}** · {row['Field']}", "",
                            row["Outcome"] + ".", "", links, ""])
            status, cell = "Written preprint", ""
            if root == "results":
                target, report, replay = proof_links(row, folder)
                date = row["Last replay"]
                status = f"Replayed {date}" if date else "Saved axiom report"
                tag = "Replayed" if date else "Saved report"
                cell = f" [{tag}](LEDGER.md#{anchor}) |"
                details.extend([f"[`{row['Declaration']}`]({target}) · [Replay script]({replay}) · "
                                f"[Axiom report]({report})", ""])
            index.append(f"| {guide} | {row['Outcome']} |{cell} [PDF]({pdf}) |")
            ledger.append(f"| [{key}](#{anchor}) | {guide} | {status} | "
                          f"{row['Public deposit']} | {row['Priority']} |")
        index.append("")
        ledger.append("")
    source = Path("README.md").read_text()
    if source.count(START) != 1 or source.count(END) != 1 or source.index(START) > source.index(END):
        raise ValueError("Missing or duplicate README markers")
    return {"README.md": source.split(START)[0] + START + "\n" + "\n".join(index)
            + END + source.split(END)[1], "LEDGER.md": "\n".join(ledger + details)}


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate both Markdown views")
    args = parser.parse_args()
    rows = read_ledger()
    for name, content in build(rows).items():
        path = Path(name)
        if args.write:
            path.write_text(content)
        elif not path.is_file() or path.read_text() != content:
            raise SystemExit(f"Stale {name}. Run python3 scripts/catalogue.py --write")
    print(f"Checked {len(rows)} papers and the recorded Lean endpoints.")


if __name__ == "__main__":
    main()
