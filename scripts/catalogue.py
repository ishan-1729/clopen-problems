"""Build the ranked README table and the proof ledger from LEDGER.csv."""
import argparse
import csv
import datetime
import os
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
START, END = "<!-- results:start -->", "<!-- results:end -->"


def proof_links(row, directory):
    """Locate the recorded endpoint. Verification itself is done by Lean."""
    name = row["Declaration"]
    reports = [directory / "lean" / name for name in ("axioms.txt", "full/axioms.txt")
               if (directory / "lean" / name).is_file()]
    if len(reports) != 1:
        raise ValueError(f"Expected one axiom report in {directory}")
    report = reports[0]
    targets = re.findall(r"^'([^']+)' depends on axioms:", report.read_text(), re.M)
    if targets.count(name) != 1:
        raise ValueError(f"Missing or duplicated audit target {name}")

    namespace, _, theorem = name.rpartition(".")
    matches = []
    for path in report.parent.glob("*.lean"):
        source = path.read_text().splitlines()
        if f"namespace {namespace}" not in source:
            continue
        for line, text in enumerate(source, 1):
            if re.match(rf"^(?:theorem|lemma) {re.escape(theorem)}\b", text):
                matches.append(f"{path}#L{line}")
    if len(matches) != 1:
        raise ValueError(f"Cannot locate a unique declaration for {name}")
    replay = report.with_name("replay.sh")
    if not replay.is_file():
        raise ValueError(f"Missing {replay}")
    return matches[0], report, replay, len(targets)


def build(rows):
    ids = [r["ID"] for r in rows]
    folders = [r["Directory"] for r in rows]
    if not ids or len(set(ids)) != len(ids) or not all(re.fullmatch(r"CP-\d{3,}", x) for x in ids):
        raise ValueError("Result IDs must be unique and use the CP-001 format")
    if sorted(folders) != sorted(p.name for p in Path("results").iterdir() if p.is_dir()):
        raise ValueError("Each result directory must have exactly one ledger entry")

    index = [f"**{len(rows)} results** · ✅ **{len(rows)} verified in Lean**", "",
             "| Rank | Problem | Answer | Lean | Paper |", "|---:|---|---|:---:|:---:|"]
    status = ["# Proof ledger", "",
              "[Home](README.md) · [Catalogue](CONTENTS.md) · [Search or download](LEDGER.csv) · "
              "[Verification](docs/verification.md) · [History](HISTORY.md)", "",
              "Each ID follows one result across revisions. A replay date records a successful "
              "local Lean check. The public deposit and priority fields are tracked separately from proof verification.", "",
              "| ID | Problem | Last Lean replay | Public deposit | Priority |", "|---|---|---|---|---|"]
    details = []
    for rank, row in enumerate(rows, 1):
        key, label, slug = row["ID"], row["Problem"], row["Directory"]
        if row["Lean"] != "Verified":
            raise ValueError(f"{key} lacks full Lean verification")
        date = datetime.date.fromisoformat(row["Last replay"])
        folder = Path("results") / slug
        pdf = folder / f"{slug}.pdf"
        tex = folder / "paper" / f"{slug}.tex"
        for path in [pdf, tex, folder / "README.md"]:
            if not path.is_file():
                raise ValueError(f"Missing {path}")
        target, report, replay, count = proof_links(row, folder)
        anchor = key.lower()
        index.append(f"| **{rank}** | [{label}]({folder}/) | {row['Outcome']} | "
                     f"[✅ Verified](LEDGER.md#{anchor}) | [PDF]({pdf}) |")
        status.append(f"| [{key}](#{anchor}) | [{label}]({folder}/) | {date} | "
                      f"{row['Public deposit']} | {row['Priority']} |")
        details.extend(["", f"## {key}", "", f"**{label}** · {row['Field']} · {row['Outcome']}", "",
                        f"✅ **Full Lean proof** · [{row['Declaration']}]({target})", "",
                        f"[Manuscript]({pdf}) · [LaTeX]({tex}) · [Proof guide]({folder}/) · "
                        f"[Replay script]({replay}) · [Axiom report for {count} declarations]({report})"])

    readme = Path("README.md").read_text()
    if readme.count(START) != 1 or readme.count(END) != 1 or readme.index(START) > readme.index(END):
        raise ValueError("Missing or duplicate README markers")
    before, after = readme.split(START)[0], readme.split(END)[1]
    return {"README.md": before + START + "\n" + "\n".join(index) + "\n" + END + after,
            "LEDGER.md": "\n".join(status + details) + "\n"}


def main():
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate both Markdown views")
    args = parser.parse_args()
    with open("LEDGER.csv", newline="", encoding="utf-8") as ledger:
        rows = list(csv.DictReader(ledger))
    for name, content in build(rows).items():
        path = Path(name)
        if args.write:
            path.write_text(content)
        elif not path.is_file() or path.read_text() != content:
            raise SystemExit(f"Stale {name}. Run python3 scripts/catalogue.py --write")
    print(f"Checked {len(rows)} ledger entries and their formal targets.")


if __name__ == "__main__":
    main()
