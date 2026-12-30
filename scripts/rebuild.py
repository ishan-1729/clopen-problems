"""Build each single-source archive in an empty directory and compare the exact PDF."""
import argparse
import concurrent.futures
import csv
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

from audit_links import check_url

ROOT = Path(__file__).resolve().parents[1]
BAD_LOG = re.compile(
    r"Missing character:|Overfull|undefined (?:references|citations)|"
    r"(?:Reference|Citation) .+ undefined|Label\(s\) may have changed|"
    r"Token not allowed in a PDF string|multiply defined", re.I
)


def output(*args):
    return subprocess.check_output(args, text=True)


def build(row):
    slug = row["Directory"]
    base = ROOT / ("results" if row["ID"].startswith("CP-") else "preprints") / slug
    with zipfile.ZipFile(ROOT / "archives" / f"{slug}-source.zip") as archive:
        if archive.namelist() != ["main.tex"]:
            raise ValueError(f"Wrong archive contents for {slug}")
        tex = archive.read("main.tex")
    if tex != (base / "paper" / f"{slug}.tex").read_bytes():
        raise ValueError(f"Source mismatch for {slug}")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path / "main.tex").write_bytes(tex)
        for passes in range(1, 5):
            task = subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                 "-halt-on-error", "main.tex"], cwd=path, stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, errors="replace"
            )
            if task.returncode:
                raise ValueError(f"{slug}\n{task.stdout[-1600:]}")
            log = (path / "main.log").read_text(errors="replace")
            if passes >= 2 and "Label(s) may have changed" not in log:
                break
        if BAD_LOG.search(log):
            raise ValueError(f"{slug} has a build issue: {BAD_LOG.search(log)[0]}")
        pdf = path / "main.pdf"
        data = pdf.read_bytes()
        if data != (base / f"{slug}.pdf").read_bytes():
            raise ValueError(f"PDF byte mismatch for {slug}")
        meta = dict([f.strip() for f in line.split(":", 1)]
                    for line in output("pdfinfo", pdf).splitlines() if ":" in line)
        if any(meta.get(k) for k in ("Author", "CreationDate", "ModDate")):
            raise ValueError(f"Author or dates in {slug}")
        version = re.search(rb"\\newcommand\{\\paperVersion\}\{(\d+)\}", tex)
        if not meta.get("Title") or "A4" not in meta["Page size"] or output("pdfinfo", "-meta", pdf).strip():
            raise ValueError(f"Unexpected paper metadata for {slug}")
        if version is None:
            version = re.search(rb"pdfsubject=\{Mathematics preprint, version (\d+)\}", tex)
        expected = version[1].decode() if version else ""
        if not expected or meta["Subject"] != "Mathematics preprint, version " + expected:
            raise ValueError(f"Wrong version in {slug}")
        links = output("pdfinfo", "-url", pdf).splitlines()[1:]
        for record in links:
            url = record.split(maxsplit=2)[-1]
            check_url(url, slug)
        return (row["ID"], passes, int(meta["Pages"]), len(links), hashlib.sha256(data).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("ids", nargs="*", help="optional paper IDs")
    args = parser.parse_args()
    with (ROOT / "LEDGER.csv").open(newline="") as file:
        rows = list(csv.DictReader(file))
    if set(args.ids).difference(r["ID"] for r in rows):
        parser.error("unknown paper ID")
    selected = [r for r in rows if not args.ids or r["ID"] in args.ids]
    print("ID,passes,pages,external_annotations,pdf_sha256")
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for item in pool.map(build, selected):
            print(*item, sep=",", flush=True)


if __name__ == "__main__":
    main()
