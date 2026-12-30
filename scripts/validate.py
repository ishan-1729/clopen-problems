"""Check the complete distribution, manuscript archives, references and proof links."""
import csv
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit
import zipfile

from audit_links import ROOT, audit, check_url, paths


def require(condition, message):
    if not condition:
        raise ValueError(message)


def links(files, pages):
    checked = 0
    for doc in files:
        if doc.suffix != ".md":
            continue
        for link in re.findall(r"\]\(([^)\n]+)\)", doc.read_text()):
            url = urlsplit(link)
            if url.scheme:
                check_url(link, doc.name)
                continue
            target = (doc.parent / unquote(url.path)).resolve() if url.path else doc
            error = f"Broken local link in {doc.relative_to(ROOT)}: {link}"
            require(not url.netloc and not url.path.startswith("/") and target.is_relative_to(ROOT), error)
            require(target in files or (target.is_dir() and any(target in f.parents for f in files)), error)
            checked += 1
            anchor = unquote(url.fragment)
            if not anchor:
                continue
            if target.suffix == ".md":
                headings = re.findall(r"^#+ (.+)$", target.read_text(), re.M)
                require(anchor in {re.sub(r"[^\w -]", "", h).lower().replace(" ", "-") for h in headings}, error)
            elif target.suffix == ".pdf":
                require(re.fullmatch(r"page=[1-9]\d*", anchor), error)
                if pages is not None:
                    if target not in pages:
                        info = subprocess.check_output(["pdfinfo", target], text=True)
                        pages[target] = int(re.search(r"^Pages:\s*(\d+)", info, re.M)[1])
                    require(int(anchor[5:]) <= pages[target], error)
            elif target.suffix == ".lean":
                lines = target.read_text().splitlines()
                require(re.fullmatch(r"L\d+(-L\d+)?", anchor), error)
                nums = [int(n) for n in re.findall(r"L(\d+)", anchor)]
                require(1 <= nums[0] <= nums[-1] <= len(lines), error)
                require(re.match(r"^(?:theorem|lemma|def|noncomputable def) ", lines[nums[0]-1]), error)
            else:
                raise ValueError(error)
    return checked


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="also inspect PDF text, metadata, page references and links")
    args = parser.parse_args()
    files = set(paths())
    listed = [line.split("  ", 1)[1] for line in (ROOT / "SHA256SUMS").read_text().splitlines()]
    actual = {p.relative_to(ROOT).as_posix() for p in files} - {".gitignore", "SHA256SUMS"}
    require(len(set(listed)) == len(listed) and set(listed) == actual,
            f"Manifest and file set disagree: {sorted(set(listed) ^ actual)}")
    with (ROOT / "LEDGER.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    expected = set()
    for row in rows:
        slug = row["Directory"]
        base = ROOT / ("results" if row["ID"].startswith("CP-") else "preprints") / slug
        archive = ROOT / "archives" / f"{slug}-source.zip"
        expected.update([archive, base / f"{slug}.pdf"])
        with zipfile.ZipFile(archive) as z:
            require(z.read("main.tex") == (base / "paper" / f"{slug}.tex").read_bytes(),
                    f"Archive differs from source for {slug}")
    require(expected == {f for f in files if f.suffix.lower() in {".pdf", ".zip"}}, "Unexpected PDF or archive")
    audit(pdf=args.pdf)
    count = links(files, {} if args.pdf else None)
    print(f"Matched {len(rows)} source archives and checked {count} local links.")


if __name__ == "__main__":
    main()
