"""Validate external GitHub references, local paths and optional wording restrictions."""
import argparse
from collections import Counter
import html
import os
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import unquote, urlsplit
import zipfile

ROOT = Path(__file__).resolve().parents[1]
PUBLIC = frozenset(line.strip().casefold() for line in
                   (ROOT / "scripts/public_sources.txt").read_text().splitlines() if line.strip())
GITHUB = re.compile(
    r"(?:github\.com[/:]|(?:raw|codeload)\.githubusercontent\.com/|"
    r"api\.github\.com/repos/)([a-z0-9_.-]+/[a-z0-9_.-]+)", re.I
)
LOCAL = re.compile(r"file:/{2}|(?<![a-z0-9_])/(?:home|users|tmp|mnt/data)/|"
                   r"\b[A-Za-z]:[\\/]+Users[\\/]|https?://(?:localhost|127\.0\.0\.1)\b", re.I)


def paths():
    """Use the complete Git file list, including new files, or the whole exported tree."""
    if (ROOT / ".git").exists():
        files = subprocess.check_output(
            ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
            cwd=ROOT,
        )
        for name in files.split(b"\0"):
            if name:
                yield ROOT / os.fsdecode(name)
    else:
        for parent, dirs, files in os.walk(ROOT):
            for directory in dirs:
                if (Path(parent) / directory).is_symlink():
                    raise ValueError("Directory symlink in distribution")
            for name in files:
                yield Path(parent) / name


def normalize(text):
    text = unicodedata.normalize("NFKC", html.unescape(text))
    for _ in range(3):
        decoded = unquote(text)
        if decoded == text:
            break
        text = decoded
    return re.sub("[\u00ad\u200b-\u200f\ufeff]", "", text).replace(r"\_", "_").replace(r"\%", "%")


def inspect(text, source, terms=None):
    text = normalize(text)
    if LOCAL.search(text):
        raise ValueError(f"Local address in {source}")
    if terms and terms.search(text):
        raise ValueError(f"Excluded wording in {source}")
    for match in GITHUB.finditer(text):
        project = match[1].casefold().rstrip(".").removesuffix(".git")
        if project not in PUBLIC:
            raise ValueError(f"Unlisted GitHub project in {source}")
    return len(GITHUB.findall(text))


def check_url(url, source):
    value = normalize(url)
    parsed = urlsplit(value)
    if parsed.scheme not in ("https", "http") or not parsed.hostname or parsed.username or parsed.password:
        raise ValueError(f"Unexpected link in {source}")
    count = inspect(value, source)
    if parsed.hostname in ("github.com", "raw.githubusercontent.com", "api.github.com") and not count:
        raise ValueError(f"Expected a project URL in {source}")


def pdf_text(file):
    for command in (["pdfinfo"], ["pdfinfo", "-meta"], ["pdftotext", "-layout", str(file), "-"]):
        args = command + [str(file)] if command[0] == "pdfinfo" else command
        yield subprocess.check_output(args, encoding="utf-8")
    for line in subprocess.check_output(["pdfinfo", "-url", file], encoding="utf-8").splitlines()[1:]:
        link = line.split(maxsplit=2)[-1]
        check_url(link, file.name)
        yield link


def audit(pdf=False, excluded=()):
    terms = None
    if excluded:
        terms = re.compile(r"(?<![a-z0-9])(?:" + "|".join(map(re.escape, excluded)) + r")(?![a-z0-9])", re.I)
    counts = Counter()
    for path in paths():
        relative = path.relative_to(ROOT)
        if path.is_symlink() or not path.is_file() or not path.resolve().is_relative_to(ROOT):
            raise ValueError(f"External path in {relative}")
        inspect(str(relative), relative, terms)
        if path.suffix == ".pdf":
            if pdf:
                for value in pdf_text(path):
                    inspect(value, relative, terms)
                counts["PDFs"] += 1
        elif path.suffix == ".zip":
            with zipfile.ZipFile(path) as archive:
                if archive.namelist() != ["main.tex"] or archive.comment:
                    raise ValueError(f"Unexpected archive content in {relative}")
                entry = archive.getinfo("main.tex")
                if entry.comment or entry.extra:
                    raise ValueError(f"Unexpected archive metadata in {relative}")
                inspect(archive.read(entry).decode("utf-8"), relative, terms)
                counts["archives"] += 1
        else:
            inspect(path.read_text(encoding="utf-8"), relative, terms)
            counts["text files"] += 1
    print("Checked " + ", ".join(f"{n} {key}" for key, n in sorted(counts.items())) + ".")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", action="store_true", help="include PDF text, metadata and hyperlinks via Poppler")
    parser.add_argument("--terms", type=Path, help="local file of excluded words or phrases, one per line")
    args = parser.parse_args()
    words = []
    if args.terms:
        words = [line.strip() for line in args.terms.read_text().splitlines() if line.strip()]
    audit(args.pdf, words)
