"""Extract the pinned Wood modules and apply the audited compatibility patch."""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import subprocess
import sys
import tarfile
import time
import urllib.request

HERE = Path(__file__).resolve().parent
URL = "https://arxiv.org/src/2610.41060v1"
DIGEST = "941c224a5d43b0396046e38d7cbe69cd767683914a703900ffb81e32f547b3f0"
MODULES = (
    "Basic Ops Red1 Red2 Dense Sample Defs Connect Core Assembly Red2Base "
    "Integral SmallCert SmallPhi"
).split() + [f"SmallData/S{a:03}" for a in range(4, 51, 8)]


def read_archive(cache):
    if cache is not None:
        return Path(cache).read_bytes()
    for pause in (2, 4, 8, None):
        try:
            with urllib.request.urlopen(URL, timeout=60) as response:
                return response.read()
        except OSError:
            if pause is None:
                raise
            time.sleep(pause)


def main(dest, cache=None):
    data = read_archive(cache)
    if sha256(data).hexdigest() != DIGEST:
        raise ValueError("Unexpected SHA-256 for arXiv:2610.41060v1")
    dest = Path(dest).resolve()
    files = [f"KtMinor45/{mod}.lean" for mod in MODULES]
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as src:
        for name in files:
            item = src.getmember("anc/lean/" + name)
            if not item.isfile():
                raise ValueError(f"Not a regular source file: {name}")
            out = dest / name
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(src.extractfile(item).read())
    subprocess.run(["patch", "--batch", "--fuzz=0", "-p0", "-i", str(HERE / "wood.patch")],
                   cwd=dest, check=True)
    expected = dict(line.split()[::-1] for line in (HERE / "wood.sha256").read_text().splitlines())
    if set(expected) != set(files):
        raise ValueError("Wrong list of Wood modules")
    for name in files:
        if sha256((dest / name).read_bytes()).hexdigest() != expected[name]:
            raise ValueError(f"Unexpected adapted source: {name}")
    (dest / "wood-order").write_text("".join(f"KtMinor45/{mod}\n" for mod in MODULES))
    print(f"Verified {len(files)} adapted source modules from arXiv:2610.41060v1")


if __name__ == "__main__":
    main(*sys.argv[1:])
