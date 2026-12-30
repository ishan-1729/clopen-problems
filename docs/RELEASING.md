# Preparing a Clopen Problems edition

[Home](../README.md) · [Catalogue](../CONTENTS.md) · [Verification](verification.md) · [Paper template](templates/preprint.tex)

## Prepare the paper

1. Start from the latest edition. Preserve its identifier and directory. Increment the version for a mathematical revision. Give new papers unused sequential identifiers and leave retired numbers reserved.
2. State the question with its original quantifiers. Cite the source and earlier results, including improvements and independent solutions. Distinguish the proposed conclusion from the inputs it assumes. Check the proof, the boundary cases and any claims of priority before publication.
3. Use the [unsigned LaTeX template](templates/preprint.tex). Keep the title, version and PDF subject consistent. Use A4 paper, 11-point type, Latin Modern, 29 mm margins and dark blue headings. Omit bylines and manuscript dates from the pages and PDF metadata. Keep dates in references and in the edition record.
4. Supply the definitions and arguments needed to read the paper independently. Check comments, filenames and links as well as the typeset text. Use public references, preserve credits and include applicable license notices. Keep the ordered collection authors in [CITATION.cff](../CITATION.cff).
5. Inspect each rendered page, including displayed equations, running heads and tables. Check the final TeX log for missing characters, overflow, undefined references and warnings about PDF strings.

## Assemble the files

Use `preprints/<slug>/` for a proposed written proof and `results/<slug>/` for a theorem with a complete Lean proof. Each directory contains a guide, `<slug>.pdf` and `paper/<slug>.tex`. The matching `archives/<slug>-source.zip` contains the exact LaTeX file under the name `main.tex`. Keep additional computations in a separate directory with reproducible commands.

A Lean package supplies its toolchain, Lake configuration, pinned manifest, proof modules, replay script, source hashes and axiom reports. Compare the precise declaration with the manuscript, then check the replay in a clean environment. The [matrix paper](../results/matrix-fourth-powers/) and the [graph paper](../results/graph-complements/) illustrate the two layouts. A finite test or formalized sublemma alone does not establish the main claim.

Edit [LEDGER.csv](../LEDGER.csv), [CONTENTS.md](../CONTENTS.md) and [HISTORY.md](../HISTORY.md). Use short problem titles in the ledger. Separate multiple titles with ` • `. Put the mathematical statements in the catalogue and paper guide. Record only the last successful full Lean replay in the date column. Check public visibility before adding a GitHub project to [the source list](../scripts/public_sources.txt).

## Verify the edition

Run the following commands from the root. Stage the intended paths explicitly before rebuilding the root manifest. The commands assume a clean working tree apart from the intended changes.

~~~sh
python3 -B scripts/catalogue.py --write
git add -- README.md LEDGER.md
git ls-files -z -- ':!SHA256SUMS' ':!.gitignore' |
  LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
git add -- SHA256SUMS
git diff --cached --check
bash verify.sh records
python3 -B scripts/validate.py --pdf
python3 -B scripts/rebuild.py --jobs 2
~~~

Use [the proof commands](verification.md) for affected projects. Check the staged files, including any new binary files, and confirm that each local link resolves in the distributed edition. See [the license](../LICENSE) for redistribution terms.

## Export a snapshot

With the intended edition committed, run `bash scripts/export.sh PATH` with a new ZIP filename outside the checkout. This checks a fresh copy of the committed tree, then creates a local archive of the entire edition. The command does not publish anything.

Transfer only approved files. Confirm the intended owner, repository, visibility and branch before any push. Rebuild the indexes and manifest for the exact selection. Compare local and remote commit IDs after an authorized push and check the published links. Never publish a development branch or merge its history into a release.
