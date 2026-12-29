# Microstates

Lean formalization of Dima Shlyakhtenko’s *Vanishing of the first L²-Betti number and W∗-equivalence*.

**Scope.** The formalization covers Sections 1–5. Section 6 (Applications) is excluded from the Lean project and all tracker totals.

- [Definition audit](DEFINITION_AUDIT.md) and [checked statements of Theorems A, B and C](Microstates/Definitions.lean).
- **Manuscript submitted to arXiv.** [LyX source](paper/Microstates.lyx), [LaTeX export](paper/Microstates.tex) and [23-page PDF](paper/Microstates.pdf). Tracker page references follow this PDF.
- [Proof dashboard](index.html). Download this standalone file and open it in a browser. Each row contains the source passage, the precise Lean types, proof code, dependencies, and open work.
- [Read the strategy](PLAN.md). All 31 targets have audited endpoints. [Theorem B](Microstates/RandomTree.lean), restated as Theorem 5.1, includes a direct proof of non-treeability using invariant random spanning trees.
- [Inspect the target map](targets.json) and [the public declaration audit](proofs.json).
- [See the upstream source inventory](reuse.json). The necessary Lean files are included. No other project checkout is required.

## Included Lean sources

The directories `CStarAbsorption/`, `Complementation/` and `FreeComplements/` contain 560 Lean sources copied verbatim from `free-group-factors` at commit `e631363ef3f3aa9360db4d58a9c0daba19233dc4`. The inventory in [reuse.json](reuse.json) records the SHA-256 digest of each file. The build checks these files locally. Mathlib and its normal Lake dependencies are fetched at the pinned revisions. No sibling checkout, symlink or Git submodule is required.

## Build and update

Use Lean via elan, Git, Python 3.10 or newer, and Make. Node enables the extra dashboard control test. In a fresh checkout run the following commands from this directory.

    lake exe cache get
    make check
    make install-hooks

The local pre-commit hook regenerates the dashboard from the staged files and runs the tracker tests before every commit. A stale proof audit stops the commit. Run `make check` after changing Lean sources and stage the updated audit with the changes. The Git checkpoint time and the Lean verification time are displayed separately.

The manifest pins the dependencies. A first build needs network access to download them. On the working Mac the local project already has the packages. Run the following commands as needed.

| Command | What it does |
| --- | --- |
| make references | Run pdfLaTeX three times in a temporary directory and compare labels and pages with paper/references.json and targets.json |
| make build | Build the active import tree |
| make check | Build the complete tree, audit all public theorems and refresh the dashboard and tests |
| make verify | Test the saved audit and dashboard against the current files, offline |
| make report | Rerender after editorial changes to the target map or template |
| make bundle | Check and create the portable source ZIP without build caches |

## Adding proofs

Keep one namespace per file under Microstates and add its import to Microstates.lean. Use ordinary public theorem declarations. Register each module or individual theorem in targets.json. Record only reviewed endpoints that prove the target in its full mathematical scope. A row with verified supporting lemmas remains partial until its open work is discharged. Run make check after editing Lean.

The files in paper are a reference snapshot. Keep editing the separate working LyX document. When adopting a new snapshot, compare its statements with the recorded ones, update the LaTeX excerpts and pages, review affected endpoints, then update both manuscript digests in targets.json. The renderer rejects a changed snapshot or stale Lean sources.
