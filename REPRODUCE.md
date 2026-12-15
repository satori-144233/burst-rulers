# Reproduce the preview

Use a clean copy, Python 3.13 with assertions enabled, Node.js 22 or later for the site, PowerShell 7 for the C# programs and Lean 4.8.0 for formal checks. The mathematics scripts use the Python standard library only. Run from the repository root unless stated otherwise.

~~~sh
python checks/run.py
python checks/run.py --full
node web/test.cjs
~~~

The quick run checks byte hashes against the stored Lean log and all 357 run summaries, replays the Python witnesses, enumerates small cases through length 15, compares the optimal profile table via a prefix search, and exercises two constructions. Full mode regenerates the profile table, compares 67,933 exhaustive or seeded cases and separately checks 296,898 layouts through h=7. These sets can overlap. The commands use temporary copies. The website test exercises the offline explorer.

**Formal checks.** Follow [lean/README.md](lean/README.md). From lean/ run pwsh -File verify.ps1 with Lean 4.8.0 on PATH. The archive log alone cannot substitute for recompilation.

**Full optimization.** Run pwsh -NoProfile -File solvers/rebuild.ps1 on Windows in a disposable copy. This overwrites generated tables and certificates. Compare certificates and data CSVs against a fresh checkout. Byte hashes depend on Windows line endings. See [algorithm notes](solvers/README.md). The primary search sweeps candidate sizes. The audit recomputes the optimum and the preceding count separately.

**Paper.** Inside paper/ use tectonic burst.tex or run pdflatex -no-shell-escape -halt-on-error burst.tex three times. References are embedded. Compare content rather than PDF bytes because engine metadata and fonts can differ.

**Automation.** [.github/workflows/checks.yml](.github/workflows/checks.yml) specifies replay, formal compilation and paper builds on pushes and pull requests. Full Windows searches run on tag pushes or manual dispatch. The GitHub-hosted workflow has not run in this private preparation. No green remote badge is claimed.
