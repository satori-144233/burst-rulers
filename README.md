# BURST · Sparse rulers under consecutive deletions

**v0.1.0 · Research preview**　[Paper](paper/burst.pdf) · [Interactive explorer](web/index.html) · [Claim index](CLAIMS.md) · [Reproduce](REPRODUCE.md) · [中文](README.zh-CN.md)

> AI-generated mathematical research draft. No independent human mathematical review has been completed. Lean checks selected statements. The central boundary criterion and asymptotic arguments remain open to scrutiny. No claim of priority is made.

## What if the next two marks disappear?

Take a ruler of length 22. Keep the 13 marks below and protect the endpoints. Cross out any two consecutive interior marks **in sorted order**. Every integer distance from 1 to 22 can still be measured.

![A length-22 ruler after removing 6 and 8. The surviving pair 3 and 13 measures 10.](web/ruler.svg)

The distinction matters. Remove 3 and 8 instead, skipping 6, and distance 10 disappears. Its only two representations were (3,13) and (8,18). [Witness.lean](lean/Witness.lean) checks the valid burst model. The lower bound of 13 for this example comes from exhaustive search.

Open [web/index.html](web/index.html) locally after downloading the repository to try all 357 stored layouts. No server is required. Distinct reflected layouts count separately.

## Results to check

Write L for the length, k for the maximum number of consecutive interior marks lost in one burst, and M for the minimum number of marks including both endpoints. All variables are integers with L ≥ 2 and k ≥ 1.

| Claim | Evidence |
|---|---|
| Feasibility exactly when L ≥ 3k | [Lean-checked](lean/Burst.lean) |
| At fixed h = L − 3k ≥ 1, M − 3k stabilizes for k ≥ 2h − 1 and the number of optimal layouts becomes polynomial in k | [Mathematical argument](paper/local.tex) and finite checks |
| For 2 ≤ h ≤ k, M = 3k + 1 + Θ(√h) | [Argument](paper/excess.tex) and [partial formalization](lean/Excess.lean) |
| Exact minima at h = 0 through 16, all k | [Boundary counts](theory/stable.csv) plus [finite searches](data/optima.csv), conditional on the boundary argument |

## Start with the evidence

Run the following from the repository root using Python 3.13. No third-party Python packages are required.

~~~sh
python checks/run.py
~~~

This checks stored witnesses, small direct enumerations, table agreement, selected constructions and source hashes. It cannot validate a universal proof. [Full instructions](REPRODUCE.md) include Lean compilation and both exhaustive searches.

- [Scope of each claim and what would falsify it](CLAIMS.md)
- [Related work and novelty limits](PRIOR-ART.md)
- [Research provenance](AI-DISCLOSURE.md) and [revision history](HISTORY.md)

Counterexamples, corrections, prior references and independent reproductions are welcome. Specify L, k, the ordered marks, the deleted ranks and a missing distance when relevant. Do not include private logs.

**Citation and rights.** Refer to the manuscript title, revision and exact commit. The project label identifies the research archive. Individual authorship and licensing have not been assigned. This preview grants no additional reuse license.

**Formal follow-up.** [Stability supplement](lean/Stability.md) gives a sharper onset under explicit hypotheses. Its assumptions remain part of the open proof audit.
