# Claim register

Use the claim ID when reporting an issue. A passing check covers its stated predicate. No human peer review is claimed.

| ID | Statement and scope | How to challenge it |
|---|---|---|
| A | Feasibility iff L ≥ 3k, forced ends, monotonicity, size at least 3k+1 and full layout through 3k+2. [Lean](lean/Burst.lean). | Compare interval-based erasure with rank erasure, especially the empty window and protected endpoints. |
| B | Three boundary tests for L=3k+h, k≥h≥1. Binomial counts and stabilization by max(h,h+⌊h/2⌋−1). [Lean statement](lean/Sorted.lean). [Proof draft](paper/local.tex). | Exhibit a layout passing the tests with a missing surviving distance, or the converse. Check disjointness of recorded regions. |
| C | The excess above 3k+1 has order √h when 2≤h≤k. [Argument](paper/excess.tex), [conditional lemmas](lean/Excess.lean). | Check the charging inequality and the map from triangular positions to all three tests. Neither bridge is fully formalized. |
| D | Minimum sizes for all k at h=0 through 16. [Coefficient table](theory/stable.csv), [direct table](data/optima.csv). | Recount boundary profiles and the 120 small pairs k<h. The infinite statement depends on A and B. |
| E | Uniform upper bound 5k+4√L+8. [Grid](paper/grid.tex). | Check odd midpoints and rank gaps across reflected pairs. |
| F | The displayed length-22 layout survives k=2. [Lean witness](lean/Witness.lean). | Check the selected 13 positions. Minimality and the count of six come separately from enumeration. |

A defect in A puts uses of its lemmas on hold. A defect in B also puts C and the extrapolation in D on hold. Keep surviving direct computations visible with their scope. Claims E and F should be reviewed separately. Partial results in C do not formalize B.

**Evidence limits.** The two search programs share the model and forced-end reasoning. The CSV files contain witnesses and run summaries, not proof-assistant certificates of nonexistence. Independent here means separate implementations or AI agents, not unaffiliated human replication.

**Formal scope of B.** [Sorted deletion](lean/Rank.lean) and [local equivalence](lean/Bridge.lean) supply a coordinate-based proof. [Geometric counting](lean/Main.lean) supplies the expansion, and [Support](lean/Support.lean) supplies the coefficient bound. The implementation of the paper’s rank tests and the table generator are separate audit targets. The formal polynomial certificate is a binomial expansion with vanishing higher differences.
