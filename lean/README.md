# Lean verification

The authoritative build is a direct invocation of **Lean 4.8.0**. No mathlib or other package is required. Run the commands from this directory. Use the public [Lean 4.8.0 release](https://github.com/leanprover/lean4/releases/tag/v4.8.0) or a standard elan installation with the pinned toolchain. The project is not a distribution of the compiler.

```sh
mkdir -p .tools
lean --version
lean -o .tools/Stability.olean Stability.lean
lean -o .tools/Excess.olean Excess.lean
lean -o .tools/Burst.olean Burst.lean
LEAN_PATH="$PWD/.tools" lean -o .tools/Witness.olean Witness.lean
```

PowerShell users can run `./verify.ps1` when lean is on PATH. The script records SHA-256 digests and audits theorem dependencies.

## What the definitions mean

A set of marks is a predicate on natural numbers. Ruler requires both endpoints and excludes positions greater than L. Robust quantifies over every half-open interval [a,b) with 1 ≤ a ≤ b ≤ L. Fits means there is no strictly increasing sequence of k+1 marked positions inside it. Thus [a,b) can span any number of unmarked coordinates. Every such interval erases a consecutive run, and any nonempty consecutive run in the sorted marks is realized by taking a to be the first removed position and b one past the last. The empty run uses a=b. This interval definition is used directly. The bridge to an alternative list-based model is an explanatory argument, not a separate Lean theorem.

## Coverage

* Burst.mono proves robustness under adding marks. The super-ruler must also satisfy Ruler when used as a valid layout.
* Burst.threshold and Burst.full_of_threshold give the lower obstruction and a full-ruler construction. Burst.feasibility proves existence iff 3k ≤ L for L ≥ 2.
* Burst.forced forces j and L−j for 1 ≤ j ≤ k. Burst.hole_fits shows that a window of k+1 consecutive coordinates containing a hole can be erased. Burst.critical proves that all positions must be marked when L ≤ 3k+2 on a feasible instance.
* Burst.central proves at least k+1 marks lie in [k,L−k] by contradiction using the distance k. Burst.cardinal_lower exhibits 3k+1 strictly increasing marks for any robust ruler with k ≥ 1, L ≥ 2. The cardinality predicate is an increasing sequence of that length.
* Witness.lean imports the same definitions. Burst.valid22 and Burst.size22 check a 13-entry layout with the required endpoints. Burst.witness22 verifies all distances for any legal burst with budget 2. The proof uses the fact that three distinct marks cannot all be erased. This certifies an upper bound only.
* The asymptotic construction, the optimality of the 13-mark layout, the full enumeration table, and novelty are outside these Lean files.

## Excess.lean — local arguments, separate from the ruler model

This standalone module has no imports from Burst. It verifies fragments of the excess proof as statements on sequences of natural numbers.

* rank advances at the next triangular position, with the bracket theorem sandwiching the current coordinate. On each side keep triangular positions below H, then all positions from H onward. count and run recursively compute the kept count and terminal hole length in this sequence. testI proves the inequality for these identical strings at every position.
* For H ≥ 1, t = rank (H−1), sq_upper verifies (2t+1)²+7 ≤ 8H. bound_of_count assumes an offset enumeration a with i ≤ count H (a i) for every i. It deduces H+i ≤ a i+t+1 when i>t. This hypothesis uses an infinite dense extension for local tests. It does not describe actual offsets past the end of the finite test domain.
* Assuming this tail inequality and H = floor(h/2), testII proves the required lower bound for index 2t+2+q−1, q ≥ 1. testIII_empty proves emptiness of the relevant interval when j+r=2t+1.
* small_prefix assumes Test III (SplitTest), positive s, 3m+1<h, and that the offsets up to ranks x and y on each side are at most m. It uses 2m+1 as the missing sum and concludes x+y+2 ≤ s. sq_lower derives 8m+16 ≤ (s+2)² assuming that conclusion and the charging inequality 2m ≤ xy+2(x+y).

No Lean theorem here identifies the local tests with Robust, establishes the full layout-to-offset correspondence, proves the charging inequality, or concludes the full order theorem. The square inequalities are purely integral.



## Stability supplement

[Stability.lean](Stability.lean) derives onset and finite-difference statements from abstract count assumptions. See [scope](Stability.md). It does not prove the geometric expansion.
