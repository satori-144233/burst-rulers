# Exact enumeration of rulers surviving a single burst

Reference environment: PowerShell 7.7 (Add-Type with optimization), Python 3.13 standard library, Windows x64. No SDK, external solver or downloaded code was used. Run the following in this directory in a fresh PowerShell 7 session. The first call alone rechecks all published layouts and repeats the smallest brute-force searches. The second reproduces the complete database, rewriting generated CSVs.

```powershell
python verify.py
./rebuild.ps1
```

Single case examples in a fresh process:

```powershell
./run.ps1 -K 2 -Start 50 -End 50
./audit.ps1 -K 2 -L 50
```

Use parameter values in the supplied table. Bit shifts require L at most 62 and k positive with L ≥ 3k. Work grows exponentially. The runs used a single search thread. No randomness or timeout enters the reported results. Each primary run file is flushed after each size. An interrupted file with no positive final count is incomplete. Rerun that case from the initial size before auditing. One may resume a batch by skipping completed individual lengths.

## Results

357 feasible instances. L runs from 3k through 40, 50 and 43 for k = 1, 2, 3 respectively, then through max(38, 3k+16) for k = 4 to 15, then through 60 for k = 16. The adjacent directory data contains optima.csv (all results, one witness per optimum, row counts including reflections as distinct when distinct, visit totals and per-file hashes), counts.csv and offset.csv (columns index L−3k), audit.csv (independent replay of optimal and preceding counts) and verification.txt. The certificates directory contains a search summary and upper certificate for each case. A hash refers to the bytes of the CSV including its original line endings. These files are replayable computational evidence. They do not include a formal unsatisfiability proof. Count distinct subsets, without counting reflections of symmetric subsets twice.

## Principles shared by both enumerators

It suffices to try exactly k deletions if the ruler has at least k interior marks. Extend a shorter window to k, and note that every distance surviving extra deletions also survives fewer. A feasible ruler has more than k interior marks, since deleting the entire interior leaves only distance L. For 1 ≤ j ≤ k, deleting all available marks from positions 1 through j forces distance L−j to use 0 and L−j. Reflect this argument to force 1 through k as well. Therefore at least 2k+2 marks are required. Adding marks preserves the rule because the old marks removed by a new window are themselves a possibly empty run of at most k old entries. Thus ruling out the preceding size suffices.

Both searches decide positions p and L−p from outside in. After deciding positions through p at both ends, each pair for distance L−p has endpoints already decided. In increasing order the left-side and right-side chosen ranks are fixed when total size is specified. No unassigned position changes those ranks.

## Primary search (Search.cs)

Visit each size in ascending order. Use a 64-bit mask for each set of coordinates. Use a separate mask per mark rank encoding starts of windows that delete this mark. For any distance d, each representing pair fails on the union of the endpoint masks. Intersect across all pairs. A zero intersection certifies that the distance is safe against all windows. Check high distances as they become fixed, and all remaining ones when the quota is filled. Before the first asymmetric pair of coordinate decisions only the left-only branch is kept instead of both left-only and right-only choices. Once symmetry is broken, every solution contributes two layouts. A single central position never breaks symmetry.

Every d smaller than L must have at least two representations, as a unique pair has a deletable endpoint. When adding x, the old marks smaller than x generate distinct differences, and the larger marks generate distinct differences too. Union and intersection update the sets of differences represented at least once and at least twice. Distance L occurs exactly once. Thus 2L−1 minus the sizes of these two sets is a lower bound on the number of additional pairs required. Prune only if insufficient new pairs can be generated. Leaves in the log count assignments reaching the final distance checks, after earlier pruning.

## Second search (Audit.cs)

Use an independently written four-choice recursion, no reflection reduction, no global pair-budget test. For each fixed high distance reject zero or one representation. On each side separately inspect the extremal ranks of all endpoints of its representations. If no endpoint on that side is protected and the endpoint ranks fit in one window, this distance can be destroyed. Applying that test to only some prefixes is safe. When the undecided zone must be all full or all empty, directly delete each k-entry window in turn, then build the surviving difference set by shifts. The count at size M−1 must vanish and the count at M must agree with the primary program. The two implementations share the forced-mark argument and outside-in enumeration idea. They are not external replications.

## Third check (verify.py)

Every upper witness is checked by enumerating actual surviving pairs in Python. For all 35 feasible cases with L ≤ 15 enumerate every interior subset of every relevant size up to M, starting with k interior marks and using neither the forced fringes nor branch pruning. This tests both minima and multiplicities.

## Scope

For each k from 1 to 16, observed M(3k+h,k)−3k for h = 0 to 12 is 1,2,3,3,4,4,4,5,5,5,6,6,6. For 1 ≤ k ≤ 15 offsets at h = 13 to 16 are all 7. Blank cells are untested. The computational table alone makes no universal claim. At k=2,L=50 the optimum is 19 with 182 layouts. At k=3,L=40 the optimum is 20 with 45,670 layouts. At k=4,L=35 the optimum is 21 with 4,644 layouts.

Optional profile comparison: python compare_profiles.py reads the separately generated theory/stable.csv. It reproduces the profile prediction by evaluating its binomial coefficients. All 147 overlapping rows with 1 ≤ h ≤ 16 and k ≥ h−1 agree in both size and count. The direct searches do not take profile predictions as inputs.
