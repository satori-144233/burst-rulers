# From surviving distances to stable counts

Fix h ≥ 1 and L = 3k+h. Work with ordered layouts, so distinct reflections count separately. The final [theorem](Sorted.lean) takes h and its positivity proof as inputs.

1. [Rank](Rank.lean) counts marks strictly before a coordinate. The half-open interval of ranks starts at rank 1 or later and ends at or before the right endpoint rank. [Window](Window.lean) reduces the interval model to the two surviving ends of a cut. [Lower](Lower.lean) bounds the holes by h.
2. [Local](Local.lean) defines Safe. Its three clauses cover central sums, outer spans and runs of holes. [Suff](Suff.lean) realizes short distances on the longer surviving side, then splits longer distances according to the spans. [Bridge](Bridge.lean) proves equivalence for the two reflected tests on the recorded masks. This coordinate proof avoids assuming correctness of an external rank-test program.
3. [Layout](Layout.lean) proves inverse laws for two boundary masks of length h−1 and a middle mask of length k−h+1. [Counting](Counting.lean) groups the last mask by its number d of holes. [Main](Main.lean) counts actual Robust layouts and derives rulerExpansion and existence of the full row.
4. [Support](Support.lean) uses the outer-span test with r=1 to bound h by twice the sum of the excess s and the hole count on either side. Together these inequalities give d ≤ min(h−s,s−(h mod 2)) for positive coefficients. Subtraction is truncated on naturals.
5. [Stability](Stability.lean) locates the first active row s and its first positive coefficient d. This row is optimal exactly when k ≥ max(h,h+d−1) within k ≥ h. The bound d ≤ ⌊h/2⌋ gives a uniform onset. Burst.geometric_capped in Main.lean records the vanishing higher differences. No real polynomial library is needed.

The expansion uses classical, noncomputable predicates. The proof does not certify the Python or C# implementations, the separate square-root argument, or the accuracy of the literature review.
