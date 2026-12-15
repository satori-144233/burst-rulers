# Stability supplement

## Scope

Fix h ≥ 1. N(k,s) counts ordered layouts of length 3k+h and size 3k+1+s. The Lean theorem assumes **Expansion**, the nonnegative integral binomial expansion for k ≥ h and 0 ≤ s ≤ h in the paper. It also assumes N(h,h)>0 where existence is required. Both are external hypotheses. Opt minimizes over offsets 0 through h. To identify this minimum with the unrestricted geometric one, use the 3k+1 lower bound and feasibility of the full ruler from the original project. No equality of a Lean count of actual rulers with the binomial expansion is asserted.

## Exact onset

Choose the lexicographically first (s,d) with 0 ≤ s ≤ h, 0 ≤ d ≤ h−s and positive coefficient. Such a pair exists by the full-ruler assumption. For every k ≥ h, s is optimal **if and only if** k ≥ max(h,h+d−1). Indeed a nonnegative binomial row is positive if and only if some nonzero term has index at most k−h+1. This gives the original uniform threshold 2h−1. Pascal's identity implies the forward difference drops the first coefficient, and the (h−s+1)-st difference vanishes. This is a finite-difference certificate in natural numbers. The additive identity is checked before subtraction to exclude truncation artifacts. No real polynomial library is invoked.

## Sharpening under Test II

For 2s<h, positivity supplies recorded hole counts x,y and offsets a,b of rank s. Since the two recorded prefixes and free region exhaust all holes, x+y+d+s=h. For s>0 at most x holes precede a on its own side, giving a≤s+x, and likewise b≤s+y. If s+x<h, the first s+x positions are recorded and already contain at least s marks. At equality s+x=h there are no free holes because d=0, so position h is marked as well. For s=0 use a=b=0. Test II at q=1 requires h≤2a and h≤2b. These facts form the explicit extra hypothesis TestIIWitness. Adding the two integer bounds gives d≤s−(h mod 2). For 2s≥h, d≤h−s already implies the same upper bound. Therefore d≤min(h−s,s−(h mod 2))≤floor(h/2). The Lean expression uses truncated natural subtraction. In the potentially problematic case s=0 and h odd the witness itself is impossible.

**Consequence.** Every row stabilizes in feasibility by max(h,h+floor(h/2)−1), and the optimal row stabilizes by max(h,h+s−1). Combined with the paper's excess upper bound this gives an h+O(√h) sufficient threshold for the optimum. The Lean code checks the support, exact and accelerated onset, and row-wise stabilization conditional on the stated inputs. The asymptotic combination and the passage from geometric layouts to the two input hypotheses are informal.



