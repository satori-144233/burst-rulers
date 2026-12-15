import Main
import Rank
namespace Burst
open BurstCounting Stabilization

def SortedMinimum (L k n : Nat) :=
  First (fun m => ∃ A, Ruler A L ∧ SortedRobust A L k ∧ rank A (L+1)=m) n

theorem sorted_minimum (L k n : Nat) : SortedMinimum L k n ↔ MinimumSize L k n := by
  have eq : (fun m => ∃ A, Ruler A L ∧ SortedRobust A L k ∧ rank A (L+1)=m) =
      (fun m => ∃ A, Ruler A L ∧ Robust A L k ∧ L+1-holes A 0 (L+1)=m) := by
    funext m
    apply propext
    constructor
    · rintro ⟨A,ra,r,v⟩
      exact ⟨A,ra,(sorted_iff ra).mp r,v⟩
    · rintro ⟨A,ra,r,v⟩
      exact ⟨A,ra,(sorted_iff ra).mpr r,v⟩
  unfold SortedMinimum MinimumSize
  rw [eq]

theorem burst_stability (h : Nat) (hh : 1≤h) :
    ∃ s d, s≤h ∧ d ≤ min (h-s) (s-h%2) ∧
    (∀ k, h≤k → (SortedMinimum (3*k+h) k (3*k+1+s) ↔ max h (h+d-1) ≤ k)) ∧
    (∀ k, max h (h+h/2-1) ≤ k → SortedMinimum (3*k+h) k (3*k+1+s)) ∧
    (∀ k t, h≤k → t≤h → rulerCount h k t =
      sumRow (coeff h (rule h) t) (min (h-t) (t-h%2)) (k-h+1)) := by
  obtain ⟨s,d,l,b,e,u⟩ := geometric_onset hh
  exact ⟨s,d,l.1.1.1,b,fun k hk => (sorted_minimum _ _ _).trans (e k hk),
    fun k hk => (sorted_minimum _ _ _).mpr (u k hk),fun _ _ hk ht => row_capped hh hk ht⟩
#print axioms burst_stability
end Burst
