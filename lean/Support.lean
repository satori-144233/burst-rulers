import Local
import Counting

namespace Burst
open BurstCounting

def face (a : Marks) : Marks := fun i => i = 0 ∨ ¬ a (i-1)
def rule (h : Nat) : BurstCounting.Rule := fun s a b =>
  Safe (face a) (face b) h s ∧ Safe (face b) (face a) h s

theorem holes_face (a : Marks) (n : Nat) :
    holes (face a) 1 n = weight n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [holes,ih,weight]
    have e : face a (1+n) ↔ ¬ a n := by
      simp only [face,show 1+n-1=n by omega,show (1+n=0)=False by simp;omega,false_or]
    by_cases z : a n <;> simp [bit,e,z]

private theorem exists_mark (Q : Marks) (q0 : Q 0) (s n : Nat)
    (ineq : s + holes Q 1 n ≤ n) :
    ∃ q, q ≤ n ∧ Q q ∧ s + holes Q 1 q ≤ q := by
  induction n with
  | zero => exact ⟨0,by omega,q0,ineq⟩
  | succ n ih =>
    by_cases z : Q (n+1)
    · exact ⟨n+1,by omega,z,ineq⟩
    rw [holes,Nat.add_comm 1 n,if_neg z] at ineq
    obtain ⟨q,le,m,e⟩ := ih (by omega)
    exact ⟨q,by omega,m,e⟩

theorem side_bound {P a : Marks} {h s : Nat} (ok : Safe P (face a) h s) :
    h ≤ 2*(s+weight (h-1) a) := by
  apply Classical.byContradiction
  intro small
  let n := s+weight (h-1) a
  have nh : n < h := by dsimp [n]; omega
  have le : holes (face a) 1 n ≤ holes (face a) 1 (h-1) :=
    holes_mono _ (by omega) (by omega)
  rw [holes_face a (h-1)] at le
  obtain ⟨q,lq,m,e⟩ := exists_mark (face a) (Or.inl rfl) s n (Nat.add_le_add_left le s)
  have := ok.2.1 1 q (by omega) (by omega) m (by omega)
  dsimp [n] at lq
  omega

theorem witness (h : Nat) : Stabilization.TestIIWitness h (BurstCounting.coeff h (rule h)) := by
  intro s d lt _ p
  obtain ⟨a,b,_,_,ok,eq⟩ := (coeff_pos _ _ _ _).mp p
  exact ⟨weight (h-1) a,weight (h-1) b,s+weight (h-1) a,s+weight (h-1) b,
    by omega,by omega,by omega,side_bound ok.2,side_bound ok.1⟩

#print axioms witness
end Burst
