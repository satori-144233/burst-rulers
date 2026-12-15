import Window
namespace Burst
noncomputable def rank (A : Marks) (i : Nat) := i - holes A 0 i
def SortedRobust (A : Marks) (L k : Nat) :=
  ∀ p q, 1≤p → p≤q → q≤rank A L → q-p≤k →
  ∀ d, 1≤d → d≤L → ∃ i j, A i ∧ A j ∧ (rank A i<p ∨ q≤rank A i) ∧
    (rank A j<p ∨ q≤rank A j) ∧ i+d=j

variable {A : Marks} {L k i j : Nat}
theorem rank_diff (A : Marks) (le : i≤j) :
    rank A j + holes A i (j-i) = rank A i + (j-i) := by
  have e := holes_add A 0 i (j-i)
  rw [Nat.zero_add,show i+(j-i)=j by omega] at e
  have := holes_le A 0 i
  have := holes_le A 0 j
  unfold rank
  omega

theorem rank_mono (A : Marks) (le : i≤j) : rank A i ≤ rank A j := by
  have := rank_diff A le
  have := holes_le A i (j-i)
  omega

theorem step_mark (a : A i) : rank A (i+1) = rank A i+1 := by
  have := holes_le A 0 i
  unfold rank
  rw [holes,Nat.zero_add,if_pos a]
  omega

theorem rank_lt (a : A i) : rank A i < rank A j ↔ i<j := by
  constructor
  · intro hi
    by_cases le : j≤i
    · have := rank_mono A le; omega
    omega
  · intro hi
    have := rank_mono A (show i+1≤j by omega)
    rw [step_mark a] at this
    omega

theorem rank_hit (A : Marks) (u : j≤rank A L) : ∃ i, i≤L ∧ rank A i=j := by
  induction L with
  | zero => exact ⟨0,by omega,by simp [rank,holes] at *; omega⟩
  | succ L ih =>
    by_cases e : j≤rank A L
    · obtain ⟨i,w,v⟩ := ih e
      exact ⟨i,by omega,v⟩
    have := rank_diff A (show L≤L+1 by omega)
    exact ⟨L+1,by omega,by omega⟩

theorem outside (a : A i) (p q : Nat) :
    (rank A i<rank A p ∨ rank A q≤rank A i) ↔ (i<p ∨ q≤i) := by
  have := rank_lt (j:=p) a
  have := rank_lt (j:=q) a
  omega

theorem sorted_iff (ra : Ruler A L) : SortedRobust A L k ↔ Robust A L k := by
  constructor
  · intro r a b ha ab bl fit d hd dl
    have one := step_mark (A:=A) (i:=0) ra.1
    change rank A 1 = rank A 0 + 1 at one
    have lo := rank_mono A ha
    have f := (fits_iff ab).mp fit
    have := rank_diff A ab
    obtain ⟨i,j,u,v,x,y,e⟩ := r _ _ (by omega : 1≤rank A a) (rank_mono A ab)
      (rank_mono A bl) (by omega) d hd dl
    exact ⟨i,j,u,v,(outside u a b).mp x,(outside v a b).mp y,e⟩
  · intro r p q hp pq ql cost d hd dl
    obtain ⟨a,al,ap⟩ := rank_hit A (Nat.le_trans pq ql)
    obtain ⟨b,bl,bq⟩ := rank_hit A ql
    have ha : 1≤a := by unfold rank at ap; omega
    by_cases ab : a≤b
    · have := rank_diff A ab
      obtain ⟨i,j,u,v,x,y,e⟩ := r a b ha ab bl ((fits_iff ab).mpr (by omega)) d hd dl
      subst p; subst q
      exact ⟨i,j,u,v,(outside u a b).mpr x,(outside v a b).mpr y,e⟩
    have := rank_mono A (show b≤a by omega)
    obtain ⟨i,j,u,v,_,_,e⟩ := r a a ha (by omega) al (fits_of_width (by omega)) d hd dl
    exact ⟨i,j,u,v,by omega,by omega,e⟩
#print axioms sorted_iff
end Burst

