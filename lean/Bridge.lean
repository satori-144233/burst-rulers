import Suff
import Layout
import Support
namespace Burst
variable {P Q U V A : Marks} {L k h s : Nat}
def MatchBelow (P U : Marks) (h : Nat) := ∀ i, i<h → (P i ↔ U i)

theorem match_count (m : MatchBelow P U h) {n : Nat} (nh : n<h) :
    holes P 1 n = holes U 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [holes,ih (by omega)]
    by_cases p : P (1+n)
    · rw [if_pos p,if_pos ((m _ (by omega)).mp p)]
    · rw [if_neg p,if_neg (mt (m _ (by omega)).mpr p)]

theorem transfer (m : MatchBelow P U h) (n : MatchBelow Q V h)
    (o : Safe P Q h s) : Safe U V h s := by
  refine ⟨?_,?_,?_⟩
  · intro p q t u v pt qt ph qh cost
    rw [← match_count m (show p<h by omega),← match_count n (show q<h by omega)] at cost
    obtain ⟨i,j,a,b,c,d,e⟩ := o.1 p q t ((m _ (by omega)).mpr u)
      ((n _ (by omega)).mpr v) pt qt ph qh cost
    exact ⟨i,j,a,b,(m i (by omega)).mp c,(n j (by omega)).mp d,e⟩
  · intro r q hr qh v cost
    rw [← match_count n qh] at cost
    exact o.2.1 r q hr qh ((n _ qh).mpr v) cost
  · intro x v xv vh cost
    rw [← match_count m vh] at cost
    obtain ⟨j,u,w,b⟩ := o.2.2 x v xv vh cost
    exact ⟨j,u,w,(n j (by omega)).mp b⟩

theorem match_edge (ak : A k) :
    MatchBelow (edge A k) (face (strip A k h)) h := by
  intro i hi
  by_cases z : i=0
  · simp [z,edge,face,ak]
  simp [face,strip,edge,z,show i-1<h-1 by omega,show k+1+(i-1)=k+i by omega]

theorem bridge (ra : Ruler A L) (dn : Dense A L k) (_hh : 1≤h) (hk : h≤k)
    (e : L=3*k+h) (z : holes A 0 (L+1)+s=h) :
    Robust A L k ↔ rule h s (strip A k h) (strip (mirror A L) k h) := by
  have a : ∀ i, i≤k → A i := fun i hi => (dn i hi).1
  have b : ∀ i, i≤k → mirror A L i := fun i hi => ⟨by omega,(dn i hi).2⟩
  have m := match_edge (h:=h) (A:=A) (a k (by omega))
  have n := match_edge (h:=h) (A:=mirror A L) (b k (by omega))
  constructor
  · intro r
    have zm : holes (mirror A L) 0 (L+1)+s=h := by
      rw [holes_mirror A (by omega),show L+1-0-(L+1)=0 by omega]; exact z
    have v := necessary (mirror_ruler ra) (mirror_robust ra r) e hk zm b
      (by rw [mirror_twice ra]; exact a)
    rw [mirror_twice ra] at v
    exact ⟨transfer m n (necessary ra r e hk z a b),transfer n m v⟩
  · rintro ⟨u,v⟩
    exact sufficient ra e hk z a b
      (transfer (fun i hi => (m i hi).symm) (fun i hi => (n i hi).symm) u)
      (transfer (fun i hi => (n i hi).symm) (fun i hi => (m i hi).symm) v)
#print axioms bridge
end Burst

