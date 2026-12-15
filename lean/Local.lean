import Window
namespace Burst
set_option maxHeartbeats 2000000
def edge (A : Marks) (k : Nat) : Marks := fun i => A (k+i)

def Safe (P Q : Marks) (h s : Nat) : Prop :=
  (∀ p q t, P p → Q q → p<t → q<t → p+t<h → q+t<h →
    s + holes P 1 p + holes Q 1 q ≤ p+q+1 →
    ∃ i j, i≤p ∧ j≤q ∧ P i ∧ Q j ∧ i+j=t) ∧
  (∀ r q, 1≤r → q<h → Q q → r+s+holes Q 1 q ≤ q+1 → h+r ≤ 2*q+1) ∧
  (∀ x v, x<v → v<h → v ≤ x+holes P 1 v →
    ∃ j, v-x≤j ∧ j≤v ∧ Q j)

variable {A B : Marks} {L k h s x y d : Nat}
theorem holes_all (A : Marks) (l n : Nat) (e : ∀ i, l≤i → i<l+n → ¬A i) :
    holes A l n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [holes,if_neg (e _ (by omega) (by omega)),ih (fun i u v => e i u (by omega))]

theorem edge_count (A : Marks) (k n : Nat) :
    holes (edge A k) 1 n = holes A (k+1) n := by
  induction n with
  | zero => rfl
  | succ n ih => 
                 conv => rhs; rw [holes]
                 rw [holes,ih]; unfold edge; rw [Nat.add_assoc k 1 n]

theorem trim (a : ∀ i, i≤k → A i) (n : Nat) :
    holes A 0 (k+n+1) = holes (edge A k) 1 n := by
  rw [show k+n+1=k+1+n by omega, holes_add,edge_count,
    (holes_zero_iff _ _ _).mpr (fun i _ hi => a i (by omega)),Nat.zero_add,Nat.zero_add]

def Legal (A B : Marks) (k s x y : Nat) :=
  2*k+s+holes A 0 (x+1)+holes B 0 (y+1) ≤ x+y+1

theorem legal_iff (e : L=3*k+h) (z : holes A 0 (L+1)+s=h) (xy : x+y<L) :
    L-y-(x+1) ≤ k+holes A (x+1) (L-y-(x+1)) ↔ Legal A (mirror A L) k s x y := by
  unfold Legal
  rw [holes_mirror A (by omega),show L+1-0-(y+1)=L-y by omega]
  have a := holes_add A 0 (L-y) (y+1)
  have b := holes_add A 0 (x+1) (L-y-(x+1))
  rw [show L-y+(y+1)=L+1 by omega,Nat.zero_add] at a
  rw [show x+1+(L-y-(x+1))=L-y by omega,Nat.zero_add] at b
  omega

def Cross (A B : Marks) (x y w : Nat) :=
  ∃ i j, i≤x ∧ j≤y ∧ A i ∧ B j ∧ i+j=w

theorem long_cross (ra : Ruler A L) (rob : Robust A L k)
    (xy : x+y<L) (fit : L-y-(x+1) ≤ k+holes A (x+1) (L-y-(x+1)))
    (dx : x<d) (dy : y<d) (dl : d≤L) :
    Cross A (mirror A L) x y (L-d) := by
  obtain ⟨i,j,u,v,a,b,c⟩ := rob (x+1) (L-y) (by omega) (by omega) (by omega)
    ((fits_iff (by omega)).mpr fit) d (by omega) dl
  have := ra.2.2 j v
  refine ⟨i,L-j,by omega,by omega,u,⟨by omega,?_⟩,by omega⟩
  rwa [show L-(L-j)=j by omega]

theorem necessary (ra : Ruler A L) (rob : Robust A L k)
    (e : L=3*k+h) (hk : h≤k) (z : holes A 0 (L+1)+s=h)
    (a : ∀ i, i≤k → A i) (b : ∀ i, i≤k → mirror A L i) :
    Safe (edge A k) (edge (mirror A L) k) h s := by
  refine ⟨?_,?_,?_⟩
  · intro p q t _ _ pt qt ph qh cost
    have fit := (legal_iff (x:=k+p) (y:=k+q) e z (by omega)).mpr
      (by unfold Legal; rw [trim (A:=A) a,trim (A:=mirror A L) b]; omega)
    obtain ⟨i,j,u,v,ai,bj,ij⟩ := long_cross (d:=k+h-t) ra rob (by omega) fit
      (by omega) (by omega) (by omega)
    refine ⟨i-k,j-k,by omega,by omega,?_,?_,by omega⟩
    · unfold edge; rwa [show k+(i-k)=i by omega]
    · unfold edge; rwa [show k+(j-k)=j by omega]
  · intro r q hr qh _ cost
    by_cases c : h+r≤2*q+1
    · exact c
    have fit := (legal_iff (x:=k-r) (y:=k+q) e z (by omega)).mpr (by
      unfold Legal
      rw [trim (A:=mirror A L) b,(holes_zero_iff A 0 (k-r+1)).mpr (fun i _ hi => a i (by omega))]
      omega)
    obtain ⟨i,j,u,v,_,_,ij⟩ := long_cross (d:=k+q+1) ra rob (by omega) fit
      (by omega) (by omega) (by omega)
    omega
  · intro u v uv vh cost
    rw [edge_count] at cost
    have m := holes_mono A (l:=u+1) (n:=k+v-u) (i:=k+1) (m:=v) (by omega) (by omega)
    obtain ⟨i,j,_ai,aj,p,q,ij⟩ := rob (u+1) (k+v+1) (by omega) (by omega)
      (by omega) ((fits_iff (by omega)).mpr (by rw [show k+v+1-(u+1)=k+v-u by omega]; omega))
      (L-(k+v)) (by omega) (by omega)
    have := ra.2.2 j aj
    refine ⟨v-i,by omega,by omega,by unfold edge mirror; exact ⟨by omega,by rwa [show L-(k+(v-i))=j by omega]⟩⟩



