import Counting
import Window

namespace Burst
open BurstCounting Classical

def strip (A : Marks) (k h : Nat) : Marks := fun i => i < h-1 ∧ ¬ A (k+1+i)
def mid (A : Marks) (k h : Nat) : Marks := fun i => i < k-h+1 ∧ ¬ A (k+h+i)
def Dense (A : Marks) (L k : Nat) := ∀ i, i ≤ k → A i ∧ A (L-i)

def assemble (L k h : Nat) (a b c : Marks) : Marks := fun i =>
  i ≤ L ∧ (k < i → i < k+h → ¬ a (i-(k+1))) ∧
  (k < L-i → L-i < k+h → ¬ b (L-i-(k+1))) ∧
  (k+h ≤ i → k+h ≤ L-i → ¬ c (i-(k+h)))

theorem strip_fits (A : Marks) (k h : Nat) : BurstCounting.Fits (h-1) (strip A k h) :=
  fun _ hi => hi.1
theorem mid_fits (A : Marks) (k h : Nat) : BurstCounting.Fits (k-h+1) (mid A k h) :=
  fun _ hi => hi.1

theorem slice_weight (A : Marks) (l n : Nat) (a : Marks)
    (eq : ∀ i, i < n → (a i ↔ ¬ A (l+i))) : weight n a = holes A l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight,holes,ih (fun i hi => eq _ (by omega))]
    by_cases hi : A (l+n) <;> simp [bit,eq n (by omega),hi]

variable {A a b c : Marks} {L k h : Nat}

theorem layout_total (hh : 1 ≤ h) (hk : h ≤ k) (e : L = 3*k+h) (dn : Dense A L k) :
    holes A 0 (L+1) = weight (h-1) (strip A k h) + weight (h-1) (strip (mirror A L) k h)
    + weight (k-h+1) (mid A k h) := by
  have strip_w : ∀ B, weight (h-1) (strip B k h) = holes B (k+1) (h-1) := by
    intro B
    exact slice_weight _ _ _ _ (by intro i hi; simp [strip,hi])
  have mid_w : weight (k-h+1) (mid A k h) = holes A (k+h) (k-h+1) :=
    slice_weight _ _ _ _ (by intro i hi; simp [mid,hi])
  rw [strip_w,strip_w,mid_w,holes_mirror A (by omega)]
  have lo := (holes_zero_iff A 0 (k+1)).mpr (fun i _ hi => (dn i (by omega)).1)
  have hi := (holes_zero_iff A (L-k) (k+1)).mpr (by
    intro i li ui
    have t := (dn (L-i) (by omega)).2
    rwa [show L-(L-i)=i by omega] at t)
  have e1 := holes_add A 0 (k+1) (h-1)
  have e2 := holes_add A 0 (k+h) (k-h+1)
  have e3 := holes_add A 0 (2*k+1) (h-1)
  have e4 := holes_add A 0 (L-k) (k+1)
  simp only [Nat.zero_add] at e1 e2 e3 e4
  rw [show k+1+(h-1)=k+h by omega] at e1
  rw [show k+h+(k-h+1)=2*k+1 by omega] at e2
  rw [show 2*k+1+(h-1)=L-k by omega] at e3
  rw [show L-k+(k+1)=L+1 by omega] at e4
  rw [show L+1-(k+1)-(h-1)=2*k+1 by omega]
  omega

theorem assemble_spec (hh : 1 ≤ h) (hk : h ≤ k) (e : L = 3*k+h)
    (ha : BurstCounting.Fits (h-1) a) (hb : BurstCounting.Fits (h-1) b)
    (hc : BurstCounting.Fits (k-h+1) c) :
    Ruler (assemble L k h a b c) L ∧ Dense (assemble L k h a b c) L k ∧
    strip (assemble L k h a b c) k h = a ∧
    strip (mirror (assemble L k h a b c) L) k h = b ∧
    mid (assemble L k h a b c) k h = c := by
  have dn : Dense (assemble L k h a b c) L k := by
    intro i hi
    constructor <;> unfold assemble <;>
      exact ⟨by omega, by intros; omega, by intros; omega, by intros; omega⟩
  refine ⟨⟨(dn 0 (by omega)).1, by simpa using (dn 0 (by omega)).2,fun _ hi => hi.1⟩,
    dn,?_,?_,?_⟩
  · funext i
    by_cases hi : i < h-1
    · simp [strip,assemble,hi,show k < k+1+i by omega,show k+1+i-(k+1)=i by omega,show k+1+i ≤ L by omega,show k+1+i < k+h by omega,
        show ¬ L-(k+1+i) < k+h by omega,show ¬ k+h ≤ k+1+i by omega]
    · simp [strip,hi,show ¬ a i from fun h => hi (ha i h)]
  · funext i
    by_cases hi : i < h-1
    · simp [strip,mirror,assemble,hi,show k < k+1+i by omega,show k+1+i-(k+1)=i by omega,show k+1+i ≤ L by omega,
        show L-(k+1+i) ≤ L by omega,show L-(L-(k+1+i))=k+1+i by omega,show k+1+i < k+h by omega,
        show ¬ L-(k+1+i) < k+h by omega,show ¬ k+h ≤ k+1+i by omega]
    · simp [strip,hi,show ¬ b i from fun h => hi (hb i h)]
  · funext i
    by_cases hi : i < k-h+1
    · simp [mid,assemble,hi,show k+h+i-(k+h)=i by omega,show k+h ≤ k+h+i by omega,show ¬k+h+i < k+h by omega,show k+h+i ≤ L by omega,show k+h ≤ L-(k+h+i) by omega,
        show ¬ L-(k+h+i) < k+h by omega]
    · simp [mid,hi,show ¬ c i from fun h => hi (hc i h)]

theorem assemble_inverse (hh : 1 ≤ h) (hk : h ≤ k) (e : L = 3*k+h)
    (ra : Ruler A L) (dn : Dense A L k) :
    assemble L k h (strip A k h) (strip (mirror A L) k h) (mid A k h) = A := by
  funext i
  apply propext
  constructor
  · rintro ⟨hi,l,r,m⟩
    by_cases li : i ≤ k
    · exact (dn i li).1
    by_cases ri : L-i ≤ k
    · have t := (dn (L-i) ri).2
      rwa [show L-(L-i)=i by omega] at t
    apply Classical.byContradiction
    intro no
    by_cases lx : i < k+h
    · apply l (by omega) lx
      exact ⟨by omega,by rwa [show k+1+(i-(k+1))=i by omega]⟩
    by_cases rx : L-i < k+h
    · apply r (by omega) rx
      refine ⟨by omega,?_⟩
      rw [show k+1+(L-i-(k+1))=L-i by omega]
      intro q
      apply no
      have t := q.2
      rwa [show L-(L-i)=i by omega] at t
    apply m (by omega) (by omega)
    exact ⟨by omega,by rwa [show k+h+(i-(k+h))=i by omega]⟩
  · intro ai
    have hi := ra.2.2 i ai
    refine ⟨hi,?_,?_,?_⟩
    · intro u _ t
      apply t.2
      rwa [show k+1+(i-(k+1))=i by omega]
    · intro u _ t
      apply t.2
      rw [show k+1+(L-i-(k+1))=L-i by omega]
      exact ⟨by omega,by rwa [show L-(L-i)=i by omega]⟩
    · intro u _ t
      apply t.2
      rwa [show k+h+(i-(k+h))=i by omega]

#print axioms layout_total
#print axioms assemble_spec
#print axioms assemble_inverse
end Burst

