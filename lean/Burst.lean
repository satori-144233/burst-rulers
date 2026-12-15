-- Lean 4.8.0, standard prelude only.
namespace Burst

abbrev Marks := Nat → Prop

def Ruler (A : Marks) (L : Nat) : Prop :=
  A 0 ∧ A L ∧ ∀ x, A x → x ≤ L

-- A half-open coordinate interval selects precisely a consecutive run in
-- the sorted marks. Count *marks*, via absence of a chain of length k+1.
def Fits (A : Marks) (a b k : Nat) : Prop :=
  ∀ f : Nat → Nat,
    (∀ i, i ≤ k → A (f i) ∧ a ≤ f i ∧ f i < b) →
    (∀ i, i < k → f i < f (i+1)) → False

def Robust (A : Marks) (L k : Nat) : Prop :=
  ∀ a b, 1 ≤ a → a ≤ b → b ≤ L → Fits A a b k →
  ∀ d, 1 ≤ d → d ≤ L →
  ∃ x y, A x ∧ A y ∧ (x < a ∨ b ≤ x) ∧ (y < a ∨ b ≤ y) ∧ x+d = y

def Full (L : Nat) : Marks := fun x => x ≤ L

theorem fits_of_width {A : Marks} {a b k : Nat} (h : b ≤ a+k) :
    Fits A a b k := by
  intro f hf hs
  have step : ∀ i, i ≤ k → a+i ≤ f i := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact (hf 0 hi).2.1
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := hs i (by omega)
      omega
  have lo := step k (by omega)
  have hi := (hf k (by omega)).2.2
  omega

theorem mono {A B : Marks} {L k : Nat} (sub : ∀ x, A x → B x)
    (r : Robust A L k) : Robust B L k := by
  intro a b ha hab hb hf d hd hl
  have thin : Fits A a b k := by
    intro f hp hs
    apply hf f _ hs
    intro i hi
    exact ⟨sub _ (hp i hi).1, (hp i hi).2⟩
  obtain ⟨x,y,hx,hy,u,v,e⟩ := r a b ha hab hb thin d hd hl
  exact ⟨x,y,sub x hx,sub y hy,u,v,e⟩

theorem full_of_threshold {L k : Nat} (t : 3*k ≤ L) :
    Robust (Full L) L k := by
  intro a b ha _hab hb hf d hd hl
  have width : b ≤ a+k := by
    by_cases h : b ≤ a+k
    · exact h
    · exfalso
      apply hf (fun i => a+i)
      · intro i hi
        change a+i ≤ L ∧ a ≤ a+i ∧ a+i < b
        omega
      · intro i _hi
        change a+i < a+(i+1)
        omega
  unfold Full
  by_cases h : d < a
  · exact ⟨0,d,by omega,by omega,by omega,by omega,by omega⟩
  by_cases g : b+d ≤ L
  · exact ⟨L-d,L,by omega,by omega,by omega,by omega,by omega⟩
  by_cases e : b ≤ d
  · exact ⟨0,d,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨b-d,b,by omega,by omega,by omega,by omega,by omega⟩

theorem threshold {A : Marks} {L k : Nat} (l : 2 ≤ L)
    (ra : Ruler A L) (r : Robust A L k) : 3*k ≤ L := by
  by_cases h : 3*k ≤ L
  · exact h
  let q := (L+2)/3
  obtain ⟨x,y,_hx,hy,u,v,e⟩ :=
    r q (min L (q+k)) (by omega) (by omega) (by omega)
      (fits_of_width (by omega)) q (by omega) (by omega)
  have := ra.2.2 y hy
  omega

theorem feasibility {L k : Nat} (l : 2 ≤ L) :
    (∃ A, Ruler A L ∧ Robust A L k) ↔ 3*k ≤ L := by
  constructor
  · intro h
    obtain ⟨A,ra,r⟩ := h
    exact threshold l ra r
  · intro h
    exact ⟨Full L, ⟨Nat.zero_le _, Nat.le_refl _, fun _ hx => hx⟩, full_of_threshold h⟩

theorem forced {A : Marks} {L k : Nat} (l : 2 ≤ L)
    (ra : Ruler A L) (r : Robust A L k)
    (j : Nat) (hj : 1 ≤ j) (hk : j ≤ k) : A j ∧ A (L-j) := by
  have t := threshold l ra r
  constructor
  · obtain ⟨x,y,hx,hy,_u,v,e⟩ :=
      r (L-j) L (by omega) (by omega) (by omega) (fits_of_width (by omega))
        (L-j) (by omega) (by omega)
    have bound := ra.2.2 y hy
    have eq : x = j := by omega
    exact eq ▸ hx
  · obtain ⟨x,y,_hx,hy,u,v,e⟩ :=
      r 1 (j+1) (by omega) (by omega) (by omega) (fits_of_width (by omega))
        (L-j) (by omega) (by omega)
    have bound := ra.2.2 y hy
    have eq : y = L-j := by omega
    exact eq ▸ hy

#print axioms mono
#print axioms feasibility
#print axioms forced
end Burst

namespace Burst

-- If just one position in a (k+1)-position window is missing, the
-- residue of that entire window can be erased by a legal burst.
theorem hole_fits {A : Marks} {a k z : Nat}
    (left : a ≤ z) (right : z ≤ a+k) (hole : ¬ A z) :
    Fits A a (a+k+1) k := by
  intro f hf hs
  have step : ∀ i n, i+n ≤ k → f i + n ≤ f (i+n) := by
    intro i n
    induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih =>
      intro h
      have t := ih (by omega)
      have v := hs (i+n) (by omega)
      exact Nat.le_trans (Nat.succ_le_succ t) v
  let j := z-a
  have t := step 0 j (by omega)
  have v := step j (k-j) (by omega)
  rw [Nat.zero_add] at t
  rw [show j+(k-j)=k by omega] at v
  have lo := (hf 0 (by omega)).2.1
  have hi := (hf k (by omega)).2.2
  have eq : f j = z := by omega
  exact hole (eq ▸ (hf j (by omega)).1)

theorem critical {A : Marks} {L k : Nat} (l : 2 ≤ L) (h : L ≤ 3*k+2)
    (ra : Ruler A L) (r : Robust A L k) : ∀ z, z ≤ L → A z := by
  intro z hz
  by_cases h0 : z = 0
  · rw [h0]; exact ra.1
  by_cases hL : z = L
  · rw [hL]; exact ra.2.1
  by_cases hl : z ≤ k
  · exact (forced l ra r z (by omega) hl).1
  by_cases hr : L-z ≤ k
  · have u := (forced l ra r (L-z) (by omega) hr).2
    rw [show L-(L-z)=z by omega] at u
    exact u
  by_cases hzA : A z
  · exact hzA
  have hf : Fits A (k+1) (k+1+k+1) k := hole_fits (by omega) (by omega) hzA
  obtain ⟨x,y,_hx,hy,u,v,e⟩ :=
    r (k+1) (k+1+k+1) (by omega) (by omega) (by omega) hf
      (k+1) (by omega) (by omega)
  have bound := ra.2.2 y hy
  omega

#print axioms full_of_threshold
#print axioms threshold
#print axioms hole_fits
#print axioms critical
end Burst

namespace Burst
-- A strictly increasing list of n marks witnesses the cardinality lower bound.
def AtLeast (A : Marks) (n : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < n → A (f i)) ∧
    ∀ i, i+1 < n → f i < f (i+1)

theorem central {A : Marks} {L k : Nat} (pk : 1 ≤ k) (l : 2 ≤ L)
    (ra : Ruler A L) (r : Robust A L k) :
    ∃ f : Nat → Nat, (∀ i, i ≤ k → A (f i) ∧ k ≤ f i ∧ f i < L-k+1) ∧
      ∀ i, i < k → f i < f (i+1) := by
  apply Classical.byContradiction
  intro h
  have t := threshold l ra r
  have hf : Fits A k (L-k+1) k := fun f hp hs => h ⟨f,hp,hs⟩
  obtain ⟨x,y,_hx,hy,u,v,e⟩ :=
    r k (L-k+1) pk (by omega) (by omega) hf k pk (by omega)
  have bound := ra.2.2 y hy
  omega

theorem cardinal_lower {A : Marks} {L k : Nat} (pk : 1 ≤ k) (l : 2 ≤ L)
    (ra : Ruler A L) (r : Robust A L k) : AtLeast A (3*k+1) := by
  obtain ⟨f,hf,hs⟩ := central pk l ra r
  have t := threshold l ra r
  let g := fun i => if i < k then i else if i ≤ 2*k then f (i-k) else L-3*k+i
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    dsimp [g]
    split
    · by_cases e : i = 0
      · exact e.symm ▸ ra.1
      · exact (forced l ra r i (by omega) (by omega)).1
    · split
      · exact (hf (i-k) (by omega)).1
      · by_cases e : i = 3*k
        · rw [show L-3*k+i=L by omega]
          exact ra.2.1
        · have right := (forced l ra r (3*k-i) (by omega) (by omega)).2
          rw [show L-3*k+i=L-(3*k-i) by omega]
          exact right
  · intro i hi
    dsimp [g]
    by_cases a : i < k
    · rw [if_pos a]
      by_cases b : i+1 < k
      · rw [if_pos b]; omega
      · rw [if_neg b, if_pos (show i+1 ≤ 2*k by omega)]
        have := (hf (i+1-k) (by omega)).2.1
        omega
    rw [if_neg a, if_neg (show ¬i+1 < k by omega)]
    by_cases b : i < 2*k
    · rw [if_pos (show i ≤ 2*k by omega), if_pos (show i+1 ≤ 2*k by omega)]
      rw [show i+1-k=i-k+1 by omega]
      exact hs (i-k) (by omega)
    rw [if_neg (show ¬i+1 ≤ 2*k by omega)]
    split
    · have := (hf (i-k) (by omega)).2.2
      omega
    · omega

#print axioms central
#print axioms cardinal_lower
end Burst
