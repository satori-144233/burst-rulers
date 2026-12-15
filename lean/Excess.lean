-- No imports beyond the standard prelude.
namespace Excess

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n + 1

-- In the prefix preceding H, keep exactly the successive triangular positions.
def rank : Nat → Nat
  | 0 => 0
  | v+1 => if v+1 = tri (rank v + 1) then rank v + 1 else rank v

theorem bracket (v : Nat) : tri (rank v) ≤ v ∧ v < tri (rank v + 1) := by
  induction v with
  | zero => decide
  | succ v ih =>
    rw [rank]
    split
    · constructor
      · omega
      · rw [tri]; omega
    · omega

def present (H v : Nat) : Prop := H ≤ v+1 ∨ v+1 = tri (rank v + 1)

def count (H : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => if H ≤ v+1 ∨ v+1 = tri (rank v + 1) then count H v + 1 else count H v

def run (H : Nat) : Nat → Nat
  | 0 => 0
  | v+1 => if H ≤ v+1 ∨ v+1 = tri (rank v + 1) then 0 else run H v + 1

theorem prefix_inv (H v : Nat) (h : v < H) :
    count H v = rank v ∧ run H v + tri (rank v) = v := by
  induction v with
  | zero => exact ⟨rfl,rfl⟩
  | succ v ih =>
    have p := ih (by omega)
    rw [count,run,rank]
    by_cases e : v+1 = tri (rank v + 1)
    · rw [if_pos (Or.inr e), if_pos (Or.inr e), if_pos e]
      omega
    · have n : ¬(H ≤ v+1 ∨ v+1 = tri (rank v + 1)) := by omega
      rw [if_neg n,if_neg n,if_neg e]
      omega

-- Both sides use the same string, so the opposite count is count H v.
theorem testI (H v : Nat) : run H v ≤ count H v := by
  by_cases h : v < H
  · have p := prefix_inv H v h
    have q := (bracket v).2
    rw [tri] at q
    omega
  cases v with
  | zero => exact Nat.le_refl 0
  | succ v =>
    rw [run, if_pos (Or.inl (Nat.le_of_not_gt h))]
    omega

theorem twice (n : Nat) : 2 * tri n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, Nat.mul_add, ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
    omega

theorem sq_upper {H : Nat} (h : 1 ≤ H) :
    let t := rank (H-1)
    (2*t+1)*(2*t+1)+7 ≤ 8*H := by
  dsimp
  have p := (bracket (H-1)).1
  have e := twice (rank (H-1))
  generalize rank (H-1) = t at *
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_left_comm t 2] at *
  omega

-- Only the offsets in the dense tail are needed for tests II and III.
def tailBound (H t : Nat) (a : Nat → Nat) : Prop :=
  ∀ i, t < i → H+i ≤ a i + t+1

theorem testII {h t q : Nat} {a : Nat → Nat}
    (bound : tailBound (h/2) t a) (hq : 1 ≤ q) :
    h+q-1 ≤ 2 * a (2*t+2+q-1) := by
  have := bound (2*t+2+q-1) (by omega)
  omega

theorem testIII_empty {h t j r : Nat} {a b : Nat → Nat}
    (ha : tailBound (h/2) t a) (hb : tailBound (h/2) t b)
    (splitIndex : j+r = 2*t+1) :
    h - max (a j) (b r) - 1 < max (a j) (b r) + 1 := by
  by_cases z : t < j
  · have := ha j z
    omega
  · have := hb r (by omega)
    omega

def SplitTest (h s : Nat) (a b : Nat → Nat) : Prop :=
  ∀ j r, j+r+1=s → ∀ n, max (a j) (b r) < n →
    n + max (a j) (b r) + 1 ≤ h →
    ∃ u v, u ≤ j ∧ v ≤ r ∧ a u + b v = n

theorem small_prefix {h m s x y : Nat} {a b : Nat → Nat}
    (p : 3*m+1 < h) (pos : 1 ≤ s) (st : SplitTest h s a b)
    (left : ∀ i, i ≤ x → a i ≤ m) (right : ∀ i, i ≤ y → b i ≤ m) :
    x+y+2 ≤ s := by
  by_cases q : x+y+2 ≤ s
  · exact q
  let j := min x (s-1)
  let r := s-1-j
  have lj := left j (by omega)
  have rr := right r (by omega)
  obtain ⟨u,v,hu,hv,e⟩ := st j r (by omega) (2*m+1) (by omega) (by omega)
  have := left u (by omega)
  have := right v (by omega)
  omega

#print axioms bracket
#print axioms testI
#print axioms sq_upper
#print axioms testII
#print axioms testIII_empty
#print axioms small_prefix
end Excess
namespace Excess

theorem tail_count (H v : Nat) (pos : 1 ≤ H) :
    count H v ≤ rank (H-1) + (v-(H-1)) := by
  have grow : ∀ n, count H (H-1+n) = rank (H-1) + n := by
    intro n
    induction n with
    | zero => exact (prefix_inv H (H-1) (by omega)).1
    | succ n ih =>
      rw [← Nat.add_assoc, count, if_pos (Or.inl (show H ≤ H-1+n+1 by omega)), ih]; rfl
  by_cases large : H-1 ≤ v
  · have eq := grow (v-(H-1))
    rw [show H-1+(v-(H-1))=v by omega] at eq
    exact Nat.le_of_eq eq
  have mono : ∀ n, count H v ≤ count H (v+n) := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [← Nat.add_assoc, count]
      split <;> omega
  have m := mono (H-1-v)
  rw [show v+(H-1-v)=H-1 by omega, (prefix_inv H (H-1) (by omega)).1] at m
  omega

-- Offset i has at least i kept positions through its own coordinate.
-- The hypothesis is allowed to be restricted to i ≤ h−1 in actual use
-- by extending the finite string with all positions marked.
theorem bound_of_count {H : Nat} (pos : 1 ≤ H) {a : Nat → Nat}
    (enum : ∀ i, i ≤ count H (a i)) :
    tailBound H (rank (H-1)) a := by
  intro i hi
  have := enum i
  have := tail_count H (a i) pos
  omega

theorem sq_lower {m x y s : Nat}
    (charge : 2*m ≤ x*y + 2*(x+y)) (short : x+y+2 ≤ s) :
    8*m+16 ≤ (s+2)*(s+2) := by
  have am : ∀ a b : Nat, a ≤ b → 2*(a*b) ≤ a*a+b*b := by
    intro a b le

    have v := Nat.mul_le_mul_right (b-a) le
    have h1 := Nat.mul_add a a (b-a)
    have h2 := Nat.mul_add b a (b-a)
    rw [show a+(b-a)=b by omega] at h1 h2
    rw [Nat.mul_comm b a] at h2

    omega
  have p : 2*(x*y) ≤ x*x+y*y := by
    by_cases h : x ≤ y
    · exact am x y h
    · rw [Nat.mul_comm x y,Nat.add_comm (x*x)]
      exact am y x (by omega)
  have b : x+y+4 ≤ s+2 := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul b b)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm y x, Nat.mul_comm x 4,Nat.mul_comm y 4]
  omega

#print axioms bound_of_count
#print axioms sq_lower
end Excess
