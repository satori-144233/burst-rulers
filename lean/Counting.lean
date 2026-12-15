import Stability
namespace BurstCounting
open Stabilization
open Classical
noncomputable section
abbrev Mask := Nat → Prop
abbrev Rule := Nat → Mask → Mask → Prop
def Fits (n : Nat) (a : Mask) : Prop := ∀ i, a i → i < n
def blank : Mask := fun _ => False
def put (b : Prop) (a : Mask) : Mask
  | 0 => b
  | i+1 => a i
def tail (a : Mask) : Mask := fun i => a (i+1)
def bit (p : Prop) : Nat := if p then 1 else 0

def weight : Nat → Mask → Nat
  | 0, _ => 0
  | n+1, a => weight n a + bit (a n)

theorem weight_put (n : Nat) (p : Prop) (a : Mask) :
    weight (n+1) (put p a) = weight n a + bit p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight,ih,weight,show put p a (n+1) = a n by rfl]
    omega

-- Every sum uses precisely one decision at each coordinate.
def total : Nat → (Mask → Nat) → Nat
  | 0, f => f blank
  | n+1, f => total n (fun a => f (put False a)) +
                total n (fun a => f (put True a))

theorem fits_put (n : Nat) (p : Prop) (a : Mask) :
    Fits (n+1) (put p a) ↔ Fits n a := by
  constructor
  · intro h i hi
    exact Nat.lt_of_succ_lt_succ (h (i+1) hi)
  · intro h i hi
    cases i with
    | zero => omega
    | succ i => exact Nat.succ_lt_succ (h i hi)

theorem split_mask (n : Nat) (a : Mask) (h : Fits (n+1) a) :
    Fits n (tail a) ∧ (a = put False (tail a) ∨ a = put True (tail a)) := by
  refine ⟨fun i hi => Nat.lt_of_succ_lt_succ (h (i+1) hi),?_⟩
  by_cases hp : a 0
  · right; funext i; cases i <;> simp [put,tail,hp]
  · left; funext i; cases i <;> simp [put,tail,hp]

theorem blank_unique (a : Mask) (h : Fits 0 a) : a = blank := by
  funext i
  exact propext ⟨fun p => Nat.not_lt_zero _ (h i p),False.elim⟩

theorem total_pos (n : Nat) (f : Mask → Nat) :
    0 < total n f ↔ ∃ a, Fits n a ∧ 0 < f a := by
  induction n generalizing f with
  | zero =>
    constructor
    · intro h; exact ⟨blank,fun _ h => False.elim h,h⟩
    · rintro ⟨a,ha,h⟩
      rw [blank_unique a ha] at h
      exact h
  | succ n ih =>
    rw [total,show ∀ a b : Nat, 0 < a+b ↔ 0 < a ∨ 0 < b from by intros; omega,ih,ih]
    constructor
    · rintro (⟨a,ha,h⟩|⟨a,ha,h⟩)
      · exact ⟨_,(fits_put n False a).mpr ha,h⟩
      · exact ⟨_,(fits_put n True a).mpr ha,h⟩
    · rintro ⟨a,ha,h⟩
      obtain ⟨ht,u|u⟩ := split_mask n a ha
      · exact Or.inl ⟨_,ht,congrArg f u ▸ h⟩
      · exact Or.inr ⟨_,ht,congrArg f u ▸ h⟩

theorem zero_total (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

theorem put_same (p : Prop) (a b : Mask) : put p a = put p b ↔ a=b := by
  exact ⟨fun h => funext (fun i => congrFun h (i+1)), fun h => congrArg _ h⟩

theorem disjoint (a b : Mask) : put False a ≠ put True b := by
  intro h
  have e : False = True := congrFun h 0
  exact e.symm ▸ True.intro

theorem singleton (n : Nat) (b : Mask) (hb : Fits n b) :
    total n (fun a => bit (a=b)) = 1 := by
  induction n generalizing b with
  | zero => simp [blank_unique b hb,total,bit]
  | succ n ih =>
    obtain ⟨ht,h|h⟩ := split_mask n b hb
    · rw [h,total]
      have no : ∀ a c, put True a ≠ put False c := fun a c => Ne.symm (disjoint c a)
      simp only [put_same,no,bit,if_false,zero_total,Nat.add_zero]
      exact ih _ ht
    · rw [h,total]
      simp only [put_same,disjoint,bit,if_false,zero_total,Nat.zero_add]
      exact ih _ ht

theorem bit_pos (p : Prop) : 0 < bit p ↔ p := by
  by_cases h : p <;> simp [bit,h]

theorem fiber (n d : Nat) :
    total n (fun a => bit (weight n a = d)) = binom n d := by
  induction n generalizing d with
  | zero => cases d <;> simp [total,weight,bit,binom]
  | succ n ih =>
    have l : bit False = 0 := by simp [bit]
    have r : bit True = 1 := by simp [bit]
    rw [total]
    simp only [weight_put,l,r,Nat.add_zero]
    cases d with
    | zero =>
      have e : binom n 0 = 1 := by cases n <;> rfl
      have z : bit False = 0 := by simp [bit]
      simp only [ih,e,z,zero_total,Nat.add_zero,binom]
    | succ d =>
      simp only [Nat.add_right_cancel_iff,ih,binom,Nat.add_comm]

theorem row_add (l r : Row) (D n : Nat) :
    sumRow (fun d => l d + r d) D n = sumRow l D n + sumRow r D n := by
  induction D with
  | zero => rfl
  | succ D ih =>
    simp only [sumRow,ih,Nat.add_mul]
    omega

theorem row_total (m D n : Nat) (f : Mask → Row) :
    sumRow (fun d => total m (fun a => f a d)) D n =
    total m (fun a => sumRow (f a) D n) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [total]
    rw [row_add,ih,ih]

theorem row_empty (n D : Nat) (c : Row) (z : ∀ d, d ≤ D → c d = 0) :
    sumRow c D n = 0 := by
  induction D with
  | zero => exact z 0 (by omega)
  | succ D ih =>
    rw [sumRow,ih (by intro d hd; exact z d (by omega)),z _ (by omega)]
    simp

theorem row_single (n D d : Nat) (hd : d ≤ D) :
    sumRow (fun i => bit (i=d)) D n = binom n d := by
  induction D with
  | zero =>
    have e : d = 0 := by omega
    cases n <;> simp [e,sumRow,bit,binom]
  | succ D ih =>
    rw [sumRow]
    by_cases e : D+1 = d
    · subst d
      rw [row_empty n D _ (by intro i hi; simp [bit,show i≠D+1 by omega])]
      simp [bit]
    · rw [ih (by omega)]
      simp [bit,e]

theorem free_sum (n D w : Nat) (p : Prop) :
    total n (fun c => bit (p ∧ w + weight n c = D)) =
    sumRow (fun i => bit (p ∧ w + i = D)) D n := by
  by_cases h : p ∧ w ≤ D
  · have eq : ∀ i, bit (p ∧ w + i = D) = bit (i=D-w) := by
      intro i
      have e : w+i = D ↔ i=D-w := by omega
      simp only [h.1,true_and,e]
    simp only [eq]
    rw [fiber,row_single n D (D-w) (by omega)]
  · have eq : ∀ i, bit (p ∧ w + i = D) = 0 := by
      intro i
      have e : ¬(p ∧ w+i = D) := by
        rintro ⟨hp,hq⟩
        exact h ⟨hp,by omega⟩
      simp [bit,e]
    simp only [eq,zero_total]
    exact (row_empty _ _ _ (fun _ _ => rfl)).symm

def coeff (h : Nat) (P : Rule) : Table := fun s d =>
  total (h-1) fun a => total (h-1) fun b =>
    bit (P s a b ∧ weight (h-1) a + weight (h-1) b + d = h-s)

def counts (h : Nat) (P : Rule) : Counts := fun k s =>
  total (h-1) fun a => total (h-1) fun b => total (k-h+1) fun c =>
    bit (P s a b ∧ weight (h-1) a + weight (h-1) b + weight (k-h+1) c = h-s)

theorem expansion (h : Nat) (P : Rule) : Expansion h (coeff h P) (counts h P) := by
  intro k s _ _
  unfold counts coeff
  let f : Mask → Mask → Row := fun a b i =>
    bit (P s a b ∧ weight (h-1) a + weight (h-1) b + i = h-s)
  rw [row_total (h-1) (h-s) (k-h+1) (fun a d => total (h-1) (fun b => f a b d))]
  apply congrArg (total (h-1))
  funext a
  rw [row_total (h-1) (h-s) (k-h+1) (f a)]
  apply congrArg (total (h-1))
  funext b
  exact free_sum _ _ _ _

theorem coeff_pos (h : Nat) (P : Rule) (s d : Nat) :
    0 < coeff h P s d ↔ ∃ a b : Mask, Fits (h-1) a ∧ Fits (h-1) b ∧
      P s a b ∧ weight (h-1) a + weight (h-1) b + d = h-s := by
  simp only [coeff,total_pos,bit_pos]
  constructor
  · rintro ⟨a,ha,b,hb,w⟩
    exact ⟨a,b,ha,hb,w⟩
  · rintro ⟨a,b,ha,hb,w⟩
    exact ⟨a,ha,b,hb,w⟩

theorem counts_pos (h : Nat) (P : Rule) (k s : Nat) :
    0 < counts h P k s ↔ ∃ a b c : Mask, Fits (h-1) a ∧ Fits (h-1) b ∧
      Fits (k-h+1) c ∧ P s a b ∧
      weight (h-1) a + weight (h-1) b + weight (k-h+1) c = h-s := by
  simp only [counts,total_pos,bit_pos]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,w⟩
    exact ⟨a,b,c,ha,hb,hc,w⟩
  · rintro ⟨a,b,c,ha,hb,hc,w⟩
    exact ⟨a,ha,b,hb,c,hc,w⟩

#print axioms singleton
#print axioms fiber
#print axioms expansion
#print axioms counts_pos
#print axioms coeff_pos
end
end BurstCounting
