namespace Stabilization

def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, d+1 => binom n d + binom n (d+1)

theorem binom_pos (n d : Nat) : 0 < binom n d ↔ d ≤ n := by
  induction n generalizing d with
  | zero => cases d <;> simp [binom]
  | succ n ih =>
    cases d with
    | zero => simp [binom]
    | succ d =>
      rw [binom]
      have := ih d
      have := ih (d+1)
      omega

abbrev Row := Nat → Nat

-- Through degree D inclusive, evaluated at the number n of free positions.
def sumRow (c : Row) : Nat → Nat → Nat
  | 0, _ => c 0
  | D+1, n => sumRow c D n + c (D+1) * binom n (D+1)

theorem positive (c : Row) (D n : Nat) :
    0 < sumRow c D n ↔ ∃ d, d ≤ D ∧ d ≤ n ∧ 0 < c d := by
  induction D with
  | zero =>
    rw [sumRow]
    constructor
    · intro p; exact ⟨0,by omega,by omega,p⟩
    · rintro ⟨d,le,_,p⟩
      rw [show d=0 by omega] at p
      exact p
  | succ D ih =>
    rw [sumRow]
    constructor
    · intro p
      by_cases old : 0 < sumRow c D n
      · obtain ⟨d,h,j,k⟩ := ih.mp old
        exact ⟨d,by omega,j,k⟩
      have coef : 0 < c (D+1) := by
        by_cases z : c (D+1) = 0
        · rw [z,Nat.zero_mul] at p; omega
        · omega
      have term : 0 < binom n (D+1) := by
        by_cases z : binom n (D+1) = 0
        · rw [z,Nat.mul_zero] at p; omega
        · omega
      exact ⟨D+1,by omega,(binom_pos n (D+1)).mp term,coef⟩
    · rintro ⟨d,h,j,k⟩
      by_cases eq : d = D+1
      · subst d
        have := Nat.mul_pos k ((binom_pos n (D+1)).mpr j)
        omega
      · have := ih.mpr ⟨d,by omega,j,k⟩
        exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

def First (p : Nat → Prop) (j : Nat) : Prop :=
  p j ∧ ∀ i, p i → j ≤ i

theorem first_exists {p : Nat → Prop} {n : Nat} (hn : p n) :
    ∃ i, First p i := by
  have bound : ∀ m, p m → ∃ i, First p i := by
    intro m
    induction m using Nat.strongInductionOn with
    | ind m ih =>
      intro hm
      by_cases smaller : ∃ j, j < m ∧ p j
      · obtain ⟨j,hj,pj⟩ := smaller
        exact ih j hj pj
      · refine ⟨m,hm,?_⟩
        intro j pj
        by_cases lt : j < m
        · exact False.elim (smaller ⟨j,lt,pj⟩)
        · omega
  exact bound n hn

-- Counts k s is the number of ordered layouts at budget k and excess s.
-- The coefficient table is fixed across k. The parameter h is fixed too.
abbrev Counts := Nat → Nat → Nat
abbrev Table := Nat → Row

def Expansion (h : Nat) (C : Table) (N : Counts) : Prop :=
  ∀ k s, h ≤ k → s ≤ h → N k s = sumRow (C s) (h-s) (k-h+1)

def Active (h : Nat) (C : Table) (s : Nat) : Prop :=
  s ≤ h ∧ ∃ d, d ≤ h-s ∧ 0 < C s d

def Opt (h : Nat) (N : Counts) (k s : Nat) : Prop :=
  First (fun t => t ≤ h ∧ 0 < N k t) s

def Leading (h : Nat) (C : Table) (s d : Nat) : Prop :=
  First (Active h C) s ∧ First (fun i => i ≤ h-s ∧ 0 < C s i) d

variable {h k s d : Nat} {C : Table} {N : Counts}

theorem leading_exists (ex : Expansion h C N) (full : 0 < N h h) :
    ∃ s d, Leading h C s d := by
  rw [ex h h (by omega) (by omega)] at full
  obtain ⟨i,hi,_,pi⟩ := (positive _ _ _).mp full
  have active : Active h C h := ⟨by omega,i,hi,pi⟩
  obtain ⟨s,hs⟩ := first_exists active
  obtain ⟨j,hj,pj⟩ := hs.1.2
  obtain ⟨d,hd⟩ := first_exists (p := fun i => i ≤ h-s ∧ 0 < C s i)
    (n := j) ⟨hj,pj⟩
  exact ⟨s,d,hs,hd⟩

theorem exact_onset (ex : Expansion h C N) (lead : Leading h C s d)
    (hk : h ≤ k) : Opt h N k s ↔ max h (h+d-1) ≤ k := by
  obtain ⟨⟨⟨sh,_⟩,minS⟩,⟨⟨dh,pd⟩,minD⟩⟩ := lead
  constructor
  · intro opt
    have p := opt.1.2
    rw [ex k s hk sh] at p
    obtain ⟨j,hj,le,pj⟩ := (positive _ _ _).mp p
    have := minD j ⟨hj,pj⟩
    omega
  · intro e
    refine ⟨⟨sh,?_⟩,?_⟩
    · rw [ex k s hk sh]
      exact (positive _ _ _).mpr ⟨d,dh,by omega,pd⟩
    · rintro t ⟨ht,pt⟩
      rw [ex k t hk ht] at pt
      obtain ⟨j,hj,_,pj⟩ := (positive _ _ _).mp pt
      exact minS t ⟨ht,j,hj,pj⟩

theorem stable (ex : Expansion h C N) (full : 0 < N h h)
    (hh : 1 ≤ h) :
    ∃ s, ∀ k, 2*h-1 ≤ k → Opt h N k s := by
  obtain ⟨s,d,lead⟩ := leading_exists ex full
  have dh := lead.2.1.1
  refine ⟨s,?_⟩
  intro k hk
  exact (exact_onset ex lead (by omega : h ≤ k)).mpr (by omega)

#print axioms binom_pos
#print axioms positive
#print axioms leading_exists
#print axioms exact_onset
#print axioms stable
end Stabilization

namespace Stabilization

def shift (c : Row) : Row := fun d => c (d+1)

-- Additive form precedes subtraction, so no information is lost to Nat truncation.
theorem pascal (c : Row) (D n : Nat) :
    sumRow c (D+1) (n+1) = sumRow c (D+1) n + sumRow (shift c) D n := by
  induction D with
  | zero =>
    have one : binom n 0 = 1 := by cases n <;> rfl
    simp only [sumRow,binom,one,shift,Nat.mul_add,Nat.mul_one]
    omega
  | succ D ih =>
    rw [sumRow, ih, binom, Nat.mul_add]
    rw [show sumRow c (D+1+1) n =
      sumRow c (D+1) n + c (D+1+1) * binom n (D+1+1) by rfl]
    rw [show sumRow (shift c) (D+1) n =
      sumRow (shift c) D n + c (D+1+1) * binom n (D+1) by rfl]
    omega

def delta (f : Row) : Row := fun n => f (n+1) - f n

def deltaN : Nat → Row → Row
  | 0, f => f
  | r+1, f => deltaN r (delta f)

theorem vanish (c : Row) (D : Nat) :
    deltaN (D+1) (sumRow c D) = fun _ => 0 := by
  induction D generalizing c with
  | zero =>
    funext _n
    simp [deltaN,delta,sumRow]
  | succ D ih =>
    have eq : delta (sumRow c (D+1)) = sumRow (shift c) D := by
      funext n
      unfold delta
      rw [pascal]
      omega
    rw [deltaN,eq]
    exact ih (shift c)

theorem optimum_sequence {h : Nat} {C : Table} {N : Counts}
    (ex : Expansion h C N) (full : 0 < N h h) (hh : 1 ≤ h) :
    ∃ s f, (∀ k, 2*h-1 ≤ k → Opt h N k s ∧ N k s = f (k-h+1)) ∧
      deltaN (h-s+1) f = fun _ => 0 := by
  obtain ⟨s,ok⟩ := stable ex full hh
  refine ⟨s,sumRow (C s) (h-s),?_,vanish _ _⟩
  intro k hk
  exact ⟨ok k hk,ex k s (by omega) (ok k hk).1.1⟩

#print axioms pascal
#print axioms vanish
#print axioms optimum_sequence
end Stabilization

namespace Stabilization

-- Imported combinatorial premise: for positive coefficients with 2s < h,
-- take x and y to be the recorded hole counts, and a and b the s-th
-- offsets. Test II at q=1 gives the last two inequalities.
def TestIIWitness (h : Nat) (C : Table) : Prop :=
  ∀ s d, 2*s < h → d ≤ h-s → 0 < C s d →
  ∃ x y a b : Nat, x+y+d+s=h ∧ a ≤ s+x ∧ b ≤ s+y ∧ h ≤ 2*a ∧ h ≤ 2*b

theorem support_bound {h s d : Nat} {C : Table}
    (w : TestIIWitness h C) (dh : d ≤ h-s) (p : 0 < C s d) (sh : s ≤ h) :
    d ≤ min (h-s) (s-h%2) ∧ d ≤ h/2 := by
  by_cases lt : 2*s < h
  · obtain ⟨x,y,a,b,e,ax,by',ha,hb⟩ := w s d lt dh p
    omega
  omega

theorem accelerated {h : Nat} {C : Table} {N : Counts}
    (ex : Expansion h C N) (full : 0 < N h h) (w : TestIIWitness h C) :
    ∃ s d, Leading h C s d ∧ d ≤ min (h-s) (s-h%2) ∧
      (∀ k, h ≤ k → (Opt h N k s ↔ max h (h+d-1) ≤ k)) ∧
      (∀ k, max h (h+h/2-1) ≤ k → Opt h N k s) := by
  obtain ⟨s,d,lead⟩ := leading_exists ex full
  have b := support_bound w lead.2.1.1 lead.2.1.2 lead.1.1.1
  refine ⟨s,d,lead,b.1,fun _ hk => exact_onset ex lead hk,?_⟩
  intro k hk
  exact (exact_onset ex lead (by omega : h ≤ k)).mpr (by omega)

theorem active_iff {h s k : Nat} {C : Table} {N : Counts}
    (ex : Expansion h C N) (w : TestIIWitness h C) (sh : s ≤ h)
    (hk : max h (h+h/2-1) ≤ k) : 0 < N k s ↔ Active h C s := by
  rw [ex k s (by omega) sh,positive]
  constructor
  · rintro ⟨d,dh,_,p⟩
    exact ⟨sh,d,dh,p⟩
  · rintro ⟨_,d,dh,p⟩
    have b := (support_bound w dh p sh).2
    exact ⟨d,dh,by omega,p⟩

#print axioms support_bound
#print axioms accelerated
#print axioms active_iff
end Stabilization
