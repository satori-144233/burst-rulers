import Burst
namespace Burst
open Classical
noncomputable def holes (A : Marks) (l : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => holes A l n + if A (l+n) then 0 else 1

def mirror (A : Marks) (L : Nat) : Marks := fun i => i ≤ L ∧ A (L-i)

theorem holes_add (A : Marks) (l m n : Nat) :
    holes A l (m+n) = holes A l m + holes A (l+m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc m n 1,holes,ih,holes,Nat.add_assoc l m n]
    omega

theorem holes_one (A : Marks) (l : Nat) :
    holes A l 1 = if A l then 0 else 1 := by
  rw [holes,holes,Nat.zero_add,Nat.add_zero]

theorem holes_le (A : Marks) (l n : Nat) : holes A l n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [holes]; split <;> omega

theorem holes_mirror (A : Marks) {L l n : Nat} (h : l+n ≤ L+1) :
    holes (mirror A L) l n = holes A (L+1-l-n) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [holes,ih (by omega)]
    rw [Nat.add_comm n 1,holes_add A _ 1 n,holes_one]
    rw [show L+1-l-(1+n)=L-(l+n) by omega,show L-(l+n)+1=L+1-l-n by omega]
    simp only [mirror,show l+n≤L by omega,true_and,Nat.add_comm]

theorem holes_zero_iff (A : Marks) (l n : Nat) :
    holes A l n = 0 ↔ ∀ i, l ≤ i → i < l+n → A i := by
  induction n with
  | zero =>
    constructor
    · intro _ i _ _; omega
    · intro _; rfl
  | succ n ih =>
    rw [holes]
    constructor
    · intro h i hi hu
      by_cases e : i = l+n
      · subst i; split at h
        · assumption
        · simp at h
      · exact ih.mp (by omega) i hi (by omega)
    · intro h
      rw [if_pos (h (l+n) (by omega) (by omega)),Nat.add_zero]
      exact ih.mpr (fun i hi hu => h i hi (by omega))

theorem holes_mono (A : Marks) {l n i m : Nat} (lo : l ≤ i) (hi : i+m ≤ l+n) :
    holes A i m ≤ holes A l n := by
  rw [show n=(i-l+m)+(l+n-(i+m)) by omega,holes_add,holes_add A l (i-l) m,
    show l+(i-l)=i by omega]
  omega

theorem holes_pos {A : Marks} {l n i : Nat} (lo : l ≤ i) (hi : i < l+n)
    (absent : ¬ A i) : 1 ≤ holes A l n := by
  by_cases e : holes A l n = 0
  · exact False.elim (absent ((holes_zero_iff A l n).mp e i lo hi))
  · omega

private def Chain (A : Marks) (l n m : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < m → A (f i) ∧ l ≤ f i ∧ f i < l+n) ∧
    ∀ i, i+1 < m → f i < f (i+1)

private theorem step_chain {m : Nat} {f : Nat → Nat}
    (hs : ∀ i, i+1 < m → f i < f (i+1)) :
    ∀ i j, i ≤ j → j < m → f i ≤ f j := by
  intro i j
  induction j with
  | zero =>
    intro le _
    rw [show i=0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    intro le jm
    by_cases e : i = j+1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (hs j jm))

private theorem chain_count (A : Marks) (l n m : Nat) :
    Chain A l n m ↔ m + holes A l n ≤ n := by
  induction n generalizing m with
  | zero =>
    rw [holes]
    constructor
    · rintro ⟨f,hf,_⟩
      by_cases e : m=0
      · omega
      have := hf 0 (by omega)
      omega
    · intro h
      exact ⟨fun _ => 0,by intros; omega,by intros; omega⟩
  | succ n ih =>
    rw [holes]
    constructor
    · rintro ⟨f,hf,hs⟩
      by_cases e : A (l+n)
      · rw [if_pos e]
        have old : Chain A l n (m-1) := by
          refine ⟨f,?_,fun i hi => hs i (by omega)⟩
          intro i hi
          have next := (hf (i+1) (by omega)).2.2
          have lt := hs i (by omega)
          have old := hf i (by omega)
          exact ⟨old.1,old.2.1,by omega⟩
        have := (ih _).mp old
        omega
      · rw [if_neg e]
        have old : Chain A l n m := by
          refine ⟨f,?_,hs⟩
          intro i hi
          have old := hf i hi
          have ne : f i ≠ l+n := fun eq => e (eq ▸ old.1)
          exact ⟨old.1,old.2.1,by omega⟩
        have := (ih _).mp old
        omega
    · intro bound
      by_cases old : m + holes A l n ≤ n
      · obtain ⟨f,hf,hs⟩ := (ih _).mpr old
        refine ⟨f,?_,hs⟩
        intro i hi
        have p := hf i hi
        exact ⟨p.1,p.2.1,by omega⟩
      · have e : A (l+n) := by
          split at bound
          · assumption
          · omega
        have := holes_le A l n
        obtain ⟨f,hf,hs⟩ := (ih (m-1)).mpr (by omega)
        refine ⟨fun i => if i < m-1 then f i else l+n,?_,?_⟩
        · intro i _hi
          dsimp only
          split
          · have p := hf i (by omega)
            exact ⟨p.1,p.2.1,by omega⟩
          · exact ⟨e,by omega,by omega⟩
        · intro i _hi
          dsimp only
          rw [if_pos (show i < m-1 by omega)]
          split
          · exact hs i (by omega)
          · exact (hf i (by omega)).2.2

theorem fits_iff {A : Marks} {a b k : Nat} (h : a ≤ b) :
    Fits A a b k ↔ b-a ≤ k + holes A a (b-a) := by
  constructor
  · intro hf
    by_cases e : b-a ≤ k + holes A a (b-a)
    · exact e
    obtain ⟨f,hp,hs⟩ := (chain_count A a (b-a) (k+1)).mpr (by omega)
    rw [show a+(b-a)=b by omega] at hp
    exact False.elim (hf f (fun i hi => hp i (by omega)) (fun i hi => hs i (by omega)))
  · intro hle f hp hs
    have c : Chain A a (b-a) (k+1) := by
      unfold Chain
      rw [show a+(b-a)=b by omega]
      exact ⟨f,fun i hi => hp i (by omega), fun i hi => hs i (by omega)⟩
    have := (chain_count A a (b-a) (k+1)).mp c
    omega
private theorem last_mark (A : Marks) (init : A 0) (n : Nat) :
    ∃ x, A x ∧ x ≤ n ∧ ∀ i, A i → i ≤ n → i ≤ x := by
  induction n with
  | zero => exact ⟨0,init,by omega,fun _ _ h => h⟩
  | succ n ih =>
    by_cases z : A (n+1)
    · exact ⟨n+1,z,by omega,fun _ _ h => h⟩
    obtain ⟨x,hx,lx,maxx⟩ := ih
    refine ⟨x,hx,by omega,?_⟩
    intro i hi li
    have ne : i ≠ n+1 := fun e => z (e ▸ hi)
    exact maxx i hi (by omega)

theorem robust_iff_window {A : Marks} {L k : Nat} (ra : Ruler A L) :
    Robust A L k ↔ ∀ x y, x+y<L → A x → A (L-y) →
    L-y-(x+1) ≤ k+holes A (x+1) (L-y-(x+1)) →
    ∀ d, 1≤d → d≤L → ∃ i j, A i ∧ A j ∧ (i≤x ∨ L-y≤i) ∧
      (j≤x ∨ L-y≤j) ∧ i+d=j := by
  constructor
  · intro r x y xy _ _ fit d hd dl
    obtain ⟨i,j,hi,hj,u,v,e⟩ := r (x+1) (L-y) (by omega) (by omega)
      (by omega) ((fits_iff (by omega)).mpr fit) d hd dl
    exact ⟨i,j,hi,hj,by omega,by omega,e⟩
  · intro w a b ha ab bl fit d hd dl
    obtain ⟨x,hx,lx,mx⟩ := last_mark A ra.1 (a-1)
    obtain ⟨y,hy,ly,my⟩ := last_mark (mirror A L) ⟨by omega,by simpa using ra.2.1⟩ (L-b)
    have f : Fits A (x+1) (L-y) k := by
      intro g hg hs
      apply fit g _ hs
      intro i li
      obtain ⟨z,u,v⟩ := hg i li
      refine ⟨z,?_,?_⟩
      · apply Classical.byContradiction
        intro h
        have := mx _ z (by omega)
        omega
      · apply Classical.byContradiction
        intro h
        have hz : mirror A L (L-g i) := ⟨by omega,by rw [show L-(L-g i)=g i by omega];exact z⟩
        have := my _ hz (by omega)
        omega
    obtain ⟨i,j,hi,hj,u,v,e⟩ := w x y (by omega) hx hy.2
      ((fits_iff (by omega)).mp f) d hd dl
    exact ⟨i,j,hi,hj,by omega,by omega,e⟩

#print axioms robust_iff_window
end Burst
