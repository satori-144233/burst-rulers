import Bridge
namespace Burst
open BurstCounting Stabilization

variable {A : Marks} {L k h s : Nat}

theorem dense_of_robust (l : 2 ≤ L) (ra : Ruler A L) (rob : Robust A L k) :
    Dense A L k := by
  intro i hi
  cases i with
  | zero => exact ⟨ra.1,ra.2.1⟩
  | succ i => exact forced l ra rob _ (by omega) hi

-- The two inverse laws in Layout ensure every dense ruler occurs exactly once.
noncomputable def rulerCount (h : Nat) : Counts := fun k s =>
  let L := 3*k+h
  total (h-1) fun a => total (h-1) fun b => total (k-h+1) fun c =>
    let A := assemble L k h a b c
    bit (Robust A L k ∧ holes A 0 (L+1)+s=h)

theorem total_congr (n : Nat) {f g : Mask → Nat}
    (same : ∀ a, BurstCounting.Fits n a → f a = g a) : total n f = total n g := by
  induction n generalizing f g with
  | zero => exact same blank (fun _ hi => False.elim hi)
  | succ n ih =>
    rw [total,total]
    exact (show ∀ a b c d : Nat, a=b → c=d → a+c=b+d from by intros; omega) _ _ _ _
      (ih (fun a ha => same _ ((fits_put n False a).mpr ha)))
      (ih (fun a ha => same _ ((fits_put n True a).mpr ha)))

theorem count_eq (hh : 1≤h) (hk : h≤k) (sh : s≤h) :
    rulerCount h k s = counts h (rule h) k s := by
  unfold rulerCount counts
  apply total_congr
  intro a ha
  apply total_congr
  intro b hb
  apply total_congr
  intro c hc
  obtain ⟨ra,dn,ea,eb,ec⟩ := assemble_spec hh hk rfl ha hb hc
  have eq := layout_total hh hk rfl dn
  rw [ea,eb,ec] at eq
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨rob,z⟩
    have p := (bridge ra dn hh hk rfl z).mp rob
    rw [ea,eb] at p
    exact ⟨p,by omega⟩
  · rintro ⟨p,z⟩
    refine ⟨(bridge (s:=s) ra dn hh hk rfl (by omega)).mpr ?_,by omega⟩
    rwa [ea,eb]

theorem rulerExpansion (hh : 1≤h) : Expansion h (coeff h (rule h)) (rulerCount h) := by
  intro k s hk sh
  rw [count_eq hh hk sh]
  exact expansion h (rule h) k s hk sh

theorem ruler_positive (hh : 1≤h) (hk : h≤k) (e : L = 3*k+h) :
    0 < rulerCount h k s ↔ ∃ A, Ruler A L ∧ Robust A L k ∧ holes A 0 (L+1)+s=h := by
  subst L
  simp only [rulerCount,total_pos,bit_pos]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,p⟩
    exact ⟨_,(assemble_spec hh hk rfl ha hb hc).1,p⟩
  · rintro ⟨A,ra,rob,z⟩
    have dn := dense_of_robust (by omega) ra rob
    refine ⟨_,strip_fits A k h,_,strip_fits (mirror A (3*k+h)) k h,_,mid_fits A k h,?_⟩
    rw [assemble_inverse hh hk rfl ra dn]
    exact ⟨rob,z⟩

theorem ruler_full (hh : 1≤h) : 0 < rulerCount h h h := by
  apply (ruler_positive hh (Nat.le_refl _) rfl).mpr
  refine ⟨Full (3*h+h),⟨by exact Nat.zero_le _,Nat.le_refl _,fun _ hi => hi⟩,
    full_of_threshold (by omega),?_⟩
  rw [(holes_zero_iff _ _ _).mpr (by intro i _ hi; unfold Full; omega),Nat.zero_add]

def MinimumSize (L k n : Nat) : Prop :=
  First (fun m => ∃ A, Ruler A L ∧ Robust A L k ∧ L+1-holes A 0 (L+1)=m) n

theorem opt_iff_min (hh : 1≤h) (hk : h≤k) (e : L=3*k+h) :
    Opt h (rulerCount h) k s ↔ MinimumSize L k (3*k+1+s) := by
  constructor
  · rintro ⟨⟨_,p⟩,mn⟩
    obtain ⟨A,ra,rob,z⟩ := (ruler_positive hh hk e).mp p
    refine ⟨⟨A,ra,rob,by omega⟩,?_⟩
    rintro m ⟨B,rb,r,bm⟩
    have := hole_bound (by omega) e rb r
    have := mn (h-holes B 0 (L+1)) ⟨by omega,(ruler_positive hh hk e).mpr ⟨B,rb,r,by omega⟩⟩
    omega
  · rintro ⟨⟨A,ra,rob,z⟩,mn⟩
    refine ⟨⟨by omega,(ruler_positive hh hk e).mpr ⟨A,ra,rob,by omega⟩⟩,?_⟩
    rintro t ⟨_,p⟩
    obtain ⟨B,rb,r,bm⟩ := (ruler_positive hh hk e).mp p
    have := mn _ ⟨B,rb,r,rfl⟩
    omega

theorem geometric_onset (hh : 1≤h) :
    ∃ s d, Leading h (coeff h (rule h)) s d ∧ d ≤ min (h-s) (s-h%2) ∧
      (∀ k, h ≤ k → (MinimumSize (3*k+h) k (3*k+1+s) ↔ max h (h+d-1) ≤ k)) ∧
      (∀ k, max h (h+h/2-1) ≤ k → MinimumSize (3*k+h) k (3*k+1+s)) := by
  obtain ⟨s,d,l,b,ex,acc⟩ := accelerated (rulerExpansion hh) (ruler_full hh) (witness h)
  exact ⟨s,d,l,b,fun k hk => (opt_iff_min hh hk rfl).symm.trans (ex k hk),
    fun k hk => (opt_iff_min hh (by omega) rfl).mp (acc k hk)⟩

theorem geometric_sequence (hh : 1≤h) :
    ∃ s f, (∀ k, 2*h-1 ≤ k → MinimumSize (3*k+h) k (3*k+1+s) ∧
      rulerCount h k s = f (k-h+1)) ∧ deltaN (h-s+1) f = fun _ => 0 := by
  obtain ⟨s,f,p,z⟩ := optimum_sequence (rulerExpansion hh) (ruler_full hh) hh
  exact ⟨s,f,fun k hk => ⟨(opt_iff_min hh (by omega) rfl).mp (p k hk).1,
    (p k hk).2⟩,z⟩

#print axioms rulerExpansion
#print axioms ruler_positive
#print axioms ruler_full
#print axioms opt_iff_min
#print axioms geometric_onset
#print axioms geometric_sequence
theorem row_capped (hh : 1≤h) (hk : h≤k) (sh : s≤h) :
    rulerCount h k s = sumRow (coeff h (rule h) s) (min (h-s) (s-h%2)) (k-h+1) := by
  rw [rulerExpansion hh k s hk sh]
  let D := min (h-s) (s-h%2)
  have trunc : ∀ d, D ≤ d → d ≤ h-s →
      sumRow (coeff h (rule h) s) d (k-h+1) =
      sumRow (coeff h (rule h) s) D (k-h+1) := by
    intro d
    induction d with
    | zero =>
      intro lo _
      rw [show D=0 by omega]
    | succ d ih =>
      intro lo hi
      by_cases eq : d+1=D
      · rw [eq]
      have z : coeff h (rule h) s (d+1) = 0 := by
        apply Classical.byContradiction
        intro ne
        have b := (support_bound (witness h) hi (Nat.pos_of_ne_zero ne) sh).1
        exact eq (Nat.le_antisymm b lo)
      rw [sumRow,z,Nat.zero_mul,Nat.add_zero,ih (by omega) (by omega)]
  exact trunc _ (by change min (h-s) (s-h%2) ≤ h-s; omega) (by omega)

theorem geometric_capped (hh : 1≤h) :
    ∃ s f, (∀ k, max h (h+h/2-1) ≤ k → MinimumSize (3*k+h) k (3*k+1+s) ∧
      rulerCount h k s = f (k-h+1)) ∧ deltaN (min (h-s) (s-h%2)+1) f = fun _ => 0 := by
  obtain ⟨s,_,lead,_,_,p⟩ := geometric_onset hh
  exact ⟨s, sumRow (coeff h (rule h) s) (min (h-s) (s-h%2)),
    fun k hk => ⟨p k hk,row_capped hh (by omega) lead.1.1.1⟩,vanish _ _⟩

#print axioms row_capped
#print axioms geometric_capped
end Burst



