import Window
namespace Burst
variable {A : Marks} {L k h : Nat}

theorem hole_bound (hk : 1 ≤ k) (e : L = 3*k+h) (ra : Ruler A L)
    (rob : Robust A L k) : holes A 0 (L+1) ≤ h := by
  obtain ⟨f,hf,hs⟩ := cardinal_lower hk (by omega) ra rob
  apply Classical.byContradiction
  intro bad
  have fit : Fits A 0 (L+1) (3*k) := (fits_iff (by omega)).mpr (by simp; omega)
  apply fit f _ (fun i hi => hs i (by omega))
  intro i hi
  have p := hf i (by omega)
  have := ra.2.2 _ p
  exact ⟨p,by omega,by omega⟩

theorem mirror_ruler (ra : Ruler A L) : Ruler (mirror A L) L :=
  ⟨⟨by omega,by simpa using ra.2.1⟩,⟨by omega,by simpa using ra.1⟩, fun _ h => h.1⟩

theorem mirror_twice (ra : Ruler A L) : mirror (mirror A L) L = A := by
  funext i
  apply propext
  unfold mirror
  constructor
  · rintro ⟨hi,_,p⟩
    rwa [show L-(L-i)=i by omega] at p
  · intro p
    have := ra.2.2 _ p
    exact ⟨this,by omega,by rwa [show L-(L-i)=i by omega]⟩

theorem mirror_robust (ra : Ruler A L) (r : Robust A L k) :
    Robust (mirror A L) L k := by
  apply (robust_iff_window (mirror_ruler ra)).mpr
  intro x y xy hx hy fit d hd dl
  have ay := hy.2
  rw [show L-(L-y)=y by omega] at ay
  rw [holes_mirror A (by omega),
    show L+1-(x+1)-(L-y-(x+1))=y+1 by omega,
    show L-y-(x+1)=L-x-(y+1) by omega] at fit
  obtain ⟨i,j,hi,hj,u,v,e⟩ := (robust_iff_window ra).mp r y x
    (by omega) ay hx.2 fit d hd dl
  have il := ra.2.2 _ hi
  have jl := ra.2.2 _ hj
  exact ⟨L-j,L-i,⟨by omega,by rwa [show L-(L-j)=j by omega]⟩,
    ⟨by omega,by rwa [show L-(L-i)=i by omega]⟩,by omega,by omega,by omega⟩

#print axioms hole_bound
#print axioms mirror_robust
end Burst
