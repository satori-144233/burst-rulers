import Local
import Lower
namespace Burst
set_option maxHeartbeats 3000000
variable {A B : Marks} {L k h s x y d w : Nat}

theorem internal (b : ∀ i, i≤k → B i) (byy : B y) (yl : y≤L)
    (z : holes B 0 (L+1) ≤ k) (dy : d≤y) :
    ∃ i j, i≤y ∧ j≤y ∧ B i ∧ B j ∧ i+d=j := by
  by_cases small : y-d≤k
  · exact ⟨y-d,y,by omega,by omega,b _ small,byy,by omega⟩
  apply Classical.byContradiction
  intro no
  have m := holes_mono B (l:=0) (n:=L+1) (i:=d) (m:=k+1) (by omega) (by omega)
  rw [holes_all B d (k+1) (by
    intro i lo hi bi
    exact no ⟨i-d,i,by omega,by omega,b _ (by omega),bi,by omega⟩)] at m
  omega

theorem center (e : L=3*k+h) (hk : h≤k)
    (a : ∀ i, i≤k → A i) (b : ∀ i, i≤k → B i)
    (ax : A x) (byy : B y) (kx : k≤x) (ky : k≤y)
    (wx : w+x<L) (wy : w+y<L)
    (cost : Legal A B k s x y) (ok : Safe (edge A k) (edge B k) h s) :
    Cross A B x y w := by
  by_cases sm : w≤2*k
  · exact ⟨w-min k w,min k w,by omega,by omega,a _ (by omega),b _ (by omega),by omega⟩
  by_cases u : w≤x+k
  · exact ⟨x,w-x,by omega,by omega,ax,b _ (by omega),by omega⟩
  by_cases v : w≤y+k
  · exact ⟨w-y,y,by omega,by omega,a _ (by omega),byy,by omega⟩
  have ap : edge A k (x-k) := by unfold edge; rwa [show k+(x-k)=x by omega]
  have bq : edge B k (y-k) := by unfold edge; rwa [show k+(y-k)=y by omega]
  have t1 := trim (A:=A) a (x-k)
  have t2 := trim (A:=B) b (y-k)
  rw [show k+(x-k)=x by omega] at t1
  rw [show k+(y-k)=y by omega] at t2
  unfold Legal at cost
  obtain ⟨i,j,u1,v1,ai,bj,ij⟩ := ok.1 _ _ (w-2*k) ap bq (by omega)
    (by omega) (by omega) (by omega) (by omega)
  exact ⟨k+i,k+j,by omega,by omega,ai,bj,by omega⟩

theorem outer (e : L=3*k+h)
    (a : ∀ i, i≤k → A i) (b : ∀ i, i≤k → mirror A L i)
    (byy : mirror A L y) (xk : x<k) (ky : k≤y)
    (wy : w+y<L) (cost : Legal A (mirror A L) k s x y)
    (fit : L-y-(x+1) ≤ k+holes A (x+1) (L-y-(x+1)))
    (ok : Safe (edge A k) (edge (mirror A L) k) h s) :
    Cross A (mirror A L) x y w := by
  unfold Legal at cost
  by_cases big : y≤w
  · by_cases hit : w≤x+y
    · exact ⟨w-y,y,by omega,by omega,a _ (by omega),byy,by omega⟩
    have ht := trim (A:=mirror A L) b (y-k)
    rw [show k+(y-k)=y by omega] at ht
    have q : edge (mirror A L) k (y-k) := by unfold edge; rwa [show k+(y-k)=y by omega]
    have := ok.2.1 (k-x) (y-k) (by omega) (by omega) q (by omega)
    omega
  by_cases low : w≤k+x
  · exact ⟨w-min k w,min k w,by omega,by omega,a _ (by omega),b _ (by omega),by omega⟩
  apply Classical.byContradiction
  intro no
  have m := holes_mono (mirror A L) (l:=0) (n:=y+1) (i:=w-x) (m:=x+1) (by omega) (by omega)
  rw [holes_all _ (w-x) (x+1) (by
    intro i lo hi bi
    exact no ⟨w-i,i,by omega,by omega,a _ (by omega),bi,by omega⟩)] at m
  have short : Fits A (x+1) (w+1) k := by
    intro f hp hs
    apply ((fits_iff (a:=x+1) (b:=L-y) (by omega)).mpr fit) f _ hs
    intro i hi
    obtain ⟨u,v,t⟩ := hp i hi
    exact ⟨u,v,by omega⟩
  have c := (fits_iff (by omega)).mp short
  rw [show w+1-(x+1)=k-x+(w-k) by omega,holes_add,
    show x+1+(k-x)=k+1 by omega,
    (holes_zero_iff A (x+1) (k-x)).mpr (fun i _ hi => a i (by omega))] at c
  obtain ⟨j,jl,jh,bj⟩ := ok.2.2 x (w-k) (by omega) (by omega) (by rw [edge_count]; omega)
  exact no ⟨w-(k+j),k+j,by omega,by omega,a _ (by omega),bj,by omega⟩


theorem orient (e : L=3*k+h) (hk : h≤k) (z : holes A 0 (L+1)+s=h)
    (a : ∀ i, i≤k → A i) (b : ∀ i, i≤k → mirror A L i)
    (ax : A x) (byy : mirror A L y) (xy : x+y<L) (ord : x≤y)
    (cost : Legal A (mirror A L) k s x y)
    (ok : Safe (edge A k) (edge (mirror A L) k) h s) (dl : d≤L) :
    Cross A (mirror A L) x y (L-d) ∨
    ∃ i j, i≤y ∧ j≤y ∧ mirror A L i ∧ mirror A L j ∧ i+d=j := by
  by_cases dy : d≤y
  · right
    apply internal (L:=L) (B:=mirror A L) b byy (by omega) _ dy
    rw [holes_mirror A (by omega),show L+1-0-(L+1)=0 by omega]
    omega
  left
  have ky : k≤y := by unfold Legal at cost; omega
  by_cases kx : k≤x
  · exact center e hk a b ax byy kx ky (by omega) (by omega) cost ok
  exact outer e a b byy (by omega) ky (by omega) cost ((legal_iff e z xy).mpr cost) ok

theorem sufficient (ra : Ruler A L) (e : L=3*k+h) (hk : h≤k)
    (z : holes A 0 (L+1)+s=h)
    (a : ∀ i, i≤k → A i) (b : ∀ i, i≤k → mirror A L i)
    (ok : Safe (edge A k) (edge (mirror A L) k) h s)
    (rev : Safe (edge (mirror A L) k) (edge A k) h s) :
    Robust A L k := by
  apply (robust_iff_window ra).mpr
  intro x y xy ax ay fit d _ dl
  have byy : mirror A L y := ⟨by omega,ay⟩
  have c := (legal_iff e z xy).mp fit
  by_cases ord : x≤y
  · rcases orient e hk z a b ax byy xy ord c ok dl with
      ⟨i,j,u,v,ai,bj,ij⟩ | ⟨i,j,u,v,bi,bj,ij⟩
    · exact ⟨i,L-j,ai,bj.2,by omega,by omega,by omega⟩
    · exact ⟨L-j,L-i,bj.2,bi.2,by omega,by omega,by omega⟩
  have zm : holes (mirror A L) 0 (L+1)+s=h := by
    rw [holes_mirror A (by omega),show L+1-0-(L+1)=0 by omega]; exact z
  have tw := mirror_twice ra
  have r := orient (x:=y) (y:=x) e hk zm b (by rw [tw]; exact a) byy
    (by rw [tw]; exact ax) (by omega) (by omega)
    (by rw [tw]; unfold Legal at *; omega) (by rw [tw]; exact rev) dl
  rw [tw] at r
  rcases r with ⟨i,j,u,v,bi,aj,ij⟩ | ⟨i,j,u,v,ai,aj,ij⟩
  · exact ⟨j,L-i,aj,bi.2,by omega,by omega,by omega⟩
  · exact ⟨i,j,ai,aj,by omega,by omega,ij⟩
#print axioms sufficient
end Burst

