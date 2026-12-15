import Burst
namespace Burst

def sample : List Nat := [0,1,2,3,6,8,9,13,17,18,20,21,22]
def S22 : Marks := fun i => i ∈ sample

theorem size22 : sample.length = 13 := by decide

theorem valid22 : Ruler S22 22 := by
  refine ⟨by unfold S22 sample; simp,by unfold S22 sample; simp,?_⟩
  intro x h
  simp [S22, sample] at h
  omega

theorem triple {A : Marks} {a b : Nat} (hf : Fits A a b 2)
    (x y z : Nat) (hx : A x) (hy : A y) (hz : A z)
    (hxy : x < y) (hyz : y < z) : x < a ∨ b ≤ z := by
  by_cases h : x < a ∨ b ≤ z
  · exact h
  exfalso
  apply hf (fun i => if i = 0 then x else if i = 1 then y else z)
  · intro i _hi
    split
    · exact ⟨hx, by omega, by omega⟩
    · split
      · exact ⟨hy, by omega, by omega⟩
      · exact ⟨hz, by omega, by omega⟩
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    cases this with
    | inl h => rw [h]; exact hxy
    | inr h => rw [h]; exact hyz

set_option maxHeartbeats 5000000 in
theorem witness22 : Robust S22 22 2 := by
  intro a b ha _hab hb hf d hd hl
  have m0 : S22 0 := by unfold S22 sample; simp
  have m1 : S22 1 := by unfold S22 sample; simp
  have m2 : S22 2 := by unfold S22 sample; simp
  have m3 : S22 3 := by unfold S22 sample; simp
  have m6 : S22 6 := by unfold S22 sample; simp
  have m8 : S22 8 := by unfold S22 sample; simp
  have m9 : S22 9 := by unfold S22 sample; simp
  have m13 : S22 13 := by unfold S22 sample; simp
  have m17 : S22 17 := by unfold S22 sample; simp
  have m18 : S22 18 := by unfold S22 sample; simp
  have m20 : S22 20 := by unfold S22 sample; simp
  have m21 : S22 21 := by unfold S22 sample; simp
  have m22 : S22 22 := by unfold S22 sample; simp
  have gap1 := triple hf 1 2 3 m1 m2 m3 (by decide) (by decide)
  have gap2 := triple hf 2 3 6 m2 m3 m6 (by decide) (by decide)
  have gap3 := triple hf 3 6 8 m3 m6 m8 (by decide) (by decide)
  have gap6 := triple hf 6 8 9 m6 m8 m9 (by decide) (by decide)
  have gap8 := triple hf 8 9 13 m8 m9 m13 (by decide) (by decide)
  have gap9 := triple hf 9 13 17 m9 m13 m17 (by decide) (by decide)
  have gap13 := triple hf 13 17 18 m13 m17 m18 (by decide) (by decide)
  have gap17 := triple hf 17 18 20 m17 m18 m20 (by decide) (by decide)
  have gap18 := triple hf 18 20 21 m18 m20 m21 (by decide) (by decide)
  by_cases q1 : d = 1
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (1 < a ∨ b ≤ 1)
    · exact ⟨0,1,m0,m1,c0.1,c0.2,rfl⟩
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (2 < a ∨ b ≤ 2)
    · exact ⟨1,2,m1,m2,c1.1,c1.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (3 < a ∨ b ≤ 3)
    · exact ⟨2,3,m2,m3,c2.1,c2.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (9 < a ∨ b ≤ 9)
    · exact ⟨8,9,m8,m9,c8.1,c8.2,rfl⟩
    by_cases c17 : (17 < a ∨ b ≤ 17) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨17,18,m17,m18,c17.1,c17.2,rfl⟩
    by_cases c20 : (20 < a ∨ b ≤ 20) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨20,21,m20,m21,c20.1,c20.2,rfl⟩
    by_cases c21 : (21 < a ∨ b ≤ 21) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨21,22,m21,m22,c21.1,c21.2,rfl⟩
    omega
  by_cases q2 : d = 2
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (2 < a ∨ b ≤ 2)
    · exact ⟨0,2,m0,m2,c0.1,c0.2,rfl⟩
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (3 < a ∨ b ≤ 3)
    · exact ⟨1,3,m1,m3,c1.1,c1.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (8 < a ∨ b ≤ 8)
    · exact ⟨6,8,m6,m8,c6.1,c6.2,rfl⟩
    by_cases c18 : (18 < a ∨ b ≤ 18) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨18,20,m18,m20,c18.1,c18.2,rfl⟩
    by_cases c20 : (20 < a ∨ b ≤ 20) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨20,22,m20,m22,c20.1,c20.2,rfl⟩
    omega
  by_cases q3 : d = 3
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (3 < a ∨ b ≤ 3)
    · exact ⟨0,3,m0,m3,c0.1,c0.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (6 < a ∨ b ≤ 6)
    · exact ⟨3,6,m3,m6,c3.1,c3.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (9 < a ∨ b ≤ 9)
    · exact ⟨6,9,m6,m9,c6.1,c6.2,rfl⟩
    by_cases c17 : (17 < a ∨ b ≤ 17) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨17,20,m17,m20,c17.1,c17.2,rfl⟩
    by_cases c18 : (18 < a ∨ b ≤ 18) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨18,21,m18,m21,c18.1,c18.2,rfl⟩
    omega
  by_cases q4 : d = 4
  · subst d
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (6 < a ∨ b ≤ 6)
    · exact ⟨2,6,m2,m6,c2.1,c2.2,rfl⟩
    by_cases c9 : (9 < a ∨ b ≤ 9) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨9,13,m9,m13,c9.1,c9.2,rfl⟩
    by_cases c13 : (13 < a ∨ b ≤ 13) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨13,17,m13,m17,c13.1,c13.2,rfl⟩
    by_cases c17 : (17 < a ∨ b ≤ 17) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨17,21,m17,m21,c17.1,c17.2,rfl⟩
    by_cases c18 : (18 < a ∨ b ≤ 18) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨18,22,m18,m22,c18.1,c18.2,rfl⟩
    omega
  by_cases q5 : d = 5
  · subst d
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (6 < a ∨ b ≤ 6)
    · exact ⟨1,6,m1,m6,c1.1,c1.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (8 < a ∨ b ≤ 8)
    · exact ⟨3,8,m3,m8,c3.1,c3.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨8,13,m8,m13,c8.1,c8.2,rfl⟩
    by_cases c13 : (13 < a ∨ b ≤ 13) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨13,18,m13,m18,c13.1,c13.2,rfl⟩
    by_cases c17 : (17 < a ∨ b ≤ 17) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨17,22,m17,m22,c17.1,c17.2,rfl⟩
    omega
  by_cases q6 : d = 6
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (6 < a ∨ b ≤ 6)
    · exact ⟨0,6,m0,m6,c0.1,c0.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (8 < a ∨ b ≤ 8)
    · exact ⟨2,8,m2,m8,c2.1,c2.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (9 < a ∨ b ≤ 9)
    · exact ⟨3,9,m3,m9,c3.1,c3.2,rfl⟩
    omega
  by_cases q7 : d = 7
  · subst d
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (8 < a ∨ b ≤ 8)
    · exact ⟨1,8,m1,m8,c1.1,c1.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (9 < a ∨ b ≤ 9)
    · exact ⟨2,9,m2,m9,c2.1,c2.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨6,13,m6,m13,c6.1,c6.2,rfl⟩
    by_cases c13 : (13 < a ∨ b ≤ 13) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨13,20,m13,m20,c13.1,c13.2,rfl⟩
    omega
  by_cases q8 : d = 8
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (8 < a ∨ b ≤ 8)
    · exact ⟨0,8,m0,m8,c0.1,c0.2,rfl⟩
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (9 < a ∨ b ≤ 9)
    · exact ⟨1,9,m1,m9,c1.1,c1.2,rfl⟩
    by_cases c9 : (9 < a ∨ b ≤ 9) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨9,17,m9,m17,c9.1,c9.2,rfl⟩
    by_cases c13 : (13 < a ∨ b ≤ 13) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨13,21,m13,m21,c13.1,c13.2,rfl⟩
    omega
  by_cases q9 : d = 9
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (9 < a ∨ b ≤ 9)
    · exact ⟨0,9,m0,m9,c0.1,c0.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨8,17,m8,m17,c8.1,c8.2,rfl⟩
    by_cases c9 : (9 < a ∨ b ≤ 9) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨9,18,m9,m18,c9.1,c9.2,rfl⟩
    by_cases c13 : (13 < a ∨ b ≤ 13) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨13,22,m13,m22,c13.1,c13.2,rfl⟩
    omega
  by_cases q10 : d = 10
  · subst d
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨3,13,m3,m13,c3.1,c3.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨8,18,m8,m18,c8.1,c8.2,rfl⟩
    omega
  by_cases q11 : d = 11
  · subst d
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨2,13,m2,m13,c2.1,c2.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨6,17,m6,m17,c6.1,c6.2,rfl⟩
    by_cases c9 : (9 < a ∨ b ≤ 9) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨9,20,m9,m20,c9.1,c9.2,rfl⟩
    omega
  by_cases q12 : d = 12
  · subst d
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨1,13,m1,m13,c1.1,c1.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨6,18,m6,m18,c6.1,c6.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨8,20,m8,m20,c8.1,c8.2,rfl⟩
    by_cases c9 : (9 < a ∨ b ≤ 9) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨9,21,m9,m21,c9.1,c9.2,rfl⟩
    omega
  by_cases q13 : d = 13
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (13 < a ∨ b ≤ 13)
    · exact ⟨0,13,m0,m13,c0.1,c0.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨8,21,m8,m21,c8.1,c8.2,rfl⟩
    by_cases c9 : (9 < a ∨ b ≤ 9) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨9,22,m9,m22,c9.1,c9.2,rfl⟩
    omega
  by_cases q14 : d = 14
  · subst d
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨3,17,m3,m17,c3.1,c3.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨6,20,m6,m20,c6.1,c6.2,rfl⟩
    by_cases c8 : (8 < a ∨ b ≤ 8) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨8,22,m8,m22,c8.1,c8.2,rfl⟩
    omega
  by_cases q15 : d = 15
  · subst d
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨2,17,m2,m17,c2.1,c2.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨3,18,m3,m18,c3.1,c3.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨6,21,m6,m21,c6.1,c6.2,rfl⟩
    omega
  by_cases q16 : d = 16
  · subst d
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨1,17,m1,m17,c1.1,c1.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨2,18,m2,m18,c2.1,c2.2,rfl⟩
    by_cases c6 : (6 < a ∨ b ≤ 6) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨6,22,m6,m22,c6.1,c6.2,rfl⟩
    omega
  by_cases q17 : d = 17
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (17 < a ∨ b ≤ 17)
    · exact ⟨0,17,m0,m17,c0.1,c0.2,rfl⟩
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨1,18,m1,m18,c1.1,c1.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨3,20,m3,m20,c3.1,c3.2,rfl⟩
    omega
  by_cases q18 : d = 18
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (18 < a ∨ b ≤ 18)
    · exact ⟨0,18,m0,m18,c0.1,c0.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨2,20,m2,m20,c2.1,c2.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨3,21,m3,m21,c3.1,c3.2,rfl⟩
    omega
  by_cases q19 : d = 19
  · subst d
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨1,20,m1,m20,c1.1,c1.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨2,21,m2,m21,c2.1,c2.2,rfl⟩
    by_cases c3 : (3 < a ∨ b ≤ 3) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨3,22,m3,m22,c3.1,c3.2,rfl⟩
    omega
  by_cases q20 : d = 20
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (20 < a ∨ b ≤ 20)
    · exact ⟨0,20,m0,m20,c0.1,c0.2,rfl⟩
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨1,21,m1,m21,c1.1,c1.2,rfl⟩
    by_cases c2 : (2 < a ∨ b ≤ 2) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨2,22,m2,m22,c2.1,c2.2,rfl⟩
    omega
  by_cases q21 : d = 21
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (21 < a ∨ b ≤ 21)
    · exact ⟨0,21,m0,m21,c0.1,c0.2,rfl⟩
    by_cases c1 : (1 < a ∨ b ≤ 1) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨1,22,m1,m22,c1.1,c1.2,rfl⟩
    omega
  by_cases q22 : d = 22
  · subst d
    by_cases c0 : (0 < a ∨ b ≤ 0) ∧ (22 < a ∨ b ≤ 22)
    · exact ⟨0,22,m0,m22,c0.1,c0.2,rfl⟩
    omega
  omega

#print axioms valid22
#print axioms size22
#print axioms witness22
end Burst
