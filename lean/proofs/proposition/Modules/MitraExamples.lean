import MitraModel

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace MitraTopology

variable {d : ℕ}

theorem projection_posSemidef {P : Effect d} (hP : P.IsHermitian) (hPP : P * P = P) :
    P.PosSemidef := by
  simpa only [hP.eq, hPP] using posSemidef_conjTranspose_mul_self P

theorem projection_complement_posSemidef {P : Effect d}
    (hP : P.IsHermitian) (hPP : P * P = P) : (1 - P).PosSemidef := by
  apply projection_posSemidef
  · simp [Matrix.IsHermitian, hP.eq]
  · simp only [sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel

/-- Two noncommuting projections on the first two coordinate directions. -/
theorem exists_noncommuting_projections (d : ℕ) (hd : 2 ≤ d) :
    ∃ P Q : Effect d, P.IsHermitian ∧ P * P = P ∧ Q.IsHermitian ∧ Q * Q = Q ∧
      P * Q ≠ Q * P := by
  let p : Fin d := ⟨0, by omega⟩
  let q : Fin d := ⟨1, by omega⟩
  have hpq : p ≠ q := by
    intro h
    exact Nat.zero_ne_one (congrArg Fin.val h)
  let u : Fin d → ℂ := Pi.single p 1
  let v : Fin d → ℂ := Pi.single q 1
  let w := u + v
  let P := Matrix.diagonal u
  let Q := (1 / 2 : ℂ) • vecMulVec w (star w)
  have hw : star w ⬝ᵥ w = 2 := by
    simp [w, u, v, star_add, dotProduct_add, hpq, Ne.symm hpq]
    norm_num
  have hP : P.IsHermitian := by
    unfold P u
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = p <;> simp [hi]
  have hPP : P * P = P := by
    rw [show P = diagonal u from rfl, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = p <;> simp [u, hi]
  have hQ : Q.IsHermitian := by
    simp [Q, IsHermitian, conjTranspose_smul, conjTranspose_vecMulVec]
  have hQQ : Q * Q = Q := by
    simp only [Q, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, hw, smul_smul]
    rw [vecMulVec_smul, smul_smul]
    norm_num
  refine ⟨P, Q, hP, hPP, hQ, hQQ, ?_⟩
  intro hcomm
  have h := congrArg (fun A : Effect d => A p q) hcomm
  change (diagonal u * Q) p q = (Q * diagonal u) p q at h
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Q, w, u, v, hpq,
    Ne.symm hpq, Matrix.vecMulVec_apply] at h

private theorem single_effect_pos {k : ℕ} (j i : Fin k) {X : Effect d}
    (hX : X.PosSemidef) : ((Pi.single j X : Fin k → Effect d) i).PosSemidef := by
  by_cases h : i = j
  · simpa [h] using hX
  · simpa [Pi.single_apply, h] using (Matrix.PosSemidef.zero : (0 : Effect d).PosSemidef)

/-- A binary projection-valued measurement, padded with zero effects. -/
def binaryPovm (k : ℕ) (hk : 2 ≤ k) (P : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) : POVM d k := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  refine ⟨Pi.single a P + Pi.single b (1 - P), fun i => ?_, ?_⟩
  · exact (single_effect_pos a i (projection_posSemidef hP hPP)).add
      (single_effect_pos b i (projection_complement_posSemidef hP hPP))
  · simp [Finset.sum_add_distrib, add_sub_cancel]

theorem binaryPovm_first (k : ℕ) (hk : 2 ≤ k) (P : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    (binaryPovm k hk P hP hPP).val ⟨0, by omega⟩ = P := by
  simp [binaryPovm, Fin.ext_iff]

theorem binaryPovm_second (k : ℕ) (hk : 2 ≤ k) (P : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) :
    (binaryPovm k hk P hP hPP).val ⟨1, by omega⟩ = 1 - P := by
  simp [binaryPovm, Fin.ext_iff]

theorem binaryPovm_padding (k : ℕ) (hk : 2 ≤ k) (P : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) (i : Fin k) (hi : 2 ≤ i.val) :
    (binaryPovm k hk P hP hPP).val i = 0 := by
  have h₀ : i.val ≠ 0 := by omega
  have h₁ : i.val ≠ 1 := by omega
  simp [binaryPovm, Fin.ext_iff, h₀, h₁]

private theorem half_nonneg : (0 : ℂ) ≤ (2 : ℂ)⁻¹ := by
  apply Complex.nonneg_iff.mpr
  norm_num [Complex.inv_re, Complex.inv_im]

/-- Two half-scale projections and the remaining positive effect, padded with zeros. -/
noncomputable def ternaryPovm (k : ℕ) (hk : 3 ≤ k) (P Q : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) : POVM d k := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨1, by omega⟩
  let c : Fin k := ⟨2, by omega⟩
  let r := (2 : ℂ)⁻¹
  let R := r • (1 - P + (1 - Q))
  refine ⟨Pi.single a (r • P) + Pi.single b (r • Q) + Pi.single c R, fun i => ?_, ?_⟩
  · exact ((single_effect_pos a i ((projection_posSemidef hP hPP).smul half_nonneg)).add
      (single_effect_pos b i ((projection_posSemidef hQ hQQ).smul half_nonneg))).add
      (single_effect_pos c i (((projection_complement_posSemidef hP hPP).add
        (projection_complement_posSemidef hQ hQQ)).smul half_nonneg))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, R]
    rw [← smul_add, ← smul_add]
    rw [show P + Q + (1 - P + (1 - Q)) = (2 : ℂ) • (1 : Effect d) by
      rw [two_smul]
      abel]
    rw [smul_smul]
    simp [r]

theorem ternaryPovm_first (k : ℕ) (hk : 3 ≤ k) (P Q : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (ternaryPovm k hk P Q hP hPP hQ hQQ).val ⟨0, by omega⟩ = (2 : ℂ)⁻¹ • P := by
  simp [ternaryPovm, Fin.ext_iff]

theorem ternaryPovm_second (k : ℕ) (hk : 3 ≤ k) (P Q : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (ternaryPovm k hk P Q hP hPP hQ hQQ).val ⟨1, by omega⟩ = (2 : ℂ)⁻¹ • Q := by
  simp [ternaryPovm, Fin.ext_iff]

theorem ternaryPovm_third (k : ℕ) (hk : 3 ≤ k) (P Q : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (ternaryPovm k hk P Q hP hPP hQ hQQ).val ⟨2, by omega⟩ =
      1 - (2 : ℂ)⁻¹ • (P + Q) := by
  simp only [ternaryPovm, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  norm_num only [Nat.reduceEqDiff, ite_false, ite_true, zero_add]
  have h : (1 / 2 : ℂ) • ((1 : Effect d) + 1) = 1 := by
    rw [← two_smul ℂ, smul_smul]
    norm_num
  rw [show (1 : Effect d) - P + (1 - Q) = (1 + 1) - (P + Q) by abel, smul_sub, h]

theorem ternaryPovm_padding (k : ℕ) (hk : 3 ≤ k) (P Q : Effect d)
    (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (i : Fin k) (hi : 3 ≤ i.val) :
    (ternaryPovm k hk P Q hP hPP hQ hQQ).val i = 0 := by
  have h₀ : i.val ≠ 0 := by omega
  have h₁ : i.val ≠ 1 := by omega
  have h₂ : i.val ≠ 2 := by omega
  simp [ternaryPovm, Fin.ext_iff, h₀, h₁, h₂]

end MitraTopology
