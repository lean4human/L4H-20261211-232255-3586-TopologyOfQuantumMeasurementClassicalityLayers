import MitraModel

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder InnerProductSpace

namespace MitraTopology

/-- A positive summand of an orthogonal projection is supported on its range. -/
theorem positive_summand_supported {d : ℕ} (P A : Effect d)
    (hP : Pᴴ = P) (hPP : P * P = P) (hA : A.PosSemidef) (hPA : (P - A).PosSemidef) :
    P * A = A ∧ A * P = A := by
  let T : Effect d := 1 - P
  have hT : Tᴴ = T := by simp [T, hP]
  have hTP : T * P = 0 := by
    simp [T, sub_mul, hPP]
  have h1 := hA.conjTranspose_mul_mul_same T
  have h2 := hPA.conjTranspose_mul_mul_same T
  rw [hT] at h1 h2
  have hzero : T * A * T = 0 := by
    have he : T * (P - A) * T = -(T * A * T) := by
      rw [mul_sub T P A, hTP, zero_sub, neg_mul]
    rw [he] at h2
    exact le_antisymm (neg_nonneg.mp h2.nonneg) h1.nonneg
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  change A = Sᴴ * S at hS
  have hz : (S * T)ᴴ * (S * T) = 0 := by
    rw [Matrix.conjTranspose_mul, hT, ← Matrix.mul_assoc, Matrix.mul_assoc T, ← hS]
    exact hzero
  have hST : S * T = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hz
  have hAT : A * T = 0 := by rw [hS, Matrix.mul_assoc, hST, Matrix.mul_zero]
  have hAP : A * P = A := by
    dsimp only [T] at hAT
    rw [mul_sub, Matrix.mul_one, sub_eq_zero] at hAT
    exact hAT.symm
  have hAP' := congrArg Matrix.conjTranspose hAP
  rw [Matrix.conjTranspose_mul, hP, hA.isHermitian.eq] at hAP'
  exact ⟨hAP', hAP⟩

/-- A positive joint refinement of a sharp effect and another effect makes them commute. -/
theorem commutes_of_positive_split {d : ℕ} (P Q A B : Effect d)
    (hP : Pᴴ = P) (hPP : P * P = P)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hPA : (P - A).PosSemidef) (hPB : (1 - P - B).PosSemidef) (hQ : A + B = Q) :
    P * Q = Q * P := by
  obtain ⟨hPA', hAP⟩ := positive_summand_supported P A hP hPP hA hPA
  have hPC : (1 - P)ᴴ = 1 - P := by simp [hP]
  have hPC2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  obtain ⟨hCB, hBC⟩ := positive_summand_supported (1 - P) B hPC hPC2 hB hPB
  have hPB' : P * B = 0 := by
    rwa [sub_mul, Matrix.one_mul, sub_eq_self] at hCB
  have hBP : B * P = 0 := by
    rwa [mul_sub, Matrix.mul_one, sub_eq_self] at hBC
  rw [← hQ, mul_add, add_mul, hPA', hAP, hPB', hBP]

def vectorState {d : ℕ} (x : Fin d → ℂ) : Effect d :=
  Matrix.vecMulVec x (star x)

theorem trace_vectorState_mul {d : ℕ} (x : Fin d → ℂ) (A : Effect d) :
    (vectorState x * A).trace = (star x) ⬝ᵥ (A *ᵥ x) := by
  simp only [vectorState, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem trace_vectorState {d : ℕ} (x : Fin d → ℂ) :
    (vectorState x).trace = ∑ i, (‖x i‖ ^ 2 : ℂ) := by
  rw [vectorState, Matrix.trace_vecMulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _

private theorem trace_vectorState_ne_zero {d : ℕ} (x : Fin d → ℂ) (hx : x ≠ 0) :
    (vectorState x).trace ≠ 0 := by
  rw [trace_vectorState]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hpos : 0 < ∑ j : Fin d, ‖x j‖ ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  exact_mod_cast hpos.ne'

/-- Density matrices separate matrix effects by the trace pairing. -/
theorem density_trace_separates {d : ℕ} (A B : Effect d)
    (h : ∀ ρ, Density ρ → (ρ * A).trace = (ρ * B).trace) : A = B := by
  apply Matrix.toEuclideanLin.injective
  apply (ext_inner_map _ _).mp
  intro v
  let x := v.ofLp
  suffices hs : (star x) ⬝ᵥ (A *ᵥ x) = (star x) ⬝ᵥ (B *ᵥ x) by
    have hinner (M : Effect d) : ⟪M.toEuclideanLin v, v⟫_ℂ = star ((star x) ⬝ᵥ (M *ᵥ x)) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, star_sum, star_mul,
        Pi.star_apply, star_star]
      apply Finset.sum_congr rfl
      intro i _
      change x i * star ((M *ᵥ x) i) = star ((M *ᵥ x) i) * x i
      exact mul_comm _ _
    rw [hinner, hinner, hs]
  by_cases hx : x = 0
  · simp [hx]
  let X := vectorState x
  let s := X.trace
  have hs0 : s ≠ 0 := trace_vectorState_ne_zero x hx
  have hsnonneg : 0 ≤ s := (Matrix.posSemidef_vecMulVec_self_star x).trace_nonneg
  have hρ : Density (s⁻¹ • X) := by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star x).smul (inv_nonneg.mpr hsnonneg), ?_⟩
    rw [Matrix.trace_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hs0
  have hh := h _ hρ
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at hh
  have htrace : (X * A).trace = (X * B).trace := mul_left_cancel₀ (inv_ne_zero hs0) hh
  simpa only [X, trace_vectorState_mul] using htrace

end MitraTopology
