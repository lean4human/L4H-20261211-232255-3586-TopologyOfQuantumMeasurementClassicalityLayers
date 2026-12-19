import MitraPullback
import MitraObstruction

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace MitraTopology

variable {d : ℕ}

private theorem projection_posSemidef (P : Effect d) (hP : Pᴴ = P) (hPP : P * P = P) :
    P.PosSemidef := by
  simpa only [hP, hPP] using Matrix.posSemidef_conjTranspose_mul_self P

private theorem complement_posSemidef (P : Effect d) (hP : Pᴴ = P) (hPP : P * P = P) :
    (1 - P).PosSemidef := by
  apply projection_posSemidef
  · simp [hP]
  · simp only [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]
    abel

/-- Sharp effects separately preserved on the two outputs must commute. -/
theorem commute_of_choi_preserves_projections {J : Choi d (Output d)} {P Q : Effect d}
    (hJ : J.PosSemidef) (hTP : TracePreserving J)
    (hP : Pᴴ = P) (hPP : P * P = P) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hleft : ∀ ρ, Density ρ → preservesLeft J ρ P)
    (hright : ∀ ρ, Density ρ → preservesRight J ρ Q) :
    P * Q = Q * P := by
  have hLP : pullChoi J (P ⊗ₖ (1 : Effect d)) = P := by
    apply density_trace_separates
    intro ρ hρ
    rw [← trace_applyChoi_mul_eq]
    exact hleft ρ hρ
  have hRQ : pullChoi J ((1 : Effect d) ⊗ₖ Q) = Q := by
    apply density_trace_separates
    intro ρ hρ
    rw [← trace_applyChoi_mul_eq]
    exact hright ρ hρ
  let A := pullChoi J (P ⊗ₖ Q)
  let B := pullChoi J ((1 - P) ⊗ₖ Q)
  have hA : A.PosSemidef := pullChoi_posSemidef hJ
    ((projection_posSemidef P hP hPP).kronecker (projection_posSemidef Q hQ hQQ))
  have hB : B.PosSemidef := pullChoi_posSemidef hJ
    ((complement_posSemidef P hP hPP).kronecker (projection_posSemidef Q hQ hQQ))
  have hAB : A + B = Q := by
    dsimp only [A, B]
    have hc : P + (1 - P) = 1 := by abel
    rw [← pullChoi_add_right, ← Matrix.add_kronecker, hc, hRQ]
  have hrem (T : Effect d) :
      pullChoi J (T ⊗ₖ (1 - Q)) + pullChoi J (T ⊗ₖ Q) =
        pullChoi J (T ⊗ₖ (1 : Effect d)) := by
    rw [← pullChoi_add_right, ← Matrix.kronecker_add, sub_add_cancel]
  have hPA : (P - A).PosSemidef := by
    have heq : P - A = pullChoi J (P ⊗ₖ (1 - Q)) := by
      exact sub_eq_iff_eq_add.mpr (hLP.symm.trans (hrem P).symm)
    rw [heq]
    exact pullChoi_posSemidef hJ
      ((projection_posSemidef P hP hPP).kronecker (complement_posSemidef Q hQ hQQ))
  have hLC : pullChoi J ((1 - P) ⊗ₖ (1 : Effect d)) = 1 - P := by
    apply eq_sub_iff_add_eq.mpr
    conv_lhs => arg 2; rw [← hLP]
    rw [← pullChoi_add_right, ← Matrix.add_kronecker, sub_add_cancel,
      Matrix.one_kronecker_one, pullChoi_one_of_tracePreserving hTP]
  have hPB : (1 - P - B).PosSemidef := by
    have heq : 1 - P - B = pullChoi J ((1 - P) ⊗ₖ (1 - Q)) := by
      exact sub_eq_iff_eq_add.mpr (hLC.symm.trans (hrem (1 - P)).symm)
    rw [heq]
    exact pullChoi_posSemidef hJ
      ((complement_posSemidef P hP hPP).kronecker (complement_posSemidef Q hQ hQQ))
  exact commutes_of_positive_split P Q A B hP hPP hA hB hPA hPB hAB

theorem commute_of_oneSideBroadcastable_sharp {m n : ℕ} {p : MeasurementPair d m n}
    (x : Fin m) (y : Fin n)
    (hP : (p.1.val x)ᴴ = p.1.val x) (hPP : p.1.val x * p.1.val x = p.1.val x)
    (hQ : (p.2.val y)ᴴ = p.2.val y) (hQQ : p.2.val y * p.2.val y = p.2.val y)
    (h : p ∈ OneSideBroadcastable d m n) :
    p.1.val x * p.2.val y = p.2.val y * p.1.val x := by
  obtain ⟨J, hJ, hTP, h⟩ := h
  exact commute_of_choi_preserves_projections hJ hTP hP hPP hQ hQQ
    (fun ρ hρ => (h ρ hρ).1 x) (fun ρ hρ => (h ρ hρ).2 y)

/-- An instrument preserving a sharp effect can jointly refine it with the
measured effect, so sharp measured and preserved effects commute. -/
theorem commute_of_measuresWithoutDisturbing_sharp {m n : ℕ}
    {A : Fin m → Effect d} {B : Fin n → Effect d} (x : Fin m) (y : Fin n)
    (hP : (A x)ᴴ = A x) (hPP : A x * A x = A x)
    (hQ : (B y)ᴴ = B y) (hQQ : B y * B y = B y)
    (h : MeasuresWithoutDisturbing A B) :
    A x * B y = B y * A x := by
  obtain ⟨J, hJ, hTP, h⟩ := h
  let S : Choi d (Fin d) := ∑ z ∈ Finset.univ.erase x, J z
  have hsum : J x + S = ∑ z, J z := Finset.add_sum_erase _ _ (Finset.mem_univ x)
  have hS : S.PosSemidef := Matrix.posSemidef_sum _ (fun z _ => hJ z)
  let P := A x
  let Q := B y
  let U := pullChoi (J x) Q
  let V := pullChoi S Q
  have hP1 : pullChoi (J x) 1 = P := by
    apply density_trace_separates
    intro ρ hρ
    rw [← trace_applyChoi_mul_eq, Matrix.mul_one]
    exact (h ρ hρ).1 x
  have hQ1 : pullChoi (∑ z, J z) Q = Q := by
    apply density_trace_separates
    intro ρ hρ
    rw [← trace_applyChoi_mul_eq]
    exact (h ρ hρ).2 y
  have hUV : U + V = Q := by
    dsimp only [U, V]
    rw [← pullChoi_add_left, hsum, hQ1]
  have hS1 : pullChoi S 1 = 1 - P := by
    apply eq_sub_iff_add_eq.mpr
    rw [← hP1, ← pullChoi_add_left, add_comm S (J x), hsum,
      pullChoi_one_of_tracePreserving hTP]
  have hrem (K : Choi d (Fin d)) :
      pullChoi K (1 - Q) + pullChoi K Q = pullChoi K 1 := by
    rw [← pullChoi_add_right, sub_add_cancel]
  have hPU : (P - U).PosSemidef := by
    have he : P - U = pullChoi (J x) (1 - Q) := by
      rw [sub_eq_iff_eq_add, ← hP1]
      exact (hrem (J x)).symm
    rw [he]
    exact pullChoi_posSemidef (hJ x) (complement_posSemidef Q hQ hQQ)
  have hPV : (1 - P - V).PosSemidef := by
    have he : 1 - P - V = pullChoi S (1 - Q) := by
      rw [sub_eq_iff_eq_add, ← hS1]
      exact (hrem S).symm
    rw [he]
    exact pullChoi_posSemidef hS (complement_posSemidef Q hQ hQQ)
  have hQpos := projection_posSemidef Q hQ hQQ
  exact commutes_of_positive_split P Q U V hP hPP
    (pullChoi_posSemidef (hJ x) hQpos) (pullChoi_posSemidef hS hQpos) hPU hPV hUV

end MitraTopology
