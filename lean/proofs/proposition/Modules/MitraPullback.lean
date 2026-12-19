import MitraModel

open Matrix
open scoped BigOperators Matrix ComplexOrder

namespace MitraTopology

variable {d : ℕ} {out : Type} [Fintype out]

/-- Pull an output effect back to the input via the trace pairing. -/
def pullChoi (J : Choi d out) (E : Matrix out out ℂ) : Effect d :=
  Matrix.of fun i j => ∑ a : out, ∑ b : out, J (j,a) (i,b) * E b a

theorem trace_applyChoi_mul_eq (J : Choi d out) (ρ : Effect d) (E : Matrix out out ℂ) :
    (applyChoi J ρ * E).trace = (ρ * pullChoi J E).trace := by
  simp only [applyChoi, pullChoi, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    (∑ a : out, ∑ b : out, ∑ i : Fin d, ∑ j : Fin d, ρ i j * J (i,a) (j,b) * E b a) =
        ∑ a : out, ∑ i : Fin d, ∑ b : out, ∑ j : Fin d, ρ i j * J (i,a) (j,b) * E b a :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ i : Fin d, ∑ a : out, ∑ b : out, ∑ j : Fin d, ρ i j * J (i,a) (j,b) * E b a :=
      Finset.sum_comm
    _ = ∑ i : Fin d, ∑ a : out, ∑ j : Fin d, ∑ b : out, ρ i j * J (i,a) (j,b) * E b a :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ a : out, ∑ b : out, ρ i j * J (i,a) (j,b) * E b a :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := by simp only [mul_assoc]

theorem pullChoi_add_left (J K : Choi d out) (E : Matrix out out ℂ) :
    pullChoi (J + K) E = pullChoi J E + pullChoi K E := by
  ext i j
  simp [pullChoi, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem pullChoi_add_right (J : Choi d out) (E F : Matrix out out ℂ) :
    pullChoi J (E + F) = pullChoi J E + pullChoi J F := by
  ext i j
  simp [pullChoi, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem pullChoi_smul_left (c : ℂ) (J : Choi d out) (E : Matrix out out ℂ) :
    pullChoi (c • J) E = c • pullChoi J E := by
  ext i j
  simp [pullChoi, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem pullChoi_smul_right (J : Choi d out) (c : ℂ) (E : Matrix out out ℂ) :
    pullChoi J (c • E) = c • pullChoi J E := by
  ext i j
  simp [pullChoi, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem pullChoi_sum_left {κ : Type*} [Fintype κ] (J : κ → Choi d out)
    (E : Matrix out out ℂ) :
    pullChoi (∑ k, J k) E = ∑ k, pullChoi (J k) E := by
  classical
  ext i j
  simp only [pullChoi, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  calc
    (∑ a : out, ∑ b : out, ∑ k : κ, J k (j,a) (i,b) * E b a) =
        ∑ a : out, ∑ k : κ, ∑ b : out, J k (j,a) (i,b) * E b a :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem pullChoi_sum_right {κ : Type*} [Fintype κ] (J : Choi d out)
    (E : κ → Matrix out out ℂ) :
    pullChoi J (∑ k, E k) = ∑ k, pullChoi J (E k) := by
  classical
  ext i j
  simp only [pullChoi, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]
  calc
    (∑ a : out, ∑ b : out, ∑ k : κ, J (j,a) (i,b) * E k b a) =
        ∑ a : out, ∑ k : κ, ∑ b : out, J (j,a) (i,b) * E k b a :=
      Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem pullChoi_vecMulVec (v : Fin d × out → ℂ) (E : Matrix out out ℂ) :
    let K : Matrix out (Fin d) ℂ := fun a i => v (i,a)
    pullChoi (Matrix.vecMulVec v (star v)) E = Kᴴ * E * K := by
  intro K
  ext i j
  change (∑ a : out, ∑ b : out, v (j,a) * star (v (i,b)) * E b a) = (Kᴴ * E * K) i j
  have hmul : (Kᴴ * E * K) i j =
      ∑ a : out, (∑ b : out, star (v (i,b)) * E b a) * v (j,a) := rfl
  rw [hmul]
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pullChoi_posSemidef {J : Choi d out} {E : Matrix out out ℂ}
    (hJ : J.PosSemidef) (hE : E.PosSemidef) : (pullChoi J E).PosSemidef := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hJ
  rw [pullChoi_sum_left]
  apply Matrix.posSemidef_sum
  intro k _
  rw [pullChoi_vecMulVec]
  exact hE.conjTranspose_mul_mul_same _

theorem pullChoi_one_of_tracePreserving [DecidableEq out]
    {J : Choi d out} (hJ : TracePreserving J) : pullChoi J 1 = 1 := by
  classical
  ext i j
  simp only [pullChoi, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := hJ j i
  simpa [Matrix.one_apply, eq_comm] using h

end MitraTopology
