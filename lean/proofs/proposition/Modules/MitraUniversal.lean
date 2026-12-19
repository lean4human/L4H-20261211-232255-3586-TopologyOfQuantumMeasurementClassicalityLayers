import MitraModel

open scoped BigOperators Matrix Kronecker ComplexOrder
open Matrix

namespace MitraTopology

section KrausWitnesses

variable {d : ℕ} {out : Type} {κ : Type*} [Fintype κ] [Fintype out]

private def choiOfKraus (K : κ → Matrix out (Fin d) ℂ) : Choi d out :=
  ∑ k, Matrix.vecMulVec (fun z => K k z.2 z.1) (star fun z => K k z.2 z.1)

private theorem choiOfKraus_pos (K : κ → Matrix out (Fin d) ℂ) :
    (choiOfKraus K).PosSemidef :=
  Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_vecMulVec_self_star _)

private theorem choiOfKraus_tracePreserving (K : κ → Matrix out (Fin d) ℂ)
    (hK : (∑ k, (K k)ᴴ * K k) = 1) : TracePreserving (choiOfKraus K) := by
  intro i j
  have h := congrArg (fun X : Effect d => X j i) hK
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h
  unfold choiOfKraus
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, ∑ a, star (K k a j) * K k a i := by
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => mul_comm _ _
    _ = _ := by rw [h]; simp [Matrix.one_apply, eq_comm]

omit [Fintype out] in
private theorem applyChoi_choiOfKraus (K : κ → Matrix out (Fin d) ℂ) (ρ : Effect d) :
    applyChoi (choiOfKraus K) ρ = ∑ k, K k * ρ * (K k)ᴴ := by
  ext a b
  simp only [applyChoi, Matrix.of_apply, choiOfKraus, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i : Fin d, ∑ k, ∑ j : Fin d, ρ i j * (K k a i * star (K k b j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i : Fin d, ∑ j : Fin d, ρ i j * (K k a i * star (K k b j)) := by
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i : Fin d, ∑ j : Fin d, ρ j i * (K k a j * star (K k b i)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
    _ = _ := by
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring

private theorem kraus_trace (K : κ → Matrix out (Fin d) ℂ) (ρ : Effect d)
    (E : Matrix out out ℂ) :
    (applyChoi (choiOfKraus K) ρ * E).trace =
      (ρ * ∑ k, (K k)ᴴ * E * K k).trace := by
  rw [applyChoi_choiOfKraus, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = Matrix.trace (K k * (ρ * ((K k)ᴴ * E))) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

end KrausWitnesses

section BasisWitnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def prepareLeft (q : ι) : Matrix (ι × ι) ι ℂ :=
  fun a i => if a = (q, i) then 1 else 0

private def prepareRight (q : ι) : Matrix (ι × ι) ι ℂ :=
  fun a i => if a = (i, q) then 1 else 0

private theorem prepareLeft_sandwich (q : ι) (X Y : Matrix ι ι ℂ) :
    (prepareLeft q)ᴴ * (X ⊗ₖ Y) * prepareLeft q = X q q • Y := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prepareLeft, apply_ite, star_one,
    star_zero, ite_mul, zero_mul, mul_zero, one_mul, mul_one]
  simp [Matrix.smul_apply, smul_eq_mul]

private theorem prepareRight_sandwich (q : ι) (X Y : Matrix ι ι ℂ) :
    (prepareRight q)ᴴ * (X ⊗ₖ Y) * prepareRight q = Y q q • X := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prepareRight, apply_ite, star_one,
    star_zero, ite_mul, zero_mul, mul_zero, one_mul, mul_one]
  simp [Matrix.smul_apply, smul_eq_mul, mul_comm]

private def basisCopy (i : ι) : Matrix (ι × ι) ι ℂ := Matrix.single (i, i) i 1

private def changeBasis (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * Uᴴ

private def copyKraus (U : Matrix ι ι ℂ) (i : ι) : Matrix (ι × ι) ι ℂ :=
  (U ⊗ₖ U) * basisCopy i * Uᴴ

private theorem copyKraus_sandwich (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (X Y : Matrix ι ι ℂ) (i : ι) :
    (copyKraus U i)ᴴ * (changeBasis U X ⊗ₖ changeBasis U Y) * copyKraus U i =
      changeBasis U (Matrix.single i i (X i i * Y i i)) := by
  let W := U ⊗ₖ U
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU,
      Matrix.one_kronecker_one]
  have hXY : changeBasis U X ⊗ₖ changeBasis U Y = W * (X ⊗ₖ Y) * Wᴴ := by
    simp only [changeBasis, W, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rw [hXY]
  simp only [copyKraus, ← show W = U ⊗ₖ U from rfl,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, changeBasis]
  calc
    _ = U * ((basisCopy i)ᴴ * ((Wᴴ * W) * (X ⊗ₖ Y) * (Wᴴ * W)) * basisCopy i) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, one_mul, mul_one]; simp [basisCopy]

private theorem sum_copyKraus_sandwich (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (X Y : Matrix ι ι ℂ) :
    (∑ i, (copyKraus U i)ᴴ * (changeBasis U X ⊗ₖ changeBasis U Y) * copyKraus U i) =
      changeBasis U (Matrix.diagonal fun i => X i i * Y i i) := by
  simp_rw [copyKraus_sandwich U hU]
  unfold changeBasis
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Matrix.sum_single_eq_diagonal]

private theorem changeBasis_one {U : Matrix ι ι ℂ} (hU : U * Uᴴ = 1) :
    changeBasis U 1 = 1 := by simpa [changeBasis] using hU

omit [DecidableEq ι] in
private theorem changeBasis_sub (U X Y : Matrix ι ι ℂ) :
    changeBasis U (X - Y) = changeBasis U X - changeBasis U Y := by
  simp [changeBasis, Matrix.mul_sub, Matrix.sub_mul]

omit [Fintype ι] in
private theorem singleton_effect (A : Fin 1 → Matrix ι ι ℂ) (hA : ∑ x, A x = 1)
    (x : Fin 1) : A x = 1 := by
  rw [Subsingleton.elim x 0]
  simpa using hA

private theorem small_povm_diagonal (n : ℕ) (hn₀ : 0 < n) (hn : n ≤ 2)
    (B : Fin n → Matrix ι ι ℂ) (hpos : ∀ x, (B x).PosSemidef) (hB : ∑ x, B x = 1) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ y, ∃ f : ι → ℂ, B y = changeBasis U (Matrix.diagonal f) := by
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · refine ⟨1, by simp, by simp, fun y => ⟨fun _ => 1, ?_⟩⟩
    simp [changeBasis, singleton_effect B hB]
  let h := (hpos 0).isHermitian
  let V := h.eigenvectorUnitary
  let U : Matrix ι ι ℂ := V
  have hleft : Uᴴ * U = 1 := Unitary.coe_star_mul_self V
  have hright : U * Uᴴ = 1 := Unitary.coe_mul_star_self V
  let f : ι → ℂ := fun i => (h.eigenvalues i : ℂ)
  have h0 : B 0 = changeBasis U (Matrix.diagonal f) := by
    exact h.spectral_theorem
  have hsum : B 0 + B 1 = 1 := by simpa [Fin.sum_univ_two] using hB
  have h1 : B 1 = 1 - B 0 := eq_sub_of_add_eq' hsum
  refine ⟨U, hleft, hright, fun y => ?_⟩
  fin_cases y
  · exact ⟨f, h0⟩
  · refine ⟨fun i => 1 - f i, ?_⟩
    change B 1 = _
    rw [h1, h0, ← changeBasis_one hright, ← changeBasis_sub]
    congr 1
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]

end BasisWitnesses

private theorem broadcast_of_common_diagonal {d m n : ℕ} (p : MeasurementPair d m n)
    (U : Effect d) (h₁ : Uᴴ * U = 1) (h₂ : U * Uᴴ = 1)
    (hA : ∀ x, ∃ f : Fin d → ℂ, p.1.val x = changeBasis U (diagonal f))
    (hB : ∀ y, ∃ f : Fin d → ℂ, p.2.val y = changeBasis U (diagonal f)) :
    p ∈ Broadcastable d m n := by
  let K := copyKraus U
  have hu := changeBasis_one h₂
  have htotal : (∑ i, (K i)ᴴ * K i) = 1 := by
    simpa [K, hu, Matrix.one_kronecker_one, Matrix.diagonal_one] using
      sum_copyKraus_sandwich U h₁ (1 : Effect d) 1
  have hpres (ρ : Effect d) (f : Fin d → ℂ) :
      preservesLeft (choiOfKraus K) ρ (changeBasis U (diagonal f)) ∧
      preservesRight (choiOfKraus K) ρ (changeBasis U (diagonal f)) := by
    constructor
    · unfold preservesLeft
      rw [kraus_trace]
      have he := sum_copyKraus_sandwich U h₁ (diagonal f) (1 : Effect d)
      simp only [hu, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_one] at he
      rw [he]
    · unfold preservesRight
      rw [kraus_trace]
      have he := sum_copyKraus_sandwich U h₁ (1 : Effect d) (diagonal f)
      simp only [hu, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, one_mul] at he
      rw [he]
  refine ⟨choiOfKraus K, choiOfKraus_pos K, choiOfKraus_tracePreserving K htotal, ?_⟩
  intro ρ _
  constructor
  · intro x
    obtain ⟨f, hf⟩ := hA x
    rw [hf]
    exact hpres ρ f
  · intro y
    obtain ⟨f, hf⟩ := hB y
    rw [hf]
    exact hpres ρ f

private theorem broadcast_dim_one {m n : ℕ} (p : MeasurementPair 1 m n) :
    p ∈ Broadcastable 1 m n := by
  have hdiag (E : Effect 1) : E = changeBasis 1 (diagonal fun _ => E 0 0) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [changeBasis]
  exact broadcast_of_common_diagonal p 1 (by simp) (by simp)
    (fun x => ⟨_, hdiag (p.1.val x)⟩) (fun y => ⟨_, hdiag (p.2.val y)⟩)

theorem broadcast_full_of_open {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : d = 1 ∨ (m = 1 ∧ n ≤ 2) ∨ (n = 1 ∧ m ≤ 2)) :
    Broadcastable d m n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  rcases h with (rfl | ⟨rfl, hn₂⟩ | ⟨rfl, hm₂⟩)
  · exact broadcast_dim_one p
  · obtain ⟨U, hU, hU', hB⟩ := small_povm_diagonal n hn hn₂ p.2.val p.2.prop.1 p.2.prop.2
    refine broadcast_of_common_diagonal p U hU hU' (fun x => ⟨fun _ => 1, ?_⟩) hB
    rw [singleton_effect p.1.val p.1.prop.2 x, Matrix.diagonal_one, changeBasis_one hU']
  · obtain ⟨U, hU, hU', hA⟩ := small_povm_diagonal m hm hm₂ p.1.val p.1.prop.1 p.1.prop.2
    refine broadcast_of_common_diagonal p U hU hU' hA (fun y => ⟨fun _ => 1, ?_⟩)
    rw [singleton_effect p.2.val p.2.prop.2 y, Matrix.diagonal_one, changeBasis_one hU']

theorem oneSide_full_of_open {d m n : ℕ} (hd : 0 < d) (h : d = 1 ∨ m = 1 ∨ n = 1) :
    OneSideBroadcastable d m n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  rcases h with (rfl | rfl | rfl)
  · obtain ⟨J, hJ, htp, hp⟩ := broadcast_dim_one p
    exact ⟨J, hJ, htp, fun ρ hρ =>
      ⟨fun x => ((hp ρ hρ).1 x).1, fun y => ((hp ρ hρ).2 y).2⟩⟩
  · let q : Fin d := ⟨0, hd⟩
    let K : Unit → Matrix (Output d) (Fin d) ℂ := fun _ => prepareLeft q
    have htp : (∑ k, (K k)ᴴ * K k) = 1 := by
      simpa [K, Matrix.one_kronecker_one] using prepareLeft_sandwich q (1 : Effect d) 1
    refine ⟨choiOfKraus K, choiOfKraus_pos K, choiOfKraus_tracePreserving K htp, ?_⟩
    intro ρ _
    constructor
    · intro x
      rw [singleton_effect p.1.val p.1.prop.2 x]
      rw [preservesLeft, Matrix.one_kronecker_one, kraus_trace]
      simp only [Matrix.mul_one]
      rw [htp, Matrix.mul_one]
    · intro y
      simp [preservesRight, kraus_trace, K, prepareLeft_sandwich]
  · let q : Fin d := ⟨0, hd⟩
    let K : Unit → Matrix (Output d) (Fin d) ℂ := fun _ => prepareRight q
    have htp : (∑ k, (K k)ᴴ * K k) = 1 := by
      simpa [K, Matrix.one_kronecker_one] using prepareRight_sandwich q (1 : Effect d) 1
    refine ⟨choiOfKraus K, choiOfKraus_pos K, choiOfKraus_tracePreserving K htp, ?_⟩
    intro ρ _
    constructor
    · intro x
      simp [preservesLeft, kraus_trace, K, prepareRight_sandwich]
    · intro y
      rw [singleton_effect p.2.val p.2.prop.2 y]
      rw [preservesRight, Matrix.one_kronecker_one, kraus_trace]
      simp only [Matrix.mul_one]
      rw [htp, Matrix.mul_one]

private theorem measure_singleton {d n : ℕ} (A : POVM d 1) (B : POVM d n) :
    MeasuresWithoutDisturbing A.val B.val := by
  let K : Unit → Effect d := fun _ => 1
  have hK : (∑ k, (K k)ᴴ * K k) = 1 := by simp [K]
  let C := choiOfKraus K
  have happly (ρ : Effect d) : applyChoi C ρ = ρ := by
    simp [C, applyChoi_choiOfKraus, K]
  refine ⟨fun _ => C, fun _ => choiOfKraus_pos K, ?_, ?_⟩
  · simpa using choiOfKraus_tracePreserving K hK
  · intro ρ _
    refine ⟨fun x => ?_, fun y => ?_⟩
    · rw [happly, singleton_effect A.val A.prop.2 x, Matrix.mul_one]
    · simpa using congrArg (fun M : Effect d => (M * B.val y).trace) (happly ρ)

private theorem applyChoi_replacement {d : ℕ} (A S ρ : Effect d) :
    applyChoi (Aᵀ ⊗ₖ S) ρ = (ρ * A).trace • S := by
  ext a b
  simp only [applyChoi, Matrix.of_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem measure_preserving_scalars {d m n : ℕ} (hd : 0 < d)
    (A : POVM d m) (B : POVM d n) (hB : ∀ y, ∃ c : ℂ, B.val y = c • (1 : Effect d)) :
    MeasuresWithoutDisturbing A.val B.val := by
  let q : Fin d := ⟨0, hd⟩
  let S : Effect d := Matrix.single q q 1
  have hS : S.PosSemidef := by
    let v : Fin d → ℂ := Pi.single q 1
    have h : Matrix.vecMulVec v (star v) = S := by
      ext i j
      by_cases hi : i = q <;> by_cases hj : j = q <;>
        simp [v, S, Matrix.vecMulVec_apply, hi, hj, eq_comm]
    rw [← h]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have htr : S.trace = 1 := by simp [S]
  let J : Fin m → Choi d (Fin d) := fun x => (A.val x)ᵀ ⊗ₖ S
  have hsum : (∑ x, J x) = (1 : Effect d)ᵀ ⊗ₖ S := by
    ext ij kl
    rcases ij with ⟨i, j⟩
    rcases kl with ⟨k, l⟩
    simp only [J, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.transpose_apply, ← Finset.sum_mul]
    have hA := congrArg (fun M : Effect d => M k i) A.prop.2
    simp only [Matrix.sum_apply] at hA
    rw [hA]
  refine ⟨J, fun x => (A.prop.1 x).transpose.kronecker hS, ?_, ?_⟩
  · rw [hsum]
    intro i j
    simp only [Matrix.kronecker_apply, Matrix.transpose_apply, ← Finset.mul_sum]
    change (1 : Effect d) j i * S.trace = (1 : Effect d) i j
    simp [htr, Matrix.one_apply, eq_comm]
  · intro ρ _
    constructor
    · intro x
      change (applyChoi ((A.val x)ᵀ ⊗ₖ S) ρ).trace = _
      rw [applyChoi_replacement, Matrix.trace_smul, htr, smul_eq_mul, mul_one]
    · intro y
      obtain ⟨c, hc⟩ := hB y
      rw [hsum, applyChoi_replacement, Matrix.mul_one, hc]
      simp [Matrix.trace_smul, htr]

private theorem singleton_povm_scalar {d : ℕ} (B : POVM d 1) :
    ∀ y, ∃ c : ℂ, B.val y = c • (1 : Effect d) :=
  fun y => ⟨1, by rw [one_smul]; exact singleton_effect B.val B.prop.2 y⟩

private theorem dimension_one_scalar (E : Effect 1) :
    E = E 0 0 • (1 : Effect 1) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

theorem mutual_full_of_open {d m n : ℕ} (hd : 0 < d) (h : d = 1 ∨ m = 1 ∨ n = 1) :
    Mutual d m n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  rcases h with (rfl | rfl | rfl)
  · refine ⟨measure_preserving_scalars (by omega) p.1 p.2 ?_,
      measure_preserving_scalars (by omega) p.2 p.1 ?_⟩
    · exact fun y => ⟨_, dimension_one_scalar (p.2.val y)⟩
    · exact fun x => ⟨_, dimension_one_scalar (p.1.val x)⟩
  · exact ⟨measure_singleton p.1 p.2,
      measure_preserving_scalars hd p.2 p.1 (singleton_povm_scalar p.1)⟩
  · exact ⟨measure_preserving_scalars hd p.1 p.2 (singleton_povm_scalar p.2),
      measure_singleton p.2 p.1⟩

theorem nondisturbing_full_of_open {d m n : ℕ} (hd : 0 < d) (h : d = 1 ∨ m = 1 ∨ n = 1) :
    Nondisturbing d m n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  have hp : p ∈ Mutual d m n := by rw [mutual_full_of_open hd h]; trivial
  exact Or.inl hp.1

private def deterministic (d k : ℕ) (q : Fin k) : POVM d k :=
  ⟨fun x => if x = q then 1 else 0, by
    constructor
    · intro x
      by_cases h : x = q
      · simpa [h] using (Matrix.PosSemidef.one : (1 : Effect d).PosSemidef)
      · simpa [h] using (Matrix.PosSemidef.zero : (0 : Effect d).PosSemidef)
    · simp⟩

theorem universalLayerPair (d m n : ℕ) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    ∃ p : MeasurementPair d m n, p ∈ Broadcastable d m n ∧ p ∈ OneSideBroadcastable d m n ∧
      p ∈ Mutual d m n ∧ p ∈ Nondisturbing d m n := by
  let x₀ : Fin m := ⟨0, hm⟩
  let y₀ : Fin n := ⟨0, hn⟩
  let p : MeasurementPair d m n := (deterministic d m x₀, deterministic d n y₀)
  have hdiag {k : ℕ} (q x : Fin k) :
      (deterministic d k q).val x = changeBasis 1 (diagonal fun (_ : Fin d) =>
        if x = q then (1 : ℂ) else 0) := by
    by_cases h : x = q <;> simp [deterministic, h, changeBasis]
  have hscal {k : ℕ} (q x : Fin k) :
      (deterministic d k q).val x = (if x = q then (1 : ℂ) else 0) • (1 : Effect d) := by
    by_cases h : x = q <;> simp [deterministic, h]
  have hb : p ∈ Broadcastable d m n :=
    broadcast_of_common_diagonal p 1 (by simp) (by simp)
      (fun x => ⟨_, hdiag x₀ x⟩) (fun y => ⟨_, hdiag y₀ y⟩)
  have hf : p ∈ Forward d m n :=
    measure_preserving_scalars hd p.1 p.2 (fun y => ⟨_, hscal y₀ y⟩)
  have hr : p ∈ Backward d m n :=
    measure_preserving_scalars hd p.2 p.1 (fun x => ⟨_, hscal x₀ x⟩)
  refine ⟨p, hb, ?_, ⟨hf, hr⟩, Or.inl hf⟩
  obtain ⟨J, hJ, htp, hpres⟩ := hb
  exact ⟨J, hJ, htp, fun ρ hρ =>
    ⟨fun x => ((hpres ρ hρ).1 x).1, fun y => ((hpres ρ hρ).2 y).2⟩⟩

end MitraTopology
