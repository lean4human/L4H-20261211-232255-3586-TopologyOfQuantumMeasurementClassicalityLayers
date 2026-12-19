import Mathlib

open scoped BigOperators ComplexOrder
open Set Matrix

namespace MitraTopology

private theorem re_sum_fin {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  change Complex.reAddGroupHom (∑ i, f i) = _
  rw [map_sum]
  rfl

private theorem norm_entry_le_trace_re {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i j : ι) :
    ‖A i j‖ ≤ A.trace.re := by
  classical
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have hdiag (q : ι) :
      (∑ k : Fin m, v k q * star (v k q)).re = ∑ k, ‖v k q‖ ^ 2 := by
    rw [re_sum_fin]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htrace : (∑ k : Fin m, Matrix.vecMulVec (v k) (star (v k))).trace.re =
      ∑ q : ι, ∑ k : Fin m, ‖v k q‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [re_sum_fin]
    exact Finset.sum_congr rfl (fun q _ => hdiag q)
  rw [htrace]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hpair (q : ι) : (∑ k : Fin m, ‖v k q‖ ^ 2) ≤ ∑ r : ι, ∑ k : Fin m, ‖v k r‖ ^ 2 :=
    Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun c _ => sq_nonneg ‖v c r‖))
      (Finset.mem_univ q)
  calc
    _ ≤ ∑ k : Fin m, ‖v k i * star (v k j)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin m, (‖v k i‖ ^ 2 + ‖v k j‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖v k i‖ - ‖v k j‖)]
    _ ≤ _ := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      linarith [hpair i, hpair j]

private theorem continuous_trace_re {ι : Type*} [Fintype ι] :
    Continuous (fun A : Matrix ι ι ℂ => A.trace.re) := by
  change Continuous (Complex.re ∘ (fun A : Matrix ι ι ℂ => A.trace))
  apply Complex.continuous_re.comp
  unfold Matrix.trace Matrix.diag
  fun_prop

/-- Positive semidefinite matrices with a common upper trace bound form
a compact subset for the entrywise topology. -/
theorem isCompact_psd_trace_le {ι : Type*} [Fintype ι] (r : ℝ) :
    IsCompact {A : Matrix ι ι ℂ | A.PosSemidef ∧ A.trace.re ≤ r} := by
  classical
  have hclosed : IsClosed {A : Matrix ι ι ℂ | A.PosSemidef ∧ A.trace.re ≤ r} :=
    Matrix.posSemidef_is_closed.inter (isClosed_le continuous_trace_re continuous_const)
  apply (isCompact_closedBall (0 : ℂ) r).matrix.of_isClosed_subset hclosed
  intro A hA i j
  exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using
    (norm_entry_le_trace_re hA.1 i j).trans hA.2)

/-- Compactness of lists of positive Choi matrices whose total trace is bounded. -/
theorem isCompact_psd_family_traceSum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ℝ) :
    IsCompact {J : κ → Matrix ι ι ℂ |
      (∀ x, (J x).PosSemidef) ∧ (∑ x, (J x).trace.re) ≤ r} := by
  classical
  have hclosed : IsClosed {J : κ → Matrix ι ι ℂ |
      (∀ x, (J x).PosSemidef) ∧ (∑ x, (J x).trace.re) ≤ r} := by
    apply IsClosed.inter
    · have heq : {J : κ → Matrix ι ι ℂ | ∀ x, (J x).PosSemidef} =
          ⋂ x : κ, {J : κ → Matrix ι ι ℂ | (J x).PosSemidef} := by
        ext J
        simp
      show IsClosed {J : κ → Matrix ι ι ℂ | ∀ x, (J x).PosSemidef}
      rw [heq]
      apply isClosed_iInter
      intro x
      change IsClosed ((fun J : κ → Matrix ι ι ℂ => J x) ⁻¹'
        {A : Matrix ι ι ℂ | A.PosSemidef})
      exact Matrix.posSemidef_is_closed.preimage (continuous_apply x)
    · have hc : Continuous (fun J : κ → Matrix ι ι ℂ => ∑ x, (J x).trace.re) :=
        continuous_finsetSum _ (fun x _ => continuous_trace_re.comp (continuous_apply x))
      exact isClosed_le hc continuous_const
  have hbox : IsCompact {J : κ → Matrix ι ι ℂ |
      ∀ x, (J x).PosSemidef ∧ (J x).trace.re ≤ r} :=
    isCompact_pi_infinite (fun _ => isCompact_psd_trace_le r)
  apply hbox.of_isClosed_subset hclosed
  intro J hJ x
  refine ⟨hJ.1 x, ?_⟩
  exact (Finset.single_le_sum
    (f := fun y => (J y).trace.re) (fun y _ => (RCLike.nonneg_iff.mp (hJ.1 y).trace_nonneg).1)
    (Finset.mem_univ x)).trans hJ.2

/-- A closed relation with witnesses confined to a compact parameter space
gives a closed set of inputs admitting a witness. -/
theorem isClosed_exists_mem_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set Y} (hC : IsCompact C) {R : X → Y → Prop}
    (hR : IsClosed {p : X × Y | R p.1 p.2}) :
    IsClosed {x : X | ∃ y ∈ C, R x y} := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : X × C → X × Y := fun p => (p.1, p.2.val)
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace (X := X) _ (hR.preimage hf) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, f]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨(x, ⟨y, hy⟩), hxy, rfl⟩
  · rintro ⟨⟨z, y⟩, hzy, rfl⟩
    exact ⟨y, y.prop, hzy⟩

/-- The frozen Choi trace-preserving equations fix the trace. -/
theorem trace_eq_card_of_choiTP {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (J : Matrix (ι × α) (ι × α) ℂ)
    (h : ∀ i j : ι, (∑ a : α, J (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j) :
    J.trace = (Fintype.card ι : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  simp [h]

/-- The Choi matrices admissible as channel witnesses form a compact set. -/
theorem isCompact_choiTP {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] :
    IsCompact {J : Matrix (ι × α) (ι × α) ℂ | J.PosSemidef ∧
      ∀ i j : ι, (∑ a : α, J (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j} := by
  let T := {J : Matrix (ι × α) (ι × α) ℂ |
    ∀ i j : ι, (∑ a : α, J (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j}
  have hT : IsClosed T := by
    have heq : T = ⋂ (i : ι) (j : ι), {J : Matrix (ι × α) (ι × α) ℂ |
        (∑ a : α, J (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j} := by
      ext J
      simp [T]
    rw [heq]
    apply isClosed_iInter fun i => isClosed_iInter fun j => ?_
    apply isClosed_eq _ continuous_const
    fun_prop
  have H := (isCompact_psd_trace_le (ι := ι × α) (Fintype.card ι : ℝ)).inter_right hT
  convert H using 1
  ext J
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨⟨hP, ?_⟩, h⟩
    rw [trace_eq_card_of_choiTP J h, Complex.natCast_re]
  · rintro ⟨⟨hP, _⟩, h⟩
    exact ⟨hP, h⟩

/-- A finite tuple of positive Choi matrices with trace-preserving sum is compact. -/
theorem isCompact_choiInstrument {ι α κ : Type*}
    [Fintype ι] [Fintype α] [Fintype κ] [DecidableEq ι] :
    IsCompact {J : κ → Matrix (ι × α) (ι × α) ℂ |
      (∀ x, (J x).PosSemidef) ∧
      ∀ i j : ι, (∑ a : α, (∑ x, J x) (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j} := by
  let T := {J : κ → Matrix (ι × α) (ι × α) ℂ |
    ∀ i j : ι, (∑ a : α, (∑ x, J x) (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j}
  have hT : IsClosed T := by
    have heq : T = ⋂ (i : ι) (j : ι), {J : κ → Matrix (ι × α) (ι × α) ℂ |
        (∑ a : α, (∑ x, J x) (i,a) (j,a)) = (1 : Matrix ι ι ℂ) i j} := by
      ext J
      simp [T]
    rw [heq]
    apply isClosed_iInter fun i => isClosed_iInter fun j => ?_
    apply isClosed_eq _ continuous_const
    simp only [Matrix.sum_apply]
    fun_prop
  have H := (isCompact_psd_family_traceSum_le (ι := ι × α) (κ := κ)
    (Fintype.card ι : ℝ)).inter_right hT
  convert H using 1
  ext J
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨⟨hP, ?_⟩, h⟩
    have ht := congrArg Complex.re (trace_eq_card_of_choiTP (∑ x, J x) h)
    rw [Matrix.trace_sum, re_sum_fin, Complex.natCast_re] at ht
    exact ht.le
  · rintro ⟨⟨hP, _⟩, h⟩
    exact ⟨hP, h⟩

end MitraTopology
