import MitraModel
import ChoiCompact

open Matrix Set
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace MitraTopology

private theorem isClosed_forall {X ι : Type*} [TopologicalSpace X] {P : ι → X → Prop}
    (hP : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  convert isClosed_iInter hP using 1
  ext x
  simp

private theorem isClosed_forall_if {X ι : Type*} [TopologicalSpace X]
    {C : ι → Prop} {P : ι → X → Prop}
    (hP : ∀ i, C i → IsClosed {x | P i x}) : IsClosed {x | ∀ i, C i → P i x} := by
  apply isClosed_forall
  intro i
  by_cases hi : C i
  · simpa only [hi, true_implies] using hP i hi
  · simp [hi]

private theorem isClosed_preservesLeft {X : Type*} [TopologicalSpace X] {d : ℕ}
    {J : X → Choi d (Output d)} {E : X → Effect d}
    (hJ : Continuous J) (hE : Continuous E) (ρ : Effect d) :
    IsClosed {x | preservesLeft (J x) ρ (E x)} := by
  unfold preservesLeft
  apply isClosed_eq
  · simp only [applyChoi, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply]
    fun_prop
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    fun_prop

private theorem isClosed_preservesRight {X : Type*} [TopologicalSpace X] {d : ℕ}
    {J : X → Choi d (Output d)} {E : X → Effect d}
    (hJ : Continuous J) (hE : Continuous E) (ρ : Effect d) :
    IsClosed {x | preservesRight (J x) ρ (E x)} := by
  unfold preservesRight
  apply isClosed_eq
  · simp only [applyChoi, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply]
    fun_prop
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    fun_prop

private theorem continuous_firstEffect {d m n : ℕ} (x : Fin m) :
    Continuous (fun p : MeasurementPair d m n => p.1.val x) :=
  (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)

private theorem continuous_secondEffect {d m n : ℕ} (y : Fin n) :
    Continuous (fun p : MeasurementPair d m n => p.2.val y) :=
  (continuous_apply y).comp (continuous_subtype_val.comp continuous_snd)

theorem broadcastable_isClosed (d m n : ℕ) : IsClosed (Broadcastable d m n) := by
  let C := {J : Choi d (Output d) | J.PosSemidef ∧ TracePreserving J}
  have hC : IsCompact C := isCompact_choiTP
  unfold Broadcastable
  simp only [← and_assoc]
  change IsClosed {p : MeasurementPair d m n | ∃ J ∈ C,
    ∀ ρ : Effect d, Density ρ →
      (∀ x : Fin m, preservesLeft J ρ (p.1.val x) ∧ preservesRight J ρ (p.1.val x)) ∧
      (∀ y : Fin n, preservesLeft J ρ (p.2.val y) ∧ preservesRight J ρ (p.2.val y))}
  apply isClosed_exists_mem_compact hC
  apply isClosed_forall_if
  intro ρ _
  apply IsClosed.inter
  · apply isClosed_forall
    intro x
    exact (isClosed_preservesLeft continuous_snd ((continuous_firstEffect x).comp continuous_fst) ρ).inter
      (isClosed_preservesRight continuous_snd ((continuous_firstEffect x).comp continuous_fst) ρ)
  · apply isClosed_forall
    intro y
    exact (isClosed_preservesLeft continuous_snd ((continuous_secondEffect y).comp continuous_fst) ρ).inter
      (isClosed_preservesRight continuous_snd ((continuous_secondEffect y).comp continuous_fst) ρ)

theorem oneSideBroadcastable_isClosed (d m n : ℕ) : IsClosed (OneSideBroadcastable d m n) := by
  let C := {J : Choi d (Output d) | J.PosSemidef ∧ TracePreserving J}
  have hC : IsCompact C := isCompact_choiTP
  unfold OneSideBroadcastable
  simp only [← and_assoc]
  change IsClosed {p : MeasurementPair d m n | ∃ J ∈ C,
    ∀ ρ : Effect d, Density ρ →
      (∀ x : Fin m, preservesLeft J ρ (p.1.val x)) ∧
      (∀ y : Fin n, preservesRight J ρ (p.2.val y))}
  apply isClosed_exists_mem_compact hC
  apply isClosed_forall_if
  intro ρ _
  apply IsClosed.inter
  · exact isClosed_forall (fun x => isClosed_preservesLeft continuous_snd
      ((continuous_firstEffect x).comp continuous_fst) ρ)
  · exact isClosed_forall (fun y => isClosed_preservesRight continuous_snd
      ((continuous_secondEffect y).comp continuous_fst) ρ)

private theorem isClosed_measuresWithoutDisturbing {X : Type*} [TopologicalSpace X] {d k l : ℕ}
    {A : X → Fin k → Effect d} {B : X → Fin l → Effect d}
    (hA : ∀ x, Continuous (fun p => A p x)) (hB : ∀ y, Continuous (fun p => B p y)) :
    IsClosed {p : X | MeasuresWithoutDisturbing (A p) (B p)} := by
  let C := {J : Fin k → Choi d (Fin d) | (∀ x, (J x).PosSemidef) ∧ TracePreserving (∑ x, J x)}
  have hC : IsCompact C := isCompact_choiInstrument
  unfold MeasuresWithoutDisturbing
  simp only [← and_assoc]
  change IsClosed {p : X | ∃ J ∈ C,
    ∀ ρ : Effect d, Density ρ →
      (∀ x : Fin k, (applyChoi (J x) ρ).trace = (ρ * A p x).trace) ∧
      (∀ y : Fin l, (applyChoi (∑ x, J x) ρ * B p y).trace = (ρ * B p y).trace)}
  apply isClosed_exists_mem_compact hC
  apply isClosed_forall_if
  intro ρ _
  apply IsClosed.inter
  · apply isClosed_forall
    intro x
    apply isClosed_eq
    · simp only [applyChoi, Matrix.trace, Matrix.diag, Matrix.of_apply]
      fun_prop
    · have h := (hA x).comp (continuous_fst : Continuous (Prod.fst : X × (Fin k → Choi d (Fin d)) → X))
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      fun_prop
  · apply isClosed_forall
    intro y
    have h := (hB y).comp (continuous_fst : Continuous (Prod.fst : X × (Fin k → Choi d (Fin d)) → X))
    apply isClosed_eq
    · simp only [applyChoi, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply]
      fun_prop
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      fun_prop

theorem forward_isClosed (d m n : ℕ) : IsClosed (Forward d m n) :=
  isClosed_measuresWithoutDisturbing continuous_firstEffect continuous_secondEffect

theorem backward_isClosed (d m n : ℕ) : IsClosed (Backward d m n) :=
  isClosed_measuresWithoutDisturbing continuous_secondEffect continuous_firstEffect

theorem mutual_isClosed (d m n : ℕ) : IsClosed (Mutual d m n) :=
  (forward_isClosed d m n).inter (backward_isClosed d m n)

theorem nondisturbing_isClosed (d m n : ℕ) : IsClosed (Nondisturbing d m n) :=
  (forward_isClosed d m n).union (backward_isClosed d m n)

private theorem povmSet_convex (d k : ℕ) :
    Convex ℝ {A : Fin k → Effect d | (∀ x, (A x).PosSemidef) ∧ ∑ x, A x = 1} := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun x => ?_, ?_⟩
  · change (a • A x + b • B x).PosSemidef
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact ((hA.1 x).smul (RCLike.ofReal_nonneg.mpr ha)).add
      ((hB.1 x).smul (RCLike.ofReal_nonneg.mpr hb))
  · change (∑ x, (a • A x + b • B x)) = 1
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hA.2, hB.2,
      ← add_smul, hab, one_smul]

private theorem povmSet_nonempty (d k : ℕ) (hk : 0 < k) :
    ({A : Fin k → Effect d | (∀ x, (A x).PosSemidef) ∧ ∑ x, A x = 1} :
      Set (Fin k → Effect d)).Nonempty := by
  let x₀ : Fin k := ⟨0,hk⟩
  refine ⟨fun x => if x = x₀ then 1 else 0, fun x => ?_, ?_⟩
  · by_cases hx : x = x₀
    · simpa only [hx, ite_true] using
        (Matrix.PosSemidef.one : (1 : Effect d).PosSemidef)
    · simpa only [hx, ite_false] using
        (Matrix.PosSemidef.zero : (0 : Effect d).PosSemidef)
  · simp

theorem povm_pathConnectedSpace (d k : ℕ) (hk : 0 < k) :
    PathConnectedSpace (POVM d k) :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((povmSet_convex d k).isPathConnected (povmSet_nonempty d k hk))

theorem measurementPair_pathConnectedSpace (d m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    PathConnectedSpace (MeasurementPair d m n) := by
  let _ := povm_pathConnectedSpace d m hm
  let _ := povm_pathConnectedSpace d n hn
  infer_instance

end MitraTopology
