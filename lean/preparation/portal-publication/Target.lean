import Mathlib

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ (d m n : ℕ), 0 < d → 0 < m → 0 < n →
    let M := Matrix (Fin d) (Fin d) ℂ
    let identityEffect : M := 1
    let isDensity (ρ : M) : Prop := Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1
    let Observable (k : ℕ) :=
      {A : Fin k → M // (∀ x, Matrix.PosSemidef (A x)) ∧ ∑ x, A x = identityEffect}
    let Pair := Observable m × Observable n
    let Choi (out : Type) := Matrix (Fin d × out) (Fin d × out) ℂ
    let isTracePreserving (out : Type) [Fintype out] (J : Choi out) : Prop :=
      ∀ i j : Fin d, (∑ a : out, J (i, a) (j, a)) = identityEffect i j
    let applyChoi (out : Type) (J : Choi out) (ρ : M) : Matrix out out ℂ :=
      Matrix.of fun a b => ∑ i : Fin d, ∑ j : Fin d, ρ i j * J (i, a) (j, b)
    let Output := Fin d × Fin d
    let preservesLeft (J : Choi Output) (ρ E : M) : Prop :=
      Matrix.trace (applyChoi Output J ρ * (E ⊗ₖ identityEffect)) = Matrix.trace (ρ * E)
    let preservesRight (J : Choi Output) (ρ E : M) : Prop :=
      Matrix.trace (applyChoi Output J ρ * (identityEffect ⊗ₖ E)) = Matrix.trace (ρ * E)
    let broadcastable : Set Pair :=
      {p | ∃ J : Choi Output,
        Matrix.PosSemidef J ∧ isTracePreserving Output J ∧
        ∀ ρ : M, isDensity ρ →
          (∀ x : Fin m, preservesLeft J ρ (p.1.val x) ∧ preservesRight J ρ (p.1.val x)) ∧
          (∀ y : Fin n, preservesLeft J ρ (p.2.val y) ∧ preservesRight J ρ (p.2.val y))}
    let oneSideBroadcastable : Set Pair :=
      {p | ∃ J : Choi Output,
        Matrix.PosSemidef J ∧ isTracePreserving Output J ∧
        ∀ ρ : M, isDensity ρ →
          (∀ x : Fin m, preservesLeft J ρ (p.1.val x)) ∧
          (∀ y : Fin n, preservesRight J ρ (p.2.val y))}
    let measuresWithoutDisturbing (k l : ℕ) (A : Fin k → M) (B : Fin l → M) : Prop :=
      ∃ J : Fin k → Choi (Fin d),
        (∀ x, Matrix.PosSemidef (J x)) ∧ isTracePreserving (Fin d) (∑ x, J x) ∧
        ∀ ρ : M, isDensity ρ →
          (∀ x : Fin k, Matrix.trace (applyChoi (Fin d) (J x) ρ) = Matrix.trace (ρ * A x)) ∧
          (∀ y : Fin l,
            Matrix.trace (applyChoi (Fin d) (∑ x, J x) ρ * B y) = Matrix.trace (ρ * B y))
    let forward : Set Pair := {p | measuresWithoutDisturbing m n p.1.val p.2.val}
    let backward : Set Pair := {p | measuresWithoutDisturbing n m p.2.val p.1.val}
    let mutuallyNondisturbing : Set Pair := forward ∩ backward
    let nondisturbing : Set Pair := forward ∪ backward
    let openBroadcasting := d = 1 ∨ (m = 1 ∧ n ≤ 2) ∨ (n = 1 ∧ m ≤ 2)
    let openOtherLayers := d = 1 ∨ m = 1 ∨ n = 1
    IsClosed broadcastable ∧ IsClosed oneSideBroadcastable ∧
    IsClosed mutuallyNondisturbing ∧ IsClosed nondisturbing ∧
    (IsOpen broadcastable ↔ openBroadcasting) ∧
    (IsOpen oneSideBroadcastable ↔ openOtherLayers) ∧
    (IsOpen mutuallyNondisturbing ↔ openOtherLayers) ∧
    (IsOpen nondisturbing ↔ openOtherLayers)
