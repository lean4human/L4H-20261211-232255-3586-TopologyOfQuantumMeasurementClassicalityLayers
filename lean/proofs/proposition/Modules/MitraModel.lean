import Mathlib

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace MitraTopology

abbrev Effect (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def Density (ρ : Effect d) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

abbrev POVM (d k : ℕ) :=
  {A : Fin k → Effect d // (∀ x, (A x).PosSemidef) ∧ ∑ x, A x = 1}

abbrev MeasurementPair (d m n : ℕ) := POVM d m × POVM d n
abbrev Choi (d : ℕ) (out : Type) := Matrix (Fin d × out) (Fin d × out) ℂ
abbrev Output (d : ℕ) := Fin d × Fin d

def TracePreserving {d : ℕ} {out : Type} [Fintype out] (J : Choi d out) : Prop :=
  ∀ i j : Fin d, (∑ a : out, J (i, a) (j, a)) = (1 : Effect d) i j

def applyChoi {d : ℕ} {out : Type} (J : Choi d out) (ρ : Effect d) : Matrix out out ℂ :=
  Matrix.of fun a b => ∑ i : Fin d, ∑ j : Fin d, ρ i j * J (i, a) (j, b)

def preservesLeft {d : ℕ} (J : Choi d (Output d)) (ρ E : Effect d) : Prop :=
  (applyChoi J ρ * (E ⊗ₖ (1 : Effect d))).trace = (ρ * E).trace

def preservesRight {d : ℕ} (J : Choi d (Output d)) (ρ E : Effect d) : Prop :=
  (applyChoi J ρ * ((1 : Effect d) ⊗ₖ E)).trace = (ρ * E).trace

def Broadcastable (d m n : ℕ) : Set (MeasurementPair d m n) :=
  {p | ∃ J : Choi d (Output d),
    J.PosSemidef ∧ TracePreserving J ∧
    ∀ ρ : Effect d, Density ρ →
      (∀ x : Fin m, preservesLeft J ρ (p.1.val x) ∧ preservesRight J ρ (p.1.val x)) ∧
      (∀ y : Fin n, preservesLeft J ρ (p.2.val y) ∧ preservesRight J ρ (p.2.val y))}

def OneSideBroadcastable (d m n : ℕ) : Set (MeasurementPair d m n) :=
  {p | ∃ J : Choi d (Output d),
    J.PosSemidef ∧ TracePreserving J ∧
    ∀ ρ : Effect d, Density ρ →
      (∀ x : Fin m, preservesLeft J ρ (p.1.val x)) ∧
      (∀ y : Fin n, preservesRight J ρ (p.2.val y))}

def MeasuresWithoutDisturbing {d k l : ℕ} (A : Fin k → Effect d) (B : Fin l → Effect d) : Prop :=
  ∃ J : Fin k → Choi d (Fin d),
    (∀ x, (J x).PosSemidef) ∧ TracePreserving (∑ x, J x) ∧
    ∀ ρ : Effect d, Density ρ →
      (∀ x : Fin k, (applyChoi (J x) ρ).trace = (ρ * A x).trace) ∧
      (∀ y : Fin l, (applyChoi (∑ x, J x) ρ * B y).trace = (ρ * B y).trace)

def Forward (d m n : ℕ) : Set (MeasurementPair d m n) :=
  {p | MeasuresWithoutDisturbing p.1.val p.2.val}

def Backward (d m n : ℕ) : Set (MeasurementPair d m n) :=
  {p | MeasuresWithoutDisturbing p.2.val p.1.val}

def Mutual (d m n : ℕ) : Set (MeasurementPair d m n) :=
  Forward d m n ∩ Backward d m n

def Nondisturbing (d m n : ℕ) : Set (MeasurementPair d m n) :=
  Forward d m n ∪ Backward d m n

end MitraTopology
