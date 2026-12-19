import MitraClassification
import MitraExamples
import MitraSharp

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

namespace MitraTopology

private theorem broadcast_to_oneSide {d m n : ℕ} {p : MeasurementPair d m n}
    (hp : p ∈ Broadcastable d m n) : p ∈ OneSideBroadcastable d m n := by
  obtain ⟨J, hJ, hTP, h⟩ := hp
  exact ⟨J, hJ, hTP, fun ρ hρ => ⟨fun x => ((h ρ hρ).1 x).1, fun y => ((h ρ hρ).2 y).2⟩⟩

private theorem proper_pair_of_two_outcomes {d m n : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ p : MeasurementPair d m n, p ∉ OneSideBroadcastable d m n ∧ p ∉ Nondisturbing d m n := by
  obtain ⟨P, Q, hP, hPP, hQ, hQQ, hPQ⟩ := exists_noncommuting_projections d hd
  let p : MeasurementPair d m n := (binaryPovm m hm P hP hPP, binaryPovm n hn Q hQ hQQ)
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin n := ⟨0, by omega⟩
  have hA : p.1.val x = P := binaryPovm_first m hm P hP hPP
  have hB : p.2.val y = Q := binaryPovm_first n hn Q hQ hQQ
  have h1 : (p.1.val x)ᴴ = p.1.val x := hA ▸ hP
  have h2 : p.1.val x * p.1.val x = p.1.val x := hA ▸ hPP
  have h3 : (p.2.val y)ᴴ = p.2.val y := hB ▸ hQ
  have h4 : p.2.val y * p.2.val y = p.2.val y := hB ▸ hQQ
  refine ⟨p, ?_, ?_⟩
  · intro hp
    exact hPQ (by simpa only [hA, hB] using commute_of_oneSideBroadcastable_sharp x y h1 h2 h3 h4 hp)
  · intro hp
    rcases hp with hF | hBdir
    · exact hPQ (by simpa only [hA, hB] using commute_of_measuresWithoutDisturbing_sharp x y h1 h2 h3 h4 hF)
    · exact hPQ (by simpa only [hA, hB] using (commute_of_measuresWithoutDisturbing_sharp y x h3 h4 h1 h2 hBdir).symm)

private theorem preservesLeft_of_scaled {d : ℕ} (J : Choi d (Output d)) (ρ E : Effect d)
    (s : ℂ) (hs : s ≠ 0) (h : preservesLeft J ρ (s • E)) : preservesLeft J ρ E := by
  unfold preservesLeft at h ⊢
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ hs h

private theorem preservesRight_of_scaled {d : ℕ} (J : Choi d (Output d)) (ρ E : Effect d)
    (s : ℂ) (hs : s ≠ 0) (h : preservesRight J ρ (s • E)) : preservesRight J ρ E := by
  unfold preservesRight at h ⊢
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ hs h

private theorem cannot_broadcast_ternary {d k : ℕ} (hk : 3 ≤ k)
    (P Q : Effect d) (hP : P.IsHermitian) (hPP : P * P = P) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hPQ : P * Q ≠ Q * P) {J : Choi d (Output d)}
    (hJ : J.PosSemidef) (hTP : TracePreserving J)
    (hp : ∀ ρ : Effect d, Density ρ → ∀ x : Fin k,
      preservesLeft J ρ ((ternaryPovm k hk P Q hP hPP hQ hQQ).val x) ∧
      preservesRight J ρ ((ternaryPovm k hk P Q hP hPP hQ hQQ).val x)) : False := by
  apply hPQ
  apply commute_of_choi_preserves_projections hJ hTP hP hPP hQ hQQ
  · intro ρ hρ
    apply preservesLeft_of_scaled J ρ P (2 : ℂ)⁻¹ (by norm_num)
    simpa only [ternaryPovm_first] using (hp ρ hρ ⟨0, by omega⟩).1
  · intro ρ hρ
    apply preservesRight_of_scaled J ρ Q (2 : ℂ)⁻¹ (by norm_num)
    simpa only [ternaryPovm_second] using (hp ρ hρ ⟨1, by omega⟩).2

private theorem proper_broadcast_with_ternary {d m n : ℕ} (hd : 2 ≤ d)
    (hm : 0 < m) (hn : 0 < n) (h : 3 ≤ m ∨ 3 ≤ n) :
    Broadcastable d m n ≠ Set.univ := by
  obtain ⟨P, Q, hP, hPP, hQ, hQQ, hPQ⟩ := exists_noncommuting_projections d hd
  obtain ⟨p, _⟩ := universalLayerPair d m n (by omega) hm hn
  intro hfull
  rcases h with hleft | hright
  · let q : MeasurementPair d m n := (ternaryPovm m hleft P Q hP hPP hQ hQQ, p.2)
    have hq : q ∈ Broadcastable d m n := by rw [hfull]; exact Set.mem_univ q
    obtain ⟨J, hJ, hTP, hpres⟩ := hq
    exact cannot_broadcast_ternary hleft P Q hP hPP hQ hQQ hPQ hJ hTP (fun ρ hρ => (hpres ρ hρ).1)
  · let q : MeasurementPair d m n := (p.1, ternaryPovm n hright P Q hP hPP hQ hQQ)
    have hq : q ∈ Broadcastable d m n := by rw [hfull]; exact Set.mem_univ q
    obtain ⟨J, hJ, hTP, hpres⟩ := hq
    exact cannot_broadcast_ternary hright P Q hP hPP hQ hQQ hPQ hJ hTP (fun ρ hρ => (hpres ρ hρ).2)

theorem classicality_layers_topology (d m n : ℕ) (hd : 0 < d) (hm : 0 < m) (hn : 0 < n) :
    LayerTopology d m n := by
  apply layerTopology_of_proper_cases hd hm hn
  · intro h
    unfold BroadcastOpenRegime at h
    have hd2 : 2 ≤ d := by omega
    by_cases hboth : 2 ≤ m ∧ 2 ≤ n
    · obtain ⟨p, hp, _⟩ := proper_pair_of_two_outcomes hd2 hboth.1 hboth.2
      intro hfull
      have hpb : p ∈ Broadcastable d m n := by rw [hfull]; exact Set.mem_univ p
      exact hp (broadcast_to_oneSide hpb)
    · exact proper_broadcast_with_ternary hd2 hm hn (by omega)
  · intro h
    unfold OtherOpenRegime at h
    obtain ⟨p, hp, _⟩ := proper_pair_of_two_outcomes (show 2 ≤ d by omega)
      (show 2 ≤ m by omega) (show 2 ≤ n by omega)
    exact fun hfull => hp (by rw [hfull]; exact Set.mem_univ p)
  · intro h
    unfold OtherOpenRegime at h
    obtain ⟨p, _, hp⟩ := proper_pair_of_two_outcomes (show 2 ≤ d by omega)
      (show 2 ≤ m by omega) (show 2 ≤ n by omega)
    exact fun hfull => hp (by rw [hfull]; exact Set.mem_univ p)

end MitraTopology
