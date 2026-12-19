import MitraClosure
import MitraUniversal

namespace MitraTopology

def BroadcastOpenRegime (d m n : ℕ) : Prop :=
  d = 1 ∨ (m = 1 ∧ n ≤ 2) ∨ (n = 1 ∧ m ≤ 2)

def OtherOpenRegime (d m n : ℕ) : Prop :=
  d = 1 ∨ m = 1 ∨ n = 1

def LayerTopology (d m n : ℕ) : Prop :=
  IsClosed (Broadcastable d m n) ∧ IsClosed (OneSideBroadcastable d m n) ∧
  IsClosed (Mutual d m n) ∧ IsClosed (Nondisturbing d m n) ∧
  (IsOpen (Broadcastable d m n) ↔ BroadcastOpenRegime d m n) ∧
  (IsOpen (OneSideBroadcastable d m n) ↔ OtherOpenRegime d m n) ∧
  (IsOpen (Mutual d m n) ↔ OtherOpenRegime d m n) ∧
  (IsOpen (Nondisturbing d m n) ↔ OtherOpenRegime d m n)

private theorem open_iff_full {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    {s : Set α} (hc : IsClosed s) (hne : s.Nonempty) : IsOpen s ↔ s = Set.univ := by
  constructor
  · intro ho
    exact (isClopen_iff.mp ⟨hc, ho⟩).resolve_left hne.ne_empty
  · rintro rfl
    exact isOpen_univ

theorem layerTopology_of_proper_cases {d m n : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hn : 0 < n)
    (hB : ¬ BroadcastOpenRegime d m n → Broadcastable d m n ≠ Set.univ)
    (hO : ¬ OtherOpenRegime d m n → OneSideBroadcastable d m n ≠ Set.univ)
    (hN : ¬ OtherOpenRegime d m n → Nondisturbing d m n ≠ Set.univ) :
    LayerTopology d m n := by
  let _ := measurementPair_pathConnectedSpace d m n hm hn
  obtain ⟨p, hpb, hpo, hpm, hpn⟩ := universalLayerPair d m n hd hm hn
  have hb := broadcastable_isClosed d m n
  have ho := oneSideBroadcastable_isClosed d m n
  have hmut := mutual_isClosed d m n
  have hnon := nondisturbing_isClosed d m n
  have hM (h : ¬ OtherOpenRegime d m n) : Mutual d m n ≠ Set.univ := by
    intro hM
    apply hN h
    apply Set.eq_univ_of_forall
    intro q
    have hq : q ∈ Mutual d m n := by rw [hM]; exact Set.mem_univ q
    exact Or.inl hq.1
  refine ⟨hb, ho, hmut, hnon, ?_, ?_, ?_, ?_⟩
  · rw [open_iff_full hb ⟨p, hpb⟩]
    exact ⟨fun h => by_contra fun hn => hB hn h, broadcast_full_of_open hm hn⟩
  · rw [open_iff_full ho ⟨p, hpo⟩]
    exact ⟨fun h => by_contra fun hn => hO hn h, oneSide_full_of_open hd⟩
  · rw [open_iff_full hmut ⟨p, hpm⟩]
    exact ⟨fun h => by_contra fun hn => hM hn h, mutual_full_of_open hd⟩
  · rw [open_iff_full hnon ⟨p, hpn⟩]
    exact ⟨fun h => by_contra fun hn => hN hn h, nondisturbing_full_of_open hd⟩

end MitraTopology
