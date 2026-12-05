module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19514.ClosedTCCGadget

import Mathlib.Data.List.GetD
import Papers.arxiv_2406_19514.CliqueToOpenTCC

/-!
# Polynomial-Time Self-Reductions for `Closed-TCC` (`arXiv:2406.19514`, §5)

Under standard Lean axioms, this module completes Theorem `\ref{ctcc is hard}` and Claims
`\ref{x2 not in s}`, `\ref{no aux vertes reach}`, and `\ref{only original vertices}` of Section 5
(`\label{sec:limits}`) of Casteigts, Morawietz, and Wolf (`arXiv:2406.19514`) across all four
`Closed-TCC` variants (directed/undirected, strict/non-strict):

* `claim_x2_not_in_S` (Claim `\ref{x2 not in s}`, `Main-Transitivity.tex:1530`): no closed TCC `S`
  of size `> 4` contains `x_2`.
* `claim_no_aux_verts_reach` (Claim `\ref{no aux vertes reach}`, `Main-Transitivity.tex:1543`):
  for `1 ≤ u < v ≤ n`, every temporal path from `v'` to `u'` in `𝒢'` visits `x_2`.
* `claim_only_original_vertices` (Claim `\ref{only original vertices}`,
  `Main-Transitivity.tex:1556`): every closed TCC `S` of size `> 4` in `𝒢'` is contained in `1..n`.
* `ctcc_self_reduction_undir` and `ctcc_self_reduction_dir` (Theorem `\ref{ctcc is hard}`,
  `Main-Transitivity.tex:1331`).
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Claims `\ref{x2 not in s}`, `\ref{no aux vertes reach}`, `\ref{only original vertices}` -/

private theorem x2_neighbors_only (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    {u v : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    (hadj : ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj u v) :
    (u = sec5X2 𝒢 →
      (t.1 = 𝒢.snapshots.length + 𝒢.distinctVerts.length + 1 ∧ v = sec5X1 𝒢) ∨
      (t.1 = 𝒢.snapshots.length + 𝒢.distinctVerts.length + 2 ∧ v = sec5X3 𝒢)) ∧
    (v = sec5X2 𝒢 →
      (t.1 = 𝒢.snapshots.length + 𝒢.distinctVerts.length + 1 ∧ u = sec5X1 𝒢) ∨
      (t.1 = 𝒢.snapshots.length + 𝒢.distinctVerts.length + 2 ∧ u = sec5X3 𝒢)) := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  by_cases ht : t.1 < L
  · obtain ⟨hu_le, hv_le, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht u v).mp hadj
    exact ⟨fun hu ↦ by rw [hu, sec5X2_val] at hu_le; omega,
      fun hv ↦ by rw [hv, sec5X2_val] at hv_le; omega⟩
  · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) u v).mp hadj
    constructor
    · intro hu; rw [hu] at hg
      split_ifs at hg with h0 h1 h2 h3 h4
      · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X2_val] at h; omega)
      · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [sec5X2_val] at h; omega)
      · rcases hg with ⟨h, _⟩ | ⟨_, h⟩
        · rw [sec5X2_val] at h; omega
        · exact Or.inl ⟨by omega, Subtype.ext h⟩
      · rcases hg with ⟨_, h⟩ | ⟨h, _⟩
        · exact Or.inr ⟨by omega, Subtype.ext h⟩
        · rw [sec5X2_val] at h; omega
      · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [sec5X2_val] at h; omega)
      · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X2_val] at h; omega)
    · intro hv; rw [hv] at hg
      split_ifs at hg with h0 h1 h2 h3 h4
      · obtain ⟨x, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := hg <;> (rw [sec5X2_val] at h; omega)
      · rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [sec5X2_val] at h; omega)
      · rcases hg with ⟨h, _⟩ | ⟨_, h⟩
        · exact Or.inl ⟨by omega, Subtype.ext h⟩
        · rw [sec5X2_val] at h; omega
      · rcases hg with ⟨_, h⟩ | ⟨h, _⟩
        · rw [sec5X2_val] at h; omega
        · exact Or.inr ⟨by omega, Subtype.ext h⟩
      · rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [sec5X2_val] at h; omega)
      · obtain ⟨x, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := hg <;> (rw [sec5X2_val] at h; omega)

private theorem x3_non_x2_time_gt (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    {w : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}} (hw : w ≠ sec5X2 𝒢)
    (hadj : ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj w (sec5X3 𝒢)) :
    𝒢.snapshots.length + 𝒢.distinctVerts.length + 2 < t.1 := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  by_cases ht : t.1 < L
  · obtain ⟨_, hv_le, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht w (sec5X3 𝒢)).mp hadj
    rw [sec5X3_val] at hv_le; omega
  · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) w (sec5X3 𝒢)).mp hadj
    split_ifs at hg with h0 h1 h2 h3 h4
    · obtain ⟨x, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := hg <;> (rw [sec5X3_val] at h; omega)
    · rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [sec5X3_val] at h; omega)
    · rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [sec5X3_val] at h; omega)
    · rcases hg with ⟨hw_eq, _⟩ | ⟨_, h⟩
      · exact absurd (Subtype.ext hw_eq) hw
      · rw [sec5X3_val] at h; omega
    · omega
    · obtain ⟨x, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ := hg <;> (rw [sec5X3_val] at h; omega)

private theorem x1_non_x2_time_lt (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    {w : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}} (hw : w ≠ sec5X2 𝒢)
    (hadj : ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj (sec5X1 𝒢) w) :
    t.1 < 𝒢.snapshots.length + 𝒢.distinctVerts.length + 1 := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  by_cases ht : t.1 < L
  · obtain ⟨hu_le, _, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht (sec5X1 𝒢) w).mp hadj
    rw [sec5X1_val] at hu_le; omega
  · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) (sec5X1 𝒢) w).mp hadj
    split_ifs at hg with h0 h1 h2 h3 h4
    · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X1_val] at h; omega)
    · omega
    · rcases hg with ⟨_, hw_eq⟩ | ⟨h, _⟩
      · exact absurd (Subtype.ext hw_eq) hw
      · rw [sec5X1_val] at h; omega
    · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [sec5X1_val] at h; omega)
    · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [sec5X1_val] at h; omega)
    · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X1_val] at h; omega)

/-- **Claim (`\label{x2 not in s}`, `Main-Transitivity.tex:1530`)**:
for any closed TCC `S` of cardinality `> 4` in `dirSelfRedGraph 𝒢`, `x_2 ∉ S`. -/
theorem claim_x2_not_in_S (strict : Bool) (𝒢 : TemporalGraphData)
    {S : Finset {v // v ∈ (dirSelfRedGraph 𝒢).vertices}} (hcard : 4 < S.card)
    (hcl : (dirSelfRedGraph 𝒢).toDirTemporalGraph.IsClosedTCC strict (S : Set _)) :
    sec5X2 𝒢 ∉ S := by
  classical
  intro hx2S
  rw [DirectedTemporalGraph.isClosedTCC_iff] at hcl
  have hnot_both : ¬(sec5X1 𝒢 ∈ S ∧ sec5X3 𝒢 ∈ S) := by
    rintro ⟨h1S, h3S⟩
    exact (claim_nearly_complete_dir strict 𝒢).1
      ((DirectedTemporalGraph.reachabilityDigraph_adj _ _ _ _).mpr (hcl h3S h1S).reaches)
  have hex_vstar : ∃ v_star ∈ S, v_star ≠ sec5X1 𝒢 ∧ v_star ≠ sec5X2 𝒢 ∧ v_star ≠ sec5X3 𝒢 := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {sec5X1 𝒢, sec5X2 𝒢, sec5X3 𝒢} := by
      intro x hx
      by_cases h1 : x = sec5X1 𝒢
      · simp [h1]
      · by_cases h2 : x = sec5X2 𝒢
        · simp [h2]
        · simp [hno x hx h1 h2]
    have hle3 : S.card ≤ 3 :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    omega
  obtain ⟨v_star, hvS, hv1, hv2, hv3⟩ := hex_vstar
  simp_rw [DirectedTemporalGraph.reachesIn_iff] at hcl
  by_cases hx1S : sec5X1 𝒢 ∈ S
  · have hx3_not : sec5X3 𝒢 ∉ S := fun h3 ↦ hnot_both ⟨hx1S, h3⟩
    obtain ⟨p₀, hp₀S⟩ := hcl hx2S hvS
    obtain ⟨p, hp_nd, hp_sub⟩ := p₀.exists_nodup
    have hpS : ∀ z ∈ p.verts, z ∈ S := fun z hz ↦ hp₀S z (hp_sub z hz)
    obtain ⟨hpos, hv_start, hv_end⟩ := path_pos_and_endpoints hv2.symm p
    have hpv := p.length_verts
    have hadj0 := p.adj_step 0 hpos
    rw [hv_start] at hadj0
    rcases (x2_neighbors_only 𝒢 hadj0).1 rfl with ⟨ht0, hv1_eq⟩ | ⟨_, hv3_eq⟩
    · have hlen_gt1 : 1 < p.times.length := by
        by_contra hle1
        have hlen1 : p.times.length = 1 := by omega
        have h_end : p.verts[1]'(by omega) = v_star := by simpa [hlen1] using hv_end
        exact hv1 (h_end.symm.trans hv1_eq)
      have hv2_ne_x2 : p.verts[2]'(by omega) ≠ sec5X2 𝒢 := by
        intro heq
        have hinj := List.nodup_iff_injective_get.mp hp_nd
        have hf : (⟨0, by omega⟩ : Fin p.verts.length) = ⟨2, by omega⟩ :=
          hinj (hv_start.trans heq.symm)
        simp at hf
      have hadj1 := p.adj_step 1 hlen_gt1
      rw [hv1_eq] at hadj1
      have ht1_lt := x1_non_x2_time_lt 𝒢 hv2_ne_x2 hadj1
      have hle01 : (p.times[0]'hpos).1 ≤ (p.times[1]'hlen_gt1).1 :=
        p.time_le_of_le (by omega) hlen_gt1
      omega
    · exact hx3_not (hv3_eq ▸ hpS _ (List.getElem_mem (by omega)))
  · obtain ⟨p₀, hp₀S⟩ := hcl hvS hx2S
    obtain ⟨p, hp_nd, hp_sub⟩ := p₀.exists_nodup
    have hpS : ∀ z ∈ p.verts, z ∈ S := fun z hz ↦ hp₀S z (hp_sub z hz)
    obtain ⟨hpos, hv_start, hv_end⟩ := path_pos_and_endpoints hv2 p
    have hpv := p.length_verts
    let r := p.times.length
    have hadj_last := p.adj_step (r - 1) (by omega)
    have hlast_v : p.verts[r - 1 + 1]'(by omega) = sec5X2 𝒢 := by
      simpa [r, Nat.sub_add_cancel hpos] using hv_end
    rw [hlast_v] at hadj_last
    rcases (x2_neighbors_only 𝒢 hadj_last).2 rfl with ⟨_, hu1_eq⟩ | ⟨ht_last, hu3_eq⟩
    · exact hx1S (hu1_eq ▸ hpS _ (List.getElem_mem (by omega)))
    · have hr2 : 2 ≤ r := by
        by_contra hlt2
        have hr1 : r - 1 = 0 := by omega
        have h0_eq : p.verts[0]'(by omega) = sec5X3 𝒢 := by simpa [hr1] using hu3_eq
        exact hv3 (hv_start.symm.trans h0_eq)
      have hprev_ne_x2 : p.verts[r - 2]'(by omega) ≠ sec5X2 𝒢 := by
        intro heq
        have hinj := List.nodup_iff_injective_get.mp hp_nd
        have hf : (⟨r - 2, by omega⟩ : Fin p.verts.length) = ⟨r, by omega⟩ :=
          hinj (heq.trans hv_end.symm)
        have : r - 2 = r := congrArg Fin.val hf
        omega
      have hadj_prev := p.adj_step (r - 2) (by omega)
      have hidx : r - 2 + 1 = r - 1 := by omega
      simp only [hidx, hu3_eq] at hadj_prev
      have ht_prev_gt := x3_non_x2_time_gt 𝒢 hprev_ne_x2 hadj_prev
      have hle_prev : (p.times[r - 2]'(by omega)).1 ≤ (p.times[r - 1]'(by omega)).1 :=
        p.time_le_of_le (by omega) (by omega)
      omega

private theorem orig_adj_ge_L_unique (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    (ht : 𝒢.snapshots.length ≤ t.1)
    {y w : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}} (hy : y.1 ≤ 𝒢.distinctVerts.length) :
    (((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj y w →
      w.1 = 𝒢.distinctVerts.length + y.1 ∧
        (t.1 = 𝒢.snapshots.length ∨
          t.1 = 𝒢.snapshots.length + 2 * 𝒢.distinctVerts.length + 3)) ∧
    (((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj w y →
      w.1 = 𝒢.distinctVerts.length + y.1 ∧
        (t.1 = 𝒢.snapshots.length ∨
          t.1 = 𝒢.snapshots.length + 2 * 𝒢.distinctVerts.length + 3)) := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  have hy_ge1 : 1 ≤ y.1 := ((mem_selfRed_vertices_iff 𝒢 y.1).mp y.2).1
  have hlife := dirSelfRedGraph_lifetime 𝒢
  have ht_hi : t.1 < L + (2 * n + 4) := hlife ▸ t.2
  constructor
  · intro hadj
    have hg := (dirSelfRedGraph_snap_ge 𝒢 ht y w).mp hadj
    split_ifs at hg with h0 h1 h2 h3 h4
    · obtain ⟨x, hx1, hxn, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := hg
      · exact ⟨by omega, Or.inl (by omega)⟩
      · omega
    · rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · obtain ⟨x, hx1, hxn, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := hg
      · exact ⟨by omega, Or.inr (by omega)⟩
      · omega
  · intro hadj
    have hg := (dirSelfRedGraph_snap_ge 𝒢 ht w y).mp hadj
    split_ifs at hg with h0 h1 h2 h3 h4
    · obtain ⟨x, hx1, hxn, ⟨_, h2⟩ | ⟨h1, h2⟩⟩ := hg
      · omega
      · exact ⟨by omega, Or.inl (by omega)⟩
    · rcases hg with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rcases hg with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rcases hg with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · rcases hg with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    · obtain ⟨x, hx1, hxn, ⟨_, h2⟩ | ⟨h1, h2⟩⟩ := hg
      · omega
      · exact ⟨by omega, Or.inr (by omega)⟩

private theorem aux_adj_cases (𝒢 : TemporalGraphData)
    {t : Fin (dirSelfRedGraph 𝒢).toDirTemporalGraph.lifetime}
    {z w : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    {v : ℕ} (hv1 : 1 ≤ v) (hvn : v ≤ 𝒢.distinctVerts.length)
    (hz : z.1 = 𝒢.distinctVerts.length + v) :
    (((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj z w →
      𝒢.snapshots.length ≤ t.1 ∧
        ((w.1 = v ∧ (t.1 = 𝒢.snapshots.length ∨
            t.1 = 𝒢.snapshots.length + 2 * 𝒢.distinctVerts.length + 3)) ∨
          (w = sec5X1 𝒢 ∧ t.1 = 𝒢.snapshots.length + v) ∨
          (w = sec5X3 𝒢 ∧ t.1 = 𝒢.snapshots.length + 𝒢.distinctVerts.length + 2 + v))) ∧
    (((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot t).Adj w z →
      𝒢.snapshots.length ≤ t.1 ∧
        ((w.1 = v ∧ (t.1 = 𝒢.snapshots.length ∨
            t.1 = 𝒢.snapshots.length + 2 * 𝒢.distinctVerts.length + 3)) ∨
          (w = sec5X1 𝒢 ∧ t.1 = 𝒢.snapshots.length + v) ∨
          (w = sec5X3 𝒢 ∧ t.1 = 𝒢.snapshots.length + 𝒢.distinctVerts.length + 2 + v))) := by
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  have hlife := dirSelfRedGraph_lifetime 𝒢
  have ht_hi : t.1 < L + (2 * n + 4) := hlife ▸ t.2
  constructor
  · intro hadj
    by_cases ht : t.1 < L
    · obtain ⟨hu_le, _, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht z w).mp hadj
      omega
    · have ht_ge := Nat.le_of_not_lt ht
      refine ⟨ht_ge, ?_⟩
      have hg := (dirSelfRedGraph_snap_ge 𝒢 ht_ge z w).mp hadj
      split_ifs at hg with h0 h1 h2 h3 h4
      · obtain ⟨x, _, hxn, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := hg
        · omega
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
      · rcases hg with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨Subtype.ext h2, by omega⟩)
        · omega
      · rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases hg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · rcases hg with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨Subtype.ext h2, by omega⟩)
        · omega
      · obtain ⟨x, _, hxn, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ := hg
        · omega
        · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
  · intro hadj
    by_cases ht : t.1 < L
    · obtain ⟨_, hv_le, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht w z).mp hadj
      omega
    · have ht_ge := Nat.le_of_not_lt ht
      refine ⟨ht_ge, ?_⟩
      have hg := (dirSelfRedGraph_snap_ge 𝒢 ht_ge w z).mp hadj
      split_ifs at hg with h0 h1 h2 h3 h4
      · obtain ⟨x, _, hxn, ⟨h1, h2⟩ | ⟨_, h2⟩⟩ := hg
        · exact Or.inl ⟨by omega, Or.inl (by omega)⟩
        · omega
      · rcases hg with ⟨_, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact Or.inr (Or.inl ⟨Subtype.ext h1, by omega⟩)
      · rcases hg with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · rcases hg with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · rcases hg with ⟨_, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact Or.inr (Or.inr ⟨Subtype.ext h1, by omega⟩)
      · obtain ⟨x, _, hxn, ⟨h1, h2⟩ | ⟨_, h2⟩⟩ := hg
        · exact Or.inl ⟨by omega, Or.inr (by omega)⟩
        · omega

/-- **Claim (`\label{no aux vertes reach}`, `Main-Transitivity.tex:1543`)**:
for `1 ≤ u < v ≤ n`, every temporal path from `v' = n + v` to `u' = n + u` in `dirSelfRedGraph 𝒢`
visits `x_2`. -/
theorem claim_no_aux_verts_reach (strict : Bool) (𝒢 : TemporalGraphData)
    {u v : ℕ} (hu1 : 1 ≤ u) (huv : u < v) (hvn : v ≤ 𝒢.distinctVerts.length)
    {vu' uu' : {x // x ∈ (dirSelfRedGraph 𝒢).vertices}}
    (hvu : vu'.1 = 𝒢.distinctVerts.length + v) (huu : uu'.1 = 𝒢.distinctVerts.length + u)
    (p : (dirSelfRedGraph 𝒢).toDirTemporalGraph.TemporalPath strict vu' uu') :
    sec5X2 𝒢 ∈ p.verts := by
  by_contra hno_x2
  obtain ⟨q, hq_nd, hq_sub⟩ := p.exists_nodup
  have hqx2 : sec5X2 𝒢 ∉ q.verts := fun h ↦ hno_x2 (hq_sub _ h)
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  have hv1 : 1 ≤ v := by omega
  have hne_vu : vu' ≠ uu' := fun h ↦ by have := congrArg Subtype.val h; omega
  obtain ⟨hpos, hq0, hqr⟩ := path_pos_and_endpoints hne_vu q
  have hqv := q.length_verts
  have hinj := List.nodup_iff_injective_get.mp hq_nd
  have ht0_ge_L : L ≤ (q.times[0]'hpos).1 := by
    have hadj0 := q.adj_step 0 hpos
    rw [hq0] at hadj0
    exact (aux_adj_cases 𝒢 hv1 hvn hvu).1 hadj0 |>.1
  have hall_ge_L : ∀ i (hi : i < q.times.length), L ≤ (q.times[i]'hi).1 := fun i hi ↦
    ht0_ge_L.trans (q.time_le_of_le (Nat.zero_le i) hi)
  have hno_orig : ∀ m (hm : m < q.verts.length), ¬(q.verts[m]'hm).1 ≤ n := by
    intro m hm hle
    have hm_ne0 : m ≠ 0 := fun h ↦ by subst h; rw [hq0] at hle; omega
    have hm_ner : m ≠ q.times.length := fun h ↦ by subst h; rw [hqr] at hle; omega
    have hadj_in := q.adj_step (m - 1) (by omega)
    have hadj_out := q.adj_step m (by omega)
    have hadj_in' : ((dirSelfRedGraph 𝒢).toDirTemporalGraph.snapshot
        (q.times[m - 1]'(by omega))).Adj (q.verts[m - 1]'(by omega))
        (q.verts[m]'(by omega)) := by
      convert hadj_in using 2
      omega
    have h1 := ((orig_adj_ge_L_unique 𝒢 (hall_ge_L (m - 1) (by omega)) hle).2 hadj_in').1
    have h2 := ((orig_adj_ge_L_unique 𝒢 (hall_ge_L m (by omega)) hle).1 hadj_out).1
    have heq_ends : q.verts[m - 1]'(by omega) = q.verts[m + 1]'(by omega) :=
      Subtype.ext (h1.trans h2.symm)
    have hf : (⟨m - 1, by omega⟩ : Fin q.verts.length) = ⟨m + 1, by omega⟩ := hinj heq_ends
    have : m - 1 = m + 1 := congrArg Fin.val hf
    omega
  have x1_step_out : ∀ i (hi : i < q.times.length), q.verts[i]'(by omega) = sec5X1 𝒢 →
      ∃ w, 1 ≤ w ∧ w ≤ n ∧ (q.verts[i + 1]'(by omega)).1 = n + w ∧
        (q.times[i]'hi).1 = L + w := by
    intro i hi hvi
    have hadj := q.adj_step i hi
    rw [hvi] at hadj
    have hg := (dirSelfRedGraph_snap_ge 𝒢 (hall_ge_L i hi) (sec5X1 𝒢) _).mp hadj
    split_ifs at hg with h0 h1 h2 h3 h4
    · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X1_val] at h; omega)
    · rcases hg with ⟨h, _⟩ | ⟨_, h⟩
      · rw [sec5X1_val] at h; omega
      · exact ⟨(q.times[i]'hi).1 - L, by omega, h1, h, by omega⟩
    · rcases hg with ⟨_, h⟩ | ⟨h, _⟩
      · dsimp only at h
        exact absurd (Subtype.ext (h.trans (sec5X2_val 𝒢).symm) ▸
          List.getElem_mem (by omega)) hqx2
      · dsimp only at h; rw [sec5X1_val] at h; omega
    · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only at h; rw [sec5X1_val] at h; omega)
    · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [sec5X1_val] at h; omega)
    · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X1_val] at h; omega)
  have x3_step_out : ∀ i (hi : i < q.times.length), q.verts[i]'(by omega) = sec5X3 𝒢 →
      ∃ w, 1 ≤ w ∧ w ≤ n ∧ (q.verts[i + 1]'(by omega)).1 = n + w ∧
        (q.times[i]'hi).1 = L + n + 2 + w := by
    intro i hi hvi
    have hadj := q.adj_step i hi
    rw [hvi] at hadj
    have hg := (dirSelfRedGraph_snap_ge 𝒢 (hall_ge_L i hi) (sec5X3 𝒢) _).mp hadj
    split_ifs at hg with h0 h1 h2 h3 h4
    · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X3_val] at h; omega)
    · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (rw [sec5X3_val] at h; omega)
    · rcases hg with ⟨h, _⟩ | ⟨h, _⟩ <;> (dsimp only at h; rw [sec5X3_val] at h; omega)
    · rcases hg with ⟨h, _⟩ | ⟨_, h⟩
      · dsimp only at h; rw [sec5X3_val] at h; omega
      · dsimp only at h
        exact absurd (Subtype.ext (h.trans (sec5X2_val 𝒢).symm) ▸
          List.getElem_mem (by omega)) hqx2
    · rcases hg with ⟨h, _⟩ | ⟨_, h⟩
      · rw [sec5X3_val] at h; omega
      · exact ⟨(q.times[i]'hi).1 - L - (n + 2), by omega, by omega, h, by omega⟩
    · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X3_val] at h; omega)
  have hadj0 := q.adj_step 0 hpos
  rw [hq0] at hadj0
  rcases ((aux_adj_cases 𝒢 hv1 hvn hvu).1 hadj0).2 with
    ⟨hv1_orig, _⟩ | ⟨hv1_x1, ht0_eq⟩ | ⟨hv1_x3, ht0_eq⟩
  · exact hno_orig 1 (by omega) (hv1_orig ▸ hvn)
  · have hgt1 : 1 < q.times.length := by
      by_contra hle1
      have hl1 : q.times.length = 1 := by omega
      have hend : q.verts[1]'(by omega) = uu' := by simpa [hl1] using hqr
      have : (sec5X1 𝒢).1 = uu'.1 := congrArg Subtype.val (hv1_x1.symm.trans hend)
      rw [sec5X1_val] at this; omega
    obtain ⟨w, hw1, hwn, hvw, ht1_eq⟩ := x1_step_out 1 hgt1 hv1_x1
    have hle01 := q.time_le_of_le (i := 0) (j := 1) (by omega) hgt1
    have hw_ne_v : w ≠ v := by
      intro h; subst h
      have heq02 : q.verts[0]'(by omega) = q.verts[2]'(by omega) :=
        Subtype.ext (by rw [hq0, hvu, hvw])
      have hf : (⟨0, by omega⟩ : Fin q.verts.length) = ⟨2, by omega⟩ := hinj heq02
      simp at hf
    have hv_lt_w : v < w := by omega
    have hgt2 : 2 < q.times.length := by
      by_contra hle2
      have hl2 : q.times.length = 2 := by omega
      have hend : q.verts[2]'(by omega) = uu' := by simpa [hl2] using hqr
      have : n + w = n + u := hvw.symm.trans (congrArg Subtype.val hend |>.trans huu)
      omega
    have hadj2 := q.adj_step 2 hgt2
    rcases ((aux_adj_cases 𝒢 hw1 hwn hvw).1 hadj2).2 with
      ⟨hw_orig, _⟩ | ⟨hv3_x1, _⟩ | ⟨hv3_x3, ht2_eq⟩
    · exact hno_orig 3 (by omega) (hw_orig ▸ hwn)
    · have hf : (⟨1, by omega⟩ : Fin q.verts.length) = ⟨3, by omega⟩ :=
        hinj (hv1_x1.trans hv3_x1.symm)
      simp at hf
    · have hgt3 : 3 < q.times.length := by
        by_contra hle3
        have hl3 : q.times.length = 3 := by omega
        have hend : q.verts[3]'(by omega) = uu' := by simpa [hl3] using hqr
        have : (sec5X3 𝒢).1 = uu'.1 := congrArg Subtype.val (hv3_x3.symm.trans hend)
        rw [sec5X3_val] at this; omega
      obtain ⟨z, hz1, hzn, hvz, ht3_eq⟩ := x3_step_out 3 hgt3 hv3_x3
      have hle23 := q.time_le_of_le (i := 2) (j := 3) (by omega) hgt3
      have hz_ne_w : z ≠ w := by
        intro h; subst h
        have heq24 : q.verts[2]'(by omega) = q.verts[4]'(by omega) :=
          Subtype.ext (hvw.trans hvz.symm)
        have hf : (⟨2, by omega⟩ : Fin q.verts.length) = ⟨4, by omega⟩ := hinj heq24
        simp at hf
      have hw_lt_z : w < z := by omega
      have hgt4 : 4 < q.times.length := by
        by_contra hle4
        have hl4 : q.times.length = 4 := by omega
        have hend : q.verts[4]'(by omega) = uu' := by simpa [hl4] using hqr
        have : n + z = n + u := hvz.symm.trans (congrArg Subtype.val hend |>.trans huu)
        omega
      have hadj4 := q.adj_step 4 hgt4
      rcases ((aux_adj_cases 𝒢 hz1 hzn hvz).1 hadj4).2 with
        ⟨hz_orig, _⟩ | ⟨hv5_x1, _⟩ | ⟨hv5_x3, _⟩
      · exact hno_orig 5 (by omega) (hz_orig ▸ hzn)
      · have hf : (⟨1, by omega⟩ : Fin q.verts.length) = ⟨5, by omega⟩ :=
          hinj (hv1_x1.trans hv5_x1.symm)
        simp at hf
      · have hf : (⟨3, by omega⟩ : Fin q.verts.length) = ⟨5, by omega⟩ :=
          hinj (hv3_x3.trans hv5_x3.symm)
        simp at hf
  · have hgt1 : 1 < q.times.length := by
      by_contra hle1
      have hl1 : q.times.length = 1 := by omega
      have hend : q.verts[1]'(by omega) = uu' := by simpa [hl1] using hqr
      have : (sec5X3 𝒢).1 = uu'.1 := congrArg Subtype.val (hv1_x3.symm.trans hend)
      rw [sec5X3_val] at this; omega
    obtain ⟨w, hw1, hwn, hvw, ht1_eq⟩ := x3_step_out 1 hgt1 hv1_x3
    have hle01 := q.time_le_of_le (i := 0) (j := 1) (by omega) hgt1
    have hw_ne_v : w ≠ v := by
      intro h; subst h
      have heq02 : q.verts[0]'(by omega) = q.verts[2]'(by omega) :=
        Subtype.ext (by rw [hq0, hvu, hvw])
      have hf : (⟨0, by omega⟩ : Fin q.verts.length) = ⟨2, by omega⟩ := hinj heq02
      simp at hf
    have hv_lt_w : v < w := by omega
    have hgt2 : 2 < q.times.length := by
      by_contra hle2
      have hl2 : q.times.length = 2 := by omega
      have hend : q.verts[2]'(by omega) = uu' := by simpa [hl2] using hqr
      have : n + w = n + u := hvw.symm.trans (congrArg Subtype.val hend |>.trans huu)
      omega
    have hadj2 := q.adj_step 2 hgt2
    have hle02 := q.time_le_of_le (i := 0) (j := 2) (by omega) hgt2
    rcases ((aux_adj_cases 𝒢 hw1 hwn hvw).1 hadj2).2 with
      ⟨hw_orig, _⟩ | ⟨_, ht2_eq⟩ | ⟨hv3_x3, _⟩
    · exact hno_orig 3 (by omega) (hw_orig ▸ hwn)
    · omega
    · have hf : (⟨1, by omega⟩ : Fin q.verts.length) = ⟨3, by omega⟩ :=
        hinj (hv1_x3.trans hv3_x3.symm)
      simp at hf

/-- **Claim (`\label{only original vertices}`, `Main-Transitivity.tex:1556`)**:
for any closed TCC `S` of cardinality `> 4` in `dirSelfRedGraph 𝒢`, every vertex `z ∈ S` satisfies
`z.1 ≤ 𝒢.distinctVerts.length`. -/
theorem claim_only_original_vertices (strict : Bool) (𝒢 : TemporalGraphData)
    {S : Finset {v // v ∈ (dirSelfRedGraph 𝒢).vertices}} (hcard : 4 < S.card)
    (hcl : (dirSelfRedGraph 𝒢).toDirTemporalGraph.IsClosedTCC strict (S : Set _)) :
    ∀ z ∈ S, z.1 ≤ 𝒢.distinctVerts.length := by
  classical
  set n := 𝒢.distinctVerts.length
  set L := 𝒢.snapshots.length
  have hx2_not : sec5X2 𝒢 ∉ S := claim_x2_not_in_S strict 𝒢 hcard hcl
  rw [DirectedTemporalGraph.isClosedTCC_iff] at hcl
  have hnot_both : ¬(sec5X1 𝒢 ∈ S ∧ sec5X3 𝒢 ∈ S) := fun ⟨h1, h3⟩ ↦
    (claim_nearly_complete_dir strict 𝒢).1
      ((DirectedTemporalGraph.reachabilityDigraph_adj _ _ _ _).mpr (hcl h3 h1).reaches)
  simp_rw [DirectedTemporalGraph.reachesIn_iff] at hcl
  let S_orig := S.filter fun z ↦ z.1 ≤ n
  let S_aux := S.filter fun z ↦ n < z.1 ∧ z.1 ≤ 2 * n
  let S_top := S.filter fun z ↦ 2 * n < z.1
  have haux_le1 : S_aux.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    by_contra hab
    obtain ⟨haS, ha_gt, ha_le⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hb_gt, hb_le⟩ := Finset.mem_filter.mp hb
    have hval_ne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · obtain ⟨p, hpS⟩ := hcl hbS haS
      exact hx2_not (hpS _ (claim_no_aux_verts_reach strict 𝒢 (u := a.1 - n) (v := b.1 - n)
        (by omega) (by omega) (by omega) (by omega) (by omega) p))
    · obtain ⟨p, hpS⟩ := hcl haS hbS
      exact hx2_not (hpS _ (claim_no_aux_verts_reach strict 𝒢 (u := b.1 - n) (v := a.1 - n)
        (by omega) (by omega) (by omega) (by omega) (by omega) p))
  have htop_le1 : S_top.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    obtain ⟨haS, ha_gt⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hb_gt⟩ := Finset.mem_filter.mp hb
    have ha_hi := ((mem_selfRed_vertices_iff 𝒢 a.1).mp a.2).2
    have hb_hi := ((mem_selfRed_vertices_iff 𝒢 b.1).mp b.2).2
    have ha_cases : a = sec5X1 𝒢 ∨ a = sec5X3 𝒢 := by
      have hne2 : a.1 ≠ 2 * n + 2 := fun h ↦
        hx2_not (Subtype.ext (h.trans (sec5X2_val 𝒢).symm) ▸ haS)
      rcases (by omega : a.1 = 2 * n + 1 ∨ a.1 = 2 * n + 3) with h1 | h3
      · exact Or.inl (Subtype.ext (h1.trans (sec5X1_val 𝒢).symm))
      · exact Or.inr (Subtype.ext (h3.trans (sec5X3_val 𝒢).symm))
    have hb_cases : b = sec5X1 𝒢 ∨ b = sec5X3 𝒢 := by
      have hne2 : b.1 ≠ 2 * n + 2 := fun h ↦
        hx2_not (Subtype.ext (h.trans (sec5X2_val 𝒢).symm) ▸ hbS)
      rcases (by omega : b.1 = 2 * n + 1 ∨ b.1 = 2 * n + 3) with h1 | h3
      · exact Or.inl (Subtype.ext (h1.trans (sec5X1_val 𝒢).symm))
      · exact Or.inr (Subtype.ext (h3.trans (sec5X3_val 𝒢).symm))
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · rfl
    · exact absurd ⟨haS, hbS⟩ hnot_both
    · exact absurd ⟨hbS, haS⟩ hnot_both
    · rfl
  have hS_sub : S ⊆ (S_orig ∪ S_aux) ∪ S_top := fun z hz ↦ by
    by_cases h1 : z.1 ≤ n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, h1⟩))
    · by_cases h2 : z.1 ≤ 2 * n
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hz, by omega, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, by omega⟩)
  have hS_card_le : S.card ≤ S_orig.card + S_aux.card + S_top.card :=
    (Finset.card_le_card hS_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have horig_ge3 : 3 ≤ S_orig.card := by omega
  obtain ⟨u, hu_orig, v, hv_orig, huv⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < S_orig.card)
  obtain ⟨huS, hu_le⟩ := Finset.mem_filter.mp hu_orig
  obtain ⟨hvS, hv_le⟩ := Finset.mem_filter.mp hv_orig
  have htop_forces_aux : ∀ z_top ∈ S, (z_top = sec5X1 𝒢 ∨ z_top = sec5X3 𝒢) →
      ∀ w ∈ S_orig, ∃ w' ∈ S_aux, w'.1 = n + w.1 := by
    intro z_top hzS hcases w hw_orig
    obtain ⟨hwS, hw_le⟩ := Finset.mem_filter.mp hw_orig
    have hzw_ne : z_top ≠ w := by
      rintro rfl
      rcases hcases with h | h <;>
        (have hv := congrArg Subtype.val h; simp only [sec5X1_val, sec5X3_val] at hv; omega)
    obtain ⟨p, hpS⟩ := hcl hzS hwS
    obtain ⟨hpos, hv0, hvr⟩ := path_pos_and_endpoints hzw_ne p
    have hpv := p.length_verts
    have ht0_gt_L : L < (p.times[0]'hpos).1 := by
      have hadj0 := p.adj_step 0 hpos
      rw [hv0] at hadj0
      rcases hcases with rfl | rfl
      · by_cases hx2_step : p.verts[1]'(by omega) = sec5X2 𝒢
        · exact absurd (hx2_step ▸ hpS _ (List.getElem_mem (by omega))) hx2_not
        · by_cases ht : (p.times[0]'hpos).1 < L
          · obtain ⟨h_le, _, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht (sec5X1 𝒢) _).mp hadj0
            rw [sec5X1_val] at h_le; omega
          · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) (sec5X1 𝒢) _).mp hadj0
            split_ifs at hg with h0
            · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X1_val] at h; omega)
            all_goals omega
      · by_cases ht : (p.times[0]'hpos).1 < L
        · obtain ⟨h_le, _, _, _⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht (sec5X3 𝒢) _).mp hadj0
          rw [sec5X3_val] at h_le; omega
        · have hg := (dirSelfRedGraph_snap_ge 𝒢 (Nat.le_of_not_lt ht) (sec5X3 𝒢) _).mp hadj0
          split_ifs at hg with h0
          · obtain ⟨x, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := hg <;> (rw [sec5X3_val] at h; omega)
          all_goals omega
    let r := p.times.length
    have ht_last_ge : L ≤ (p.times[r - 1]'(by omega)).1 :=
      ht0_gt_L.le.trans (p.time_le_of_le (Nat.zero_le _) (by omega))
    have hadj_last := p.adj_step (r - 1) (by omega)
    have hlast_eq : p.verts[r - 1 + 1]'(by omega) = w := by
      simpa [r, Nat.sub_add_cancel hpos] using hvr
    rw [hlast_eq] at hadj_last
    set w' := p.verts[r - 1]'(by omega)
    have hw'_val : w'.1 = n + w.1 := ((orig_adj_ge_L_unique 𝒢 ht_last_ge hw_le).2 hadj_last).1
    have hw'_S : w' ∈ S := hpS _ (List.getElem_mem (by omega))
    have hw_ge1 : 1 ≤ w.1 := ((mem_selfRed_vertices_iff 𝒢 w.1).mp w.2).1
    exact ⟨w', Finset.mem_filter.mpr ⟨hw'_S, by omega, by omega⟩, hw'_val⟩
  have htop_empty : S_top = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    obtain ⟨hzS, hz_gt⟩ := Finset.mem_filter.mp hz
    have hz_hi := ((mem_selfRed_vertices_iff 𝒢 z.1).mp z.2).2
    have hne2 : z.1 ≠ 2 * n + 2 := fun h ↦
      hx2_not (Subtype.ext (h.trans (sec5X2_val 𝒢).symm) ▸ hzS)
    have hcases : z = sec5X1 𝒢 ∨ z = sec5X3 𝒢 := by
      rcases (by omega : z.1 = 2 * n + 1 ∨ z.1 = 2 * n + 3) with h1 | h3
      · exact Or.inl (Subtype.ext (h1.trans (sec5X1_val 𝒢).symm))
      · exact Or.inr (Subtype.ext (h3.trans (sec5X3_val 𝒢).symm))
    obtain ⟨u', hu'_aux, hu'_eq⟩ := htop_forces_aux z hzS hcases u hu_orig
    obtain ⟨v', hv'_aux, hv'_eq⟩ := htop_forces_aux z hzS hcases v hv_orig
    have huv' : u' = v' := Finset.card_le_one.mp haux_le1 u' hu'_aux v' hv'_aux
    exact huv (Subtype.ext (by have := congrArg Subtype.val huv'; omega))
  have haux_empty : S_aux = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w' hw' ↦ by
    obtain ⟨hw'S, hw'_gt, hw'_le⟩ := Finset.mem_filter.mp hw'
    let w_val := w'.1 - n
    have hw1 : 1 ≤ w_val := by omega
    have hwn : w_val ≤ n := by omega
    obtain ⟨targ, htargS, htarg_le, htarg_ne⟩ :
        ∃ targ ∈ S, targ.1 ≤ n ∧ targ.1 ≠ w_val := by
      by_cases huw : u.1 = w_val
      · exact ⟨v, hvS, hv_le, fun hvw ↦ huv (Subtype.ext (huw.trans hvw.symm))⟩
      · exact ⟨u, huS, hu_le, huw⟩
    have hw'_ne_t : w' ≠ targ := fun h ↦ by have := congrArg Subtype.val h; omega
    obtain ⟨p₀, hp₀S⟩ := hcl hw'S htargS
    obtain ⟨q, hq_nd, hq_sub⟩ := p₀.exists_nodup
    have hqS : ∀ z ∈ q.verts, z ∈ S := fun z hz ↦ hp₀S z (hq_sub z hz)
    obtain ⟨hpos, hq0, hqr⟩ := path_pos_and_endpoints hw'_ne_t q
    have hqv := q.length_verts
    have hadj0 := q.adj_step 0 hpos
    rw [hq0] at hadj0
    obtain ⟨ht0_ge, hstep0⟩ := (aux_adj_cases 𝒢 hw1 hwn (by omega : w'.1 = n + w_val)).1 hadj0
    rcases hstep0 with ⟨hq1_w, _⟩ | ⟨hq1_x1, _⟩ | ⟨hq1_x3, _⟩
    · have hgt1 : 1 < q.times.length := by
        by_contra hle1
        have hl1 : q.times.length = 1 := by omega
        have hend : q.verts[1]'(by omega) = targ := by simpa [hl1] using hqr
        exact htarg_ne (congrArg Subtype.val hend ▸ hq1_w)
      have ht1_ge : L ≤ (q.times[1]'hgt1).1 :=
        ht0_ge.trans (q.time_le_of_le (i := 0) (j := 1) (by omega) hgt1)
      have hadj1 := q.adj_step 1 hgt1
      have hq2_val := ((orig_adj_ge_L_unique 𝒢 ht1_ge (hq1_w ▸ hwn)).1 hadj1).1
      have heq02 : q.verts[0]'(by omega) = q.verts[2]'(by omega) :=
        Subtype.ext (by rw [hq0, hq2_val, hq1_w]; omega)
      have hf : (⟨0, by omega⟩ : Fin q.verts.length) = ⟨2, by omega⟩ :=
        (List.nodup_iff_injective_get.mp hq_nd) heq02
      simp at hf
    · have hx1_S : sec5X1 𝒢 ∈ S := hq1_x1 ▸ hqS _ (List.getElem_mem (by omega))
      have hx1_top : sec5X1 𝒢 ∈ S_top :=
        Finset.mem_filter.mpr ⟨hx1_S, by rw [sec5X1_val]; omega⟩
      rw [htop_empty] at hx1_top
      exact Finset.notMem_empty _ hx1_top
    · have hx3_S : sec5X3 𝒢 ∈ S := hq1_x3 ▸ hqS _ (List.getElem_mem (by omega))
      have hx3_top : sec5X3 𝒢 ∈ S_top :=
        Finset.mem_filter.mpr ⟨hx3_S, by rw [sec5X3_val]; omega⟩
      rw [htop_empty] at hx3_top
      exact Finset.notMem_empty _ hx3_top
  intro z hz
  rcases Finset.mem_union.mp (hS_sub hz) with hOA | hT
  · rcases Finset.mem_union.mp hOA with hO | hA
    · exact (Finset.mem_filter.mp hO).2
    · rw [haux_empty] at hA; exact absurd hA (Finset.notMem_empty z)
  · rw [htop_empty] at hT; exact absurd hT (Finset.notMem_empty z)

/-! ### Theorem `\ref{ctcc is hard}` (`Main-Transitivity.tex:1331`) -/

/-- Equivalence of `dirClosedSelfRed I ∈ DirClosedTCC strict` and `I ∈ DirClosedTCC strict`
whenever `4 < I.k`. -/
theorem dirClosedSelfRed_mem_iff (strict : Bool) {I : TCCInstance} (hk : 4 < I.k) :
    dirClosedSelfRed I ∈ DirClosedTCC strict ↔ I ∈ DirClosedTCC strict := by
  classical
  rcases I with ⟨𝒢, k⟩
  simp only [mem_DirClosedTCC_iff, dirClosedSelfRed_tgraph, dirClosedSelfRed_k] at hk ⊢
  have hnd : 𝒢.distinctVerts.Nodup := 𝒢.nodup_distinctVerts
  constructor
  · rintro ⟨S, hkS, hcl⟩
    have hcard_gt4 : 4 < S.card := lt_of_lt_of_le hk hkS
    have hall_orig := claim_only_original_vertices strict 𝒢 hcard_gt4 hcl
    have horig_mem_V : ∀ z : {v // v ∈ (dirSelfRedGraph 𝒢).vertices},
        (hz_le : z.1 ≤ 𝒢.distinctVerts.length) →
        𝒢.distinctVerts[z.1 - 1]'(by
          have := ((mem_selfRed_vertices_iff 𝒢 z.1).mp z.2).1; omega) ∈ 𝒢.vertices := by
      intro z hz_le
      have hz_ge1 := ((mem_selfRed_vertices_iff 𝒢 z.1).mp z.2).1
      exact TemporalGraphData.mem_distinctVerts.mp (List.getElem_mem (by omega))
    obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let v_def : {v // v ∈ 𝒢.vertices} := ⟨𝒢.distinctVerts[s₀.1 - 1]'(by
      have := ((mem_selfRed_vertices_iff 𝒢 s₀.1).mp s₀.2).1
      have := hall_orig s₀ hs₀; omega), horig_mem_V s₀ (hall_orig s₀ hs₀)⟩
    let φ : {v // v ∈ (dirSelfRedGraph 𝒢).vertices} → {v // v ∈ 𝒢.vertices} := fun z ↦
      if hz : z.1 ≤ 𝒢.distinctVerts.length then ⟨𝒢.distinctVerts[z.1 - 1]'(by
        have := ((mem_selfRed_vertices_iff 𝒢 z.1).mp z.2).1; omega), horig_mem_V z hz⟩
      else v_def
    have hinjφ : Set.InjOn φ (S : Set _) := by
      intro a ha b hb hab
      have ha_le := hall_orig a ha
      have hb_le := hall_orig b hb
      have ha_ge := ((mem_selfRed_vertices_iff 𝒢 a.1).mp a.2).1
      have hb_ge := ((mem_selfRed_vertices_iff 𝒢 b.1).mp b.2).1
      simp only [φ, ha_le, hb_le, ↓reduceDIte, Subtype.mk.injEq] at hab
      have hidx := (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).mp hab
      exact Subtype.ext (by omega)
    refine ⟨S.image φ, by rw [Finset.card_image_of_injOn hinjφ]; exact hkS, ?_⟩
    rw [DirectedTemporalGraph.isClosedTCC_iff] at hcl ⊢
    simp_rw [DirectedTemporalGraph.reachesIn_iff] at hcl
    intro x hx y hy
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hy
    by_cases hab : a = b
    · subst hab; exact DirectedTemporalGraph.reachesIn_refl hx
    · rw [DirectedTemporalGraph.reachesIn_iff]
      obtain ⟨p₀, hp₀S⟩ := hcl haS hbS
      obtain ⟨q, hq_nd, hq_sub⟩ := p₀.exists_nodup
      have hqS : ∀ z ∈ q.verts, z ∈ S := fun z hz ↦ hp₀S z (hq_sub z hz)
      have hq_orig : ∀ z ∈ q.verts, z.1 ≤ 𝒢.distinctVerts.length :=
        fun z hz ↦ hall_orig z (hqS z hz)
      obtain ⟨hpos, hq0, hqr⟩ := path_pos_and_endpoints hab q
      have hqv := q.length_verts
      have htimes_lt_L : ∀ i (hi : i < q.times.length),
          (q.times[i]'hi).1 < 𝒢.snapshots.length := by
        intro i hi
        by_contra hge
        have ht_ge := Nat.le_of_not_lt hge
        have hadj := q.adj_step i hi
        have hu_le : (q.verts[i]'(by omega)).1 ≤ 𝒢.distinctVerts.length :=
          hq_orig _ (List.getElem_mem (by omega))
        have hv_le : (q.verts[i + 1]'(by omega)).1 ≤ 𝒢.distinctVerts.length :=
          hq_orig _ (List.getElem_mem (by omega))
        have hw_eq := ((orig_adj_ge_L_unique 𝒢 ht_ge hu_le).1 hadj).1
        have hv_ge1 := ((mem_selfRed_vertices_iff 𝒢 (q.verts[i]'(by omega)).1).mp
          (q.verts[i]'(by omega)).2).1
        omega
      let q_mapped : 𝒢.toDirTemporalGraph.TemporalPath strict (φ a) (φ b) :=
        { verts := q.verts.map φ
          verts_ne_nil := by simp [q.verts_ne_nil]
          head_eq := by rw [List.head_map, List.head_eq_getElem_zero, hq0]
          getLast_eq := by rw [List.getLast_map, q.getLast_eq]
          times := List.ofFn fun i : Fin q.times.length ↦ ⟨(q.times[i.1]'i.2).1,
            htimes_lt_L i.1 i.2⟩
          length_verts := by simp [hqv]
          adj_step i hi := by
            simp only [List.length_ofFn] at hi
            have ht_lt : (q.times[i]'hi).1 < 𝒢.snapshots.length := htimes_lt_L i hi
            have hadj := q.adj_step i hi
            obtain ⟨hu_le, hv_le, hne_uv, hes⟩ := (dirSelfRedGraph_snap_lt 𝒢 ht_lt _ _).mp hadj
            have hu_ge1 := ((mem_selfRed_vertices_iff 𝒢 _).mp (q.verts[i]'(by omega)).2).1
            have hv_ge1 := ((mem_selfRed_vertices_iff 𝒢 _).mp (q.verts[i + 1]'(by omega)).2).1
            have hu_lt : (q.verts[i]'(by omega)).1 - 1 < 𝒢.distinctVerts.length := by omega
            have hv_lt : (q.verts[i + 1]'(by omega)).1 - 1 < 𝒢.distinctVerts.length := by omega
            rw [List.getD_eq_getElem _ _ hu_lt, List.getD_eq_getElem _ _ hv_lt] at hes
            simp only [List.getElem_ofFn, List.getElem_map]
            have hφu : φ (q.verts[i]'(by omega)) =
                ⟨𝒢.distinctVerts[(q.verts[i]'(by omega)).1 - 1]'hu_lt,
                  horig_mem_V _ hu_le⟩ := by
              simp only [φ, hu_le, ↓reduceDIte]
            have hφv : φ (q.verts[i + 1]'(by omega)) =
                ⟨𝒢.distinctVerts[(q.verts[i + 1]'(by omega)).1 - 1]'hv_lt,
                  horig_mem_V _ hv_le⟩ := by
              simp only [φ, hv_le, ↓reduceDIte]
            rw [hφu, hφv]
            change 𝒢.distinctVerts[(q.verts[i]'(by omega)).1 - 1] ≠
              𝒢.distinctVerts[(q.verts[i + 1]'(by omega)).1 - 1] ∧ _
            refine ⟨fun heq ↦ hne_uv ?_, hes⟩
            have hidx := (hnd.getElem_inj_iff (hi := hu_lt) (hj := hv_lt)).mp heq
            omega
          time_chain := by
            rw [List.isChain_iff_getElem]
            intro i hi
            simp only [List.length_ofFn] at hi
            have hch := List.isChain_iff_getElem.mp q.time_chain i hi
            cases strict
            · simp only [List.getElem_ofFn, timeRel_false, Fin.le_iff_val_le_val] at hch ⊢
              exact hch
            · simp only [List.getElem_ofFn, timeRel_true, Fin.lt_def] at hch ⊢
              exact hch }
      refine ⟨q_mapped, fun w hw ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (hqS z hz))
  · rintro ⟨C, hkC, hcl⟩
    let ψ : {v // v ∈ 𝒢.vertices} → {v // v ∈ (dirSelfRedGraph 𝒢).vertices} := fun u ↦
      ⟨𝒢.distinctVerts.idxOf u.1 + 1, (mem_selfRed_vertices_iff 𝒢 _).mpr ⟨by omega, by
        have := List.idxOf_lt_length_of_mem (TemporalGraphData.mem_distinctVerts.mpr u.2)
        omega⟩⟩
    have hinjψ : Set.InjOn ψ (C : Set _) := fun u _ v _ huv ↦ Subtype.ext <|
      (List.idxOf_inj (TemporalGraphData.mem_distinctVerts.mpr u.2)).mp
        (by have := congrArg Subtype.val huv; dsimp [ψ] at this; omega)
    refine ⟨C.image ψ, by rw [Finset.card_image_of_injOn hinjψ]; exact hkC, ?_⟩
    rw [DirectedTemporalGraph.isClosedTCC_iff] at hcl ⊢
    simp_rw [DirectedTemporalGraph.reachesIn_iff] at hcl ⊢
    intro x hx y hy
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨p, hpC⟩ := hcl huC hvC
    have hpv := p.length_verts
    let p_lifted : (dirSelfRedGraph 𝒢).toDirTemporalGraph.TemporalPath strict (ψ u) (ψ v) :=
      { verts := p.verts.map ψ
        verts_ne_nil := by simp [p.verts_ne_nil]
        head_eq := by rw [List.head_map, p.head_eq]
        getLast_eq := by rw [List.getLast_map, p.getLast_eq]
        times := p.times.map fun t ↦
          ⟨t.1, by rw [dirSelfRedGraph_lifetime]; have : t.1 < 𝒢.snapshots.length := t.2; omega⟩
        length_verts := by simp [hpv]
        adj_step i hi := by
          simp only [List.length_map] at hi
          have hadj := p.adj_step i hi
          change (p.verts[i]'(by omega)).1 ≠ (p.verts[i + 1]'(by omega)).1 ∧ _ at hadj
          simp only [List.getElem_map]
          refine (dirSelfRedGraph_snap_lt 𝒢 (p.times[i]'hi).2 (ψ (p.verts[i]'(by omega)))
            (ψ (p.verts[i + 1]'(by omega)))).mpr ?_
          have ha_mem := TemporalGraphData.mem_distinctVerts.mpr (p.verts[i]'(by omega)).2
          have hb_mem := TemporalGraphData.mem_distinctVerts.mpr (p.verts[i + 1]'(by omega)).2
          have ha_lt := List.idxOf_lt_length_of_mem ha_mem
          have hb_lt := List.idxOf_lt_length_of_mem hb_mem
          refine ⟨by dsimp [ψ]; omega, by dsimp [ψ]; omega, fun heq ↦ hadj.1 ?_, ?_⟩
          · exact (List.idxOf_inj ha_mem).mp (by dsimp [ψ] at heq; omega)
          · dsimp only [ψ]
            simp only [Nat.add_sub_cancel]
            rw [List.getD_eq_getElem _ _ ha_lt, List.getD_eq_getElem _ _ hb_lt,
              List.getElem_idxOf ha_lt, List.getElem_idxOf hb_lt]
            exact hadj.2
        time_chain := by
          rw [List.isChain_iff_getElem]
          intro i hi
          simp only [List.length_map] at hi
          have hch := List.isChain_iff_getElem.mp p.time_chain i hi
          cases strict
          · simp only [List.getElem_map, timeRel_false, Fin.le_iff_val_le_val] at hch ⊢
            exact hch
          · simp only [List.getElem_map, timeRel_true, Fin.lt_def] at hch ⊢
            exact hch }
    refine ⟨p_lifted, fun w hw ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem ψ (hpC z hz))

/-- Equivalence of `undirClosedSelfRed I ∈ ClosedTCC strict` and `I ∈ ClosedTCC strict`
whenever `4 < I.k`. -/
theorem undirClosedSelfRed_mem_iff (strict : Bool) {I : TCCInstance} (hk : 4 < I.k) :
    undirClosedSelfRed I ∈ ClosedTCC strict ↔ I ∈ ClosedTCC strict := by
  have heq_dir : undirClosedSelfRed I ∈ ClosedTCC strict ↔
      dirClosedSelfRed ⟨I.tgraph.symmetrizeSnapshots, I.k⟩ ∈ DirClosedTCC strict := by
    simp only [mem_ClosedTCC_iff, mem_DirClosedTCC_iff, undirClosedSelfRed_tgraph,
      undirClosedSelfRed_k, dirClosedSelfRed_tgraph, dirClosedSelfRed_k, undir_isClosedTCC_iff]
    rw [undirSelfRedGraph_toDirected_eq]
    rfl
  have hk' : 4 < (⟨I.tgraph.symmetrizeSnapshots, I.k⟩ : TCCInstance).k := hk
  rw [heq_dir, dirClosedSelfRed_mem_iff strict hk', ← mem_ClosedTCC_iff_symmetrizeSnapshots]

/-- **Theorem (`\label{ctcc is hard}`, undirected, `Main-Transitivity.tex:1331`)**:
`undirClosedSelfRed` is a polynomial-time self-reduction on instances `(𝒢, k)` with `4 < k`
preserving target `k`, membership in `ClosedTCC strict` (for both `strict = true` and
`strict = false`), missing only a single arc in `G_R'`, and achieving `tvd = tae = 1`. -/
theorem ctcc_self_reduction_undir (strict : Bool) :
    ComputableInPolyTime undirClosedSelfRed encTCCInstance encTCCInstance ∧
      ∀ I : TCCInstance, 4 < I.k →
        (undirClosedSelfRed I).k = I.k ∧
        (undirClosedSelfRed I ∈ ClosedTCC strict ↔ I ∈ ClosedTCC strict) ∧
        IsMissingSingleArc
          ((undirClosedSelfRed I).tgraph.toTemporalGraph.reachabilityDigraph strict) ∧
        (undirClosedSelfRed I).tgraph.tvd strict = 1 ∧
        (undirClosedSelfRed I).tgraph.tae strict = 1 := by
  exact ⟨computableInPolyTime_undirClosedSelfRed, fun I hk ↦
    ⟨rfl, undirClosedSelfRed_mem_iff strict hk, claim_nearly_complete_undir strict I.tgraph,
      (tvd_tae_eq_one_of_undirSelfRed strict I.tgraph).1,
      (tvd_tae_eq_one_of_undirSelfRed strict I.tgraph).2⟩⟩

/-- **Theorem (`\label{ctcc is hard}`, directed, `Main-Transitivity.tex:1331`)**:
`dirClosedSelfRed` is a polynomial-time self-reduction on instances `(𝒢, k)` with `4 < k`
preserving target `k`, membership in `DirClosedTCC strict` (for both `strict = true` and
`strict = false`), missing only a single arc in `G_R'`, and achieving `dirTvd = dirTae = 1`. -/
theorem ctcc_self_reduction_dir (strict : Bool) :
    ComputableInPolyTime dirClosedSelfRed encTCCInstance encTCCInstance ∧
      ∀ I : TCCInstance, 4 < I.k →
        (dirClosedSelfRed I).k = I.k ∧
        (dirClosedSelfRed I ∈ DirClosedTCC strict ↔ I ∈ DirClosedTCC strict) ∧
        IsMissingSingleArc
          ((dirClosedSelfRed I).tgraph.toDirTemporalGraph.reachabilityDigraph strict) ∧
        (dirClosedSelfRed I).tgraph.dirTvd strict = 1 ∧
        (dirClosedSelfRed I).tgraph.dirTae strict = 1 := by
  exact ⟨computableInPolyTime_dirClosedSelfRed, fun I hk ↦
    ⟨rfl, dirClosedSelfRed_mem_iff strict hk, (claim_nearly_complete_dir strict I.tgraph).2.2,
      (tvd_tae_eq_one_of_dirSelfRed strict I.tgraph).1,
      (tvd_tae_eq_one_of_dirSelfRed strict I.tgraph).2⟩⟩

end Papers.arxiv_2406_19514
