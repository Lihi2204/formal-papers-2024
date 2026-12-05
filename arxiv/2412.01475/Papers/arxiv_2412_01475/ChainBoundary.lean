module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.HeightChain

/-!
# Polygon Boundary Reconstruction from Alternating Height Chains

This module proves that the cyclic polygon `altPolygonCycle (altChainVec K' u₀ ts m)` formed from
any admissible alternating height sequence `ts` recovers the boundary of $K'$
(`altChain_isPolygonBoundary`), and extracts the unified generator package `altChain_isGeneratedBy`
together with the strict-chain directional specialization `altChain_isGeneratedByInDir`.

## Main declarations

- `Papers.arxiv_2412_01475.altChain_isPolygonBoundary`.
- `Papers.arxiv_2412_01475.altChain_isGeneratedBy`.
- `Papers.arxiv_2412_01475.altChain_isGeneratedByInDir`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Propositions `\label{prop_convexinsomecone}`,
  `\label{prop_cone_union_tangent}` (subdividing polygon sides
  to obtain alternating generating families).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

section ChainBoundary

private def chainStartIdx (r : ℕ) : ℕ :=
  if r = 0 then 0 else r - 1

private def chainEndIdx (m r : ℕ) : ℕ :=
  if r = m then m else r + 1

private def chainIsHi (r : ℕ) : Bool :=
  if r = 0 then true else decide (r % 2 = 0)

/-- The cyclic polygon `altPolygonCycle (altChainVec K' u₀ ts m)` built from an admissible height
list `ts` forms a valid `IsPolygonBoundary` representation of $K'$. -/
theorem altChain_isPolygonBoundary {K' : Set (EuclideanSpace ℝ (Fin 2))} {k m : ℕ}
    {q' : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K' q')
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {i_max : Fin k}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K')
    (hH_pos : 0 < ⟪q' i_max, rotRight u₀⟫)
    (hht_mem : ∀ y ∈ K', ⟪y, rotRight u₀⟫ ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫)
    (huniq_max : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = ⟪q' i_max, rotRight u₀⟫ → y = q' i_max)
    (hlo0 : sliceLo K' u₀ 0 = 0) {ts : List ℝ} (hts_len : ts.length = m + 1) (hm : 2 ≤ m)
    (hts0 : ts[0]! = 0) (htsm : ts[m]! = ⟪q' i_max, rotRight u₀⟫)
    (hts_pair : ts.Pairwise (· ≤ ·))
    (hts_lt2 : ∀ j : ℕ, j + 2 < ts.length → ts[j]! < ts[j + 2]!)
    (hts_lt_H : ∀ j : ℕ, j < m → ts[j]! < ⟪q' i_max, rotRight u₀⟫)
    (hts_side0 : (ts[1]! = 0 ∧ 0 < sliceHi K' u₀ 0) ∨
      ((0 : ℝ) < ts[1]! ∧ sliceHi K' u₀ 0 = 0))
    (hts_lo : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 0 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_hi : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 1 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_zero_uniq : sliceHi K' u₀ 0 = 0 → ∀ y ∈ K', ⟪y, rotRight u₀⟫ = 0 → y = 0) :
    IsPolygonBoundary K' (altPolygonCycle (altChainVec K' u₀ ts m)) := by
  let z := altChainVec K' u₀ ts m
  let p := altChainPoint K' u₀ ts
  let P_cyc := altPolygonCycle z
  have hpMax_mem : q' i_max ∈ K' :=
    hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_max, rfl⟩
  have hp0 : p 0 = 0 := by simp [p, altChainPoint_def, hts0, hlo0]
  have hv_eq : ∀ r : Fin (m + 1), altVertex z r = p r.1 := altVertex_altChainVec m hp0
  have hts_Icc : ∀ r ≤ m, ts[r]! ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫ := fun r hr ↦
    ⟨hts0 ▸ list_pairwise_le_getElem hts_pair (Nat.zero_le r) (by omega),
      htsm ▸ list_pairwise_le_getElem hts_pair hr (by omega)⟩
  have hmax_s : sliceLo K' u₀ ⟪q' i_max, rotRight u₀⟫ = ⟪q' i_max, u₀⟫ ∧
      sliceHi K' u₀ ⟪q' i_max, rotRight u₀⟫ = ⟪q' i_max, u₀⟫ := by
    have hset : {s : ℝ | ⟪q' i_max, rotRight u₀⟫ • rotRight u₀ + s • u₀ ∈ K'} =
        {⟪q' i_max, u₀⟫} := by
      ext v; simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
      · have heq := huniq_max _ hv (inner_add_smul_rotRight hu₀ _ v).1
        simpa [(inner_add_smul_rotRight hu₀ _ v).2] using congrArg (fun x ↦ ⟪x, u₀⟫) heq
      · rw [hv, add_comm, ← eq_inner_smul_add_rotRight hu₀ (q' i_max)]; exact hpMax_mem
    exact ⟨by rw [sliceLo_def, hset, csInf_singleton],
      by rw [sliceHi_def, hset, csSup_singleton]⟩
  have hpm : p m = q' i_max := by
    dsimp only [p]; rw [altChainPoint_def, htsm]
    have hsl : (if m % 2 = 0 then sliceLo K' u₀ ⟪q' i_max, rotRight u₀⟫
        else sliceHi K' u₀ ⟪q' i_max, rotRight u₀⟫) = ⟪q' i_max, u₀⟫ := by
      split_ifs <;> [exact hmax_s.1; exact hmax_s.2]
    rw [hsl, add_comm, ← eq_inner_smul_add_rotRight hu₀ (q' i_max)]
  have hp_mem : ∀ r ≤ m, p r ∈ K' := fun r hr ↦
    altChainPoint_mem_K hpoly.isConvexBody hu₀ h0_mem hpMax_mem hH_pos m hts_Icc hr
  have hp_ht : ∀ r ≤ m, ⟪p r, rotRight u₀⟫ = ts[r]! := fun r _ ↦ by
    dsimp only [p]; rw [altChainPoint_def]; exact (inner_add_smul_rotRight hu₀ _ _).1
  have heq_hull : K' = convexHull ℝ (range P_cyc) := by
    rw [range_altPolygonCycle]
    refine Subset.antisymm ?_ (convexHull_min (by
      rintro _ ⟨r, rfl⟩; rw [hv_eq]; exact hp_mem r.1 (Nat.lt_succ_iff.mp r.2))
      hpoly.isConvexBody.convex)
    rw [hpoly.eq_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    have hmem_v : ∀ s : Fin (m + 1), p s.1 ∈ convexHull ℝ (range (altVertex z)) := fun s ↦
      subset_convexHull ℝ (range (altVertex z)) ⟨s, hv_eq s⟩
    have hqi_K : q' i ∈ K' := hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i, rfl⟩
    have hqi_front : q' i ∈ frontier K' := by
      rw [hpoly.frontier_eq]; exact mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
    have hqi_ht := hht_mem (q' i) hqi_K
    rcases hqi_ht.1.eq_or_lt with hbot | hpos_i
    · rcases hts_side0 with ⟨hts1_0, hhi0⟩ | ⟨_, hhi0⟩
      · obtain ⟨_, hS0⟩ := sliceSet_eq_Icc hpoly.isConvexBody hu₀ h0_mem hpMax_mem
          le_rfl hH_pos.le hH_pos
        have hqi_de : q' i = ⟪q' i, u₀⟫ • u₀ := by
          conv_lhs => rw [eq_inner_smul_add_rotRight hu₀ (q' i), ← hbot, zero_smul, add_zero]
        have hs_mem : ⟪q' i, u₀⟫ ∈ Icc 0 (sliceHi K' u₀ 0) := by
          have hmem_S : ⟪q' i, u₀⟫ ∈ Icc (sliceLo K' u₀ 0) (sliceHi K' u₀ 0) := hS0.subset (by
            change (0 : ℝ) • rotRight u₀ + ⟪q' i, u₀⟫ • u₀ ∈ K'
            rw [zero_smul, zero_add, ← hqi_de]; exact hqi_K)
          rwa [hlo0] at hmem_S
        have hp1_eq : p 1 = sliceHi K' u₀ 0 • u₀ := by
          simp [p, altChainPoint_def, hts1_0]
        set θ : ℝ := ⟪q' i, u₀⟫ / sliceHi K' u₀ 0
        have hmem_seg : q' i ∈ segment ℝ (p 0) (p 1) := by
          refine ⟨1 - θ, θ, sub_nonneg.mpr ((div_le_one hhi0).mpr hs_mem.2),
            div_nonneg hs_mem.1 hhi0.le, sub_add_cancel _ _, ?_⟩
          rw [hp0, hp1_eq, smul_zero, zero_add, smul_smul,
            div_mul_cancel₀ _ hhi0.ne', ← hqi_de]
        exact (convex_convexHull ℝ _).segment_subset
          (hmem_v ⟨0, by omega⟩) (hmem_v ⟨1, by omega⟩) hmem_seg
      · have hqi0 := hts_zero_uniq hhi0 (q' i) hqi_K hbot.symm
        rw [hqi0, ← hp0]
        exact hmem_v ⟨0, by omega⟩
    · rcases hqi_ht.2.eq_or_lt with htop | hlt_i
      · have heqM := huniq_max (q' i) hqi_K htop
        rw [heqM, ← hpm]
        exact hmem_v ⟨m, by omega⟩
      · have hclass := ((sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem
          hpMax_mem hH_pos hht_mem ⟨hpos_i, hlt_i⟩).2 (q' i)).1 ⟨hqi_front, rfl⟩
        rcases hclass with hlo_case | hhi_case
        · obtain ⟨r, hr_len, hr_ev, htsr⟩ := hts_lo i ⟨hpos_i, hlt_i⟩ hlo_case
          have hp_eq : p r = q' i := by
            simp only [p, altChainPoint_def, hr_ev, ↓reduceIte, htsr]
            exact hlo_case.symm
          rw [← hp_eq]
          exact hmem_v ⟨r, by omega⟩
        · obtain ⟨r, hr_len, hr_odd, htsr⟩ := hts_hi i ⟨hpos_i, hlt_i⟩ hhi_case
          have hr_ne : r % 2 ≠ 0 := by omega
          have hp_eq : p r = q' i := by
            simp only [p, altChainPoint_def, hr_ne, ↓reduceIte, htsr]
            exact hhi_case.symm
          rw [← hp_eq]
          exact hmem_v ⟨r, by omega⟩
  have hside_pair : ∀ r : Fin (m + 1),
      (P_cyc (altSideCycleIdx hm r) = p (chainStartIdx r.1) ∧
        P_cyc (nextFin (Nat.zero_lt_succ m) (altSideCycleIdx hm r)) = p (chainEndIdx m r.1)) ∨
      (P_cyc (altSideCycleIdx hm r) = p (chainEndIdx m r.1) ∧
        P_cyc (nextFin (Nat.zero_lt_succ m) (altSideCycleIdx hm r)) = p (chainStartIdx r.1)) := by
    intro r
    have hrlt : r.1 < m + 1 := r.2
    by_cases hr0 : r.1 = 0
    · right
      have hstart : chainStartIdx r.1 = 0 := by simp [chainStartIdx, hr0]
      have hend : chainEndIdx m r.1 = 1 := by simp [chainEndIdx, hr0, show (0 : ℕ) ≠ m by omega]
      have hsc : altSideCycleIdx hm r = ⟨m, by omega⟩ := by simp [altSideCycleIdx_def, hr0]
      have hnext : nextFin (Nat.zero_lt_succ m) ⟨m, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [nextFin_def]
      have hc1 : altCycleIdx m ⟨m, by omega⟩ = ⟨1, by omega⟩ := by
        have hm_gt : ¬ (m ≤ m / 2) := by omega
        simp [altCycleIdx_def, hm_gt]
      have hc2 : altCycleIdx m ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [altCycleIdx_def]
      rw [hsc, hnext]
      dsimp only [P_cyc]
      rw [altPolygonCycle_def, altPolygonCycle_def, hc1, hc2, hv_eq, hv_eq, hstart, hend]
      exact ⟨rfl, rfl⟩
    · by_cases hrm : r.1 = m
      · have hm0 : m ≠ 0 := by omega
        have hstart : chainStartIdx r.1 = m - 1 := by simp [chainStartIdx, hrm, hm0]
        have hend : chainEndIdx m r.1 = m := by simp [chainEndIdx, hrm]
        have hsc : altSideCycleIdx hm r = ⟨m / 2, by omega⟩ := by
          simp [altSideCycleIdx_def, hrm, hm0]
        have hnext : nextFin (Nat.zero_lt_succ m) ⟨m / 2, by omega⟩ = ⟨m / 2 + 1, by omega⟩ := by
          ext; simp only [val_nextFin]; exact Nat.mod_eq_of_lt (by omega)
        have hc1 : altCycleIdx m ⟨m / 2, by omega⟩ = ⟨2 * (m / 2), by omega⟩ := by
          simp [altCycleIdx_def]
        have hc2 : altCycleIdx m ⟨m / 2 + 1, by omega⟩ = ⟨2 * (m - (m / 2 + 1)) + 1, by omega⟩ := by
          have hgt : ¬ (m / 2 + 1 ≤ m / 2) := by omega
          simp [altCycleIdx_def, hgt]
        rw [hsc, hnext]
        dsimp only [P_cyc]
        rw [altPolygonCycle_def, altPolygonCycle_def, hc1, hc2, hv_eq, hv_eq, hstart, hend]
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · right; refine ⟨congrArg p (by dsimp; omega), congrArg p (by dsimp; omega)⟩
        · left; refine ⟨congrArg p (by dsimp; omega), congrArg p (by dsimp; omega)⟩
      · have hstart : chainStartIdx r.1 = r.1 - 1 := by simp [chainStartIdx, hr0]
        have hend : chainEndIdx m r.1 = r.1 + 1 := by simp [chainEndIdx, hrm]
        by_cases hrodd : r.1 % 2 = 1
        · left
          have hsc : altSideCycleIdx hm r = ⟨r.1 / 2, by omega⟩ := by
            simp [altSideCycleIdx_def, hr0, hrm, hrodd]
          have hnext : nextFin (Nat.zero_lt_succ m) ⟨r.1 / 2, by omega⟩ =
              ⟨r.1 / 2 + 1, by omega⟩ := by
            ext; simp only [val_nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have hc1 : altCycleIdx m ⟨r.1 / 2, by omega⟩ = ⟨r.1 - 1, by omega⟩ := by
            simp only [altCycleIdx_def, show r.1 / 2 ≤ m / 2 by omega, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          have hc2 : altCycleIdx m ⟨r.1 / 2 + 1, by omega⟩ = ⟨r.1 + 1, by omega⟩ := by
            simp only [altCycleIdx_def, show r.1 / 2 + 1 ≤ m / 2 by omega, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
          rw [hsc, hnext]
          dsimp only [P_cyc]
          rw [altPolygonCycle_def, altPolygonCycle_def, hc1, hc2, hv_eq, hv_eq, hstart, hend]
          exact ⟨rfl, rfl⟩
        · right
          have hsc : altSideCycleIdx hm r = ⟨m - r.1 / 2, by omega⟩ := by
            simp [altSideCycleIdx_def, hr0, hrm, hrodd]
          have hnext : nextFin (Nat.zero_lt_succ m) ⟨m - r.1 / 2, by omega⟩ =
              ⟨m - r.1 / 2 + 1, by omega⟩ := by
            ext; simp only [val_nextFin]; exact Nat.mod_eq_of_lt (by omega)
          have hc1 : altCycleIdx m ⟨m - r.1 / 2, by omega⟩ = ⟨r.1 + 1, by omega⟩ := by
            have hgt1 : ¬ (m - r.1 / 2 ≤ m / 2) := by omega
            simp only [altCycleIdx_def, hgt1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          have hc2 : altCycleIdx m ⟨m - r.1 / 2 + 1, by omega⟩ = ⟨r.1 - 1, by omega⟩ := by
            have hgt2 : ¬ (m - r.1 / 2 + 1 ≤ m / 2) := by omega
            simp only [altCycleIdx_def, hgt2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          rw [hsc, hnext]
          dsimp only [P_cyc]
          rw [altPolygonCycle_def, altPolygonCycle_def, hc1, hc2, hv_eq, hv_eq, hstart, hend]
          exact ⟨rfl, rfl⟩
  have hseg_eq : ∀ r : Fin (m + 1),
      segment ℝ (P_cyc (altSideCycleIdx hm r))
        (P_cyc (nextFin (Nat.zero_lt_succ m) (altSideCycleIdx hm r))) =
      segment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) := fun r ↦ by
    rcases hside_pair r with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
  have hopenseg_eq : ∀ r : Fin (m + 1),
      openSegment ℝ (P_cyc (altSideCycleIdx hm r))
        (P_cyc (nextFin (Nat.zero_lt_succ m) (altSideCycleIdx hm r))) =
      openSegment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) := fun r ↦ by
    rcases hside_pair r with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, openSegment_symm]
  have hchain_lt : ∀ r : Fin (m + 1), ¬ (r.1 = 0 ∧ ts[1]! = 0) →
      ts[chainStartIdx r.1]! < ts[chainEndIdx m r.1]! := fun r hnot ↦ by
    by_cases hr0 : r.1 = 0
    · have hm0 : (0 : ℕ) ≠ m := by omega
      rw [show chainStartIdx r.1 = 0 by simp [chainStartIdx, hr0],
        show chainEndIdx m r.1 = 1 by simp [chainEndIdx, hr0, hm0], hts0]
      rcases hts_side0 with ⟨h0, _⟩ | ⟨hpos, _⟩
      · exact absurd ⟨hr0, h0⟩ hnot
      · exact hpos
    · by_cases hrm : r.1 = m
      · have hm0 : m ≠ 0 := by omega
        rw [show chainStartIdx r.1 = m - 1 by simp [chainStartIdx, hrm, hm0],
          show chainEndIdx m r.1 = m by simp [chainEndIdx, hrm], htsm]
        exact hts_lt_H (m - 1) (by omega)
      · rw [show chainStartIdx r.1 = r.1 - 1 by simp [chainStartIdx, hr0],
          show chainEndIdx m r.1 = r.1 + 1 by simp [chainEndIdx, hrm]]
        simpa [show r.1 - 1 + 2 = r.1 + 1 by omega] using hts_lt2 (r.1 - 1) (by omega)
  have hne_end : ∀ r : Fin (m + 1), p (chainStartIdx r.1) ≠ p (chainEndIdx m r.1) := fun r heq ↦ by
    by_cases hflat : r.1 = 0 ∧ ts[1]! = 0
    · rcases hflat with ⟨hr0, h1⟩
      rcases hts_side0 with ⟨_, hhi0⟩ | ⟨hpos, _⟩
      · have hp1 : p 1 = sliceHi K' u₀ 0 • u₀ := by simp [p, altChainPoint_def, h1]
        have hstart : chainStartIdx r.1 = 0 := by simp [chainStartIdx, hr0]
        have hend : chainEndIdx m r.1 = 1 := by simp [chainEndIdx, hr0, show (0 : ℕ) ≠ m by omega]
        rw [hstart, hend, hp0, hp1] at heq
        have h0' := congrArg (fun v ↦ ⟪v, u₀⟫) heq
        rw [inner_zero_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀,
          one_pow, mul_one] at h0'
        linarith
      · linarith
    · have hlt := hchain_lt r hflat
      have hstart_le : chainStartIdx r.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
      have hend_le : chainEndIdx m r.1 ≤ m := by dsimp [chainEndIdx]; split_ifs <;> omega
      have hht := congrArg (fun v ↦ ⟪v, rotRight u₀⟫) heq
      rw [hp_ht _ hstart_le, hp_ht _ hend_le] at hht
      linarith
  have hne_next : ∀ k : Fin (m + 1),
      P_cyc k ≠ P_cyc (nextFin (Nat.zero_lt_succ m) k) := fun k ↦ by
    obtain ⟨r, rfl⟩ := (bijective_altSideCycleIdx hm).surjective k
    rcases hside_pair r with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hne_end r
    · rw [h1, h2]; exact (hne_end r).symm
  have hno_par_strict : ∀ {r : Fin (m + 1)} {r' : ℕ},
      chainStartIdx r.1 < r' → r' < chainEndIdx m r.1 →
      r' % 2 = (if chainIsHi r.1 then 1 else 0) → False := by
    intro r r' hgt hlt hpar
    by_cases hr0 : r.1 = 0
    · simp only [chainStartIdx, chainEndIdx, hr0, ↓reduceIte, show (0 : ℕ) ≠ m by omega] at hgt hlt
      omega
    · by_cases hrm : r.1 = m
      · have hm0 : m ≠ 0 := by omega
        rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hmod : m % 2 = 0 := by omega
          simp only [chainStartIdx, chainEndIdx, chainIsHi, hrm, hm0, hmod, ↓reduceIte]
            at hgt hlt hpar
          omega
        · have hmod : ¬ (m % 2 = 0) := by omega
          simp only [chainStartIdx, chainEndIdx, chainIsHi, hrm, hm0, hmod, ↓reduceIte]
            at hgt hlt hpar
          omega
      · rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hmod : r.1 % 2 = 0 := by omega
          simp [chainStartIdx, chainEndIdx, chainIsHi, hr0, hrm, hmod] at hgt hlt hpar
          omega
        · have hmod : ¬ (r.1 % 2 = 0) := by omega
          simp [chainStartIdx, chainEndIdx, chainIsHi, hr0, hrm, hmod] at hgt hlt hpar
          omega
  have hnonflat_seg : ∀ r : Fin (m + 1), ¬ (r.1 = 0 ∧ ts[1]! = 0) →
      let isHi := chainIsHi r.1
      let a := ts[chainStartIdx r.1]!
      let b := ts[chainEndIdx m r.1]!
      let sliceFn : ℝ → ℝ := fun t ↦ if isHi then sliceHi K' u₀ t else sliceLo K' u₀ t
      segment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) ⊆ frontier K' ∧
      ∀ t ∈ Icc a b, t • rotRight u₀ + sliceFn t • u₀ ∈
        segment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) := by
    intro r hnot isHi a b sliceFn
    have hlt := hchain_lt r hnot
    have hstart_le : chainStartIdx r.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
    have hend_le : chainEndIdx m r.1 ≤ m := by dsimp [chainEndIdx]; split_ifs <;> omega
    have ha0 : 0 ≤ a := (hts_Icc _ hstart_le).1
    have hbH : b ≤ ⟪q' i_max, rotRight u₀⟫ := (hts_Icc _ hend_le).2
    have hno_vert : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo a b →
        q' i ≠ ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceFn ⟪q' i, rotRight u₀⟫ • u₀ := by
      intro i hi_oo hi_eq
      have hi_0H : ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ :=
        ⟨ha0.trans_lt hi_oo.1, hi_oo.2.trans_le hbH⟩
      have ha_idx : chainStartIdx r.1 < ts.length := by omega
      have hb_idx : chainEndIdx m r.1 < ts.length := by omega
      cases hih : isHi
      · have hfn_lo : sliceFn ⟪q' i, rotRight u₀⟫ = sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ := by
          simp [sliceFn, hih]
        rw [hfn_lo] at hi_eq
        obtain ⟨r', hr'_len, hr'_ev, htsr'⟩ := hts_lo i hi_0H hi_eq
        have hr'_gt : chainStartIdx r.1 < r' := by
          by_contra hle; push Not at hle
          have := list_pairwise_le_getElem hts_pair hle ha_idx
          linarith [hi_oo.1]
        have hr'_lt : r' < chainEndIdx m r.1 := by
          by_contra hle; push Not at hle
          have := list_pairwise_le_getElem hts_pair hle hr'_len
          linarith [hi_oo.2]
        exact hno_par_strict hr'_gt hr'_lt (by simpa [isHi, hih] using hr'_ev)
      · have hfn_hi : sliceFn ⟪q' i, rotRight u₀⟫ = sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ := by
          simp [sliceFn, hih]
        rw [hfn_hi] at hi_eq
        obtain ⟨r', hr'_len, hr'_odd, htsr'⟩ := hts_hi i hi_0H hi_eq
        have hr'_gt : chainStartIdx r.1 < r' := by
          by_contra hle; push Not at hle
          have := list_pairwise_le_getElem hts_pair hle ha_idx
          linarith [hi_oo.1]
        have hr'_lt : r' < chainEndIdx m r.1 := by
          by_contra hle; push Not at hle
          have := list_pairwise_le_getElem hts_pair hle hr'_len
          linarith [hi_oo.2]
        exact hno_par_strict hr'_gt hr'_lt (by simpa [isHi, hih] using hr'_odd)
    obtain ⟨hfront_seg, hmem_seg⟩ := frontier_segment_of_no_vertex_in_Ioo hpoly hu₀ h0_mem
      hH_pos hht_mem isHi ha0 hlt hbH hno_vert
    have hpa : p (chainStartIdx r.1) = a • rotRight u₀ + sliceFn a • u₀ := by
      dsimp only [p, a, sliceFn, isHi]
      rw [altChainPoint_def]
      by_cases hr0 : r.1 = 0
      · rcases hts_side0 with ⟨h1, _⟩ | ⟨_, hhi0⟩
        · exact absurd ⟨hr0, h1⟩ hnot
        · simp [chainStartIdx, chainIsHi, hr0, hts0, hlo0, hhi0]
      · have hs_eq : chainStartIdx r.1 = r.1 - 1 := by simp [chainStartIdx, hr0]
        rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hmod1 : r.1 % 2 = 0 := by omega
          have hmod2 : (r.1 - 1) % 2 ≠ 0 := by omega
          simp [hs_eq, chainIsHi, hr0, hmod1, hmod2]
        · have hmod1 : ¬ (r.1 % 2 = 0) := by omega
          have hmod2 : (r.1 - 1) % 2 = 0 := by omega
          simp [hs_eq, chainIsHi, hr0, hmod1, hmod2]
    have hpb : p (chainEndIdx m r.1) = b • rotRight u₀ + sliceFn b • u₀ := by
      dsimp only [p, b, sliceFn, isHi]
      rw [altChainPoint_def]
      by_cases hrm : r.1 = m
      · simp only [chainEndIdx, chainIsHi, hrm, ↓reduceIte, htsm, hmax_s.1, hmax_s.2]
        split_ifs <;> rfl
      · by_cases hr0 : r.1 = 0
        · have hm0 : (0 : ℕ) ≠ m := by omega
          simp [chainEndIdx, chainIsHi, hr0, hm0]
        · have he_eq : chainEndIdx m r.1 = r.1 + 1 := by simp [chainEndIdx, hrm]
          rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hmod1 : r.1 % 2 = 0 := by omega
            have hmod2 : (r.1 + 1) % 2 ≠ 0 := by omega
            simp [he_eq, chainIsHi, hr0, hmod1, hmod2]
          · have hmod1 : ¬ (r.1 % 2 = 0) := by omega
            have hmod2 : (r.1 + 1) % 2 = 0 := by omega
            simp [he_eq, chainIsHi, hr0, hmod1, hmod2]
    rw [← hpa, ← hpb] at hfront_seg hmem_seg
    exact ⟨hfront_seg, hmem_seg⟩
  have hfront_eq : frontier K' =
      ⋃ k : Fin (m + 1), segment ℝ (P_cyc k) (P_cyc (nextFin (Nat.zero_lt_succ m) k)) := by
    refine Subset.antisymm ?_ ?_
    · intro y hy_front
      have hy_K : y ∈ K' := hpoly.isConvexBody.isClosed.closure_eq ▸ hy_front.1
      have hy_ht := hht_mem y hy_K
      rcases hy_ht.1.eq_or_lt with hbot | hy_pos
      · rcases hts_side0 with ⟨h1, hhi0⟩ | ⟨_, hhi0⟩
        · obtain ⟨_, hS0⟩ := sliceSet_eq_Icc hpoly.isConvexBody hu₀ h0_mem hpMax_mem
            le_rfl hH_pos.le hH_pos
          have hy_de : y = ⟪y, u₀⟫ • u₀ := by
            conv_lhs => rw [eq_inner_smul_add_rotRight hu₀ y, ← hbot, zero_smul, add_zero]
          have hs_mem : ⟪y, u₀⟫ ∈ Icc 0 (sliceHi K' u₀ 0) := by
            have hmem_S : ⟪y, u₀⟫ ∈ Icc (sliceLo K' u₀ 0) (sliceHi K' u₀ 0) := hS0.subset (by
              change (0 : ℝ) • rotRight u₀ + ⟪y, u₀⟫ • u₀ ∈ K'
              rw [zero_smul, zero_add, ← hy_de]; exact hy_K)
            rwa [hlo0] at hmem_S
          have hp1_eq : p 1 = sliceHi K' u₀ 0 • u₀ := by simp [p, altChainPoint_def, h1]
          set θ : ℝ := ⟪y, u₀⟫ / sliceHi K' u₀ 0
          have hmem_seg : y ∈ segment ℝ (p 0) (p 1) := by
            refine ⟨1 - θ, θ, sub_nonneg.mpr ((div_le_one hhi0).mpr hs_mem.2),
              div_nonneg hs_mem.1 hhi0.le, sub_add_cancel _ _, ?_⟩
            rw [hp0, hp1_eq, smul_zero, zero_add, smul_smul,
              div_mul_cancel₀ _ hhi0.ne', ← hy_de]
          refine mem_iUnion.mpr ⟨altSideCycleIdx hm 0, ?_⟩
          rw [hseg_eq 0]; simpa [chainStartIdx, chainEndIdx, show (0 : ℕ) ≠ m by omega]
        · have hy0 := hts_zero_uniq hhi0 y hy_K hbot.symm
          refine mem_iUnion.mpr ⟨altSideCycleIdx hm 0, ?_⟩
          rw [hseg_eq 0, show chainStartIdx (0 : Fin (m + 1)).1 = 0 by simp [chainStartIdx],
            hy0, ← hp0]
          exact left_mem_segment ℝ _ _
      · rcases hy_ht.2.eq_or_lt with htop | hy_lt
        · have hyM := huniq_max y hy_K htop
          refine mem_iUnion.mpr ⟨altSideCycleIdx hm ⟨m, by omega⟩, ?_⟩
          rw [hseg_eq ⟨m, by omega⟩, show chainEndIdx m m = m by simp [chainEndIdx], hyM, ← hpm]
          exact right_mem_segment ℝ _ _
        · set t : ℝ := ⟪y, rotRight u₀⟫
          have hclass := ((sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem
            hpMax_mem hH_pos hht_mem ⟨hy_pos, hy_lt⟩).2 y).1 ⟨hy_front, rfl⟩
          rcases hclass with hy_lo | hy_hi
          · let S_ev : Finset ℕ := (Finset.range (m + 1)).filter
              fun e ↦ e % 2 = 0 ∧ ts[e]! ≤ t
            have hS_ne : S_ev.Nonempty := ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), rfl, hts0 ▸ hy_pos.le⟩⟩
            set e := S_ev.max' hS_ne
            have he_mem := Finset.mem_filter.mp (Finset.max'_mem S_ev hS_ne)
            have he_lt_m : e < m := by
              have he_le : e ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp he_mem.1)
              rcases he_le.eq_or_lt with he_eq | hlt
              · have hm_le : ts[m]! ≤ t := he_eq ▸ he_mem.2.2
                linarith [htsm, hm_le, hy_lt]
              · exact hlt
            by_cases h1 : e + 1 = m
            · let r : Fin (m + 1) := ⟨m, by omega⟩
              have hnot_flat : ¬ (r.1 = 0 ∧ ts[1]! = 0) := fun h ↦ by
                have : (r.1 : ℕ) = m := rfl; omega
              have hr_isHi : chainIsHi r.1 = false := by
                have hm0 : m ≠ 0 := by omega
                have hmod : m % 2 ≠ 0 := by omega
                simp [chainIsHi, r, hm0, hmod]
              have ha_le : ts[chainStartIdx r.1]! ≤ t := by
                have hs_eq : chainStartIdx r.1 = e := by
                  simp only [chainStartIdx, r, show m ≠ 0 by omega, ↓reduceIte]; omega
                rw [hs_eq]; exact he_mem.2.2
              have hb_ge : t ≤ ts[chainEndIdx m r.1]! := by
                rw [show chainEndIdx m r.1 = m by simp [chainEndIdx, r], htsm]
                exact hy_lt.le
              have hmem := (hnonflat_seg r hnot_flat).2 t ⟨ha_le, hb_ge⟩
              simp only [hr_isHi, Bool.false_eq_true, ↓reduceIte] at hmem
              refine mem_iUnion.mpr ⟨altSideCycleIdx hm r, ?_⟩
              rw [hseg_eq r, hy_lo]; exact hmem
            · let r : Fin (m + 1) := ⟨e + 1, by omega⟩
              have hnot_flat : ¬ (r.1 = 0 ∧ ts[1]! = 0) := fun h ↦ by
                have : (r.1 : ℕ) = e + 1 := rfl; omega
              have hr_isHi : chainIsHi r.1 = false := by
                have hmod : (e + 1) % 2 ≠ 0 := by omega
                simp [chainIsHi, r, hmod]
              have ha_le : ts[chainStartIdx r.1]! ≤ t := by
                rw [show chainStartIdx r.1 = e by simp [chainStartIdx, r]]
                exact he_mem.2.2
              have hb_ge : t ≤ ts[chainEndIdx m r.1]! := by
                have hno : ¬ (e + 2 ∈ S_ev) := fun hm2 ↦ by
                  have := Finset.le_max' S_ev (e + 2) hm2; omega
                simp only [S_ev, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hno
                have hgt := hno (by omega) (by omega)
                rw [show chainEndIdx m r.1 = e + 2 by simp [chainEndIdx, r, h1]]
                exact hgt.le
              have hmem := (hnonflat_seg r hnot_flat).2 t ⟨ha_le, hb_ge⟩
              simp only [hr_isHi, Bool.false_eq_true, ↓reduceIte] at hmem
              refine mem_iUnion.mpr ⟨altSideCycleIdx hm r, ?_⟩
              rw [hseg_eq r, hy_lo]; exact hmem
          · let S_odd : Finset ℕ := (Finset.range (m + 1)).filter
              fun o ↦ o % 2 = 1 ∧ ts[o]! ≤ t
            by_cases hS_empty : S_odd = ∅
            · have ht1 : t ≤ ts[1]! := by
                by_contra hlt; push Not at hlt
                have hmem1 : 1 ∈ S_odd := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), rfl, hlt.le⟩
                rw [hS_empty] at hmem1; exact Finset.notMem_empty 1 hmem1
              have hts1_pos : (0 : ℝ) < ts[1]! := lt_of_lt_of_le hy_pos ht1
              have hnot_flat : ¬ ((0 : Fin (m + 1)).1 = 0 ∧ ts[1]! = 0) :=
                fun h ↦ hts1_pos.ne' h.2
              have hmem := (hnonflat_seg 0 hnot_flat).2 t
                ⟨by simpa [chainStartIdx, hts0] using hy_pos.le,
                  by simpa [chainEndIdx, show (0 : ℕ) ≠ m by omega] using ht1⟩
              simp only [chainIsHi] at hmem
              refine mem_iUnion.mpr ⟨altSideCycleIdx hm 0, ?_⟩
              rw [hseg_eq 0, hy_hi]; exact hmem
            · obtain ⟨o, ho_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
              have hS_ne : S_odd.Nonempty := ⟨o, ho_mem⟩
              set o_max := S_odd.max' hS_ne
              have ho_mem' := Finset.mem_filter.mp (Finset.max'_mem S_odd hS_ne)
              have ho_odd : o_max % 2 = 1 := ho_mem'.2.1
              have ho_lt_m : o_max < m := by
                have ho_le : o_max ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ho_mem'.1)
                rcases ho_le.eq_or_lt with ho_eq | hlt
                · have hm_le : ts[m]! ≤ t := ho_eq ▸ ho_mem'.2.2
                  linarith [htsm, hm_le, hy_lt]
                · exact hlt
              by_cases h1 : o_max + 1 = m
              · let r : Fin (m + 1) := ⟨m, by omega⟩
                have hnot_flat : ¬ (r.1 = 0 ∧ ts[1]! = 0) := fun h ↦ by
                  have : (r.1 : ℕ) = m := rfl; omega
                have hr_isHi : chainIsHi r.1 = true := by
                  have hm0 : m ≠ 0 := by omega
                  have hm_ev : m % 2 = 0 := by omega
                  simp [chainIsHi, r, hm0, hm_ev]
                have ha_le : ts[chainStartIdx r.1]! ≤ t := by
                  have hs_eq : chainStartIdx r.1 = o_max := by
                    simp only [chainStartIdx, r, show m ≠ 0 by omega, ↓reduceIte]; omega
                  rw [hs_eq]; exact ho_mem'.2.2
                have hb_ge : t ≤ ts[chainEndIdx m r.1]! := by
                  rw [show chainEndIdx m r.1 = m by simp [chainEndIdx, r], htsm]
                  exact hy_lt.le
                have hmem := (hnonflat_seg r hnot_flat).2 t ⟨ha_le, hb_ge⟩
                simp only [hr_isHi, ↓reduceIte] at hmem
                refine mem_iUnion.mpr ⟨altSideCycleIdx hm r, ?_⟩
                rw [hseg_eq r, hy_hi]; exact hmem
              · let r : Fin (m + 1) := ⟨o_max + 1, by omega⟩
                have hnot_flat : ¬ (r.1 = 0 ∧ ts[1]! = 0) := fun h ↦ by
                  have : (r.1 : ℕ) = o_max + 1 := rfl; omega
                have hr_isHi : chainIsHi r.1 = true := by
                  have ho1_ev : (o_max + 1) % 2 = 0 := by omega
                  simp [chainIsHi, r, ho1_ev]
                have ha_le : ts[chainStartIdx r.1]! ≤ t := by
                  rw [show chainStartIdx r.1 = o_max by simp [chainStartIdx, r]]
                  exact ho_mem'.2.2
                have hb_ge : t ≤ ts[chainEndIdx m r.1]! := by
                  have hno : ¬ (o_max + 2 ∈ S_odd) := fun hm2 ↦ by
                    have := Finset.le_max' S_odd (o_max + 2) hm2; omega
                  simp only [S_odd, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hno
                  have hgt := hno (by omega) (by omega)
                  rw [show chainEndIdx m r.1 = o_max + 2 by simp [chainEndIdx, r, h1]]
                  exact hgt.le
                have hmem := (hnonflat_seg r hnot_flat).2 t ⟨ha_le, hb_ge⟩
                simp only [hr_isHi, ↓reduceIte] at hmem
                refine mem_iUnion.mpr ⟨altSideCycleIdx hm r, ?_⟩
                rw [hseg_eq r, hy_hi]; exact hmem
    · refine iUnion_subset fun k ↦ ?_
      obtain ⟨r, rfl⟩ := (bijective_altSideCycleIdx hm).surjective k
      rw [hseg_eq r]
      by_cases hflat : r.1 = 0 ∧ ts[1]! = 0
      · rcases hflat with ⟨hr0, h1⟩
        rw [show chainStartIdx r.1 = 0 by simp [chainStartIdx, hr0],
          show chainEndIdx m r.1 = 1 by simp [chainEndIdx, hr0, show (0 : ℕ) ≠ m by omega]]
        intro y hy
        have hp0_K : p 0 ∈ K' := hp_mem 0 (Nat.zero_le m)
        have hp1_K : p 1 ∈ K' := hp_mem 1 (by omega)
        have hy_K : y ∈ K' := (hpoly.isConvexBody.convex.segment_subset hp0_K hp1_K) hy
        refine ⟨subset_closure hy_K, fun hy_int ↦ ?_⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
        have hy_ht0 : ⟪y, rotRight u₀⟫ = 0 := by
          rcases hy with ⟨u, v, _, _, _, rfl⟩
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hp_ht 0 (Nat.zero_le m), hp_ht 1 (by omega), hts0, h1]
          ring
        have hnrx : ‖rotRight u₀‖ = 1 := by rw [norm_rotRight, hu₀]
        have hmem_neg : y - (ε / 2) • rotRight u₀ ∈ K' := (hball.trans interior_subset) (by
          rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (by positivity), hnrx, mul_one]
          exact half_lt_self hε)
        have hge0 := (hht_mem _ hmem_neg).1
        rw [inner_sub_left, hy_ht0, zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hnrx, one_pow, mul_one] at hge0
        linarith
      · exact (hnonflat_seg r hflat).1
  have hdisj : Pairwise fun k₁ k₂ : Fin (m + 1) ↦
      Disjoint (openSegment ℝ (P_cyc k₁) (P_cyc (nextFin (Nat.zero_lt_succ m) k₁)))
        (openSegment ℝ (P_cyc k₂) (P_cyc (nextFin (Nat.zero_lt_succ m) k₂))) := by
    intro k₁ k₂ hne
    obtain ⟨r₁, rfl⟩ := (bijective_altSideCycleIdx hm).surjective k₁
    obtain ⟨r₂, rfl⟩ := (bijective_altSideCycleIdx hm).surjective k₂
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg (altSideCycleIdx hm) h)
    rw [hopenseg_eq r₁, hopenseg_eq r₂, Set.disjoint_left]
    intro y hy₁ hy₂
    have hopen_ht : ∀ (r : Fin (m + 1)), ¬ (r.1 = 0 ∧ ts[1]! = 0) →
        y ∈ openSegment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) →
        ⟪y, rotRight u₀⟫ ∈ Ioo ts[chainStartIdx r.1]! ts[chainEndIdx m r.1]! := by
      intro r hnot hy_seg
      rcases hy_seg with ⟨u, v, hu, hv, huv, hy_pt⟩
      have hstart_le : chainStartIdx r.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
      have hend_le : chainEndIdx m r.1 ≤ m := by dsimp [chainEndIdx]; split_ifs <;> omega
      have hlt := hchain_lt r hnot
      have hy_ht : ⟪y, rotRight u₀⟫ =
          u * ts[chainStartIdx r.1]! + v * ts[chainEndIdx m r.1]! := by
        rw [← hy_pt, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hp_ht _ hstart_le, hp_ht _ hend_le]
      have h1 : u * ts[chainStartIdx r.1]! + v * ts[chainEndIdx m r.1]! =
          ts[chainStartIdx r.1]! + v * (ts[chainEndIdx m r.1]! - ts[chainStartIdx r.1]!) := by
        linear_combination ts[chainStartIdx r.1]! * huv
      have h2 : u * ts[chainStartIdx r.1]! + v * ts[chainEndIdx m r.1]! =
          ts[chainEndIdx m r.1]! - u * (ts[chainEndIdx m r.1]! - ts[chainStartIdx r.1]!) := by
        linear_combination ts[chainEndIdx m r.1]! * huv
      have hp1 := mul_pos hv (sub_pos.mpr hlt)
      have hp2 := mul_pos hu (sub_pos.mpr hlt)
      exact ⟨by linarith, by linarith⟩
    have hflat_ht0 : ∀ (r : Fin (m + 1)), r.1 = 0 ∧ ts[1]! = 0 →
        y ∈ openSegment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) →
        ⟪y, rotRight u₀⟫ = 0 := by
      intro r ⟨hr0, h1⟩ ⟨u, v, _, _, _, hy_pt⟩
      rw [show chainStartIdx r.1 = 0 by simp [chainStartIdx, hr0],
        show chainEndIdx m r.1 = 1 by simp [chainEndIdx, hr0, show (0 : ℕ) ≠ m by omega]] at hy_pt
      rw [← hy_pt, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hp_ht 0 (Nat.zero_le m), hp_ht 1 (by omega), hts0, h1]
      ring
    by_cases hflat1 : r₁.1 = 0 ∧ ts[1]! = 0
    · have hflat2 : ¬ (r₂.1 = 0 ∧ ts[1]! = 0) := fun h ↦
        hr_ne (Fin.ext (by omega))
      have h0 := hflat_ht0 r₁ hflat1 hy₁
      have hht2 := hopen_ht r₂ hflat2 hy₂
      have ha0 : 0 ≤ ts[chainStartIdx r₂.1]! := by
        have hs_le : chainStartIdx r₂.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
        exact (hts_Icc _ hs_le).1
      linarith [hht2.1]
    · by_cases hflat2 : r₂.1 = 0 ∧ ts[1]! = 0
      · have h0 := hflat_ht0 r₂ hflat2 hy₂
        have hht1 := hopen_ht r₁ hflat1 hy₁
        have ha0 : 0 ≤ ts[chainStartIdx r₁.1]! := by
          have hs_le : chainStartIdx r₁.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
          exact (hts_Icc _ hs_le).1
        linarith [hht1.1]
      · have hht1 := hopen_ht r₁ hflat1 hy₁
        have hht2 := hopen_ht r₂ hflat2 hy₂
        set t := ⟪y, rotRight u₀⟫
        have h0H : t ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ := by
          have hs1 : chainStartIdx r₁.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
          have he1 : chainEndIdx m r₁.1 ≤ m := by dsimp [chainEndIdx]; split_ifs <;> omega
          exact ⟨(hts_Icc _ hs1).1.trans_lt hht1.1, hht1.2.trans_le (hts_Icc _ he1).2⟩
        by_cases hsame : chainIsHi r₁.1 = chainIsHi r₂.1
        · have hdisj_ord : ∀ {a b : Fin (m + 1)}, a.1 < b.1 → ¬ (a.1 = 0 ∧ ts[1]! = 0) →
              ¬ (b.1 = 0 ∧ ts[1]! = 0) → chainIsHi a.1 = chainIsHi b.1 →
              chainEndIdx m a.1 ≤ chainStartIdx b.1 := by
            intro a b hab _ _ heq_hi
            have hb0 : b.1 ≠ 0 := by omega
            rw [show chainStartIdx b.1 = b.1 - 1 by simp [chainStartIdx, hb0]]
            by_cases ha0 : a.1 = 0
            · have hm0 : (0 : ℕ) ≠ m := by omega
              rw [show chainEndIdx m a.1 = 1 by simp [chainEndIdx, ha0, hm0]]
              have htrue : chainIsHi b.1 = true := by
                rw [← heq_hi]; simp [chainIsHi, ha0]
              have hb_ev : b.1 % 2 = 0 := by
                simpa [chainIsHi, hb0, decide_eq_true_eq] using htrue
              omega
            · have ha_lt_m : a.1 < m := hab.trans_le (Nat.lt_succ_iff.mp b.2)
              rw [show chainEndIdx m a.1 = a.1 + 1 by simp [chainEndIdx, ha_lt_m.ne]]
              have hdec : decide (a.1 % 2 = 0) = decide (b.1 % 2 = 0) := by
                simpa [chainIsHi, ha0, hb0] using heq_hi
              have hpar : (a.1 % 2 = 0) ↔ (b.1 % 2 = 0) := by
                simpa [decide_eq_true_eq] using congrArg (· = true) hdec
              omega
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with h12 | h21
          · have hle_idx := hdisj_ord h12 hflat1 hflat2 hsame
            have hle_ts := list_pairwise_le_getElem hts_pair hle_idx (by
              have : chainStartIdx r₂.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
              omega)
            linarith [hht1.2, hht2.1]
          · have hle_idx := hdisj_ord h21 hflat2 hflat1 hsame.symm
            have hle_ts := list_pairwise_le_getElem hts_pair hle_idx (by
              have : chainStartIdx r₁.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
              omega)
            linarith [hht1.1, hht2.2]
        · have hlo_lt_hi := (sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem
            hpMax_mem hH_pos hht_mem h0H).1
          have hy_side : ∀ (r : Fin (m + 1)), ¬ (r.1 = 0 ∧ ts[1]! = 0) →
              y ∈ openSegment ℝ (p (chainStartIdx r.1)) (p (chainEndIdx m r.1)) →
              y = t • rotRight u₀ +
                (if chainIsHi r.1 then sliceHi K' u₀ t else sliceLo K' u₀ t) • u₀ := by
            intro r hnot hy_seg
            have hy_mem_ht := hopen_ht r hnot hy_seg
            have hs_le : chainStartIdx r.1 ≤ m := by dsimp [chainStartIdx]; split_ifs <;> omega
            have he_le : chainEndIdx m r.1 ≤ m := by dsimp [chainEndIdx]; split_ifs <;> omega
            have hpt2_mem := (hnonflat_seg r hnot).2 t ⟨hy_mem_ht.1.le, hy_mem_ht.2.le⟩
            rcases hy_seg with ⟨u1, v1, hu1, hv1, huv1, rfl⟩
            rcases hpt2_mem with ⟨u2, v2, hu2, hv2, huv2, heq2⟩
            dsimp only at heq2
            have hu_eq : u1 = u2 := by
              have hht_eq1 : ⟪u1 • p (chainStartIdx r.1) + v1 • p (chainEndIdx m r.1),
                  rotRight u₀⟫ = u1 * ts[chainStartIdx r.1]! + v1 * ts[chainEndIdx m r.1]! := by
                rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                  hp_ht _ hs_le, hp_ht _ he_le]
              have hht_eq2 : ⟪u2 • p (chainStartIdx r.1) + v2 • p (chainEndIdx m r.1),
                  rotRight u₀⟫ = u2 * ts[chainStartIdx r.1]! + v2 * ts[chainEndIdx m r.1]! := by
                rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
                  hp_ht _ hs_le, hp_ht _ he_le]
              have hrx2 : ⟪t • rotRight u₀ + (if chainIsHi r.1 then sliceHi K' u₀ t
                  else sliceLo K' u₀ t) • u₀, rotRight u₀⟫ = t :=
                (inner_add_smul_rotRight hu₀ _ _).1
              have ht_eq2 : u2 * ts[chainStartIdx r.1]! + v2 * ts[chainEndIdx m r.1]! = t := by
                rw [← hht_eq2, heq2, hrx2]
              have hlt := hchain_lt r hnot
              have ht_eq1' : u1 * ts[chainStartIdx r.1]! + v1 * ts[chainEndIdx m r.1]! = t :=
                hht_eq1.symm
              have hlin : (u1 - u2) * (ts[chainEndIdx m r.1]! - ts[chainStartIdx r.1]!) = 0 := by
                linear_combination ht_eq2 - ht_eq1' +
                  ts[chainEndIdx m r.1]! * (huv1.trans huv2.symm)
              exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_right (sub_pos.mpr hlt).ne')
            subst hu_eq
            have hv_eq' : v1 = v2 := by linarith only [huv1, huv2]
            subst hv_eq'; exact heq2
          have hy1_eq := hy_side r₁ hflat1 hy₁
          have hy2_eq := hy_side r₂ hflat2 hy₂
          have hcoord_eq := congrArg (fun v ↦ ⟪v, u₀⟫) (hy1_eq.symm.trans hy2_eq)
          simp only [(inner_add_smul_rotRight hu₀ _ _).2] at hcoord_eq
          cases h1 : chainIsHi r₁.1 <;> cases h2 : chainIsHi r₂.1
          · exact absurd (h1.trans h2.symm) hsame
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcoord_eq; linarith [hlo_lt_hi]
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcoord_eq; linarith [hlo_lt_hi]
          · exact absurd (h1.trans h2.symm) hsame
  exact ⟨by omega, hpoly.isConvexBody, heq_hull, hne_next, hfront_eq, hdisj⟩

/-- Unified generator theorem for admissible alternating height chains `ts`: `altChainVec`
generates $K'$, has $u_0 \in \mathrm{altCone}(z)$, is oriented with every nearby vector in the
lower half-plane $D_-$, and maintains positive `rotRight`-orientation on all non-vertical steps in
a full neighborhood of $u_0$. -/
theorem altChain_isGeneratedBy {K' : Set (EuclideanSpace ℝ (Fin 2))} {k m : ℕ}
    {q' : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K' q')
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {i_max : Fin k}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K')
    (hH_pos : 0 < ⟪q' i_max, rotRight u₀⟫)
    (hht_mem : ∀ y ∈ K', ⟪y, rotRight u₀⟫ ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫)
    (huniq_max : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = ⟪q' i_max, rotRight u₀⟫ → y = q' i_max)
    (hlo0 : sliceLo K' u₀ 0 = 0) {ts : List ℝ} (hts_len : ts.length = m + 1) (hm : 2 ≤ m)
    (hts0 : ts[0]! = 0) (htsm : ts[m]! = ⟪q' i_max, rotRight u₀⟫)
    (hts_pair : ts.Pairwise (· ≤ ·))
    (hts_lt2 : ∀ j : ℕ, j + 2 < ts.length → ts[j]! < ts[j + 2]!)
    (hts_lt_H : ∀ j : ℕ, j < m → ts[j]! < ⟪q' i_max, rotRight u₀⟫)
    (hts_side0 : (ts[1]! = 0 ∧ 0 < sliceHi K' u₀ 0) ∨
      ((0 : ℝ) < ts[1]! ∧ sliceHi K' u₀ 0 = 0))
    (hts_adj : ∀ j : ℕ, j + 1 < ts.length → ts[j]! = ts[j + 1]! → j % 2 = 0)
    (hts_lo : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 0 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_hi : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 1 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_zero_uniq : sliceHi K' u₀ 0 = 0 → ∀ y ∈ K', ⟪y, rotRight u₀⟫ = 0 → y = 0) :
    let z := altChainVec K' u₀ ts m
    IsGeneratedBy K' z ∧ u₀ ∈ altCone z ∧
      ∃ ε > 0, ∀ x ∈ ball u₀ ε,
        (⟪x, rotRight u₀⟫ < 0 → IsOrientedWith z x) ∧
        (∀ j : Fin m, ts[j.1]! < ts[j.1 + 1]! → 0 < ⟪z j, rotRight x⟫) := by
  intro z
  have hz_alt : IsAlternating z := altChain_isAlternating hpoly hu₀ h0_mem hH_pos hht_mem huniq_max
    hlo0 hts_len hm hts0 htsm hts_pair hts_lt2 hts_lt_H hts_side0 hts_adj hts_lo hts_hi
    hts_zero_uniq
  have hz_poly : IsPolygonBoundary K' (altPolygonCycle z) := altChain_isPolygonBoundary hpoly hu₀
    h0_mem hH_pos hht_mem huniq_max hlo0 hts_len hm hts0 htsm hts_pair hts_lt2 hts_lt_H hts_side0
    hts_lo hts_hi hts_zero_uniq
  have hpMax_mem : q' i_max ∈ K' :=
    hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_max, rfl⟩
  have hts_Icc : ∀ r ≤ m, ts[r]! ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫ := fun r hr ↦
    ⟨hts0 ▸ list_pairwise_le_getElem hts_pair (Nat.zero_le r) (by omega),
      htsm ▸ list_pairwise_le_getElem hts_pair hr (by omega)⟩
  have hz_rot : ∀ j : Fin m, ⟪z j, rotRight u₀⟫ = ts[j.1 + 1]! - ts[j.1]! := fun j ↦ by
    dsimp only [z]
    rw [altChainVec_def, altChainPoint_def, altChainPoint_def]
    rw [inner_sub_left, (inner_add_smul_rotRight hu₀ _ _).1, (inner_add_smul_rotRight hu₀ _ _).1]
  have hz_le : ∀ j : Fin m, ts[j.1]! ≤ ts[j.1 + 1]! := fun j ↦
    list_pairwise_le_getElem hts_pair (Nat.le_succ j.1) (by omega)
  have hu₀_cone : u₀ ∈ altCone z := by
    rw [mem_altCone]
    refine ⟨fun h0 ↦ by simp [h0] at hu₀, fun j ↦ ?_⟩
    rw [← inner_rotRight_left, real_inner_comm, hz_rot]
    exact sub_nonneg.mpr (hz_le j)
  have hz_vert_pos : ∀ j : Fin m, ts[j.1]! = ts[j.1 + 1]! → 0 < ⟪z j, u₀⟫ := by
    intro j heq
    have hj_ev : j.1 % 2 = 0 := hts_adj j.1 (by omega) heq
    have hj1_odd : (j.1 + 1) % 2 ≠ 0 := by omega
    have hzj : z j = (sliceHi K' u₀ ts[j.1]! - sliceLo K' u₀ ts[j.1]!) • u₀ := by
      dsimp only [z]
      rw [altChainVec_def, altChainPoint_def, altChainPoint_def]
      simp only [hj_ev, hj1_odd, ↓reduceIte, ← heq]
      module
    rw [hzj, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
    rcases (hts_Icc j.1 (by omega)).1.eq_or_lt with h0 | hpos
    · rcases hts_side0 with ⟨_, hhi0⟩ | ⟨hts1, _⟩
      · rw [← h0, hlo0, sub_zero]; exact hhi0
      · have hj_ne0 : j.1 ≠ 0 := fun h0' ↦ by
          have h01 : ts[0]! = ts[1]! := by simpa [h0'] using heq
          linarith [hts0, hts1, h01]
        have : ts[1]! ≤ ts[j.1]! :=
          list_pairwise_le_getElem hts_pair (by omega : 1 ≤ j.1) (by omega)
        linarith
    · exact sub_pos.mpr ((sliceLo_lt_and_frontier_height_eq hpoly.isConvexBody hu₀ h0_mem
        hpMax_mem hH_pos hht_mem ⟨hpos, hts_lt_H j.1 j.2⟩).1)
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let δ : Fin m → ℝ := fun j ↦
    if ts[j.1]! < ts[j.1 + 1]! then (ts[j.1 + 1]! - ts[j.1]!) / (2 * (|⟪z j, u₀⟫| + 1)) else 1
  have hδ_pos : ∀ j : Fin m, 0 < δ j := fun j ↦ by
    dsimp only [δ]; split_ifs with hlt
    · exact div_pos (sub_pos.mpr hlt) (by positivity)
    · exact one_pos
  set ε : ℝ := min (1 / 2) (Finset.univ.inf' Finset.univ_nonempty δ)
  have hε_pos : 0 < ε := lt_min (by norm_num)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδ_pos j)
  have hball_prop : ∀ x ∈ ball u₀ ε,
      (⟪x, rotRight u₀⟫ < 0 → IsOrientedWith z x) ∧
      (∀ j : Fin m, ts[j.1]! < ts[j.1 + 1]! → 0 < ⟪z j, rotRight x⟫) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hxu_gt : 1 / 2 < ⟪x, u₀⟫ := by
      have h1 : |⟪x - u₀, u₀⟫| ≤ ‖x - u₀‖ * ‖u₀‖ := abs_real_inner_le_norm (x - u₀) u₀
      rw [hu₀, mul_one] at h1
      have h2 := (abs_le.mp h1).1
      have hu1 : ⟪u₀, u₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₀, one_pow]
      have hdiff : ⟪x, u₀⟫ = 1 + ⟪x - u₀, u₀⟫ := by
        rw [← hu1, ← inner_add_left, add_sub_cancel]
      linarith
    have hxrot_lt : |⟪x, rotRight u₀⟫| < ε := by
      have h0 : ⟪u₀, rotRight u₀⟫ = 0 := by rw [real_inner_comm, inner_rotRight_self]
      have h1 : ⟪x, rotRight u₀⟫ = ⟪x - u₀, rotRight u₀⟫ := by
        rw [inner_sub_left, h0, sub_zero]
      rw [h1]
      calc |⟪x - u₀, rotRight u₀⟫| ≤ ‖x - u₀‖ * ‖rotRight u₀‖ :=
            abs_real_inner_le_norm (x - u₀) (rotRight u₀)
        _ = ‖x - u₀‖ := by rw [norm_rotRight, hu₀, mul_one]
        _ < ε := hx
    have hformula : ∀ j : Fin m,
        ⟪z j, rotRight x⟫ = ⟪x, u₀⟫ * (ts[j.1 + 1]! - ts[j.1]!) - ⟪x, rotRight u₀⟫ * ⟪z j, u₀⟫ :=
      fun j ↦ by
        have hrx : rotRight x = ⟪x, u₀⟫ • rotRight u₀ - ⟪x, rotRight u₀⟫ • u₀ := by
          conv_lhs =>
            rw [eq_inner_smul_add_rotRight hu₀ x, map_add, map_smul, map_smul,
              rotRight_rotRight, smul_neg, ← sub_eq_add_neg]
        rw [hrx, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hz_rot]
    have hpos_of_lt : ∀ j : Fin m, ts[j.1]! < ts[j.1 + 1]! → 0 < ⟪z j, rotRight x⟫ := by
      intro j hj_lt
      have hΔ_pos : 0 < ts[j.1 + 1]! - ts[j.1]! := sub_pos.mpr hj_lt
      have hε_le_δ : ε ≤ δ j :=
        (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ j))
      simp only [δ, hj_lt, ↓reduceIte] at hε_le_δ
      have hden_pos : 0 < |⟪z j, u₀⟫| + 1 := by positivity
      have hbd1 : ε * (|⟪z j, u₀⟫| + 1) ≤ (1 / 2) * (ts[j.1 + 1]! - ts[j.1]!) := by
        calc ε * (|⟪z j, u₀⟫| + 1)
            ≤ ((ts[j.1 + 1]! - ts[j.1]!) / (2 * (|⟪z j, u₀⟫| + 1))) * (|⟪z j, u₀⟫| + 1) :=
              mul_le_mul_of_nonneg_right hε_le_δ hden_pos.le
          _ = (1 / 2) * (ts[j.1 + 1]! - ts[j.1]!) := by field_simp [hden_pos.ne']
      have hbd2 : ⟪x, rotRight u₀⟫ * ⟪z j, u₀⟫ < (1 / 2) * (ts[j.1 + 1]! - ts[j.1]!) := by
        calc ⟪x, rotRight u₀⟫ * ⟪z j, u₀⟫
            ≤ |⟪x, rotRight u₀⟫ * ⟪z j, u₀⟫| := le_abs_self _
          _ = |⟪x, rotRight u₀⟫| * |⟪z j, u₀⟫| := abs_mul _ _
          _ ≤ ε * |⟪z j, u₀⟫| := mul_le_mul_of_nonneg_right hxrot_lt.le (abs_nonneg _)
          _ < ε * (|⟪z j, u₀⟫| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε_pos
          _ ≤ (1 / 2) * (ts[j.1 + 1]! - ts[j.1]!) := hbd1
      have hmain : (1 / 2) * (ts[j.1 + 1]! - ts[j.1]!) < ⟪x, u₀⟫ * (ts[j.1 + 1]! - ts[j.1]!) :=
        mul_lt_mul_of_pos_right hxu_gt hΔ_pos
      rw [hformula j]; linarith
    refine ⟨fun hx_neg j ↦ ?_, hpos_of_lt⟩
    rcases (hz_le j).lt_or_eq with hj_lt | hj_eq
    · exact hpos_of_lt j hj_lt
    · rw [hformula j, hj_eq, sub_self, mul_zero, zero_sub, neg_mul_eq_neg_mul]
      exact mul_pos (neg_pos.mpr hx_neg) (hz_vert_pos j hj_eq)
  set x_dir : EuclideanSpace ℝ (Fin 2) := u₀ - (ε / 2) • rotRight u₀
  have hx_dir_ball : x_dir ∈ ball u₀ ε := by
    rw [mem_ball, dist_eq_norm, show x_dir - u₀ = -(ε / 2) • rotRight u₀ by simp [x_dir],
      norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_rotRight, hu₀, mul_one]
    exact half_lt_self hε_pos
  have hx_dir_neg : ⟪x_dir, rotRight u₀⟫ < 0 := by
    dsimp only [x_dir]
    rw [inner_sub_left, show ⟪u₀, rotRight u₀⟫ = 0 by rw [real_inner_comm, inner_rotRight_self],
      zero_sub, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_rotRight, hu₀,
      one_pow, mul_one]
    linarith
  have hz_gen : IsGeneratedBy K' z :=
    ⟨x_dir, hm, hz_alt, (hball_prop x_dir hx_dir_ball).1 hx_dir_neg, hz_poly⟩
  exact ⟨hz_gen, hu₀_cone, ε, hε_pos, hball_prop⟩

/-- Strict-chain specialization: when every consecutive step in `ts` is strictly increasing,
`altChainVec K' u₀ ts m` generates $K'$ directly in direction $u_0$. -/
theorem altChain_isGeneratedByInDir {K' : Set (EuclideanSpace ℝ (Fin 2))} {k m : ℕ}
    {q' : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K' q')
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {i_max : Fin k}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K')
    (hH_pos : 0 < ⟪q' i_max, rotRight u₀⟫)
    (hht_mem : ∀ y ∈ K', ⟪y, rotRight u₀⟫ ∈ Icc 0 ⟪q' i_max, rotRight u₀⟫)
    (huniq_max : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = ⟪q' i_max, rotRight u₀⟫ → y = q' i_max)
    (hlo0 : sliceLo K' u₀ 0 = 0) (hhi0 : sliceHi K' u₀ 0 = 0)
    {ts : List ℝ} (hts_len : ts.length = m + 1) (hm : 2 ≤ m)
    (hts0 : ts[0]! = 0) (htsm : ts[m]! = ⟪q' i_max, rotRight u₀⟫)
    (hts_pair : ts.Pairwise (· ≤ ·))
    (hts_lo : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 0 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_hi : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 ⟪q' i_max, rotRight u₀⟫ →
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ • u₀ →
      ∃ r < ts.length, r % 2 = 1 ∧ ts[r]! = ⟪q' i, rotRight u₀⟫)
    (hts_zero_uniq : sliceHi K' u₀ 0 = 0 → ∀ y ∈ K', ⟪y, rotRight u₀⟫ = 0 → y = 0)
    (hts_strict : ∀ j : ℕ, j < m → ts[j]! < ts[j + 1]!) :
    IsGeneratedByInDir K' (altChainVec K' u₀ ts m) u₀ := by
  have hts_lt2 : ∀ j : ℕ, j + 2 < ts.length → ts[j]! < ts[j + 2]! := fun j hj ↦
    (hts_strict j (by omega)).trans (hts_strict (j + 1) (by omega))
  have hts_lt_H : ∀ j : ℕ, j < m → ts[j]! < ⟪q' i_max, rotRight u₀⟫ := fun j hj ↦ by
    have hlt := hts_strict j hj
    have hle := list_pairwise_le_getElem hts_pair (by omega : j + 1 ≤ m) (by omega)
    linarith [htsm]
  have hts_side0 : (ts[1]! = 0 ∧ 0 < sliceHi K' u₀ 0) ∨
      ((0 : ℝ) < ts[1]! ∧ sliceHi K' u₀ 0 = 0) :=
    Or.inr ⟨by linarith [hts0, hts_strict 0 (by omega)], hhi0⟩
  have hts_adj : ∀ j : ℕ, j + 1 < ts.length → ts[j]! = ts[j + 1]! → j % 2 = 0 := fun j hj heq ↦
    False.elim ((hts_strict j (by omega)).ne heq)
  refine ⟨hm, altChain_isAlternating hpoly hu₀ h0_mem hH_pos hht_mem huniq_max hlo0 hts_len hm
    hts0 htsm hts_pair hts_lt2 hts_lt_H hts_side0 hts_adj hts_lo hts_hi hts_zero_uniq,
    fun j ↦ ?_, altChain_isPolygonBoundary hpoly hu₀ h0_mem hH_pos hht_mem huniq_max hlo0 hts_len hm
    hts0 htsm hts_pair hts_lt2 hts_lt_H hts_side0 hts_lo hts_hi hts_zero_uniq⟩
  rw [altChainVec_def, altChainPoint_def, altChainPoint_def]
  rw [inner_sub_left, (inner_add_smul_rotRight hu₀ _ _).1, (inner_add_smul_rotRight hu₀ _ _).1]
  exact sub_pos.mpr (hts_strict j.1 j.2)

end ChainBoundary

end Papers.arxiv_2412_01475
