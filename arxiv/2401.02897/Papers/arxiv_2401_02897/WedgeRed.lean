module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.WedgeRedSideways

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Vertical Single-Wedge Classification with Red Outliers (Section 6.1, Theorem 6.3)

This module completes Section 6.1 of *Robust Bichromatic Classification using Two Lines*
(`arXiv:2401.02897`), computing an optimal `North` or `South` single wedge containing all points
of `B` (`kB = 0`) and minimizing red outliers `kR` in `O(n log n)` time.

## Main definitions

- `singleNorthWedgeRedM`, `singleSouthWedgeRedM`, `singleVerticalWedgeRedM`: `O(n log n)`
  algorithms for Theorem 6.3 (`North`/`South` wedge).

## Main results

- `thm_single_vertical_wedge`: **Theorem 6.3 (`main.tex:798-800`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-- Computes `max_{p ∈ ps} p.2 + 1` in `|ps|` ticks (for the empty-`B` vertical base case). -/
private noncomputable def maxYPlusOneWedgeM : List (ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], cur => pure cur
  | p :: rest, cur => do
    tick1
    maxYPlusOneWedgeM rest (max cur (p.2 + 1))

private lemma time_maxYPlusOneWedgeM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    (maxYPlusOneWedgeM ps cur).time = ps.length := by
  induction ps generalizing cur with
  | nil => simp [maxYPlusOneWedgeM]
  | cons p rest ih => simp [maxYPlusOneWedgeM, ih]; omega

private lemma lt_ret_maxYPlusOneWedgeM (ps : List (ℝ × ℝ)) (cur : ℝ) :
    cur ≤ (maxYPlusOneWedgeM ps cur).ret ∧ ∀ p ∈ ps, p.2 < (maxYPlusOneWedgeM ps cur).ret := by
  induction ps generalizing cur with
  | nil => simp [maxYPlusOneWedgeM]
  | cons p rest ih =>
    simp only [maxYPlusOneWedgeM, TimeM.ret_bind]
    have ⟨hge, hall⟩ := ih (max cur (p.2 + 1))
    refine ⟨le_trans (le_max_left _ _) hge, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | hmem
    · linarith [le_max_right cur (q.2 + 1)]
    · exact hall q hmem

/-! ### Section 5: Theorem 6.3 (`North` / `South` Single Wedge with Red Outliers) -/

private noncomputable def mkNorthWedge (p q y1 y2 : ℝ) : SingleWedge :=
  if hlt : p < q then
    ⟨primalLine (p, y1), primalLine (q, y2), WithBot.coe_lt_coe.mpr hlt, .north⟩
  else if hgt : q < p then
    ⟨primalLine (q, y2), primalLine (p, y1), WithBot.coe_lt_coe.mpr hgt, .north⟩
  else
    ⟨primalLine (p, y1), primalLine (p + 1, y2), WithBot.coe_lt_coe.mpr (by linarith), .north⟩

private lemma mkNorthWedge_spec {p q y1 y2 : ℝ} (hpq : p ≠ q) :
    let W := mkNorthWedge p q y1 y2
    W.dir = .north ∧
    W.region = (primalLine (p, y1)).upperHalf ∩ (primalLine (q, y2)).upperHalf ∧
    interior W.region =
      (primalLine (p, y1)).openUpperHalf ∩ (primalLine (q, y2)).openUpperHalf := by
  unfold mkNorthWedge; dsimp only
  split_ifs with hlt hgt
  · refine ⟨rfl, rfl, ?_⟩; rw [SingleWedge.interior_region]
  · refine ⟨rfl, ?_, ?_⟩
    · rw [SingleWedge.region_of_north rfl]; simp [northRegion_eq_inter, Set.inter_comm]
    · rw [SingleWedge.interior_region]; simp [Set.inter_comm]
  · exact absurd (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)) hpq

private noncomputable def mkSouthWedge (p q y1Neg y2Neg : ℝ) : SingleWedge :=
  if hlt : p < q then
    ⟨primalLine (p, -y1Neg), primalLine (q, -y2Neg), WithBot.coe_lt_coe.mpr hlt, .south⟩
  else if hgt : q < p then
    ⟨primalLine (q, -y2Neg), primalLine (p, -y1Neg), WithBot.coe_lt_coe.mpr hgt, .south⟩
  else
    ⟨primalLine (p, -y1Neg), primalLine (p + 1, -y2Neg),
      WithBot.coe_lt_coe.mpr (by linarith), .south⟩

private lemma mkSouthWedge_spec {p q y1Neg y2Neg : ℝ} (hpq : p ≠ q) :
    let W := mkSouthWedge p q y1Neg y2Neg
    W.dir = .south ∧
    W.region = (primalLine (p, -y1Neg)).lowerHalf ∩ (primalLine (q, -y2Neg)).lowerHalf ∧
    interior W.region =
      (primalLine (p, -y1Neg)).openLowerHalf ∩ (primalLine (q, -y2Neg)).openLowerHalf := by
  unfold mkSouthWedge; dsimp only
  split_ifs with hlt hgt
  · refine ⟨rfl, rfl, ?_⟩; rw [SingleWedge.interior_region]
  · refine ⟨rfl, ?_, ?_⟩
    · rw [SingleWedge.region_of_south rfl]; simp [southRegion_eq_inter, Set.inter_comm]
    · rw [SingleWedge.interior_region]; simp [Set.inter_comm]
  · exact absurd (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)) hpq

/-- Computes an optimal `North` single wedge containing all points of `B` (`kB = 0`) and
minimizing red outliers `kR` in `O(n log n)` time, returning `(W, kR)`. -/
noncomputable def singleNorthWedgeRedM (B R : List (ℝ × ℝ)) : TimeM ℕ (SingleWedge × ℕ) :=
  match B with
  | [] => do
    let yTop ← maxYPlusOneWedgeM R 0
    pure (⟨.nonVert (-1) yTop, .nonVert 1 yTop, WithBot.coe_lt_coe.mpr (by norm_num), .north⟩, 0)
  | _ :: _ => do
    let bDual ← dualLinesM B
    let envU ← buildUpperEnvM bDual
    let rDual ← dualLinesM R
    let intsU ← queryLinesAboveEnvM envU rDual
    let regions ← buildOrthoRegionsM intsU intsU
    let res ← orthoPly2DSweepM regions
    let p₀ := res.minPoint.1
    let q₀ := if res.minPoint.1 = res.minPoint.2 then res.minPoint.1 + 1 else res.minPoint.2
    let y1 ← envU.evalM p₀
    let y2 ← envU.evalM q₀
    let kVal ← orthoPlyEvalM regions (p₀, q₀)
    tick1
    pure (mkNorthWedge p₀ q₀ y1 y2, kVal)

/-- Computes an optimal `South` single wedge containing all points of `B` (`kB = 0`) and
minimizing red outliers `kR` in `O(n log n)` time, returning `(W, kR)`. -/
noncomputable def singleSouthWedgeRedM (B R : List (ℝ × ℝ)) : TimeM ℕ (SingleWedge × ℕ) :=
  match B with
  | [] => do
    let yTop ← maxYPlusOneWedgeM (R.map (fun p ↦ (p.1, -p.2))) 0
    pure (⟨.nonVert (-1) (-yTop), .nonVert 1 (-yTop),
      WithBot.coe_lt_coe.mpr (by norm_num), .south⟩, 0)
  | _ :: _ => do
    let bRefl ← reflectedDualLinesM B
    let envL ← buildUpperEnvM bRefl
    let rRefl ← reflectedDualLinesM R
    let intsL ← queryLinesAboveEnvM envL rRefl
    let regions ← buildOrthoRegionsM intsL intsL
    let res ← orthoPly2DSweepM regions
    let p₀ := res.minPoint.1
    let q₀ := if res.minPoint.1 = res.minPoint.2 then res.minPoint.1 + 1 else res.minPoint.2
    let y1Neg ← envL.evalM p₀
    let y2Neg ← envL.evalM q₀
    let kVal ← orthoPlyEvalM regions (p₀, q₀)
    tick1
    pure (mkSouthWedge p₀ q₀ y1Neg y2Neg, kVal)

/-- Algorithm for **Theorem 6.3** (`main.tex:798-800`): computes an optimal `North` or `South`
single wedge containing all points of `B` and minimizing red outliers `k_R` in `O(n log n)`
time. -/
noncomputable def singleVerticalWedgeRedM (B R : List (ℝ × ℝ)) : TimeM ℕ SingleWedge := do
  let resN ← singleNorthWedgeRedM B R
  let resS ← singleSouthWedgeRedM B R
  tick1
  if resN.2 ≤ resS.2 then pure resN.1 else pure resS.1

private lemma singleNorthWedgeRedM_spec :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleNorthWedgeRedM B R
      res.ret.1.dir = .north ∧
      res.ret.2 = kR R.toFinset res.ret.1.region ∧
      kB B.toFinset res.ret.1.region = 0 ∧
      (∀ W : SingleWedge, W.dir = .north → kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.1.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨Cply, hCply⟩ := lem_minimum_ply 4
  refine ⟨Cply + 70, fun n B R _ hRnd hBn hRn hgp ↦ ?_⟩
  cases B with
  | nil =>
    simp only [singleNorthWedgeRedM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, add_zero]
    set yTop := (maxYPlusOneWedgeM R 0).ret
    have hlt_y := (lt_ret_maxYPlusOneWedgeM R 0).2
    let W0 : SingleWedge :=
      ⟨.nonVert (-1) yTop, .nonVert 1 yTop, WithBot.coe_lt_coe.mpr (by norm_num), .north⟩
    have hkR0 : kR R.toFinset W0.region = 0 := by
      rw [kR_eq_zero_iff]
      intro r hr hmem
      rw [W0.interior_region] at hmem
      simp only [W0, Set.mem_inter_iff, Line.openUpperHalf_nonVert, Set.mem_ofPred_eq] at hmem
      have := hlt_y r (List.mem_toFinset.mp hr); linarith
    have hkB0 : kB ([] : List (ℝ × ℝ)).toFinset W0.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed W0.isClosed_region]; intro b hb; simp at hb
    refine ⟨trivial, hkR0.symm, hkB0, fun W _ _ ↦ by rw [hkR0]; exact Nat.zero_le _, ?_⟩
    rw [time_maxYPlusOneWedgeM]
    have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    calc R.length ≤ n := hRn
      _ ≤ (Cply + 70) * (n + 1) * 1 := by nlinarith
      _ ≤ (Cply + 70) * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
  | cons b₀ bRest =>
    set B' : List (ℝ × ℝ) := b₀ :: bRest
    set bDual := (dualLinesM B').ret
    have hbDual_eq : bDual = B'.map (fun p ↦ (p.1, -p.2)) := ret_dualLinesM B'
    have hbDual_ne : bDual ≠ [] := by rw [hbDual_eq]; simp [B']
    set envU := (buildUpperEnvM bDual).ret
    have hvU : envU.Valid := (buildUpperEnvM_spec hbDual_ne).1
    have hmaxU : ∀ x, listMaxAff envU.lines.toList x = listMaxAff bDual x :=
      (buildUpperEnvM_spec hbDual_ne).2
    set rDual := (dualLinesM R).ret
    have hrDual_eq : rDual = R.map (fun p ↦ (p.1, -p.2)) := ret_dualLinesM R
    set intsU := (queryLinesAboveEnvM envU rDual).ret
    have hintsU_eq : intsU = R.map (fun r ↦ (lineAboveUpperEnvM envU (r.1, -r.2)).ret) := by
      dsimp only [intsU]; rw [ret_queryLinesAboveEnvM, hrDual_eq, List.map_map]; rfl
    set regions := (buildOrthoRegionsM intsU intsU).ret
    have hreg_eq : regions = List.zipWith orthoComplProd intsU intsU :=
      ret_buildOrthoRegionsM_eq intsU intsU
    have hreg_len : regions.length ≤ n := by
      rw [hreg_eq, List.length_zipWith, hintsU_eq, List.length_map, min_self]; exact hRn
    have hreg_K : ∀ O ∈ regions, O.rects.length ≤ 4 := fun O hO ↦
      orthoComplProd_zipWith_rects_le _ _ O (hreg_eq ▸ hO)
    set res := (orthoPly2DSweepM regions).ret
    have hply_spec := hCply n regions hreg_len hreg_K
    set p₀ := res.minPoint.1
    set q₀ := if res.minPoint.1 = res.minPoint.2 then res.minPoint.1 + 1 else res.minPoint.2
    have hne : p₀ ≠ q₀ := by
      dsimp only [p₀, q₀]; split_ifs with heq
      · linarith
      · exact heq
    have hply_eq_card : ∀ p q : ℝ,
        orthoPly regions (p, q) =
          (R.toFinset.filter (fun r ↦ decProp (dualEval r p < listMaxAff bDual p ∧
            dualEval r q < listMaxAff bDual q))).card := by
      intro p q
      rw [hreg_eq, hintsU_eq, orthoPly_zip_eq_card_filter hRnd]
      congr 1; apply Finset.filter_congr; intro r _
      have heq : (¬ (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem p ∧
          ¬ (lineAboveUpperEnvM envU (r.1, -r.2)).ret.mem q) ↔
          (dualEval r p < listMaxAff bDual p ∧ dualEval r q < listMaxAff bDual q) := by
        rw [lineAboveUpperEnvM_spec hvU, lineAboveUpperEnvM_spec hvU, hmaxU, hmaxU]
        simp only [affEval_eq_mul_add, dualEval_eq_mul_sub, not_le, sub_eq_add_neg]
      by_cases h : dualEval r p < listMaxAff bDual p ∧ dualEval r q < listMaxAff bDual q
      · simp [h, heq.mpr h]
      · simp [h, mt heq.mp h]
    have hply_le_min : orthoPly regions (p₀, q₀) ≤ orthoPly regions res.minPoint := by
      dsimp only [p₀, q₀]; split_ifs with heq
      · rw [hply_eq_card, hply_eq_card]
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_filter, decProp_eq_true] at hr ⊢
        exact ⟨hr.1, hr.2.1, heq ▸ hr.2.1⟩
      · exact le_rfl
    set y1 := (envU.evalM p₀).ret
    set y2 := (envU.evalM q₀).ret
    have hy1 : y1 = listMaxAff bDual p₀ := by dsimp only [y1]; rw [envU.evalM_ret hvU, hmaxU]
    have hy2 : y2 = listMaxAff bDual q₀ := by dsimp only [y2]; rw [envU.evalM_ret hvU, hmaxU]
    set out := (singleNorthWedgeRedM B' R).ret
    have hout_val : out = (mkNorthWedge p₀ q₀ y1 y2, orthoPly regions (p₀, q₀)) := by
      dsimp only [out]
      change (singleNorthWedgeRedM (b₀ :: bRest) R).ret = _
      unfold singleNorthWedgeRedM
      simp only [TimeM.ret_bind, TimeM.ret_pure, ret_orthoPlyEvalM]
      rfl
    have hout_eq : out.1.dir = .north ∧ out.2 = orthoPly regions (p₀, q₀) ∧
        out.1.region = (primalLine (p₀, y1)).upperHalf ∩ (primalLine (q₀, y2)).upperHalf ∧
        interior out.1.region =
          (primalLine (p₀, y1)).openUpperHalf ∩ (primalLine (q₀, y2)).openUpperHalf := by
      rw [hout_val]
      have h := mkNorthWedge_spec (y1 := y1) (y2 := y2) hne
      exact ⟨h.1, rfl, h.2.1, h.2.2⟩
    have hkR_eq : kR R.toFinset out.1.region = orthoPly regions (p₀, q₀) := by
      rw [hply_eq_card, kR_eq_card]
      congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, decProp_eq_true, hout_eq.2.2.2,
        Set.mem_inter_iff, mem_primal_openUpperHalf_iff_dual, hy1, hy2]
    have hkB0 : kB B'.toFinset out.1.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed out.1.isClosed_region]
      intro b hb
      rw [hout_eq.2.2.1, Set.mem_inter_iff, mem_primal_upperHalf_iff_dual,
        mem_primal_upperHalf_iff_dual, hy1, hy2]
      have hbL := List.mem_toFinset.mp hb
      have h1 := le_listMaxAff (ls := bDual) (hbDual_eq ▸ List.mem_map.mpr ⟨b, hbL, rfl⟩) p₀
      have h2 := le_listMaxAff (ls := bDual) (hbDual_eq ▸ List.mem_map.mpr ⟨b, hbL, rfl⟩) q₀
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
    refine ⟨hout_eq.1, by rw [hout_eq.2.1, hkR_eq], hkB0, ?_, ?_⟩
    · intro W hWdir hWkB
      obtain ⟨Wnv, hnv1, hnv2, hdir_nv, hkB_nv, hkR_nv⟩ :=
        exists_nonVert_singleWedge_same_dir hgp.distinctX W
      have hBnv : kB B'.toFinset Wnv.region = 0 := by omega
      have hdirN : Wnv.dir = .north := hdir_nv.trans hWdir
      cases hl1 : Wnv.line1 with
      | vert _ => simp [hl1] at hnv1
      | nonVert a₁ c₁ =>
        cases hl2 : Wnv.line2 with
        | vert _ => simp [hl2] at hnv2
        | nonVert a₂ c₂ =>
          rw [kB_eq_zero_iff_of_isClosed Wnv.isClosed_region] at hBnv
          have hU1 : listMaxAff bDual a₁ ≤ -c₁ := by
            rw [listMaxAff_le_iff hbDual_ne]; intro l hl
            rw [hbDual_eq] at hl
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
            have hm := hBnv b (List.mem_toFinset.mpr hb)
            simp only [SingleWedge.region_of_north, hdirN, northRegion_eq_inter, hl1,
              Set.mem_inter_iff, Line.upperHalf_nonVert, Set.mem_ofPred_eq,
              affEval_eq_mul_add] at hm ⊢; linarith
          have hU2 : listMaxAff bDual a₂ ≤ -c₂ := by
            rw [listMaxAff_le_iff hbDual_ne]; intro l hl
            rw [hbDual_eq] at hl
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
            have hm := hBnv b (List.mem_toFinset.mpr hb)
            simp only [SingleWedge.region_of_north, hdirN, northRegion_eq_inter, hl2,
              Set.mem_inter_iff,
              Line.upperHalf_nonVert, Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢; linarith
          have hcard_le : orthoPly regions (a₁, a₂) ≤ kR R.toFinset Wnv.region := by
            rw [hply_eq_card, kR_eq_card]
            apply Finset.card_le_card; intro r hr
            simp only [Finset.mem_filter, decProp_eq_true] at hr
            rw [mem_redOutliers]; refine ⟨hr.1, ?_⟩
            rw [Wnv.interior_region]
            simp only [hdirN, hl1, hl2, Set.mem_inter_iff, Line.openUpperHalf_nonVert,
              Set.mem_ofPred_eq, dualEval_eq_mul_sub] at hr ⊢
            exact ⟨by linarith, by linarith⟩
          have hmin : orthoPly regions res.minPoint ≤ orthoPly regions (a₁, a₂) :=
            hply_spec.2.1 (a₁, a₂)
          rw [hkR_eq]; omega
    · have htime_eq : (singleNorthWedgeRedM B' R).time =
          (dualLinesM B').time + (buildUpperEnvM bDual).time + (dualLinesM R).time +
          (queryLinesAboveEnvM envU rDual).time + (buildOrthoRegionsM intsU intsU).time +
          (orthoPly2DSweepM regions).time + (envU.evalM p₀).time + (envU.evalM q₀).time +
          (orthoPlyEvalM regions (p₀, q₀)).time + 1 := by
        change (singleNorthWedgeRedM (b₀ :: bRest) R).time = _
        unfold singleNorthWedgeRedM
        simp only [TimeM.time_bind, time_tick1, TimeM.time_pure, add_zero]
        ring
      rw [htime_eq]
      have ht_bD := time_dualLinesM B'
      have ht_rD := time_dualLinesM R
      have ht_envU := buildUpperEnvM_time_le bDual
      have ht_qU := time_queryLinesAboveEnvM_le hvU rDual
      have ht_reg := time_buildOrthoRegionsM_le' intsU intsU
      have ht_sw := hply_spec.2.2
      have ht_e1 := envU.evalM_time_le p₀
      have ht_e2 := envU.evalM_time_le q₀
      have ht_ev := time_orthoPlyEvalM regions (p₀, q₀)
      have hbD_len : bDual.length ≤ n := by rw [hbDual_eq, List.length_map]; exact hBn
      have hrD_len : rDual.length ≤ n := by rw [hrDual_eq, List.length_map]; exact hRn
      have hiU_len : intsU.length ≤ n := by rw [hintsU_eq, List.length_map]; exact hRn
      have henvU_sz : envU.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bDual) (by omega)
      set L := Nat.clog 2 (2 * n + 1)
      have hlog_bD : Nat.clog 2 bDual.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_eU : Nat.log 2 envU.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_brU : Nat.log 2 envU.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvU.breaks_size; omega)) hlog_eU
      have hm_bD : bDual.length * Nat.clog 2 bDual.length ≤ n * L := Nat.mul_le_mul hbD_len hlog_bD
      have hm_qU : rDual.length * (3 * Nat.log 2 envU.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rDual.length * (3 * Nat.log 2 envU.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrD_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hexp : (Cply + 70) * (n + 1) * (L + 1) =
          Cply * (n + 1) * (L + 1) + 70 * (n * L) + 70 * n + 70 * L + 70 := by ring
      rw [hexp]; omega

private lemma singleSouthWedgeRedM_spec :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleSouthWedgeRedM B R
      res.ret.1.dir = .south ∧
      res.ret.2 = kR R.toFinset res.ret.1.region ∧
      kB B.toFinset res.ret.1.region = 0 ∧
      (∀ W : SingleWedge, W.dir = .south → kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.1.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨Cply, hCply⟩ := lem_minimum_ply 4
  refine ⟨Cply + 70, fun n B R _ hRnd hBn hRn hgp ↦ ?_⟩
  cases B with
  | nil =>
    simp only [singleSouthWedgeRedM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, add_zero]
    set yTop := (maxYPlusOneWedgeM (R.map (fun p ↦ (p.1, -p.2))) 0).ret
    have hlt_y := (lt_ret_maxYPlusOneWedgeM (R.map (fun p ↦ (p.1, -p.2))) 0).2
    let W0 : SingleWedge :=
      ⟨.nonVert (-1) (-yTop), .nonVert 1 (-yTop), WithBot.coe_lt_coe.mpr (by norm_num), .south⟩
    have hkR0 : kR R.toFinset W0.region = 0 := by
      rw [kR_eq_zero_iff]
      intro r hr hmem
      rw [W0.interior_region] at hmem
      simp only [W0, Set.mem_inter_iff, Line.openLowerHalf_nonVert, Set.mem_ofPred_eq] at hmem
      have := hlt_y (r.1, -r.2) (List.mem_map.mpr ⟨r, List.mem_toFinset.mp hr, rfl⟩)
      simp only at this; linarith
    have hkB0 : kB ([] : List (ℝ × ℝ)).toFinset W0.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed W0.isClosed_region]; intro b hb; simp at hb
    refine ⟨trivial, hkR0.symm, hkB0, fun W _ _ ↦ by rw [hkR0]; exact Nat.zero_le _, ?_⟩
    rw [time_maxYPlusOneWedgeM, List.length_map]
    have hpos : 1 ≤ Nat.clog 2 (2 * n + 1) + 1 := Nat.succ_pos _
    calc R.length ≤ n := hRn
      _ ≤ (Cply + 70) * (n + 1) * 1 := by nlinarith
      _ ≤ (Cply + 70) * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := Nat.mul_le_mul_left _ hpos
  | cons b₀ bRest =>
    set B' : List (ℝ × ℝ) := b₀ :: bRest
    set bRefl := (reflectedDualLinesM B').ret
    have hbRefl_eq : bRefl = B'.map (fun p ↦ (-p.1, p.2)) := ret_reflectedDualLinesM B'
    have hbRefl_ne : bRefl ≠ [] := by rw [hbRefl_eq]; simp [B']
    set envL := (buildUpperEnvM bRefl).ret
    have hvL : envL.Valid := (buildUpperEnvM_spec hbRefl_ne).1
    have hmaxL : ∀ x, listMaxAff envL.lines.toList x = listMaxAff bRefl x :=
      (buildUpperEnvM_spec hbRefl_ne).2
    set rRefl := (reflectedDualLinesM R).ret
    have hrRefl_eq : rRefl = R.map (fun p ↦ (-p.1, p.2)) := ret_reflectedDualLinesM R
    set intsL := (queryLinesAboveEnvM envL rRefl).ret
    have hintsL_eq : intsL = R.map (fun r ↦ (lineAboveUpperEnvM envL (-r.1, r.2)).ret) := by
      dsimp only [intsL]; rw [ret_queryLinesAboveEnvM, hrRefl_eq, List.map_map]; rfl
    set regions := (buildOrthoRegionsM intsL intsL).ret
    have hreg_eq : regions = List.zipWith orthoComplProd intsL intsL :=
      ret_buildOrthoRegionsM_eq intsL intsL
    have hreg_len : regions.length ≤ n := by
      rw [hreg_eq, List.length_zipWith, hintsL_eq, List.length_map, min_self]; exact hRn
    have hreg_K : ∀ O ∈ regions, O.rects.length ≤ 4 := fun O hO ↦
      orthoComplProd_zipWith_rects_le _ _ O (hreg_eq ▸ hO)
    set res := (orthoPly2DSweepM regions).ret
    have hply_spec := hCply n regions hreg_len hreg_K
    set p₀ := res.minPoint.1
    set q₀ := if res.minPoint.1 = res.minPoint.2 then res.minPoint.1 + 1 else res.minPoint.2
    have hne : p₀ ≠ q₀ := by
      dsimp only [p₀, q₀]; split_ifs with heq
      · linarith
      · exact heq
    have hply_eq_card : ∀ p q : ℝ,
        orthoPly regions (p, q) =
          (R.toFinset.filter (fun r ↦ decProp (-listMaxAff bRefl p < dualEval r p ∧
            -listMaxAff bRefl q < dualEval r q))).card := by
      intro p q
      rw [hreg_eq, hintsL_eq, orthoPly_zip_eq_card_filter hRnd]
      congr 1; apply Finset.filter_congr; intro r _
      have heq : (¬ (lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem p ∧
          ¬ (lineAboveUpperEnvM envL (-r.1, r.2)).ret.mem q) ↔
          (-listMaxAff bRefl p < dualEval r p ∧ -listMaxAff bRefl q < dualEval r q) := by
        rw [lineAboveUpperEnvM_spec hvL, lineAboveUpperEnvM_spec hvL, hmaxL, hmaxL]
        simp only [affEval_eq_mul_add, dualEval_eq_mul_sub, not_le, neg_mul]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h : -listMaxAff bRefl p < dualEval r p ∧ -listMaxAff bRefl q < dualEval r q
      · simp [h, heq.mpr h]
      · simp [h, mt heq.mp h]
    have hply_le_min : orthoPly regions (p₀, q₀) ≤ orthoPly regions res.minPoint := by
      dsimp only [p₀, q₀]; split_ifs with heq
      · rw [hply_eq_card, hply_eq_card]
        apply Finset.card_le_card; intro r hr
        simp only [Finset.mem_filter, decProp_eq_true] at hr ⊢
        exact ⟨hr.1, hr.2.1, heq ▸ hr.2.1⟩
      · exact le_rfl
    set y1Neg := (envL.evalM p₀).ret
    set y2Neg := (envL.evalM q₀).ret
    have hy1 : y1Neg = listMaxAff bRefl p₀ := by dsimp only [y1Neg]; rw [envL.evalM_ret hvL, hmaxL]
    have hy2 : y2Neg = listMaxAff bRefl q₀ := by dsimp only [y2Neg]; rw [envL.evalM_ret hvL, hmaxL]
    set out := (singleSouthWedgeRedM B' R).ret
    have hout_val : out = (mkSouthWedge p₀ q₀ y1Neg y2Neg, orthoPly regions (p₀, q₀)) := by
      dsimp only [out]
      change (singleSouthWedgeRedM (b₀ :: bRest) R).ret = _
      unfold singleSouthWedgeRedM
      simp only [TimeM.ret_bind, TimeM.ret_pure, ret_orthoPlyEvalM]
      rfl
    have hout_eq : out.1.dir = .south ∧ out.2 = orthoPly regions (p₀, q₀) ∧
        out.1.region = (primalLine (p₀, -y1Neg)).lowerHalf ∩ (primalLine (q₀, -y2Neg)).lowerHalf ∧
        interior out.1.region =
          (primalLine (p₀, -y1Neg)).openLowerHalf ∩ (primalLine (q₀, -y2Neg)).openLowerHalf := by
      rw [hout_val]
      have h := mkSouthWedge_spec (y1Neg := y1Neg) (y2Neg := y2Neg) hne
      exact ⟨h.1, rfl, h.2.1, h.2.2⟩
    have hkR_eq : kR R.toFinset out.1.region = orthoPly regions (p₀, q₀) := by
      rw [hply_eq_card, kR_eq_card]
      congr 1; ext r
      simp only [mem_redOutliers, Finset.mem_filter, decProp_eq_true, hout_eq.2.2.2,
        Set.mem_inter_iff, mem_primal_openLowerHalf_iff_dual, hy1, hy2]
    have hkB0 : kB B'.toFinset out.1.region = 0 := by
      rw [kB_eq_zero_iff_of_isClosed out.1.isClosed_region]
      intro b hb
      rw [hout_eq.2.2.1, Set.mem_inter_iff, mem_primal_lowerHalf_iff_dual,
        mem_primal_lowerHalf_iff_dual, hy1, hy2]
      have hbL := List.mem_toFinset.mp hb
      have h1 := le_listMaxAff (ls := bRefl) (hbRefl_eq ▸ List.mem_map.mpr ⟨b, hbL, rfl⟩) p₀
      have h2 := le_listMaxAff (ls := bRefl) (hbRefl_eq ▸ List.mem_map.mpr ⟨b, hbL, rfl⟩) q₀
      simp only [affEval_eq_mul_add, dualEval_eq_mul_sub] at h1 h2 ⊢
      exact ⟨by linarith, by linarith⟩
    refine ⟨hout_eq.1, by rw [hout_eq.2.1, hkR_eq], hkB0, ?_, ?_⟩
    · intro W hWdir hWkB
      obtain ⟨Wnv, hnv1, hnv2, hdir_nv, hkB_nv, hkR_nv⟩ :=
        exists_nonVert_singleWedge_same_dir hgp.distinctX W
      have hBnv : kB B'.toFinset Wnv.region = 0 := by omega
      have hdirS : Wnv.dir = .south := hdir_nv.trans hWdir
      cases hl1 : Wnv.line1 with
      | vert _ => simp [hl1] at hnv1
      | nonVert a₁ c₁ =>
        cases hl2 : Wnv.line2 with
        | vert _ => simp [hl2] at hnv2
        | nonVert a₂ c₂ =>
          rw [kB_eq_zero_iff_of_isClosed Wnv.isClosed_region] at hBnv
          have hL1 : listMaxAff bRefl a₁ ≤ c₁ := by
            rw [listMaxAff_le_iff hbRefl_ne]; intro l hl
            rw [hbRefl_eq] at hl
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
            have hm := hBnv b (List.mem_toFinset.mpr hb)
            simp only [SingleWedge.region_of_south, hdirS, southRegion_eq_inter, hl1,
              Set.mem_inter_iff, Line.lowerHalf_nonVert, Set.mem_ofPred_eq,
              affEval_eq_mul_add] at hm ⊢; linarith
          have hL2 : listMaxAff bRefl a₂ ≤ c₂ := by
            rw [listMaxAff_le_iff hbRefl_ne]; intro l hl
            rw [hbRefl_eq] at hl
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
            have hm := hBnv b (List.mem_toFinset.mpr hb)
            simp only [SingleWedge.region_of_south, hdirS, southRegion_eq_inter, hl2,
              Set.mem_inter_iff,
              Line.lowerHalf_nonVert, Set.mem_ofPred_eq, affEval_eq_mul_add] at hm ⊢; linarith
          have hcard_le : orthoPly regions (a₁, a₂) ≤ kR R.toFinset Wnv.region := by
            rw [hply_eq_card, kR_eq_card]
            apply Finset.card_le_card; intro r hr
            simp only [Finset.mem_filter, decProp_eq_true] at hr
            rw [mem_redOutliers]; refine ⟨hr.1, ?_⟩
            rw [Wnv.interior_region]
            simp only [hdirS, hl1, hl2, Set.mem_inter_iff, Line.openLowerHalf_nonVert,
              Set.mem_ofPred_eq, dualEval_eq_mul_sub] at hr ⊢
            exact ⟨by linarith, by linarith⟩
          have hmin : orthoPly regions res.minPoint ≤ orthoPly regions (a₁, a₂) :=
            hply_spec.2.1 (a₁, a₂)
          rw [hkR_eq]; omega
    · have htime_eq : (singleSouthWedgeRedM B' R).time =
          (reflectedDualLinesM B').time + (buildUpperEnvM bRefl).time +
          (reflectedDualLinesM R).time + (queryLinesAboveEnvM envL rRefl).time +
          (buildOrthoRegionsM intsL intsL).time + (orthoPly2DSweepM regions).time +
          (envL.evalM p₀).time + (envL.evalM q₀).time +
          (orthoPlyEvalM regions (p₀, q₀)).time + 1 := by
        change (singleSouthWedgeRedM (b₀ :: bRest) R).time = _
        unfold singleSouthWedgeRedM
        simp only [TimeM.time_bind, time_tick1, TimeM.time_pure, add_zero]
        ring
      rw [htime_eq]
      have ht_bR := time_reflectedDualLinesM B'
      have ht_rR := time_reflectedDualLinesM R
      have ht_envL := buildUpperEnvM_time_le bRefl
      have ht_qL := time_queryLinesAboveEnvM_le hvL rRefl
      have ht_reg := time_buildOrthoRegionsM_le' intsL intsL
      have ht_sw := hply_spec.2.2
      have ht_e1 := envL.evalM_time_le p₀
      have ht_e2 := envL.evalM_time_le q₀
      have ht_ev := time_orthoPlyEvalM regions (p₀, q₀)
      have hbR_len : bRefl.length ≤ n := by rw [hbRefl_eq, List.length_map]; exact hBn
      have hrR_len : rRefl.length ≤ n := by rw [hrRefl_eq, List.length_map]; exact hRn
      have hiL_len : intsL.length ≤ n := by rw [hintsL_eq, List.length_map]; exact hRn
      have henvL_sz : envL.lines.size ≤ 2 * n :=
        le_trans (buildUpperEnvM_lines_size_le bRefl) (by omega)
      set L := Nat.clog 2 (2 * n + 1)
      have hlog_bR : Nat.clog 2 bRefl.length ≤ L := Nat.clog_mono_right 2 (by omega)
      have hlog_eL : Nat.log 2 envL.lines.size ≤ L :=
        le_trans (Nat.log_le_clog 2 _) (Nat.clog_mono_right 2 (by omega))
      have hlog_brL : Nat.log 2 envL.breaks.size ≤ L :=
        le_trans (Nat.log_mono_right (by have := hvL.breaks_size; omega)) hlog_eL
      have hm_bR : bRefl.length * Nat.clog 2 bRefl.length ≤ n * L := Nat.mul_le_mul hbR_len hlog_bR
      have hm_qL : rRefl.length * (3 * Nat.log 2 envL.lines.size + 10) ≤ 3 * (n * L) + 10 * n := by
        calc rRefl.length * (3 * Nat.log 2 envL.lines.size + 10)
            ≤ n * (3 * L + 10) := Nat.mul_le_mul hrR_len (by omega)
          _ = 3 * (n * L) + 10 * n := by ring
      have hexp : (Cply + 70) * (n + 1) * (L + 1) =
          Cply * (n + 1) * (L + 1) + 70 * (n * L) + 70 * n + 70 * L + 70 := by ring
      rw [hexp]; omega

/-- **Theorem 6.3 (`main.tex:798-800`)**: Given `B, R ⊂ ℝ²` in general position with
`|B|, |R| ≤ n`, `singleVerticalWedgeRedM B R` computes a `North` or `South` single wedge
containing all points of `B` (`kB = 0`) and minimizing red outliers `kR` in `O(n log n)` time. -/
theorem thm_single_vertical_wedge :
    ∃ C : ℕ, ∀ (n : ℕ) (B R : List (ℝ × ℝ)),
      B.Nodup → R.Nodup → B.length ≤ n → R.length ≤ n →
      GeneralPosition B.toFinset R.toFinset →
      let res := singleVerticalWedgeRedM B R
      (res.ret.dir = .north ∨ res.ret.dir = .south) ∧
      kB B.toFinset res.ret.region = 0 ∧
      (∀ W : SingleWedge, (W.dir = .north ∨ W.dir = .south) →
        kB B.toFinset W.region = 0 →
        kR R.toFinset res.ret.region ≤ kR R.toFinset W.region) ∧
      res.time ≤ C * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by
  obtain ⟨CN, hCN⟩ := singleNorthWedgeRedM_spec
  obtain ⟨CS, hCS⟩ := singleSouthWedgeRedM_spec
  refine ⟨CN + CS + 1, fun n B R hBnd hRnd hBn hRn hgp ↦ ?_⟩
  have hN := hCN n B R hBnd hRnd hBn hRn hgp
  have hS := hCS n B R hBnd hRnd hBn hRn hgp
  simp only [singleVerticalWedgeRedM, TimeM.ret_bind, TimeM.time_bind, time_tick1]
  split_ifs with hle
  · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨Or.inl hN.1, hN.2.2.1, fun W hWdir hWkB ↦ ?_, ?_⟩
    · rcases hWdir with hdir | hdir
      · exact hN.2.2.2.1 W hdir hWkB
      · have h1 := hS.2.2.2.1 W hdir hWkB; omega
    · have hexp : (CN + CS + 1) * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) =
          CN * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
          CS * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
          (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by ring
      have hpos : 1 ≤ (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by nlinarith
      rw [hexp]; omega
  · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
    refine ⟨Or.inr hS.1, hS.2.2.1, fun W hWdir hWkB ↦ ?_, ?_⟩
    · rcases hWdir with hdir | hdir
      · have h1 := hN.2.2.2.1 W hdir hWkB; omega
      · exact hS.2.2.2.1 W hdir hWkB
    · have hexp : (CN + CS + 1) * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) =
          CN * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
          CS * (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) +
          (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by ring
      have hpos : 1 ≤ (n + 1) * (Nat.clog 2 (2 * n + 1) + 1) := by nlinarith
      rw [hexp]; omega

end Papers.arxiv_2401_02897
