module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.BmsQ0Calibration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 1–4 Rotated Rastrigin Calibration on `Q0` Blocks (`arXiv:2403.01192v2`)

Analytical and variational calibration of the two 2-D non-separable rotated Rastrigin blocks
`{3, 8}` and `{13, 2}` (`Q0`) across `bmsF12` (`q0RotSum`) and `bmsF14` (`q0RotSqrt`) over
`bmsBox = [1, 39/32]¹⁶` with `(ε₁ = ε₂ = ε = 1/10000, δ = 1/500)`:

1. **Stage 1–2 (`bmsQ0_rotRast_stage12`)**: rigorous rational 6th/8th-order cosine Taylor bounds
   prove `1/10000 < csgBeta1` and `1/10000 < msvdBeta2` on both `q0RotSum` and `q0RotSqrt`.
2. **Stage 3–4 (`bmsQ0_rotRast_stage34`)**: slice unimodality via `rotRastLine_unimodal_sandwich`
   and 5th-order sine derivative signs establish reverse-scan `csgGssMin` accuracy,
   `gsvdPred = false`, and `rgdInteractsOn = nvgSetInteracts bmsAdj`.

## Main declarations

- `Papers.arxiv_2403_01192.bmsQ0_rotRast_stage12`
- `Papers.arxiv_2403_01192.bmsQ0_rotRast_stage34`

## Source correspondence

Supports end-to-end `csgRun` recovery (`TAI_template.tex`, Algorithms 1–5, lines 502–781) on
BMS `f₁₂` and `f₁₄` (Table II `\label{tab BMS}`, lines 887–964).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. `Q0` Rotated Rastrigin Stage 1–2 (`bmsQ0_rotRast_stage12`) -/

section Q0RotRastStage12

private lemma rTerm_in {u lo hi : ℝ} (hu : |u| ≤ 1 / 4)
    (h1 : lo < u ^ 2 - 10 * (1 - (2 * (31415 / 10000) * |u|) ^ 2 / 2 +
      (2 * (31415 / 10000) * |u|) ^ 4 / 24 - (2 * (31415 / 10000) * |u|) ^ 6 / 720 +
      (2 * (31415 / 10000) * |u|) ^ 8 / 40320) + 10)
    (h2 : u ^ 2 - 10 * (1 - (2 * (31416 / 10000) * |u|) ^ 2 / 2 +
      (2 * (31416 / 10000) * |u|) ^ 4 / 24 - (2 * (31416 / 10000) * |u|) ^ 6 / 720) + 10 < hi) :
    lo < rastriginTerm u ∧ rastriginTerm u < hi := by
  have hB := rastriginTerm_bounds_inner hu; dsimp only at hB
  exact ⟨lt_of_lt_of_le h1 hB.1, lt_of_le_of_lt hB.2 h2⟩

private lemma rTerm_neg {u lo hi : ℝ} (hu : u ∈ Set.Icc (-3 / 4 : ℝ) (-1 / 4))
    (h1 : lo < u ^ 2 + 10 * (1 - (2 * (31416 / 10000) * |u + 1 / 2|) ^ 2 / 2 +
      (2 * (31416 / 10000) * |u + 1 / 2|) ^ 4 / 24 -
      (2 * (31416 / 10000) * |u + 1 / 2|) ^ 6 / 720) + 10)
    (h2 : u ^ 2 + 10 * (1 - (2 * (31415 / 10000) * |u + 1 / 2|) ^ 2 / 2 +
      (2 * (31415 / 10000) * |u + 1 / 2|) ^ 4 / 24 -
      (2 * (31415 / 10000) * |u + 1 / 2|) ^ 6 / 720 +
      (2 * (31415 / 10000) * |u + 1 / 2|) ^ 8 / 40320) + 10 < hi) :
    lo < rastriginTerm u ∧ rastriginTerm u < hi := by
  have hB := rastriginTerm_bounds_outer_neg hu; dsimp only at hB
  exact ⟨lt_of_lt_of_le h1 hB.1, lt_of_le_of_lt hB.2 h2⟩

private lemma rTerm_pos {u lo hi : ℝ} (hu : u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4))
    (h1 : lo < u ^ 2 + 10 * (1 - (2 * (31416 / 10000) * |u - 1 / 2|) ^ 2 / 2 +
      (2 * (31416 / 10000) * |u - 1 / 2|) ^ 4 / 24 -
      (2 * (31416 / 10000) * |u - 1 / 2|) ^ 6 / 720) + 10)
    (h2 : u ^ 2 + 10 * (1 - (2 * (31415 / 10000) * |u - 1 / 2|) ^ 2 / 2 +
      (2 * (31415 / 10000) * |u - 1 / 2|) ^ 4 / 24 -
      (2 * (31415 / 10000) * |u - 1 / 2|) ^ 6 / 720 +
      (2 * (31415 / 10000) * |u - 1 / 2|) ^ 8 / 40320) + 10 < hi) :
    lo < rastriginTerm u ∧ rastriginTerm u < hi := by
  have hB := rastriginTerm_bounds_outer_pos hu; dsimp only at hB
  exact ⟨lt_of_lt_of_le h1 hB.1, lt_of_le_of_lt hB.2 h2⟩

private lemma rotRast_corner_bounds :
    (192165 / 100000 : ℝ) < rotRastPair (-5 / 64) (-1 / 16) ∧
      rotRastPair (-5 / 64) (-1 / 16) < 192179 / 100000 ∧
    (447083 / 100000 : ℝ) < rotRastPair (9 / 64) (-1 / 16) ∧
      rotRastPair (9 / 64) (-1 / 16) < 447119 / 100000 ∧
    (550839 / 100000 : ℝ) < rotRastPair (-5 / 64) (5 / 32) ∧
      rotRastPair (-5 / 64) (5 / 32) < 550918 / 100000 ∧
    (765337 / 100000 : ℝ) < rotRastPair (9 / 64) (5 / 32) ∧
      rotRastPair (9 / 64) (5 / 32) < 765578 / 100000 := by
  have hll0 := rTerm_in (u := 1 / 320) (lo := 193 / 100000) (hi := 194 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hll1 := rTerm_in (u := -1 / 10) (lo := 191972 / 100000) (hi := 191985 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hul0 := rTerm_in (u := 43 / 320) (lo := 337534 / 100000) (hi := 337562 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hul1 := rTerm_in (u := 3 / 40) (lo := 109549 / 100000) (hi := 109557 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hlu0 := rTerm_in (u := -11 / 64) (lo := 531528 / 100000) (hi := 531605 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hlu1 := rTerm_in (u := 1 / 32) (lo := 19311 / 100000) (hi := 19313 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have huu0 := rTerm_in (u := -13 / 320) (lo := 32564 / 100000) (hi := 32567 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have huu1 := rTerm_in (u := 33 / 160) (lo := 732773 / 100000) (hi := 733011 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [rotRastPair_eq]
  norm_num; exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma rotRast_odd_half_bounds :
    (3323922 / 100000 : ℝ) < rotRastPair (-37 / 64) (-1 / 16) ∧
      rotRastPair (-37 / 64) (-1 / 16) < 3324139 / 100000 ∧
    (2757410 / 100000 : ℝ) < rotRastPair (-15 / 32) (-1 / 16) ∧
      rotRastPair (-15 / 32) (-1 / 16) < 2757960 / 100000 ∧
    (3699084 / 100000 : ℝ) < rotRastPair (-37 / 64) (5 / 32) ∧
      rotRastPair (-37 / 64) (5 / 32) < 3699112 / 100000 ∧
    (3050659 / 100000 : ℝ) < rotRastPair (-15 / 32) (5 / 32) ∧
      rotRastPair (-15 / 32) (5 / 32) < 3051031 / 100000 := by
  have hll0 := rTerm_neg (u := -19 / 64) (lo := 1298923 / 100000) (hi := 1299138 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hll1 := rTerm_neg (u := -1 / 2) (lo := 2024999 / 100000) (hi := 2025001 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hul0 := rTerm_in (u := -37 / 160) (lo := 887756 / 100000) (hi := 888295 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have hul1 := rTerm_neg (u := -33 / 80) (lo := 1869654 / 100000) (hi := 1869665 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hlu0 := rTerm_neg (u := -151 / 320) (lo := 2006693 / 100000) (hi := 2006695 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hlu1 := rTerm_neg (u := -59 / 160) (lo := 1692391 / 100000) (hi := 1692417 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have huu0 := rTerm_neg (u := -13 / 32) (lo := 1847972 / 100000) (hi := 1847984 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have huu1 := rTerm_neg (u := -9 / 32) (lo := 1202687 / 100000) (hi := 1203047 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  simp only [rotRastPair_eq]
  norm_num; exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma rotRast_even_half_bounds :
    (3661666 / 100000 : ℝ) < rotRastPair (-5 / 64) (-9 / 16) ∧
      rotRastPair (-5 / 64) (-9 / 16) < 3661691 / 100000 ∧
    (2927430 / 100000 : ℝ) < rotRastPair (-5 / 64) (-29 / 64) ∧
      rotRastPair (-5 / 64) (-29 / 64) < 2927609 / 100000 ∧
    (2853899 / 100000 : ℝ) < rotRastPair (9 / 64) (-9 / 16) ∧
      rotRastPair (9 / 64) (-9 / 16) < 2854342 / 100000 ∧
    (2428151 / 100000 : ℝ) < rotRastPair (9 / 64) (-29 / 64) ∧
      rotRastPair (9 / 64) (-29 / 64) < 2428208 / 100000 := by
  have hll0 := rTerm_pos (u := 129 / 320) (lo := 1836651 / 100000) (hi := 1836663 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hll1 := rTerm_neg (u := -2 / 5) (lo := 1825015 / 100000) (hi := 1825028 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hul0 := rTerm_pos (u := 101 / 320) (lo := 1410628 / 100000) (hi := 1410744 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hul1 := rTerm_neg (u := -107 / 320) (lo := 1516802 / 100000) (hi := 1516865 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hlu0 := rTerm_pos (u := 171 / 320) (lo := 2005321 / 100000) (hi := 2005323 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hlu1 := rTerm_in (u := -9 / 40) (lo := 848578 / 100000) (hi := 849019 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  have huu0 := rTerm_pos (u := 143 / 320) (lo := 1964775 / 100000) (hi := 1964779 / 100000)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have huu1 := rTerm_in (u := -51 / 320) (lo := 463376 / 100000) (hi := 463429 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [rotRastPair_eq]
  norm_num; exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma rotRast_stage12_generic {p₀ q₀ i : Fin 16} (hpq : p₀ ≠ q₀) (hi : i = p₀ ∨ i = q₀)
    (R_other : (Fin 16 → ℝ) → ℝ) (hRdep : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R_other)
    (hC_lo : R_other bmsLb = rotRastPair (-5 / 64) (-1 / 16))
    (hC_hi : R_other bmsUb = rotRastPair (9 / 64) (5 / 32)) :
    let block (x : Fin 16 → ℝ) := rotRastPair (x p₀ - 69 / 64) (x q₀ - 17 / 16)
    let fSq (x : Fin 16 → ℝ) := Real.sqrt (block x + R_other x)
    ((1 / 10000 : ℝ) < csgBeta1 block bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 block bmsLb bmsUb i) ∧
    ((1 / 10000 : ℝ) < csgBeta1 fSq bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 fSq bmsLb bmsUb i) := by
  intro block fSq
  obtain ⟨hl1, hl2, hu1, hu2, hv1, hv2, hw1, hw2⟩ := rotRast_corner_bounds
  obtain ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8⟩ := rotRast_odd_half_bounds
  obtain ⟨he1, he2, he3, he4, he5, he6, he7, he8⟩ := rotRast_even_half_bounds
  have hR_ul : R_other (csgProbeUL bmsLb bmsUb i) = R_other bmsLb :=
    dependsOnlyOn_iff.mp hRdep fun j hj ↦ by simp [csgProbeUL_apply, show j ≠ i from hj]
  have hR_lu : R_other (csgProbeLU bmsLb bmsUb i) = R_other bmsUb :=
    dependsOnlyOn_iff.mp hRdep fun j hj ↦ by simp [csgProbeLU_apply, show j ≠ i from hj]
  have hR_h : ∀ x t, R_other (coordReplace x i t) = R_other x := fun x t ↦
    dependsOnlyOn_iff.mp hRdep fun j hj ↦ coordReplace_ne x t hj
  have hB_ll : block bmsLb = rotRastPair (-5 / 64) (-1 / 16) := by
    dsimp [block]; simp [bmsLb_apply]; norm_num
  have hB_uu : block bmsUb = rotRastPair (9 / 64) (5 / 32) := by
    dsimp [block]; simp [bmsUb_apply]; norm_num
  have hs_ll := sqrt_rat (r := block bmsLb + R_other bmsLb) (a := 19604 / 10000) (by norm_num)
    (by rw [hB_ll, hC_lo]; linarith only [hl1]) (b := 19606 / 10000) (by norm_num)
    (by rw [hB_ll, hC_lo]; linarith only [hl2])
  have hs_uu := sqrt_rat (r := block bmsUb + R_other bmsUb) (a := 39123 / 10000) (by norm_num)
    (by rw [hB_uu, hC_hi]; linarith only [hw1]) (b := 39131 / 10000) (by norm_num)
    (by rw [hB_uu, hC_hi]; linarith only [hw2])
  cases hi with
  | inl hip =>
    subst hip
    have hB_ul : block (csgProbeUL bmsLb bmsUb i) = rotRastPair (9 / 64) (-1 / 16) := by
      dsimp [block]
      rw [csgProbeUL_apply, ite_eq_left rfl, csgProbeUL_apply, ite_eq_right hpq.symm,
        bmsUb_apply, bmsLb_apply]
      norm_num
    have hB_lu : block (csgProbeLU bmsLb bmsUb i) = rotRastPair (-5 / 64) (5 / 32) := by
      dsimp [block]
      rw [csgProbeLU_apply, ite_eq_left rfl, csgProbeLU_apply, ite_eq_right hpq.symm,
        bmsLb_apply, bmsUb_apply]
      norm_num
    have hB_llh : block (coordReplace bmsLb i (1 / 2)) = rotRastPair (-37 / 64) (-1 / 16) := by
      dsimp [block]
      rw [coordReplace_same, coordReplace_ne _ _ hpq.symm, bmsLb_apply]; norm_num
    have hB_ulh : block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) =
        rotRastPair (-15 / 32) (-1 / 16) := by
      dsimp [block]
      rw [coordReplace_same, coordReplace_ne _ _ hpq.symm, csgProbeUL_apply,
        ite_eq_right hpq.symm, bmsLb_apply]; norm_num
    have hB_luh : block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) =
        rotRastPair (-37 / 64) (5 / 32) := by
      dsimp [block]
      rw [coordReplace_same, coordReplace_ne _ _ hpq.symm, csgProbeLU_apply,
        ite_eq_right hpq.symm, bmsUb_apply]; norm_num
    have hB_uuh : block (coordReplace bmsUb i (39 / 64)) = rotRastPair (-15 / 32) (5 / 32) := by
      dsimp [block]
      rw [coordReplace_same, coordReplace_ne _ _ hpq.symm, bmsUb_apply]; norm_num
    have hF12_b1 : (1 / 10000 : ℝ) < csgBeta1 block bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hB_ll, hB_ul, hB_lu, hB_uu,
        abs_of_pos (by linarith only [hl2, hu1, hv1, hw2])]
      linarith only [hl2, hu1, hv1, hw2]
    have hF12_b2 : (1 / 10000 : ℝ) < msvdBeta2 block bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
      have h1 : prop1Extract block i bmsLb =
          rotRastPair (-5 / 64) (-1 / 16) - rotRastPair (-37 / 64) (-1 / 16) := by
        rw [prop1Extract_def, bmsLb_apply, hB_ll, hB_llh]
      have h2 : prop1Extract block i (csgProbeUL bmsLb bmsUb i) =
          rotRastPair (9 / 64) (-1 / 16) - rotRastPair (-15 / 32) (-1 / 16) := by
        rw [prop1Extract_def, csgProbeUL_apply, ite_eq_left rfl, bmsUb_apply,
          show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hB_ul, hB_ulh]
      have h3 : prop1Extract block i (csgProbeLU bmsLb bmsUb i) =
          rotRastPair (-5 / 64) (5 / 32) - rotRastPair (-37 / 64) (5 / 32) := by
        rw [prop1Extract_def, csgProbeLU_apply, ite_eq_left rfl, bmsLb_apply, hB_lu, hB_luh]
      have h4 : prop1Extract block i bmsUb =
          rotRastPair (9 / 64) (5 / 32) - rotRastPair (-15 / 32) (5 / 32) := by
        rw [prop1Extract_def, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num,
          hB_uu, hB_uuh]
      have hn1 : prop1Extract block i bmsLb < 0 := by rw [h1]; linarith only [hl2, ho1]
      have hn2 : prop1Extract block i (csgProbeUL bmsLb bmsUb i) < 0 := by
        rw [h2]; linarith only [hu2, ho3]
      have hn3 : prop1Extract block i (csgProbeLU bmsLb bmsUb i) < 0 := by
        rw [h3]; linarith only [hv2, ho5]
      have hn4 : prop1Extract block i bmsUb < 0 := by rw [h4]; linarith only [hw2, ho7]
      refine msvd_log_ratio hn1.ne hn2.ne hn3.ne hn4.ne (Or.inr ?_)
      rw [abs_of_neg hn1, abs_of_neg hn2, abs_of_neg hn3, abs_of_neg hn4, h1, h2, h3, h4]
      have hp1 : -(rotRastPair (-5 / 64) (-1 / 16) - rotRastPair (-37 / 64) (-1 / 16)) <
          3131974 / 100000 := by linarith only [hl1, ho2]
      have hp2 : 2310291 / 100000 <
          -(rotRastPair (9 / 64) (-1 / 16) - rotRastPair (-15 / 32) (-1 / 16)) := by
        linarith only [hu2, ho3]
      have hp3 : 3148166 / 100000 <
          -(rotRastPair (-5 / 64) (5 / 32) - rotRastPair (-37 / 64) (5 / 32)) := by
        linarith only [hv2, ho5]
      have hp4 : -(rotRastPair (9 / 64) (5 / 32) - rotRastPair (-15 / 32) (5 / 32)) <
          2285694 / 100000 := by linarith only [hw1, ho8]
      have hg1 : 0 < -(rotRastPair (-5 / 64) (-1 / 16) - rotRastPair (-37 / 64) (-1 / 16)) := by
        linarith only [hl2, ho1]
      have hg4 : 0 < -(rotRastPair (9 / 64) (5 / 32) - rotRastPair (-15 / 32) (5 / 32)) := by
        linarith only [hw2, ho7]
      rw [lt_div_iff₀ (mul_pos hg1 hg4)]
      nlinarith only [hp1, hp2, hp3, hp4, hg1, hg4]
    have hs_ul := sqrt_rat (r := block (csgProbeUL bmsLb bmsUb i) +
      R_other (csgProbeUL bmsLb bmsUb i)) (a := 25283 / 10000) (by norm_num)
      (by rw [hB_ul, hR_ul, hC_lo]; linarith only [hu1, hl1]) (b := 25285 / 10000) (by norm_num)
      (by rw [hB_ul, hR_ul, hC_lo]; linarith only [hu2, hl2])
    have hs_lu := sqrt_rat (r := block (csgProbeLU bmsLb bmsUb i) +
      R_other (csgProbeLU bmsLb bmsUb i)) (a := 36278 / 10000) (by norm_num)
      (by rw [hB_lu, hR_lu, hC_hi]; linarith only [hv1, hw1]) (b := 36284 / 10000) (by norm_num)
      (by rw [hB_lu, hR_lu, hC_hi]; linarith only [hv2, hw2])
    have hF14_b1 : (1 / 10000 : ℝ) < csgBeta1 fSq bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def]; dsimp only [fSq]
      rw [abs_of_pos (by linarith only [hs_ll.2, hs_ul.1, hs_lu.1, hs_uu.2])]
      linarith only [hs_ll.2, hs_ul.1, hs_lu.1, hs_uu.2]
    have hs_llh := sqrt_rat (r := block (coordReplace bmsLb i (1 / 2)) +
      R_other (coordReplace bmsLb i (1 / 2))) (a := 59296 / 10000) (by norm_num)
      (by rw [hB_llh, hR_h, hC_lo]; linarith only [ho1, hl1]) (b := 59299 / 10000) (by norm_num)
      (by rw [hB_llh, hR_h, hC_lo]; linarith only [ho2, hl2])
    have hs_ulh := sqrt_rat
      (r := block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) +
        R_other (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)))
      (a := 54309 / 10000) (by norm_num)
      (by rw [hB_ulh, hR_h, hR_ul, hC_lo]; linarith only [ho3, hl1])
      (b := 54316 / 10000) (by norm_num)
      (by rw [hB_ulh, hR_h, hR_ul, hC_lo]; linarith only [ho4, hl2])
    have hs_luh := sqrt_rat
      (r := block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) +
        R_other (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)))
      (a := 66816 / 10000) (by norm_num)
      (by rw [hB_luh, hR_h, hR_lu, hC_hi]; linarith only [ho5, hw1])
      (b := 66819 / 10000) (by norm_num)
      (by rw [hB_luh, hR_h, hR_lu, hC_hi]; linarith only [ho6, hw2])
    have hs_uuh := sqrt_rat (r := block (coordReplace bmsUb i (39 / 64)) +
      R_other (coordReplace bmsUb i (39 / 64))) (a := 61773 / 10000) (by norm_num)
      (by rw [hB_uuh, hR_h, hC_hi]; linarith only [ho7, hw1]) (b := 61779 / 10000) (by norm_num)
      (by rw [hB_uuh, hR_h, hC_hi]; linarith only [ho8, hw2])
    have hF14_b2 : (1 / 10000 : ℝ) < msvdBeta2 fSq bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
      have hn1 : prop1Extract fSq i bmsLb < 0 := by
        rw [prop1Extract_def, bmsLb_apply]; dsimp only [fSq]; linarith only [hs_ll.2, hs_llh.1]
      have hn2 : prop1Extract fSq i (csgProbeUL bmsLb bmsUb i) < 0 := by
        rw [prop1Extract_def, csgProbeUL_apply, ite_eq_left rfl, bmsUb_apply,
          show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fSq]; linarith only [hs_ul.2, hs_ulh.1]
      have hn3 : prop1Extract fSq i (csgProbeLU bmsLb bmsUb i) < 0 := by
        rw [prop1Extract_def, csgProbeLU_apply, ite_eq_left rfl, bmsLb_apply]
        dsimp only [fSq]; linarith only [hs_lu.2, hs_luh.1]
      have hn4 : prop1Extract fSq i bmsUb < 0 := by
        rw [prop1Extract_def, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fSq]; linarith only [hs_uu.2, hs_uuh.1]
      refine msvd_log_ratio hn1.ne hn2.ne hn3.ne hn4.ne (Or.inl ?_)
      rw [abs_of_neg hn1, abs_of_neg hn2, abs_of_neg hn3, abs_of_neg hn4]
      simp only [prop1Extract_def, csgProbeUL_apply, csgProbeLU_apply, ↓reduceIte,
        bmsLb_apply, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
      dsimp only [fSq]
      have hp1 : 39690 / 10000 < -(√(block bmsLb + R_other bmsLb) -
          √(block (coordReplace bmsLb i (1 / 2)) + R_other (coordReplace bmsLb i (1 / 2)))) := by
        linarith only [hs_ll.2, hs_llh.1]
      have hp2 : -(√(block (csgProbeUL bmsLb bmsUb i) + R_other (csgProbeUL bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) +
            R_other (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)))) < 29033 / 10000 := by
        linarith only [hs_ul.1, hs_ulh.2]
      have hp3 : -(√(block (csgProbeLU bmsLb bmsUb i) + R_other (csgProbeLU bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) +
            R_other (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)))) < 30541 / 10000 := by
        linarith only [hs_lu.1, hs_luh.2]
      have hp4 : 22642 / 10000 < -(√(block bmsUb + R_other bmsUb) -
          √(block (coordReplace bmsUb i (39 / 64)) +
            R_other (coordReplace bmsUb i (39 / 64)))) := by
        linarith only [hs_uu.2, hs_uuh.1]
      have hg2 : 0 < -(√(block (csgProbeUL bmsLb bmsUb i) + R_other (csgProbeUL bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) +
            R_other (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)))) := by
        linarith only [hs_ul.2, hs_ulh.1]
      have hg3 : 0 < -(√(block (csgProbeLU bmsLb bmsUb i) + R_other (csgProbeLU bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) +
            R_other (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)))) := by
        linarith only [hs_lu.2, hs_luh.1]
      rw [lt_div_iff₀ (mul_pos hg2 hg3)]
      nlinarith only [hp1, hp2, hp3, hp4, hg2, hg3]
    exact ⟨⟨hF12_b1, hF12_b2⟩, ⟨hF14_b1, hF14_b2⟩⟩
  | inr hiq =>
    subst hiq
    have hB_ul : block (csgProbeUL bmsLb bmsUb i) = rotRastPair (-5 / 64) (5 / 32) := by
      dsimp [block]
      rw [csgProbeUL_apply, ite_eq_right hpq, csgProbeUL_apply, ite_eq_left rfl,
        bmsLb_apply, bmsUb_apply]; norm_num
    have hB_lu : block (csgProbeLU bmsLb bmsUb i) = rotRastPair (9 / 64) (-1 / 16) := by
      dsimp [block]
      rw [csgProbeLU_apply, ite_eq_right hpq, csgProbeLU_apply, ite_eq_left rfl,
        bmsUb_apply, bmsLb_apply]; norm_num
    have hB_llh : block (coordReplace bmsLb i (1 / 2)) = rotRastPair (-5 / 64) (-9 / 16) := by
      dsimp [block]; rw [coordReplace_ne _ _ hpq, coordReplace_same, bmsLb_apply]; norm_num
    have hB_ulh : block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) =
        rotRastPair (-5 / 64) (-29 / 64) := by
      dsimp [block]
      rw [coordReplace_ne _ _ hpq, coordReplace_same, csgProbeUL_apply, ite_eq_right hpq,
        bmsLb_apply]; norm_num
    have hB_luh : block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) =
        rotRastPair (9 / 64) (-9 / 16) := by
      dsimp [block]
      rw [coordReplace_ne _ _ hpq, coordReplace_same, csgProbeLU_apply, ite_eq_right hpq,
        bmsUb_apply]; norm_num
    have hB_uuh : block (coordReplace bmsUb i (39 / 64)) = rotRastPair (9 / 64) (-29 / 64) := by
      dsimp [block]; rw [coordReplace_ne _ _ hpq, coordReplace_same, bmsUb_apply]; norm_num
    have hF12_b1 : (1 / 10000 : ℝ) < csgBeta1 block bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hB_ll, hB_ul, hB_lu, hB_uu,
        abs_of_pos (by linarith only [hl2, hv1, hu1, hw2])]
      linarith only [hl2, hv1, hu1, hw2]
    have hF12_b2 : (1 / 10000 : ℝ) < msvdBeta2 block bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
      have h1 : prop1Extract block i bmsLb =
          rotRastPair (-5 / 64) (-1 / 16) - rotRastPair (-5 / 64) (-9 / 16) := by
        rw [prop1Extract_def, bmsLb_apply, hB_ll, hB_llh]
      have h2 : prop1Extract block i (csgProbeUL bmsLb bmsUb i) =
          rotRastPair (-5 / 64) (5 / 32) - rotRastPair (-5 / 64) (-29 / 64) := by
        rw [prop1Extract_def, csgProbeUL_apply, ite_eq_left rfl, bmsUb_apply,
          show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hB_ul, hB_ulh]
      have h3 : prop1Extract block i (csgProbeLU bmsLb bmsUb i) =
          rotRastPair (9 / 64) (-1 / 16) - rotRastPair (9 / 64) (-9 / 16) := by
        rw [prop1Extract_def, csgProbeLU_apply, ite_eq_left rfl, bmsLb_apply, hB_lu, hB_luh]
      have h4 : prop1Extract block i bmsUb =
          rotRastPair (9 / 64) (5 / 32) - rotRastPair (9 / 64) (-29 / 64) := by
        rw [prop1Extract_def, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num,
          hB_uu, hB_uuh]
      have hn1 : prop1Extract block i bmsLb < 0 := by rw [h1]; linarith only [hl2, he1]
      have hn2 : prop1Extract block i (csgProbeUL bmsLb bmsUb i) < 0 := by
        rw [h2]; linarith only [hv2, he3]
      have hn3 : prop1Extract block i (csgProbeLU bmsLb bmsUb i) < 0 := by
        rw [h3]; linarith only [hu2, he5]
      have hn4 : prop1Extract block i bmsUb < 0 := by rw [h4]; linarith only [hw2, he7]
      refine msvd_log_ratio hn1.ne hn2.ne hn3.ne hn4.ne (Or.inl ?_)
      rw [abs_of_neg hn1, abs_of_neg hn2, abs_of_neg hn3, abs_of_neg hn4, h1, h2, h3, h4]
      have hp1 : 3469487 / 100000 <
          -(rotRastPair (-5 / 64) (-1 / 16) - rotRastPair (-5 / 64) (-9 / 16)) := by
        linarith only [hl2, he1]
      have hp2 : -(rotRastPair (-5 / 64) (5 / 32) - rotRastPair (-5 / 64) (-29 / 64)) <
          2376770 / 100000 := by linarith only [hv1, he4]
      have hp3 : -(rotRastPair (9 / 64) (-1 / 16) - rotRastPair (9 / 64) (-9 / 16)) <
          2407259 / 100000 := by linarith only [hu1, he6]
      have hp4 : 1662573 / 100000 <
          -(rotRastPair (9 / 64) (5 / 32) - rotRastPair (9 / 64) (-29 / 64)) := by
        linarith only [hw2, he7]
      have hg2 : 0 < -(rotRastPair (-5 / 64) (5 / 32) - rotRastPair (-5 / 64) (-29 / 64)) := by
        linarith only [hv2, he3]
      have hg3 : 0 < -(rotRastPair (9 / 64) (-1 / 16) - rotRastPair (9 / 64) (-9 / 16)) := by
        linarith only [hu2, he5]
      rw [lt_div_iff₀ (mul_pos hg2 hg3)]
      nlinarith only [hp1, hp2, hp3, hp4, hg2, hg3]
    have hs_ul := sqrt_rat (r := block (csgProbeUL bmsLb bmsUb i) +
      R_other (csgProbeUL bmsLb bmsUb i)) (a := 27257 / 10000) (by norm_num)
      (by rw [hB_ul, hR_ul, hC_lo]; linarith only [hv1, hl1]) (b := 27260 / 10000) (by norm_num)
      (by rw [hB_ul, hR_ul, hC_lo]; linarith only [hv2, hl2])
    have hs_lu := sqrt_rat (r := block (csgProbeLU bmsLb bmsUb i) +
      R_other (csgProbeLU bmsLb bmsUb i)) (a := 34819 / 10000) (by norm_num)
      (by rw [hB_lu, hR_lu, hC_hi]; linarith only [hu1, hw1]) (b := 34824 / 10000) (by norm_num)
      (by rw [hB_lu, hR_lu, hC_hi]; linarith only [hu2, hw2])
    have hF14_b1 : (1 / 10000 : ℝ) < csgBeta1 fSq bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def]; dsimp only [fSq]
      rw [abs_of_pos (by linarith only [hs_ll.2, hs_ul.1, hs_lu.1, hs_uu.2])]
      linarith only [hs_ll.2, hs_ul.1, hs_lu.1, hs_uu.2]
    have hs_llh := sqrt_rat (r := block (coordReplace bmsLb i (1 / 2)) +
      R_other (coordReplace bmsLb i (1 / 2))) (a := 62079 / 10000) (by norm_num)
      (by rw [hB_llh, hR_h, hC_lo]; linarith only [he1, hl1]) (b := 62080 / 10000) (by norm_num)
      (by rw [hB_llh, hR_h, hC_lo]; linarith only [he2, hl2])
    have hs_ulh := sqrt_rat
      (r := block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) +
        R_other (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)))
      (a := 55853 / 10000) (by norm_num)
      (by rw [hB_ulh, hR_h, hR_ul, hC_lo]; linarith only [he3, hl1])
      (b := 55856 / 10000) (by norm_num)
      (by rw [hB_ulh, hR_h, hR_ul, hC_lo]; linarith only [he4, hl2])
    have hs_luh := sqrt_rat
      (r := block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) +
        R_other (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)))
      (a := 60159 / 10000) (by norm_num)
      (by rw [hB_luh, hR_h, hR_lu, hC_hi]; linarith only [he5, hw1])
      (b := 60166 / 10000) (by norm_num)
      (by rw [hB_luh, hR_h, hR_lu, hC_hi]; linarith only [he6, hw2])
    have hs_uuh := sqrt_rat (r := block (coordReplace bmsUb i (39 / 64)) +
      R_other (coordReplace bmsUb i (39 / 64))) (a := 56510 / 10000) (by norm_num)
      (by rw [hB_uuh, hR_h, hC_hi]; linarith only [he7, hw1]) (b := 56514 / 10000) (by norm_num)
      (by rw [hB_uuh, hR_h, hC_hi]; linarith only [he8, hw2])
    have hF14_b2 : (1 / 10000 : ℝ) < msvdBeta2 fSq bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
      have hn1 : prop1Extract fSq i bmsLb < 0 := by
        rw [prop1Extract_def, bmsLb_apply]; dsimp only [fSq]; linarith only [hs_ll.2, hs_llh.1]
      have hn2 : prop1Extract fSq i (csgProbeUL bmsLb bmsUb i) < 0 := by
        rw [prop1Extract_def, csgProbeUL_apply, ite_eq_left rfl, bmsUb_apply,
          show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fSq]; linarith only [hs_ul.2, hs_ulh.1]
      have hn3 : prop1Extract fSq i (csgProbeLU bmsLb bmsUb i) < 0 := by
        rw [prop1Extract_def, csgProbeLU_apply, ite_eq_left rfl, bmsLb_apply]
        dsimp only [fSq]; linarith only [hs_lu.2, hs_luh.1]
      have hn4 : prop1Extract fSq i bmsUb < 0 := by
        rw [prop1Extract_def, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fSq]; linarith only [hs_uu.2, hs_uuh.1]
      refine msvd_log_ratio hn1.ne hn2.ne hn3.ne hn4.ne (Or.inl ?_)
      rw [abs_of_neg hn1, abs_of_neg hn2, abs_of_neg hn3, abs_of_neg hn4]
      simp only [prop1Extract_def, csgProbeUL_apply, csgProbeLU_apply, ↓reduceIte,
        bmsLb_apply, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
      dsimp only [fSq]
      have hp1 : 42473 / 10000 < -(√(block bmsLb + R_other bmsLb) -
          √(block (coordReplace bmsLb i (1 / 2)) + R_other (coordReplace bmsLb i (1 / 2)))) := by
        linarith only [hs_ll.2, hs_llh.1]
      have hp2 : -(√(block (csgProbeUL bmsLb bmsUb i) + R_other (csgProbeUL bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) +
            R_other (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)))) < 28599 / 10000 := by
        linarith only [hs_ul.1, hs_ulh.2]
      have hp3 : -(√(block (csgProbeLU bmsLb bmsUb i) + R_other (csgProbeLU bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) +
            R_other (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)))) < 25347 / 10000 := by
        linarith only [hs_lu.1, hs_luh.2]
      have hp4 : 17379 / 10000 < -(√(block bmsUb + R_other bmsUb) -
          √(block (coordReplace bmsUb i (39 / 64)) +
            R_other (coordReplace bmsUb i (39 / 64)))) := by
        linarith only [hs_uu.2, hs_uuh.1]
      have hg2 : 0 < -(√(block (csgProbeUL bmsLb bmsUb i) + R_other (csgProbeUL bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) +
            R_other (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)))) := by
        linarith only [hs_ul.2, hs_ulh.1]
      have hg3 : 0 < -(√(block (csgProbeLU bmsLb bmsUb i) + R_other (csgProbeLU bmsLb bmsUb i)) -
          √(block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) +
            R_other (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)))) := by
        linarith only [hs_lu.2, hs_luh.1]
      rw [lt_div_iff₀ (mul_pos hg2 hg3)]
      nlinarith only [hp1, hp2, hp3, hp4, hg2, hg3]
    exact ⟨⟨hF12_b1, hF12_b2⟩, ⟨hF14_b1, hF14_b2⟩⟩

/-- Stage 1–2 calibration for `Q0` rotated Rastrigin blocks `{3, 8}` and `{13, 2}`: both `q0RotSum`
(`bmsF12`) and `q0RotSqrt` (`bmsF14`) satisfy `1 / 10000 < csgBeta1` and `1 / 10000 < msvdBeta2`. -/
theorem bmsQ0_rotRast_stage12 :
    ∀ i : Fin 16, i = 3 ∨ i = 8 ∨ i = 13 ∨ i = 2 →
      ((1 / 10000 : ℝ) < csgBeta1 q0RotSum bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 q0RotSum bmsLb bmsUb i) ∧
      ((1 / 10000 : ℝ) < csgBeta1 q0RotSqrt bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 q0RotSqrt bmsLb bmsUb i) := by
  intro i hi
  rcases hi with rfl | rfl | rfl | rfl
  · let R₁ : (Fin 16 → ℝ) → ℝ := fun x ↦ rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)
    have hRdep : DependsOnlyOn ({(3 : Fin 16)}ᶜ : Set (Fin 16)) R₁ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₁]; rw [hxy 13 (by decide), hxy 2 (by decide)]
    have hG := rotRast_stage12_generic (p₀ := 3) (q₀ := 8) (i := 3) (by decide) (Or.inl rfl) R₁
      hRdep (by dsimp [R₁]; simp; norm_num) (by dsimp [R₁]; simp; norm_num)
    have hSqrt : q0RotSqrt = fun x ↦ Real.sqrt (rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16) +
      R₁ x) := funext fun x ↦ by rw [q0RotSqrt_def, q0RotSum_def]
    have hS1 := additive_summand_csgBeta1_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 3) (fun x ↦ q0RotSum_def x) hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 3) (fun x ↦ q0RotSum_def x) hRdep
    rw [hS1, hS2, hSqrt]; exact hG
  · let R₁ : (Fin 16 → ℝ) → ℝ := fun x ↦ rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)
    have hRdep : DependsOnlyOn ({(8 : Fin 16)}ᶜ : Set (Fin 16)) R₁ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₁]; rw [hxy 13 (by decide), hxy 2 (by decide)]
    have hG := rotRast_stage12_generic (p₀ := 3) (q₀ := 8) (i := 8) (by decide) (Or.inr rfl) R₁
      hRdep (by dsimp [R₁]; simp; norm_num) (by dsimp [R₁]; simp; norm_num)
    have hSqrt : q0RotSqrt = fun x ↦ Real.sqrt (rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16) +
      R₁ x) := funext fun x ↦ by rw [q0RotSqrt_def, q0RotSum_def]
    have hS1 := additive_summand_csgBeta1_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 8) (fun x ↦ q0RotSum_def x) hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 8) (fun x ↦ q0RotSum_def x) hRdep
    rw [hS1, hS2, hSqrt]; exact hG
  · let R₀ : (Fin 16 → ℝ) → ℝ := fun x ↦ rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16)
    have hRdep : DependsOnlyOn ({(13 : Fin 16)}ᶜ : Set (Fin 16)) R₀ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₀]; rw [hxy 3 (by decide), hxy 8 (by decide)]
    have hG := rotRast_stage12_generic (p₀ := 13) (q₀ := 2) (i := 13) (by decide) (Or.inl rfl) R₀
      hRdep (by dsimp [R₀]; simp; norm_num) (by dsimp [R₀]; simp; norm_num)
    have hSum : ∀ x, q0RotSum x = rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16) + R₀ x :=
      fun x ↦ by rw [q0RotSum_def, add_comm]
    have hSqrt : q0RotSqrt = fun x ↦ Real.sqrt (rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16) +
      R₀ x) := funext fun x ↦ by rw [q0RotSqrt_def, hSum x]
    have hS1 := additive_summand_csgBeta1_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 13) hSum hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 13) hSum hRdep
    rw [hS1, hS2, hSqrt]; exact hG
  · let R₀ : (Fin 16 → ℝ) → ℝ := fun x ↦ rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16)
    have hRdep : DependsOnlyOn ({(2 : Fin 16)}ᶜ : Set (Fin 16)) R₀ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₀]; rw [hxy 3 (by decide), hxy 8 (by decide)]
    have hG := rotRast_stage12_generic (p₀ := 13) (q₀ := 2) (i := 2) (by decide) (Or.inr rfl) R₀
      hRdep (by dsimp [R₀]; simp; norm_num) (by dsimp [R₀]; simp; norm_num)
    have hSum : ∀ x, q0RotSum x = rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16) + R₀ x :=
      fun x ↦ by rw [q0RotSum_def, add_comm]
    have hSqrt : q0RotSqrt = fun x ↦ Real.sqrt (rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16) +
      R₀ x) := funext fun x ↦ by rw [q0RotSqrt_def, hSum x]
    have hS1 := additive_summand_csgBeta1_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 2) hSum hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0RotSum)
      (g := fun x ↦ rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 2) hSum hRdep
    rw [hS1, hS2, hSqrt]; exact hG

end Q0RotRastStage12

/-! ### 2. `Q0` Rotated Rastrigin Stage 3–4 (`bmsQ0_rotRast_stage34`) -/

section Q0RotRastStage34

private noncomputable def rotRastDerivOdd (z₁ z₀ : ℝ) : ℝ :=
  (3 / 5) * rastriginTermDeriv ((3 / 5) * z₀ - (4 / 5) * z₁) +
    (4 / 5) * rastriginTermDeriv ((4 / 5) * z₀ + (3 / 5) * z₁)

private noncomputable def rotRastDerivEven (z₀ z₁ : ℝ) : ℝ :=
  -(4 / 5) * rastriginTermDeriv ((3 / 5) * z₀ - (4 / 5) * z₁) +
    (3 / 5) * rastriginTermDeriv ((4 / 5) * z₀ + (3 / 5) * z₁)

private lemma rastriginTermDeriv_zero_val : rastriginTermDeriv 0 = 0 := by
  simp [rastriginTermDeriv_def]

private lemma rastriginTermDeriv_neg_of_neg {u : ℝ} (hu : u ∈ Set.Icc (-1 / 4 : ℝ) 0)
    (hu0 : u < 0) : rastriginTermDeriv u < 0 := by
  have hS := (rastriginTermDeriv_slope_bounds ⟨hu.1, hu.2.trans (by norm_num)⟩
    ⟨by norm_num, by norm_num⟩ hu.2).1
  rw [rastriginTermDeriv_zero_val] at hS; linarith

private lemma rastriginTermDeriv_pos_of_pos {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hu0 : 0 < u) : 0 < rastriginTermDeriv u := by
  have hS := (rastriginTermDeriv_slope_bounds ⟨by norm_num, by norm_num⟩
    ⟨(by norm_num : (-1 / 4 : ℝ) ≤ 0).trans hu.1, hu.2⟩ hu.1).1
  rw [rastriginTermDeriv_zero_val] at hS; linarith

private lemma rastriginTermDeriv_nonpos_of_le_zero {u : ℝ} (hu : u ∈ Set.Icc (-1 / 4 : ℝ) 0) :
    rastriginTermDeriv u ≤ 0 := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · rw [rastriginTermDeriv_zero_val]
  · exact (rastriginTermDeriv_neg_of_neg hu hlt).le

private lemma rotRastOdd_unimodal (z₁ : ℝ) (hz₁ : |z₁| ≤ 3 / 64) {dzLo dzHi : ℝ}
    (hLoI : dzLo ∈ Set.Icc (-5 / 64 : ℝ) (9 / 64))
    (hHiI : dzHi ∈ Set.Icc (-5 / 64 : ℝ) (9 / 64))
    (hSignLo : rotRastDerivOdd z₁ dzLo < 0) (hSignHi : 0 < rotRastDerivOdd z₁ dzHi) :
    ∃ tstar ∈ Set.Ioo (69 / 64 + dzLo) (69 / 64 + dzHi),
      (∀ t ∈ Set.Icc (1 : ℝ) (39 / 32),
        (t - tstar) ^ 2 ≤ rotRastPair (t - 69 / 64) z₁ - rotRastPair (tstar - 69 / 64) z₁ ∧
        rotRastPair (t - 69 / 64) z₁ - rotRastPair (tstar - 69 / 64) z₁ ≤ 200 * (t - tstar) ^ 2) ∧
      GoldenSection.IsStrictlyUnimodalOn
        (fun t ↦ -rotRastPair (t - 69 / 64) z₁) 1 (39 / 32) tstar := by
  have hzB := abs_le.mp hz₁
  have hMap0 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32),
      (3 / 5) * t + (-(3 / 5) * (69 / 64) - (4 / 5) * z₁) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
    fun t ht ↦ ⟨by linarith [ht.1, hzB.2], by linarith [ht.2, hzB.1]⟩
  have hMap1 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32),
      (4 / 5) * t + (-(4 / 5) * (69 / 64) + (3 / 5) * z₁) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
    fun t ht ↦ ⟨by linarith [ht.1, hzB.1], by linarith [ht.2, hzB.2]⟩
  have hEq : ∀ t, rotRastPair (t - 69 / 64) z₁ =
      rastriginTerm ((3 / 5) * t + (-(3 / 5) * (69 / 64) - (4 / 5) * z₁)) +
        rastriginTerm ((4 / 5) * t + (-(4 / 5) * (69 / 64) + (3 / 5) * z₁)) := fun t ↦ by
    rw [rotRastPair_eq]; ring_nf
  let φ' : ℝ → ℝ := fun t ↦ rotRastDerivOdd z₁ (t - 69 / 64)
  have hφ' : ∀ t, φ' t =
      (3 / 5) * rastriginTermDeriv ((3 / 5) * t + (-(3 / 5) * (69 / 64) - (4 / 5) * z₁)) +
        (4 / 5) * rastriginTermDeriv ((4 / 5) * t + (-(4 / 5) * (69 / 64) + (3 / 5) * z₁)) :=
    fun t ↦ by dsimp only [φ', rotRastDerivOdd]; ring_nf
  have hEndLo : φ' 1 < 0 := by
    rw [hφ']
    have h0 := rastriginTermDeriv_neg_of_neg
      (u := (3 / 5) * 1 + (-(3 / 5) * (69 / 64) - (4 / 5) * z₁))
      ⟨by linarith [hzB.2], by linarith [hzB.1]⟩ (by linarith [hzB.1])
    have h1 := rastriginTermDeriv_neg_of_neg
      (u := (4 / 5) * 1 + (-(4 / 5) * (69 / 64) + (3 / 5) * z₁))
      ⟨by linarith [hzB.1], by linarith [hzB.2]⟩ (by linarith [hzB.2])
    linarith
  have hEndHi : 0 < φ' (39 / 32) := by
    rw [hφ']
    have h0 := rastriginTermDeriv_pos_of_pos
      (u := (3 / 5) * (39 / 32) + (-(3 / 5) * (69 / 64) - (4 / 5) * z₁))
      ⟨by linarith [hzB.2], by linarith [hzB.1]⟩ (by linarith [hzB.2])
    have h1 := rastriginTermDeriv_pos_of_pos
      (u := (4 / 5) * (39 / 32) + (-(4 / 5) * (69 / 64) + (3 / 5) * z₁))
      ⟨by linarith [hzB.1], by linarith [hzB.2]⟩ (by linarith [hzB.1])
    linarith
  obtain ⟨tstar, htMem, htZero, hSand, hUni⟩ := rotRastLine_unimodal_sandwich
    (lo := 1) (hi := 39 / 32) (a₀ := 3 / 5) (b₀ := -(3 / 5) * (69 / 64) - (4 / 5) * z₁)
    (a₁ := 4 / 5) (b₁ := -(4 / 5) * (69 / 64) + (3 / 5) * z₁) (by norm_num) (by norm_num)
    hMap0 hMap1 φ' hφ' hEndLo hEndHi
  have hMono : MonotoneOn φ' (Set.Icc (1 : ℝ) (39 / 32)) := by
    intro s hs t ht hst
    rw [hφ' s, hφ' t]
    have hm0 := rastriginTermDeriv_mono (hMap0 s hs) (hMap0 t ht) (by linarith)
    have hm1 := rastriginTermDeriv_mono (hMap1 s hs) (hMap1 t ht) (by linarith)
    linarith
  have hLoBox : 69 / 64 + dzLo ∈ Set.Icc (1 : ℝ) (39 / 32) :=
    ⟨by linarith [hLoI.1], by linarith [hLoI.2]⟩
  have hHiBox : 69 / 64 + dzHi ∈ Set.Icc (1 : ℝ) (39 / 32) :=
    ⟨by linarith [hHiI.1], by linarith [hHiI.2]⟩
  have hLtLo : 69 / 64 + dzLo < tstar := by
    by_contra hle; push Not at hle
    have := hMono ⟨htMem.1.le, htMem.2.le⟩ hLoBox hle
    dsimp only [φ'] at this htZero; rw [show 69 / 64 + dzLo - 69 / 64 = dzLo by ring] at this
    rw [htZero] at this; linarith
  have hLtHi : tstar < 69 / 64 + dzHi := by
    by_contra hle; push Not at hle
    have := hMono hHiBox ⟨htMem.1.le, htMem.2.le⟩ hle
    dsimp only [φ'] at this htZero; rw [show 69 / 64 + dzHi - 69 / 64 = dzHi by ring] at this
    rw [htZero] at this; linarith
  refine ⟨tstar, ⟨hLtLo, hLtHi⟩, fun t ht ↦ ?_, ?_⟩
  · simpa only [← hEq t, ← hEq tstar] using hSand t ht
  · simpa only [← hEq] using hUni

private lemma rotRastEven_unimodal (z₀ : ℝ) (hz₀ : |z₀| ≤ 3 / 64) {dzLo dzHi : ℝ}
    (hLoI : dzLo ∈ Set.Icc (-1 / 16 : ℝ) (5 / 32))
    (hHiI : dzHi ∈ Set.Icc (-1 / 16 : ℝ) (5 / 32))
    (hSignLo : rotRastDerivEven z₀ dzLo < 0) (hSignHi : 0 < rotRastDerivEven z₀ dzHi) :
    ∃ tstar ∈ Set.Ioo (17 / 16 + dzLo) (17 / 16 + dzHi),
      (∀ t ∈ Set.Icc (1 : ℝ) (39 / 32),
        (t - tstar) ^ 2 ≤ rotRastPair z₀ (t - 17 / 16) - rotRastPair z₀ (tstar - 17 / 16) ∧
        rotRastPair z₀ (t - 17 / 16) - rotRastPair z₀ (tstar - 17 / 16) ≤ 200 * (t - tstar) ^ 2) ∧
      GoldenSection.IsStrictlyUnimodalOn
        (fun t ↦ -rotRastPair z₀ (t - 17 / 16)) 1 (39 / 32) tstar := by
  have hzB := abs_le.mp hz₀
  have hMap0 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32),
      -(4 / 5) * t + ((3 / 5) * z₀ + (4 / 5) * (17 / 16)) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
    fun t ht ↦ ⟨by linarith [ht.2, hzB.1], by linarith [ht.1, hzB.2]⟩
  have hMap1 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32),
      (3 / 5) * t + ((4 / 5) * z₀ - (3 / 5) * (17 / 16)) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
    fun t ht ↦ ⟨by linarith [ht.1, hzB.1], by linarith [ht.2, hzB.2]⟩
  have hEq : ∀ t, rotRastPair z₀ (t - 17 / 16) =
      rastriginTerm (-(4 / 5) * t + ((3 / 5) * z₀ + (4 / 5) * (17 / 16))) +
        rastriginTerm ((3 / 5) * t + ((4 / 5) * z₀ - (3 / 5) * (17 / 16))) := fun t ↦ by
    rw [rotRastPair_eq]; ring_nf
  let φ' : ℝ → ℝ := fun t ↦ rotRastDerivEven z₀ (t - 17 / 16)
  have hφ' : ∀ t, φ' t =
      -(4 / 5) * rastriginTermDeriv (-(4 / 5) * t + ((3 / 5) * z₀ + (4 / 5) * (17 / 16))) +
        (3 / 5) * rastriginTermDeriv ((3 / 5) * t + ((4 / 5) * z₀ - (3 / 5) * (17 / 16))) :=
    fun t ↦ by dsimp only [φ', rotRastDerivEven]; ring_nf
  have hEndLo : φ' 1 < 0 := by
    rw [hφ']
    have h0 := rastriginTermDeriv_pos_of_pos
      (u := -(4 / 5) * 1 + ((3 / 5) * z₀ + (4 / 5) * (17 / 16)))
      ⟨by linarith [hzB.1], by linarith [hzB.2]⟩ (by linarith [hzB.1])
    have h1 := rastriginTermDeriv_nonpos_of_le_zero
      (u := (3 / 5) * 1 + ((4 / 5) * z₀ - (3 / 5) * (17 / 16)))
      ⟨by linarith [hzB.1], by linarith [hzB.2]⟩
    linarith
  have hEndHi : 0 < φ' (39 / 32) := by
    rw [hφ']
    have h0 := rastriginTermDeriv_neg_of_neg
      (u := -(4 / 5) * (39 / 32) + ((3 / 5) * z₀ + (4 / 5) * (17 / 16)))
      ⟨by linarith [hzB.1], by linarith [hzB.2]⟩ (by linarith [hzB.2])
    have h1 := rastriginTermDeriv_pos_of_pos
      (u := (3 / 5) * (39 / 32) + ((4 / 5) * z₀ - (3 / 5) * (17 / 16)))
      ⟨by linarith [hzB.1], by linarith [hzB.2]⟩ (by linarith [hzB.1])
    linarith
  obtain ⟨tstar, htMem, htZero, hSand, hUni⟩ := rotRastLine_unimodal_sandwich
    (lo := 1) (hi := 39 / 32) (a₀ := -(4 / 5)) (b₀ := (3 / 5) * z₀ + (4 / 5) * (17 / 16))
    (a₁ := 3 / 5) (b₁ := (4 / 5) * z₀ - (3 / 5) * (17 / 16)) (by norm_num) (by norm_num)
    hMap0 hMap1 φ' hφ' hEndLo hEndHi
  have hMono : MonotoneOn φ' (Set.Icc (1 : ℝ) (39 / 32)) := by
    intro s hs t ht hst
    rw [hφ' s, hφ' t]
    have hm0 := rastriginTermDeriv_mono (hMap0 t ht) (hMap0 s hs) (by linarith)
    have hm1 := rastriginTermDeriv_mono (hMap1 s hs) (hMap1 t ht) (by linarith)
    linarith
  have hLoBox : 17 / 16 + dzLo ∈ Set.Icc (1 : ℝ) (39 / 32) :=
    ⟨by linarith [hLoI.1], by linarith [hLoI.2]⟩
  have hHiBox : 17 / 16 + dzHi ∈ Set.Icc (1 : ℝ) (39 / 32) :=
    ⟨by linarith [hHiI.1], by linarith [hHiI.2]⟩
  have hLtLo : 17 / 16 + dzLo < tstar := by
    by_contra hle; push Not at hle
    have := hMono ⟨htMem.1.le, htMem.2.le⟩ hLoBox hle
    dsimp only [φ'] at this htZero; rw [show 17 / 16 + dzLo - 17 / 16 = dzLo by ring] at this
    rw [htZero] at this; linarith
  have hLtHi : tstar < 17 / 16 + dzHi := by
    by_contra hle; push Not at hle
    have := hMono hHiBox ⟨htMem.1.le, htMem.2.le⟩ hle
    dsimp only [φ'] at this htZero; rw [show 17 / 16 + dzHi - 17 / 16 = dzHi by ring] at this
    rw [htZero] at this; linarith
  refine ⟨tstar, ⟨hLtLo, hLtHi⟩, fun t ht ↦ ?_, ?_⟩
  · simpa only [← hEq t, ← hEq tstar] using hSand t ht
  · simpa only [← hEq] using hUni

private lemma rDeriv_hi_nonneg {u b c : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 5) (hu : u ≤ b)
    (ha : -1 / 5 ≤ u)
    (hNum : 2 * b + 20 * (31416 / 10000) * ((2 * (31416 / 10000) * b) -
      (2 * (31416 / 10000) * b) ^ 3 / 6 + (2 * (31416 / 10000) * b) ^ 5 / 120) ≤ c) :
    rastriginTermDeriv u ≤ c := by
  have hB := (rastriginTermDeriv_bounds_of_mem_Icc (u := u) (a := u) (b := b) ha hb
    ⟨le_rfl, hu⟩).2.2.1 hb0
  linarith

private lemma rDeriv_hi_nonpos {u b c : ℝ} (ha : -1 / 5 ≤ u) (hb : b ≤ 0) (hu : u ≤ b)
    (hNum : 2 * b - 20 * (31415 / 10000) * ((2 * (31415 / 10000) * (-b)) -
      (2 * (31415 / 10000) * (-b)) ^ 3 / 6) ≤ c) :
    rastriginTermDeriv u ≤ c := by
  have hB := (rastriginTermDeriv_bounds_of_mem_Icc (u := u) (a := u) (b := b) ha (by linarith)
    ⟨le_rfl, hu⟩).2.2.2 hb
  linarith

private lemma rDeriv_lo_nonneg {u a c : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ u) (hb : u ≤ 1 / 5)
    (hNum : c ≤ 2 * a + 20 * (31415 / 10000) * ((2 * (31415 / 10000) * a) -
      (2 * (31415 / 10000) * a) ^ 3 / 6)) :
    c ≤ rastriginTermDeriv u := by
  have hB := (rastriginTermDeriv_bounds_of_mem_Icc (u := u) (a := a) (b := u) (by linarith) hb
    ⟨ha, le_rfl⟩).1 ha0
  linarith

private lemma rDeriv_lo_nonpos {u a c : ℝ} (ha : -1 / 5 ≤ a) (ha0 : a ≤ 0) (hb : u ≤ 1 / 5)
    (hau : a ≤ u)
    (hNum : c ≤ 2 * a - 20 * (31416 / 10000) * ((2 * (31416 / 10000) * (-a)) -
      (2 * (31416 / 10000) * (-a)) ^ 3 / 6 + (2 * (31416 / 10000) * (-a)) ^ 5 / 120)) :
    c ≤ rastriginTermDeriv u := by
  have hB := (rastriginTermDeriv_bounds_of_mem_Icc (u := u) (a := a) (b := u) ha hb
    ⟨hau, le_rfl⟩).2.1 ha0
  linarith

private lemma rotRast_tstar_signs :
    (rotRastDerivOdd (3 / 64) (-1 / 5000) < 0 ∧ 0 < rotRastDerivOdd (3 / 64) (1 / 5000)) ∧
    (rotRastDerivEven (1 / 32) (-1 / 5000) < 0 ∧ 0 < rotRastDerivEven (1 / 32) (1 / 5000)) ∧
    (∀ z, |z| ≤ 1 / 4000 →
      rotRastDerivOdd z (-1 / 2500) < 0 ∧ 0 < rotRastDerivOdd z (1 / 2500) ∧
      rotRastDerivEven z (-1 / 2500) < 0 ∧ 0 < rotRastDerivEven z (1 / 2500)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · have h0 := rDeriv_hi_nonpos (u := 3 / 5 * (-1 / 5000) - 4 / 5 * (3 / 64))
      (b := -1881 / 50000) (c := -14787 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := rDeriv_hi_nonneg (u := 4 / 5 * (-1 / 5000) + 3 / 5 * (3 / 64))
      (b := 5593 / 200000) (c := 276 / 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [rotRastDerivOdd]; norm_num at h0 h1 ⊢; linarith
  · have h0 := rDeriv_lo_nonpos (u := 3 / 5 * (1 / 5000) - 4 / 5 * (3 / 64))
      (a := -1869 / 50000) (c := -14697 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := rDeriv_lo_nonneg (u := 4 / 5 * (1 / 5000) + 3 / 5 * (3 / 64))
      (a := 5657 / 200000) (c := 11163 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [rotRastDerivOdd]; norm_num at h0 h1 ⊢; linarith
  · have h0 := rDeriv_lo_nonneg (u := 3 / 5 * (1 / 32) - 4 / 5 * (-1 / 5000))
      (a := 1891 / 100000) (c := 1497 / 200)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := rDeriv_hi_nonneg (u := 4 / 5 * (1 / 32) + 3 / 5 * (-1 / 5000))
      (b := 311 / 12500) (c := 9833 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [rotRastDerivEven]; norm_num at h0 h1 ⊢; linarith
  · have h0 := rDeriv_hi_nonneg (u := 3 / 5 * (1 / 32) - 4 / 5 * (1 / 5000))
      (b := 1859 / 100000) (c := 184 / 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := rDeriv_lo_nonneg (u := 4 / 5 * (1 / 32) + 3 / 5 * (1 / 5000))
      (a := 157 / 6250) (c := 397 / 40)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    dsimp [rotRastDerivEven]; norm_num at h0 h1 ⊢; linarith
  · have hzB := abs_le.mp hz
    have ho0l := rDeriv_hi_nonpos (u := 3 / 5 * (-1 / 2500) - 4 / 5 * z) (b := -1 / 25000)
      (c := -1 / 100) (by linarith [hzB.2]) (by norm_num) (by linarith [hzB.1]) (by norm_num)
    have ho1l := rDeriv_hi_nonpos (u := 4 / 5 * (-1 / 2500) + 3 / 5 * z) (b := -17 / 100000)
      (c := -6 / 100) (by linarith [hzB.1]) (by norm_num) (by linarith [hzB.2]) (by norm_num)
    have ho0h := rDeriv_lo_nonneg (u := 3 / 5 * (1 / 2500) - 4 / 5 * z) (a := 1 / 25000)
      (c := 1 / 100) (by norm_num) (by linarith [hzB.2]) (by linarith [hzB.1]) (by norm_num)
    have ho1h := rDeriv_lo_nonneg (u := 4 / 5 * (1 / 2500) + 3 / 5 * z) (a := 17 / 100000)
      (c := 6 / 100) (by norm_num) (by linarith [hzB.1]) (by linarith [hzB.2]) (by norm_num)
    have he0l := rDeriv_lo_nonneg (u := 3 / 5 * z - 4 / 5 * (-1 / 2500)) (a := 17 / 100000)
      (c := 6 / 100) (by norm_num) (by linarith [hzB.1]) (by linarith [hzB.2]) (by norm_num)
    have he1l := rDeriv_hi_nonpos (u := 4 / 5 * z + 3 / 5 * (-1 / 2500)) (b := -1 / 25000)
      (c := -1 / 100) (by linarith [hzB.1]) (by norm_num) (by linarith [hzB.2]) (by norm_num)
    have he0h := rDeriv_hi_nonpos (u := 3 / 5 * z - 4 / 5 * (1 / 2500)) (b := -17 / 100000)
      (c := -6 / 100) (by linarith [hzB.1]) (by norm_num) (by linarith [hzB.2]) (by norm_num)
    have he1h := rDeriv_lo_nonneg (u := 4 / 5 * z + 3 / 5 * (1 / 2500)) (a := 1 / 25000)
      (c := 1 / 100) (by norm_num) (by linarith [hzB.1]) (by linarith [hzB.2]) (by norm_num)
    dsimp [rotRastDerivOdd, rotRastDerivEven]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma rotRast_ub_probe_signs :
    (∀ {t₀ : ℝ}, |t₀ - 69 / 64| ≤ 1 / 2000 →
      rotRastPair (t₀ - 1 / 500 - 69 / 64) (5 / 32) - rotRastPair (t₀ - 69 / 64) (5 / 32) < 0 ∧
      0 < rotRastPair (t₀ + 1 / 500 - 69 / 64) (5 / 32) - rotRastPair (t₀ - 69 / 64) (5 / 32)) ∧
    (∀ {t₁ : ℝ}, |t₁ - 17 / 16| ≤ 1 / 2000 →
      0 < rotRastPair (9 / 64) (t₁ - 1 / 500 - 17 / 16) - rotRastPair (9 / 64) (t₁ - 17 / 16) ∧
      rotRastPair (9 / 64) (t₁ + 1 / 500 - 17 / 16) - rotRastPair (9 / 64) (t₁ - 17 / 16) < 0) := by
  have hMono : StrictMonoOn (fun t ↦ rotRastPair (t - 69 / 64) (5 / 32))
      (Set.Icc (69 / 64 - 1 / 400 : ℝ) (69 / 64 + 1 / 400)) := by
    have hEq : (fun t : ℝ ↦ rotRastPair (t - 69 / 64) (5 / 32)) = fun t ↦
        rastriginTerm ((3 / 5) * t + (-(3 / 5) * (69 / 64) - 1 / 8)) +
          rastriginTerm ((4 / 5) * t + (-(4 / 5) * (69 / 64) + 3 / 32)) := by
      ext t; rw [rotRastPair_eq]; ring_nf
    rw [hEq]
    refine rotRastLine_strictMonoOn fun t ht ↦ ?_
    have hz : t - 69 / 64 ∈ Set.Icc (-1 / 400 : ℝ) (1 / 400) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h0 := rDeriv_lo_nonpos (u := (3 / 5) * t + (-(3 / 5) * (69 / 64) - 1 / 8))
      (a := -253 / 2000) (c := -22551 / 500) (by norm_num) (by norm_num) (by linarith [hz.2])
      (by linarith [hz.1]) (by norm_num)
    have h1 := rDeriv_lo_nonneg (u := (4 / 5) * t + (-(4 / 5) * (69 / 64) + 3 / 32))
      (a := 367 / 4000) (c := 8599 / 250) (by norm_num) (by linarith [hz.1]) (by linarith [hz.2])
      (by norm_num)
    linarith
  have hAnti : StrictAntiOn (fun t ↦ rotRastPair (9 / 64) (t - 17 / 16))
      (Set.Icc (17 / 16 - 1 / 400 : ℝ) (17 / 16 + 1 / 400)) := by
    have hEq : (fun t : ℝ ↦ rotRastPair (9 / 64) (t - 17 / 16)) = fun t ↦
        rastriginTerm (-(4 / 5) * t + (27 / 320 + (4 / 5) * (17 / 16))) +
          rastriginTerm ((3 / 5) * t + (9 / 80 - (3 / 5) * (17 / 16))) := by
      ext t; rw [rotRastPair_eq]; ring_nf
    rw [hEq]
    refine rotRastLine_strictAntiOn fun t ht ↦ ?_
    have hz : t - 17 / 16 ∈ Set.Icc (-1 / 400 : ℝ) (1 / 400) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hu0 : -(4 / 5) * t + (27 / 320 + (4 / 5) * (17 / 16)) = 27 / 320 - 4 / 5 * (t - 17 / 16) :=
      by ring
    have hu1 : (3 / 5) * t + (9 / 80 - (3 / 5) * (17 / 16)) = 9 / 80 + 3 / 5 * (t - 17 / 16) := by
      ring
    have hm0 : rastriginTermDeriv (659 / 8000) ≤
        rastriginTermDeriv (-(4 / 5) * t + (27 / 320 + (4 / 5) * (17 / 16))) := by
      rw [hu0]
      exact rastriginTermDeriv_mono ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hz.2], by linarith [hz.1]⟩ (by linarith [hz.2])
    have hm1 : rastriginTermDeriv ((3 / 5) * t + (9 / 80 - (3 / 5) * (17 / 16))) ≤
        rastriginTermDeriv (57 / 500) := by
      rw [hu1]
      exact rastriginTermDeriv_mono ⟨by linarith [hz.1], by linarith [hz.2]⟩
        ⟨by norm_num, by norm_num⟩ (by linarith [hz.2])
    have hb0 := rDeriv_lo_nonneg (u := 659 / 8000) (a := 659 / 8000) (c := 31231 / 1000)
      (by norm_num) le_rfl (by norm_num) (by norm_num)
    have hb1 := rDeriv_hi_nonneg (u := 57 / 500) (b := 57 / 500) (c := 10371 / 250)
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    linarith
  refine ⟨fun {t₀} ht₀ ↦ ?_, fun {t₁} ht₁ ↦ ?_⟩
  · have hB := abs_le.mp ht₀
    have hL := hMono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by norm_num : t₀ - 1 / 500 < t₀)
    have hR := hMono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by norm_num : t₀ < t₀ + 1 / 500)
    exact ⟨sub_neg.mpr hL, sub_pos.mpr hR⟩
  · have hB := abs_le.mp ht₁
    have hL := hAnti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by norm_num : t₁ - 1 / 500 < t₁)
    have hR := hAnti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by norm_num : t₁ < t₁ + 1 / 500)
    exact ⟨sub_pos.mpr hL, sub_neg.mpr hR⟩

private lemma rotRast_unimodal_probe_pos {φ : ℝ → ℝ} {tstar x : ℝ}
    (hx : |x - tstar| ≤ 1 / 20000)
    (hSandL : (x - 1 / 500 - tstar) ^ 2 ≤ φ (x - 1 / 500) - φ tstar)
    (hSandR : (x + 1 / 500 - tstar) ^ 2 ≤ φ (x + 1 / 500) - φ tstar)
    (hSandX : φ x - φ tstar ≤ 200 * (x - tstar) ^ 2) :
    0 < φ (x - 1 / 500) - φ x ∧ 0 < φ (x + 1 / 500) - φ x := by
  have hB := abs_le.mp hx
  have h1 : (39 / 20000 : ℝ) ^ 2 ≤ (x - 1 / 500 - tstar) ^ 2 := by nlinarith
  have h2 : (39 / 20000 : ℝ) ^ 2 ≤ (x + 1 / 500 - tstar) ^ 2 := by nlinarith
  have h3 : (x - tstar) ^ 2 ≤ (1 / 20000 : ℝ) ^ 2 := by nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma rotRast_stage34_classify {f R_sep : (Fin 16 → ℝ) → ℝ} {H : ℝ → ℝ}
    {cArc : Fin 16 → Fin 16 → ℝ} {t13 t8 t3 t2 : ℝ}
    (hf : ∀ x, f x = R_sep x + H (q0RotSum x))
    (hR : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ R_sep)
    (hH : StrictMonoOn H (Set.Ici 0))
    (hm13 : cArc 13 2 = 71 / 64) (hm8 : cArc 8 3 = 71 / 64)
    (hS13 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32), (t - t13) ^ 2 ≤
      rotRastPair (t - 69 / 64) (3 / 64) - rotRastPair (t13 - 69 / 64) (3 / 64) ∧
      rotRastPair (t - 69 / 64) (3 / 64) - rotRastPair (t13 - 69 / 64) (3 / 64) ≤
      200 * (t - t13) ^ 2)
    (hS8 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32), (t - t8) ^ 2 ≤
      rotRastPair (1 / 32) (t - 17 / 16) - rotRastPair (1 / 32) (t8 - 17 / 16) ∧
      rotRastPair (1 / 32) (t - 17 / 16) - rotRastPair (1 / 32) (t8 - 17 / 16) ≤
      200 * (t - t8) ^ 2)
    (hS3 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32), (t - t3) ^ 2 ≤
      rotRastPair (t - 69 / 64) (cArc 3 8 - 17 / 16) -
        rotRastPair (t3 - 69 / 64) (cArc 3 8 - 17 / 16) ∧
      rotRastPair (t - 69 / 64) (cArc 3 8 - 17 / 16) -
        rotRastPair (t3 - 69 / 64) (cArc 3 8 - 17 / 16) ≤ 200 * (t - t3) ^ 2)
    (hS2 : ∀ t ∈ Set.Icc (1 : ℝ) (39 / 32), (t - t2) ^ 2 ≤
      rotRastPair (cArc 2 13 - 69 / 64) (t - 17 / 16) -
        rotRastPair (cArc 2 13 - 69 / 64) (t2 - 17 / 16) ∧
      rotRastPair (cArc 2 13 - 69 / 64) (t - 17 / 16) -
        rotRastPair (cArc 2 13 - 69 / 64) (t2 - 17 / 16) ≤ 200 * (t - t2) ^ 2)
    (hc13_t13 : |cArc 13 13 - t13| ≤ 1 / 20000) (hc13_shift : |cArc 13 13 - 69 / 64| ≤ 1 / 4000)
    (hc8_t8 : |cArc 8 8 - t8| ≤ 1 / 20000) (hc8_shift : |cArc 8 8 - 17 / 16| ≤ 1 / 4000)
    (hc3_t3 : |cArc 3 3 - t3| ≤ 1 / 20000) (hc3_shift : |cArc 3 3 - 69 / 64| ≤ 1 / 2000)
    (hc2_t2 : |cArc 2 2 - t2| ≤ 1 / 20000) (hc2_shift : |cArc 2 2 - 17 / 16| ≤ 1 / 2000)
    (W : Finset (Fin 16)) (i : Fin 16) (hi : i ∈ ({2, 3, 8, 13} : Finset (Fin 16))) (hiW : i ∉ W) :
    let mate : Fin 16 := if i = 3 then 8 else if i = 8 then 3 else if i = 13 then 2 else 13
    let base := coordSplice (W : Set (Fin 16)) (cArc i) bmsUb
    bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
      f (coordReplace base i (base i - 1 / 500)) - f base ≠ 0 ∧
      f (coordReplace base i (base i + 1 / 500)) - f base ≠ 0 ∧
      (mate ∈ W →
        ((f (coordReplace base i (base i - 1 / 500)) - f base < 0 ∧
          0 < f (coordReplace base i (base i + 1 / 500)) - f base) ∨
        (0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
          f (coordReplace base i (base i + 1 / 500)) - f base < 0))) ∧
      (mate ∉ W →
        0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
        0 < f (coordReplace base i (base i + 1 / 500)) - f base) := by
  intro mate base
  obtain ⟨hUbOdd, hUbEven⟩ := rotRast_ub_probe_signs
  have hfn : ∀ x, f x = R_sep x + H (rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16) +
      rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)) := fun x ↦ by rw [hf x, q0RotSum_def]
  have hiCases : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 13 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  have hIn : bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i := by
    rw [bmsLb_apply, bmsUb_apply]
    rcases hiCases with rfl | rfl | rfl | rfl
    · have h := abs_le.mp hc2_shift; exact ⟨by linarith, by linarith⟩
    · have h := abs_le.mp hc3_shift; exact ⟨by linarith, by linarith⟩
    · have h := abs_le.mp hc8_shift; exact ⟨by linarith, by linarith⟩
    · have h := abs_le.mp hc13_shift; exact ⟨by linarith, by linarith⟩
  have hL_diff := q0_lift_diff rotRastPair_nonneg hfn hR hH hi base (base i - 1 / 500)
  have hR_diff := q0_lift_diff rotRastPair_nonneg hfn hR hH hi base (base i + 1 / 500)
  have hBaseI : base i = cArc i i := by simp [base, hiW]
  have hCasesSign : (mate ∈ W →
      (f (coordReplace base i (base i - 1 / 500)) - f base < 0 ∧
        0 < f (coordReplace base i (base i + 1 / 500)) - f base) ∨
      (0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
        f (coordReplace base i (base i + 1 / 500)) - f base < 0)) ∧
      (mate ∉ W →
        0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
        0 < f (coordReplace base i (base i + 1 / 500)) - f base) := by
    rcases hiCases with rfl | rfl | rfl | rfl
    · refine ⟨fun hm ↦ Or.inr ?_, fun hm ↦ ?_⟩
      · have hm' : 13 ∈ W := by simpa [mate] using hm
        have hs := hUbEven (t₁ := base 2) (hBaseI ▸ hc2_shift)
        have hM : base 13 - 69 / 64 = 9 / 64 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        have hL' : 0 < rotRastPair (base 13 - 69 / 64) (base 2 - 1 / 500 - 17 / 16) -
            rotRastPair (base 13 - 69 / 64) (base 2 - 17 / 16) := by
          rw [hM]; exact hs.1
        have hR' : rotRastPair (base 13 - 69 / 64) (base 2 + 1 / 500 - 17 / 16) -
            rotRastPair (base 13 - 69 / 64) (base 2 - 17 / 16) < 0 := by
          rw [hM]; exact hs.2
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hL'),
          hR_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hR')⟩
      · have hm' : 13 ∉ W := by simpa [mate] using hm
        have hMateOut : base 13 = cArc 2 13 := by
          dsimp only [base]; rw [coordSplice_of_notMem _ _ hm']
        have hs := rotRast_unimodal_probe_pos
          (φ := fun t ↦ rotRastPair (cArc 2 13 - 69 / 64) (t - 17 / 16)) (hBaseI ▸ hc2_t2)
          (hS2 (base 2 - 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 2],
            by linarith [hIn.2, hBaseI, bmsUb_apply 2]⟩).1
          (hS2 (base 2 + 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 2],
            by linarith [hIn.2, hBaseI, bmsUb_apply 2]⟩).1
          (hS2 (base 2) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 2],
            by linarith [hIn.2, hBaseI, bmsUb_apply 2]⟩).2
        rw [← hMateOut] at hs
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
    · refine ⟨fun hm ↦ Or.inl ?_, fun hm ↦ ?_⟩
      · have hm' : 8 ∈ W := by simpa [mate] using hm
        have hs := hUbOdd (t₀ := base 3) (hBaseI ▸ hc3_shift)
        have hM : base 8 - 17 / 16 = 5 / 32 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        have hL' : rotRastPair (base 3 - 1 / 500 - 69 / 64) (base 8 - 17 / 16) -
            rotRastPair (base 3 - 69 / 64) (base 8 - 17 / 16) < 0 := by
          rw [hM]; exact hs.1
        have hR' : 0 < rotRastPair (base 3 + 1 / 500 - 69 / 64) (base 8 - 17 / 16) -
            rotRastPair (base 3 - 69 / 64) (base 8 - 17 / 16) := by
          rw [hM]; exact hs.2
        exact ⟨hL_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hL'),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hR')⟩
      · have hm' : 8 ∉ W := by simpa [mate] using hm
        have hMateOut : base 8 = cArc 3 8 := by
          dsimp only [base]; rw [coordSplice_of_notMem _ _ hm']
        have hs := rotRast_unimodal_probe_pos
          (φ := fun t ↦ rotRastPair (t - 69 / 64) (cArc 3 8 - 17 / 16)) (hBaseI ▸ hc3_t3)
          (hS3 (base 3 - 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 3],
            by linarith [hIn.2, hBaseI, bmsUb_apply 3]⟩).1
          (hS3 (base 3 + 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 3],
            by linarith [hIn.2, hBaseI, bmsUb_apply 3]⟩).1
          (hS3 (base 3) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 3],
            by linarith [hIn.2, hBaseI, bmsUb_apply 3]⟩).2
        rw [← hMateOut] at hs
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
    · refine ⟨fun hm ↦ Or.inr ?_, fun hm ↦ ?_⟩
      · have hm' : 3 ∈ W := by simpa [mate] using hm
        have hs := hUbEven (t₁ := base 8) (hBaseI ▸ hc8_shift.trans (by norm_num))
        have hM : base 3 - 69 / 64 = 9 / 64 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        have hL' : 0 < rotRastPair (base 3 - 69 / 64) (base 8 - 1 / 500 - 17 / 16) -
            rotRastPair (base 3 - 69 / 64) (base 8 - 17 / 16) := by
          rw [hM]; exact hs.1
        have hR' : rotRastPair (base 3 - 69 / 64) (base 8 + 1 / 500 - 17 / 16) -
            rotRastPair (base 3 - 69 / 64) (base 8 - 17 / 16) < 0 := by
          rw [hM]; exact hs.2
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hL'),
          hR_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hR')⟩
      · have hm' : 3 ∉ W := by simpa [mate] using hm
        have hMateOut : base 3 = cArc 8 3 := by
          dsimp only [base]; rw [coordSplice_of_notMem _ _ hm']
        have hs := rotRast_unimodal_probe_pos
          (φ := fun t ↦ rotRastPair (1 / 32) (t - 17 / 16)) (hBaseI ▸ hc8_t8)
          (hS8 (base 8 - 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 8],
            by linarith [hIn.2, hBaseI, bmsUb_apply 8]⟩).1
          (hS8 (base 8 + 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 8],
            by linarith [hIn.2, hBaseI, bmsUb_apply 8]⟩).1
          (hS8 (base 8) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 8],
            by linarith [hIn.2, hBaseI, bmsUb_apply 8]⟩).2
        rw [← show cArc 8 3 - 69 / 64 = 1 / 32 by rw [hm8]; norm_num, ← hMateOut] at hs
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
    · refine ⟨fun hm ↦ Or.inl ?_, fun hm ↦ ?_⟩
      · have hm' : 2 ∈ W := by simpa [mate] using hm
        have hs := hUbOdd (t₀ := base 13) (hBaseI ▸ hc13_shift.trans (by norm_num))
        have hM : base 2 - 17 / 16 = 5 / 32 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        have hL' : rotRastPair (base 13 - 1 / 500 - 69 / 64) (base 2 - 17 / 16) -
            rotRastPair (base 13 - 69 / 64) (base 2 - 17 / 16) < 0 := by
          rw [hM]; exact hs.1
        have hR' : 0 < rotRastPair (base 13 + 1 / 500 - 69 / 64) (base 2 - 17 / 16) -
            rotRastPair (base 13 - 69 / 64) (base 2 - 17 / 16) := by
          rw [hM]; exact hs.2
        exact ⟨hL_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hL'),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hR')⟩
      · have hm' : 2 ∉ W := by simpa [mate] using hm
        have hMateOut : base 2 = cArc 13 2 := by
          dsimp only [base]; rw [coordSplice_of_notMem _ _ hm']
        have hs := rotRast_unimodal_probe_pos
          (φ := fun t ↦ rotRastPair (t - 69 / 64) (3 / 64)) (hBaseI ▸ hc13_t13)
          (hS13 (base 13 - 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 13],
            by linarith [hIn.2, hBaseI, bmsUb_apply 13]⟩).1
          (hS13 (base 13 + 1 / 500) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 13],
            by linarith [hIn.2, hBaseI, bmsUb_apply 13]⟩).1
          (hS13 (base 13) ⟨by linarith [hIn.1, hBaseI, bmsLb_apply 13],
            by linarith [hIn.2, hBaseI, bmsUb_apply 13]⟩).2
        rw [← show cArc 13 2 - 17 / 16 = 3 / 64 by rw [hm13]; norm_num, ← hMateOut] at hs
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
  have hNe : f (coordReplace base i (base i - 1 / 500)) - f base ≠ 0 ∧
      f (coordReplace base i (base i + 1 / 500)) - f base ≠ 0 := by
    by_cases hm : mate ∈ W
    · rcases hCasesSign.1 hm with ⟨hl, hr⟩ | ⟨hl, hr⟩
      exacts [⟨hl.ne, hr.ne'⟩, ⟨hl.ne', hr.ne⟩]
    · obtain ⟨hl, hr⟩ := hCasesSign.2 hm
      exact ⟨hl.ne', hr.ne'⟩
  exact ⟨hIn.1, hIn.2, hNe.1, hNe.2, hCasesSign.1, hCasesSign.2⟩

/-- Stage 3–4 calibration for `Q0` rotated Rastrigin blocks `{3, 8}` and `{13, 2}` (`bmsF12` and
`bmsF14`): establishes `gsvdPred = false` and exact `rgdInteractsOn = nvgSetInteracts bmsAdj`
for any objective `f x = R_sep x + H (q0RotSum x)` with `StrictMonoOn H (Set.Ici 0)`. -/
theorem bmsQ0_rotRast_stage34 {f R_sep : (Fin 16 → ℝ) → ℝ} {H : ℝ → ℝ}
    (hf : ∀ x, f x = R_sep x + H (q0RotSum x))
    (hR : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ R_sep)
    (hH : StrictMonoOn H (Set.Ici 0))
    (hNotSep : ∀ k ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
      let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000)
        (csgGssMin f bmsLb bmsUb (1 / 10000))
      k ∉ st.s1 ∪ st.s2) :
    let st := csgBuildArchive f bmsLb bmsUb (1 / 10000) (1 / 10000)
      (csgGssMin f bmsLb bmsUb (1 / 10000))
    (∀ S : Finset (Fin 16), ({2, 3, 8, 13} : Finset (Fin 16)) ⊆ S →
      ∀ i ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
        gsvdPred f bmsLb bmsUb st.cArc (1 / 500) S i = false) ∧
    (∀ x ∈ ({2, 3, 8, 13} : Finset (Fin 16)),
      ∀ U ⊆ ({2, 3, 8, 13} : Finset (Fin 16)) \ {x},
        rgdInteractsOn f bmsLb bmsUb st.cArc (1 / 500) x U = nvgSetInteracts bmsAdj x U) := by
  intro st
  have hSpec := csgBuildArchive_cArc_spec f bmsLb bmsUb (1 / 10000) (1 / 10000)
    (csgGssMin f bmsLb bmsUb (1 / 10000)) (fun _ ↦ by rw [bmsLb_apply, bmsUb_apply]; norm_num)
    fun i cv _ ↦ csgGssMin_mem_Icc f (by rw [bmsLb_apply, bmsUb_apply]; norm_num) _ cv
  have hfn : ∀ x, f x = R_sep x +
      H (rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16) +
        rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)) := fun x ↦ by rw [hf x, q0RotSum_def]
  obtain ⟨⟨h13L, h13H⟩, ⟨h8L, h8H⟩, h32⟩ := rotRast_tstar_signs
  obtain ⟨cv13, _, hc13Eq, hc13Lt, _⟩ := hSpec.2.2.2 13 (hNotSep 13 (by decide))
  have hm13 : st.cArc 13 2 = 71 / 64 := by
    have h2 : cv13 2 = midpointContext bmsLb bmsUb 2 := hc13Lt 2 (by decide)
    simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at h2
    rw [hc13Eq, coordReplace_ne _ _ (by decide), h2]; norm_num
  obtain ⟨t13, ht13Ioo, hS13, hU13⟩ := rotRastOdd_unimodal (3 / 64) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h13L h13H
  have hc13_t13 : |st.cArc 13 13 - t13| ≤ 1 / 20000 := by
    have hUni13 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (13 : Fin 16).1 % 2 = 1 then
        rotRastPair (t - 69 / 64) (cv13 (if (13 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else rotRastPair (cv13 (if (13 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) t13 := by
      have hz : cv13 2 - 17 / 16 = 3 / 64 := by
        have := hc13Lt 2 (by decide)
        simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at this; linarith
      simpa [show ((13 : Fin 16).1 % 2 = 1) from rfl,
        show (if (13 : Fin 16) = 3 then (8 : Fin 16) else 2) = 2 by decide, hz] using hU13
    have hLift := csgGssMin_lift_unimodal rotRastPair_nonneg hfn hR hH
      (by decide : (13 : Fin 16) ∈ _) cv13 hUni13
    rwa [hc13Eq, coordReplace_same]
  have hc13_shift : |st.cArc 13 13 - 69 / 64| ≤ 1 / 4000 := by
    have htB := ht13Ioo; have haB := abs_le.mp hc13_t13
    exact abs_le.mpr ⟨by linarith [htB.1], by linarith [htB.2]⟩
  obtain ⟨cv8, _, hc8Eq, hc8Lt, _⟩ := hSpec.2.2.2 8 (hNotSep 8 (by decide))
  have hm8 : st.cArc 8 3 = 71 / 64 := by
    have h3 : cv8 3 = midpointContext bmsLb bmsUb 3 := hc8Lt 3 (by decide)
    simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at h3
    rw [hc8Eq, coordReplace_ne _ _ (by decide), h3]; norm_num
  obtain ⟨t8, ht8Ioo, hS8, hU8⟩ := rotRastEven_unimodal (1 / 32) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h8L h8H
  have hc8_t8 : |st.cArc 8 8 - t8| ≤ 1 / 20000 := by
    have hUni8 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (8 : Fin 16).1 % 2 = 1 then
        rotRastPair (t - 69 / 64) (cv8 (if (8 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else rotRastPair (cv8 (if (8 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) t8 := by
      have hz : cv8 3 - 69 / 64 = 1 / 32 := by
        have := hc8Lt 3 (by decide)
        simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at this; linarith
      simpa [show ¬((8 : Fin 16).1 % 2 = 1) by decide,
        show (if (8 : Fin 16) = 8 then (3 : Fin 16) else 13) = 3 by decide, hz] using hU8
    have hLift := csgGssMin_lift_unimodal rotRastPair_nonneg hfn hR hH
      (by decide : (8 : Fin 16) ∈ _) cv8 hUni8
    rwa [hc8Eq, coordReplace_same]
  have hc8_shift : |st.cArc 8 8 - 17 / 16| ≤ 1 / 4000 := by
    have htB := ht8Ioo; have haB := abs_le.mp hc8_t8
    exact abs_le.mpr ⟨by linarith [htB.1], by linarith [htB.2]⟩
  obtain ⟨cv3, _, hc3Eq, _, hc3Gt⟩ := hSpec.2.2.2 3 (hNotSep 3 (by decide))
  have hm3 : st.cArc 3 8 = st.cArc 8 8 := by
    have h8 : cv3 8 = st.cv 8 := hc3Gt 8 (by decide)
    rw [hSpec.2.2.1 8,
      ite_eq_right (show (8 : Fin 16) ∉ st.s1 ∪ st.s2 from hNotSep 8 (by decide))] at h8
    rw [hc3Eq, coordReplace_ne _ _ (by decide), h8]
  have hz8_le : |st.cArc 3 8 - 17 / 16| ≤ 1 / 4000 := hm3 ▸ hc8_shift
  have h3_s := h32 (st.cArc 3 8 - 17 / 16) hz8_le
  obtain ⟨t3, ht3Ioo, hS3, hU3⟩ := rotRastOdd_unimodal (st.cArc 3 8 - 17 / 16)
    (hz8_le.trans (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    h3_s.1 h3_s.2.1
  have hc3_t3 : |st.cArc 3 3 - t3| ≤ 1 / 20000 := by
    have hUni3 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (3 : Fin 16).1 % 2 = 1 then
        rotRastPair (t - 69 / 64) (cv3 (if (3 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else rotRastPair (cv3 (if (3 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) t3 := by
      have hz : cv3 8 = st.cArc 3 8 := by rw [hc3Eq, coordReplace_ne _ _ (by decide)]
      simpa [show ((3 : Fin 16).1 % 2 = 1) from rfl,
        show (if (3 : Fin 16) = 3 then (8 : Fin 16) else 2) = 8 by decide, hz] using hU3
    have hLift := csgGssMin_lift_unimodal rotRastPair_nonneg hfn hR hH
      (by decide : (3 : Fin 16) ∈ _) cv3 hUni3
    rwa [hc3Eq, coordReplace_same]
  have hc3_shift : |st.cArc 3 3 - 69 / 64| ≤ 1 / 2000 := by
    have haB := abs_le.mp hc3_t3
    exact abs_le.mpr ⟨by linarith [ht3Ioo.1], by linarith [ht3Ioo.2]⟩
  obtain ⟨cv2, _, hc2Eq, _, hc2Gt⟩ := hSpec.2.2.2 2 (hNotSep 2 (by decide))
  have hm2 : st.cArc 2 13 = st.cArc 13 13 := by
    have h13 : cv2 13 = st.cv 13 := hc2Gt 13 (by decide)
    rw [hSpec.2.2.1 13,
      ite_eq_right (show (13 : Fin 16) ∉ st.s1 ∪ st.s2 from hNotSep 13 (by decide))] at h13
    rw [hc2Eq, coordReplace_ne _ _ (by decide), h13]
  have hz13_le : |st.cArc 2 13 - 69 / 64| ≤ 1 / 4000 := hm2 ▸ hc13_shift
  have h2_s := h32 (st.cArc 2 13 - 69 / 64) hz13_le
  obtain ⟨t2, ht2Ioo, hS2, hU2⟩ := rotRastEven_unimodal (st.cArc 2 13 - 69 / 64)
    (hz13_le.trans (by norm_num)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    h2_s.2.2.1 h2_s.2.2.2
  have hc2_t2 : |st.cArc 2 2 - t2| ≤ 1 / 20000 := by
    have hUni2 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (2 : Fin 16).1 % 2 = 1 then
        rotRastPair (t - 69 / 64) (cv2 (if (2 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else rotRastPair (cv2 (if (2 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) t2 := by
      have hz : cv2 13 = st.cArc 2 13 := by rw [hc2Eq, coordReplace_ne _ _ (by decide)]
      simpa [show ¬((2 : Fin 16).1 % 2 = 1) by decide,
        show (if (2 : Fin 16) = 8 then (3 : Fin 16) else 13) = 13 by decide, hz] using hU2
    have hLift := csgGssMin_lift_unimodal rotRastPair_nonneg hfn hR hH
      (by decide : (2 : Fin 16) ∈ _) cv2 hUni2
    rwa [hc2Eq, coordReplace_same]
  have hc2_shift : |st.cArc 2 2 - 17 / 16| ≤ 1 / 2000 := by
    have haB := abs_le.mp hc2_t2
    exact abs_le.mpr ⟨by linarith [ht2Ioo.1], by linarith [ht2Ioo.2]⟩
  have hClassify := rotRast_stage34_classify hf hR hH hm13 hm8 hS13 hS8 hS3 hS2
    hc13_t13 hc13_shift hc8_t8 hc8_shift hc3_t3 hc3_shift hc2_t2 hc2_shift
  refine ⟨fun S hS i hi ↦ ?_, fun x hx U hU ↦ ?_⟩
  · have hC := hClassify (S.erase i) i hi (Finset.notMem_erase i S)
    dsimp only at hC
    rw [gsvdPred_eq_decide_of_inBounds hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1]
    have hMateIn : (if i = 3 then 8 else if i = 8 then 3 else if i = 13 then 2 else 13) ∈
        S.erase i := by
      have hiCases : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 13 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
      rcases hiCases with rfl | rfl | rfl | rfl <;> exact Finset.mem_erase.mpr
        ⟨by decide, hS (by decide)⟩
    rcases hC.2.2.2.2.1 hMateIn with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact decide_eq_false fun ⟨h1, _⟩ ↦ hl.not_gt h1
    · exact decide_eq_false fun ⟨_, h2⟩ ↦ hr.not_gt h2
  · have hxU : x ∉ U := fun h ↦ (Finset.mem_sdiff.mp (hU h)).2 (Finset.mem_singleton_self x)
    have hC := hClassify U x hx hxU
    dsimp only at hC
    rw [rgdInteractsOn_eq_decide_of_inBounds hxU hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1]
    have hxCases : x = 2 ∨ x = 3 ∨ x = 8 ∨ x = 13 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    by_cases hm : (if x = 3 then 8 else if x = 8 then 3 else if x = 13 then 2 else 13) ∈ U
    · have hInt : rgdMinShiftInteracts f st.cArc bmsUb (1 / 500) x U := by
        rw [rgdMinShiftInteracts_iff]; rcases hC.2.2.2.2.1 hm with ⟨hl, _⟩ | ⟨_, hr⟩
        exacts [Or.inl hl, Or.inr hr]
      have hNvg : nvgSetInteracts bmsAdj x U = true := nvgSetInteracts_eq_true_iff.mpr (by
        rcases hxCases with rfl | rfl | rfl | rfl
        · exact ⟨13, hm, by rw [bmsAdj_def]; decide⟩
        · exact ⟨8, hm, by rw [bmsAdj_def]; decide⟩
        · exact ⟨3, hm, by rw [bmsAdj_def]; decide⟩
        · exact ⟨2, hm, by rw [bmsAdj_def]; decide⟩)
      rw [hNvg, decide_eq_true (rgdMinShiftInteracts_iff.mp hInt)]
    · obtain ⟨hl, hr⟩ := hC.2.2.2.2.2 hm
      have hDec : decide (f (coordReplace (coordSplice (U : Set (Fin 16)) (st.cArc x) bmsUb) x
          (coordSplice (U : Set (Fin 16)) (st.cArc x) bmsUb x - 1 / 500)) -
          f (coordSplice (U : Set (Fin 16)) (st.cArc x) bmsUb) < 0 ∨
          f (coordReplace (coordSplice (U : Set (Fin 16)) (st.cArc x) bmsUb) x
          (coordSplice (U : Set (Fin 16)) (st.cArc x) bmsUb x + 1 / 500)) -
          f (coordSplice (U : Set (Fin 16)) (st.cArc x) bmsUb) < 0) = false :=
        decide_eq_false (not_or.mpr ⟨not_lt.mpr hl.le, not_lt.mpr hr.le⟩)
      have hNvg : nvgSetInteracts bmsAdj x U = false := by
        rw [Bool.eq_false_iff]; intro hT; rw [nvgSetInteracts_eq_true_iff] at hT
        rcases hT with ⟨u, huU, hAdj⟩
        exact hm (bmsAdj_q0_eq_mate hAdj hxCases ▸ huU)
      rw [hDec, hNvg]

end Q0RotRastStage34

end Papers.arxiv_2403_01192
