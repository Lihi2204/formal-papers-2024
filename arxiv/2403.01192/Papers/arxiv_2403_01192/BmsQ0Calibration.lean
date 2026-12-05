module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v1), https://arxiv.org/abs/2403.01192v1. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01192.BmsBoxCalibration

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared `Q0` Block Forms and Schwefel 1.2 Calibration (`arXiv:2403.01192v1`)

Analytical and variational calibration of the two 2-D `Q0` blocks `{3, 8}` and `{13, 2}` for
Schwefel 1.2 (`bmsF13`, `bmsF15Shifted`) over `bmsBox = [1, 39/32]¹⁶` with `(ε₁ = ε₂ = ε =
1/10000, δ = 1/500)`, plus shared `Q0` block representations and outer-monotone lifting lemmas:

1. **Shared `Q0` block forms and outer-monotone lifting**: defines `schw2`, `q0RotSum`,
   `q0RotSqrt`, `q0SchwSum`, `q0SchwLog`, proves exact block equivalence `q0RotSum_eq_sum` and
   `q0SchwSum_eq_sum`, and provides `csgGssMin_lift_unimodal` and `q0_lift_diff` for `H ∘ sum`.
2. **Schwefel 1.2 (`bmsQ0_schw_stage12`, `bmsQ0_schw_stage34`)**: exact rational evaluations and
   6-term exponential bounds prove `1/10000 < csgBeta1` and `1/10000 < msvdBeta2` on `q0SchwSum`
   and `q0SchwLog`, plus exact quadratic slice minimizers, `gsvdPred = false`, and
   `rgdInteractsOn = nvgSetInteracts bmsAdj`.

## Main declarations

- `Papers.arxiv_2403_01192.schw2`, `q0RotSum`, `q0RotSqrt`, `q0SchwSum`, `q0SchwLog`
- `Papers.arxiv_2403_01192.q0RotSum_eq_sum`, `q0SchwSum_eq_sum`, `rotRastPair_nonneg`
- `Papers.arxiv_2403_01192.msvd_log_ratio`, `log_div_gt_ten_thousandth`, `sqrt_rat`,
  `csgGssMin_lift_unimodal`, `q0_lift_diff`
- `Papers.arxiv_2403_01192.bmsQ0_schw_stage12`, `bmsQ0_schw_stage34`

## Source correspondence

Supports end-to-end `csgRun` recovery (`TAI_template.tex`, Algorithms 1–5, lines 502–781) on
BMS `f₁₂`–`f₁₅` (Table II `\label{tab BMS}`, lines 887–964).

## Formalization Notes

None (uses `bmsF15Shifted` per `BenchmarkSuite.lean`).
-/

public section

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Block Forms and Shared `Q0` Lifting Helpers -/

section Q0BlockForms

/-- Explicit 2-D Schwefel 1.2 form `z₀ ^ 2 + (z₀ + z₁) ^ 2`. -/
noncomputable def schw2 (z₀ z₁ : ℝ) : ℝ := z₀ ^ 2 + (z₀ + z₁) ^ 2

theorem schw2_def (z₀ z₁ : ℝ) : schw2 z₀ z₁ = z₀ ^ 2 + (z₀ + z₁) ^ 2 := by rfl

theorem schw2_nonneg (z₀ z₁ : ℝ) : 0 ≤ schw2 z₀ z₁ := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem basisSchwefel12_fin2 (z₀ z₁ : ℝ) : basisSchwefel12 ![z₀, z₁] = schw2 z₀ z₁ := by
  rw [basisSchwefel12_def, schw2_def, Fin.sum_univ_two]
  simp [Fin.sum_univ_succ]

theorem rotRastPair_nonneg (z₀ z₁ : ℝ) : 0 ≤ rotRastPair z₀ z₁ := by
  rw [rotRastPair_eq]
  exact add_nonneg (rastriginTerm_nonneg _) (rastriginTerm_nonneg _)

/-- Sum of the two 2-D rotated Rastrigin blocks `{3, 8}` and `{13, 2}` under `bmsPerm`/`bmsRot`.
-/
noncomputable def q0RotSum (x : Fin 16 → ℝ) : ℝ :=
  rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16) + rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16)

theorem q0RotSum_def (x : Fin 16 → ℝ) :
    q0RotSum x =
      rotRastPair (x 3 - 69 / 64) (x 8 - 17 / 16) +
        rotRastPair (x 13 - 69 / 64) (x 2 - 17 / 16) := by rfl

theorem q0RotSum_nonneg (x : Fin 16 → ℝ) : 0 ≤ q0RotSum x :=
  add_nonneg (rotRastPair_nonneg _ _) (rotRastPair_nonneg _ _)

/-- Square-root composition of `q0RotSum` (matching `bmsF14`). -/
noncomputable def q0RotSqrt (x : Fin 16 → ℝ) : ℝ := Real.sqrt (q0RotSum x)

theorem q0RotSqrt_def (x : Fin 16 → ℝ) : q0RotSqrt x = Real.sqrt (q0RotSum x) := by rfl

/-- Sum of the two 2-D Schwefel 1.2 blocks `{3, 8}` and `{13, 2}` under `bmsPerm`. -/
noncomputable def q0SchwSum (x : Fin 16 → ℝ) : ℝ :=
  schw2 (x 3 - 69 / 64) (x 8 - 17 / 16) + schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)

theorem q0SchwSum_def (x : Fin 16 → ℝ) :
    q0SchwSum x =
      schw2 (x 3 - 69 / 64) (x 8 - 17 / 16) + schw2 (x 13 - 69 / 64) (x 2 - 17 / 16) := by rfl

theorem q0SchwSum_nonneg (x : Fin 16 → ℝ) : 0 ≤ q0SchwSum x :=
  add_nonneg (schw2_nonneg _ _) (schw2_nonneg _ _)

/-- Shifted logarithmic composition `log (1 + q0SchwSum x)` (matching `bmsF15Shifted`). -/
noncomputable def q0SchwLog (x : Fin 16 → ℝ) : ℝ := Real.log (1 + q0SchwSum x)

theorem q0SchwLog_def (x : Fin 16 → ℝ) : q0SchwLog x = Real.log (1 + q0SchwSum x) := by rfl

private lemma q0_slice0_eq (x : Fin 16 → ℝ) :
    vecSlice (shiftedPermVec bmsPerm bmsShift x) ((0 : Fin 2).1 * 2) 2
      (bmsBlock_le_D (D := 16) (m := 2) 0) = ![x 3 - 69 / 64, x 8 - 17 / 16] := by
  ext j; fin_cases j <;> simp [vecSlice_apply, shiftedPermVec_apply, bmsPerm_apply, bmsShift_apply]

private lemma q0_slice1_eq (x : Fin 16 → ℝ) :
    vecSlice (shiftedPermVec bmsPerm bmsShift x) ((1 : Fin 2).1 * 2) 2
      (bmsBlock_le_D (D := 16) (m := 2) 1) = ![x 13 - 69 / 64, x 2 - 17 / 16] := by
  ext j; fin_cases j <;> simp [vecSlice_apply, shiftedPermVec_apply, bmsPerm_apply, bmsShift_apply]

private lemma basisRotRastrigin_givens_eq_rotRastPair (z₀ z₁ : ℝ) :
    basisRotRastrigin (givensRot (0 : Fin 2) 1) ![z₀, z₁] = rotRastPair z₀ z₁ := by
  have hm0 : (givensRot (0 : Fin 2) 1).mulVec ![z₀, z₁] 0 = (3 / 5) * z₀ - (4 / 5) * z₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, givensRot_apply]; ring
  have hm1 : (givensRot (0 : Fin 2) 1).mulVec ![z₀, z₁] 1 = (4 / 5) * z₀ + (3 / 5) * z₁ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, givensRot_apply]
  rw [rotRastPair_eq, basisRotRastrigin_def, basisRastrigin_def, Fin.sum_univ_two, hm0, hm1]

/-- Equivalence between `q0RotSum` and the BMS `Q0` rotated-Rastrigin block sum. -/
theorem q0RotSum_eq_sum (x : Fin 16 → ℝ) :
    ∑ k : Fin ((16 / 4) / 2), basisRotRastrigin (bmsRot k)
      (vecSlice (shiftedPermVec bmsPerm bmsShift x) (k.1 * 2) 2 (bmsBlock_le_D k)) =
      q0RotSum x := by
  change (∑ k : Fin 2, basisRotRastrigin (bmsRot k)
      (vecSlice (shiftedPermVec bmsPerm bmsShift x) (k.1 * 2) 2
        (bmsBlock_le_D (D := 16) (m := 2) k))) = q0RotSum x
  rw [Fin.sum_univ_two, q0RotSum_def, bmsRot_apply, bmsRot_apply, q0_slice0_eq, q0_slice1_eq,
    basisRotRastrigin_givens_eq_rotRastPair, basisRotRastrigin_givens_eq_rotRastPair]

/-- Equivalence between `q0SchwSum` and the BMS `Q0` Schwefel 1.2 block sum. -/
theorem q0SchwSum_eq_sum (x : Fin 16 → ℝ) :
    ∑ k : Fin ((16 / 4) / 2), basisSchwefel12
      (vecSlice (shiftedPermVec bmsPerm bmsShift x) (k.1 * 2) 2 (bmsBlock_le_D k)) =
      q0SchwSum x := by
  change (∑ k : Fin 2, basisSchwefel12
      (vecSlice (shiftedPermVec bmsPerm bmsShift x) (k.1 * 2) 2
        (bmsBlock_le_D (D := 16) (m := 2) k))) = q0SchwSum x
  rw [Fin.sum_univ_two, q0SchwSum_def, q0_slice0_eq, q0_slice1_eq,
    basisSchwefel12_fin2, basisSchwefel12_fin2]

/-- Logarithmic cross-ratio gap exceeding `1 / 10000` for `msvdBeta2`. -/
theorem msvd_log_ratio {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : (10002 / 10000 : ℝ) < (|a| * |d|) / (|b| * |c|) ∨
      (10002 / 10000 : ℝ) < (|b| * |c|) / (|a| * |d|)) :
    (1 / 10000 : ℝ) < |(Real.log |a| - Real.log |b|) - (Real.log |c| - Real.log |d|)| := by
  have hP : 0 < |a| ∧ 0 < |b| ∧ 0 < |c| ∧ 0 < |d| :=
    ⟨abs_pos.mpr ha, abs_pos.mpr hb, abs_pos.mpr hc, abs_pos.mpr hd⟩
  have hEq : (Real.log |a| - Real.log |b|) - (Real.log |c| - Real.log |d|) =
      Real.log ((|a| * |d|) / (|b| * |c|)) := by
    rw [Real.log_div (mul_pos hP.1 hP.2.2.2).ne' (mul_pos hP.2.1 hP.2.2.1).ne',
      Real.log_mul hP.1.ne' hP.2.2.2.ne', Real.log_mul hP.2.1.ne' hP.2.2.1.ne']; ring
  rw [hEq]
  rcases h with h1 | h2
  · rw [abs_of_pos (Real.log_pos (lt_trans (by norm_num) h1)), ← Real.log_exp (1 / 10000 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_ten_thousandth_lt.trans h1)
  · have hInv : (|a| * |d|) / (|b| * |c|) = ((|b| * |c|) / (|a| * |d|))⁻¹ := by
      field_simp [hP.1.ne', hP.2.1.ne', hP.2.2.1.ne', hP.2.2.2.ne']
    have hNeg : Real.log ((|a| * |d|) / (|b| * |c|)) < 0 := by
      rw [hInv, Real.log_inv]; exact neg_neg_of_pos (Real.log_pos (lt_trans (by norm_num) h2))
    rw [abs_of_neg hNeg, hInv, Real.log_inv, neg_neg, ← Real.log_exp (1 / 10000 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) (exp_ten_thousandth_lt.trans h2)

/-- Logarithmic difference bound `1 / 10000 < |Real.log p - Real.log q|` from ratio `> 1.0002`.
-/
theorem log_div_gt_ten_thousandth {p q : ℝ} (hq : 0 < q) (hr : (10002 / 10000 : ℝ) < p / q) :
    (1 / 10000 : ℝ) < |Real.log p - Real.log q| := by
  have hp : 0 < p := by
    have hq1 : (10002 / 10000 : ℝ) * q < p := (lt_div_iff₀ hq).mp hr
    nlinarith
  rw [← Real.log_div hp.ne' hq.ne', abs_of_pos (Real.log_pos (lt_trans (by norm_num) hr)),
    ← Real.log_exp (1 / 10000 : ℝ)]
  exact Real.log_lt_log (Real.exp_pos _) (exp_ten_thousandth_lt.trans hr)

/-- Rational interval enclosure of `Real.sqrt r`. -/
theorem sqrt_rat {r a b : ℝ} (ha0 : 0 ≤ a) (ha : a ^ 2 < r) (hb0 : 0 < b) (hb : r < b ^ 2) :
    a < Real.sqrt r ∧ Real.sqrt r < b :=
  ⟨(Real.lt_sqrt ha0).mpr ha, (Real.sqrt_lt' hb0).mpr hb⟩

/-- Lifting single-block strict unimodality through `R_sep + H (pair ... + pair ...)` for
`csgGssMin` accuracy on `Q0`. -/
theorem csgGssMin_lift_unimodal {f R_sep : (Fin 16 → ℝ) → ℝ} {H : ℝ → ℝ}
    {pair : ℝ → ℝ → ℝ} (hPairNN : ∀ u v, 0 ≤ pair u v)
    (hf : ∀ x, f x = R_sep x +
      H (pair (x 3 - 69 / 64) (x 8 - 17 / 16) + pair (x 13 - 69 / 64) (x 2 - 17 / 16)))
    (hR : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ R_sep)
    (hH : StrictMonoOn H (Set.Ici 0)) {i : Fin 16} (hi : i ∈ ({2, 3, 8, 13} : Finset (Fin 16)))
    (cv : Fin 16 → ℝ) {tstar : ℝ}
    (hUni : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if i.1 % 2 = 1 then
      pair (t - 69 / 64) (cv (if i = 3 then 8 else 2) - 17 / 16)
      else pair (cv (if i = 8 then 3 else 13) - 69 / 64) (t - 17 / 16))) 1 (39 / 32) tstar) :
    |csgGssMin f bmsLb bmsUb (1 / 10000) i cv - tstar| ≤ 1 / 20000 := by
  have hR₀ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R_sep :=
    hR.mono fun j hj hji ↦ hj (by rw [Set.mem_singleton_iff] at hji; subst hji; exact hi)
  have hiCases : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 13 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  let C_other : ℝ := if i = 3 ∨ i = 8 then pair (cv 13 - 69 / 64) (cv 2 - 17 / 16)
    else pair (cv 3 - 69 / 64) (cv 8 - 17 / 16)
  have hC_nn : 0 ≤ C_other := by dsimp [C_other]; split_ifs <;> exact hPairNN _ _
  let φ : ℝ → ℝ := fun t ↦ if i.1 % 2 = 1 then
    pair (t - 69 / 64) (cv (if i = 3 then 8 else 2) - 17 / 16)
    else pair (cv (if i = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)
  have hφ_nn : ∀ t, 0 ≤ φ t := fun t ↦ by dsimp [φ]; split_ifs <;> exact hPairNN _ _
  have hSlice : ∀ t, f (coordReplace cv i t) = R_sep cv + H (C_other + φ t) := fun t ↦ by
    have hRc : R_sep (coordReplace cv i t) = R_sep cv :=
      dependsOnlyOn_iff.mp hR₀ fun j hj ↦ coordReplace_ne cv _ hj
    rw [hf, hRc]; congr 1; congr 1
    rcases hiCases with rfl | rfl | rfl | rfl <;>
      · dsimp only [C_other, φ]
        simp [coordReplace_same, coordReplace_ne, add_comm]
  have hUniF : GoldenSection.IsStrictlyUnimodalOn
      (-fun t ↦ f (coordReplace cv i t)) (bmsLb i) (bmsUb i) tstar := by
    rw [bmsLb_apply, bmsUb_apply]
    refine ⟨hUni.1, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [Pi.neg_apply, hSlice]; have hlt := hUni.2.1 hx hy hxy
      dsimp only [φ] at hlt ⊢
      have hHlt := hH (a := C_other + φ y) (b := C_other + φ x)
        (by dsimp [Set.Ici]; linarith [hC_nn, hφ_nn y])
        (by dsimp [Set.Ici]; linarith [hC_nn, hφ_nn x]) (by linarith)
      linarith
    · simp only [Pi.neg_apply, hSlice]; have hlt := hUni.2.2 hx hy hxy
      dsimp only [φ] at hlt ⊢
      have hHlt := hH (a := C_other + φ x) (b := C_other + φ y)
        (by dsimp [Set.Ici]; linarith [hC_nn, hφ_nn x])
        (by dsimp [Set.Ici]; linarith [hC_nn, hφ_nn y]) (by linarith)
      linarith
  have hB := abs_csgGssMin_sub_le_half (ε := 1 / 10000) (i := i)
    (by rw [bmsLb_apply, bmsUb_apply]; norm_num) (by norm_num) hUniF
  linarith

/-- Lifting finite-difference signs and non-vanishing across `R_sep + H (pair ... + pair ...)`. -/
theorem q0_lift_diff {f R_sep : (Fin 16 → ℝ) → ℝ} {H : ℝ → ℝ}
    {pair : ℝ → ℝ → ℝ} (hPairNN : ∀ u v, 0 ≤ pair u v)
    (hf : ∀ x, f x = R_sep x +
      H (pair (x 3 - 69 / 64) (x 8 - 17 / 16) + pair (x 13 - 69 / 64) (x 2 - 17 / 16)))
    (hR : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ R_sep)
    (hH : StrictMonoOn H (Set.Ici 0)) {i : Fin 16} (hi : i ∈ ({2, 3, 8, 13} : Finset (Fin 16)))
    (base : Fin 16 → ℝ) (t : ℝ) :
    let act : (Fin 16 → ℝ) → ℝ := fun x ↦
      if i = 3 ∨ i = 8 then pair (x 3 - 69 / 64) (x 8 - 17 / 16)
      else pair (x 13 - 69 / 64) (x 2 - 17 / 16)
    (f (coordReplace base i t) - f base ≠ 0 ↔ act (coordReplace base i t) - act base ≠ 0) ∧
    (f (coordReplace base i t) - f base > 0 ↔ act (coordReplace base i t) - act base > 0) ∧
    (f (coordReplace base i t) - f base < 0 ↔ act (coordReplace base i t) - act base < 0) := by
  intro act
  have hR₀ : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R_sep :=
    hR.mono fun j hj hji ↦ hj (by rw [Set.mem_singleton_iff] at hji; subst hji; exact hi)
  have hRc : R_sep (coordReplace base i t) = R_sep base :=
    dependsOnlyOn_iff.mp hR₀ fun j hj ↦ coordReplace_ne base _ hj
  have hiCases : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 13 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  let C_other : ℝ := if i = 3 ∨ i = 8 then pair (base 13 - 69 / 64) (base 2 - 17 / 16)
    else pair (base 3 - 69 / 64) (base 8 - 17 / 16)
  have hC_nn : 0 ≤ C_other := by dsimp [C_other]; split_ifs <;> exact hPairNN _ _
  have ha_nn : ∀ x, 0 ≤ act x := fun x ↦ by dsimp [act]; split_ifs <;> exact hPairNN _ _
  have hSum0 : pair (base 3 - 69 / 64) (base 8 - 17 / 16) +
      pair (base 13 - 69 / 64) (base 2 - 17 / 16) = C_other + act base := by
    rcases hiCases with rfl | rfl | rfl | rfl <;> · dsimp only [C_other, act]; simp [add_comm]
  have hSum1 : pair (coordReplace base i t 3 - 69 / 64) (coordReplace base i t 8 - 17 / 16) +
      pair (coordReplace base i t 13 - 69 / 64) (coordReplace base i t 2 - 17 / 16) =
      C_other + act (coordReplace base i t) := by
    rcases hiCases with rfl | rfl | rfl | rfl <;>
      · dsimp only [C_other, act]; simp [coordReplace_ne, add_comm]
  have hDiff : f (coordReplace base i t) - f base =
      H (C_other + act (coordReplace base i t)) - H (C_other + act base) := by
    rw [hf, hf, hRc, hSum1, hSum0]; ring
  rw [hDiff]
  have hMem1 : C_other + act (coordReplace base i t) ∈ Set.Ici 0 :=
    by dsimp [Set.Ici]; linarith [hC_nn, ha_nn (coordReplace base i t)]
  have hMem0 : C_other + act base ∈ Set.Ici 0 := by dsimp [Set.Ici]; linarith [hC_nn, ha_nn base]
  have hGt : H (C_other + act (coordReplace base i t)) - H (C_other + act base) > 0 ↔
      act (coordReplace base i t) - act base > 0 := by
    constructor
    · intro h
      by_contra hle; push Not at hle
      have hHle := hH.monotoneOn hMem1 hMem0 (by linarith)
      linarith
    · intro h; exact sub_pos.mpr (hH hMem0 hMem1 (by linarith))
  have hLt : H (C_other + act (coordReplace base i t)) - H (C_other + act base) < 0 ↔
      act (coordReplace base i t) - act base < 0 := by
    constructor
    · intro h
      by_contra hge; push Not at hge
      have hHge := hH.monotoneOn hMem0 hMem1 (by linarith)
      linarith
    · intro h; exact sub_neg.mpr (hH hMem1 hMem0 (by linarith))
  refine ⟨⟨fun hne h0 ↦ hne ?_, fun hne h0 ↦ hne ?_⟩, hGt, hLt⟩
  · have hEq : act (coordReplace base i t) = act base := sub_eq_zero.mp h0
    rw [hEq, sub_self]
  · rcases lt_trichotomy (act (coordReplace base i t) - act base) 0 with hl | he | hg
    · linarith [hLt.mpr hl]
    · exact he
    · linarith [hGt.mpr hg]

/-- Unique `Q0`-block neighbor lookup for `bmsAdj` on `{2, 3, 8, 13}`. -/
theorem bmsAdj_q0_eq_mate {x u : Fin 16} (h : bmsAdj x u = true)
    (hx : x = 2 ∨ x = 3 ∨ x = 8 ∨ x = 13) :
    u = if x = 3 then 8 else if x = 8 then 3 else if x = 13 then 2 else 13 := by
  rw [bmsAdj_def] at h
  rcases hx with rfl | rfl | rfl | rfl <;> revert h <;> fin_cases u <;> decide

end Q0BlockForms

/-! ### 2. `Q0` Schwefel 1.2 Stage 1–2 (`bmsQ0_schw_stage12`) -/

section Q0SchwStage12

private lemma schw_log_interval {r a b : ℝ} (hr : 0 < r) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h1 : 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 + a ^ 5 / 120 + |a| ^ 6 * (7 / 4320) < r)
    (h2 : r < 1 + b + b ^ 2 / 2 + b ^ 3 / 6 + b ^ 4 / 24 + b ^ 5 / 120 - |b| ^ 6 * (7 / 4320)) :
    a < Real.log r ∧ Real.log r < b := by
  have hSum (x : ℝ) : ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial, Nat.cast_one, div_one, pow_zero, pow_one]; ring
  exact ⟨lt_log_of_exp_sum_lt ha (by rw [hSum]; exact h1),
    log_lt_of_lt_exp_sum hr hb (by rw [hSum]; exact h2)⟩

private lemma schw_stage12_generic {p₀ q₀ i : Fin 16} (hpq : p₀ ≠ q₀) (hi : i = p₀ ∨ i = q₀)
    (R_other : (Fin 16 → ℝ) → ℝ) (hRdep : DependsOnlyOn ({i}ᶜ : Set (Fin 16)) R_other)
    (hC_lo : R_other bmsLb = 53 / 2048) (hC_hi : R_other bmsUb = 221 / 2048) :
    let block (x : Fin 16 → ℝ) := schw2 (x p₀ - 69 / 64) (x q₀ - 17 / 16)
    let fLog (x : Fin 16 → ℝ) := Real.log (1 + (block x + R_other x))
    ((1 / 10000 : ℝ) < csgBeta1 block bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 block bmsLb bmsUb i) ∧
    ((1 / 10000 : ℝ) < csgBeta1 fLog bmsLb bmsUb i ∧
      (1 / 10000 : ℝ) < msvdBeta2 fLog bmsLb bmsUb i) := by
  intro block fLog
  have hR_ul : R_other (csgProbeUL bmsLb bmsUb i) = R_other bmsLb :=
    dependsOnlyOn_iff.mp hRdep fun j hj ↦ by simp [csgProbeUL_apply, show j ≠ i from hj]
  have hR_lu : R_other (csgProbeLU bmsLb bmsUb i) = R_other bmsUb :=
    dependsOnlyOn_iff.mp hRdep fun j hj ↦ by simp [csgProbeLU_apply, show j ≠ i from hj]
  have hR_h : ∀ x t, R_other (coordReplace x i t) = R_other x := fun x t ↦
    dependsOnlyOn_iff.mp hRdep fun j hj ↦ coordReplace_ne x t hj
  have hB_ll : block bmsLb = 53 / 2048 := by
    dsimp [block]; rw [schw2_def, bmsLb_apply, bmsLb_apply]; norm_num
  have hB_uu : block bmsUb = 221 / 2048 := by
    dsimp [block]; rw [schw2_def, bmsUb_apply, bmsUb_apply]; norm_num
  cases hi with
  | inl hip =>
    subst hip
    have hB_ul : block (csgProbeUL bmsLb bmsUb i) = 53 / 2048 := by
      dsimp [block]
      rw [schw2_def, csgProbeUL_apply, ite_eq_left rfl,
        csgProbeUL_apply, ite_eq_right hpq.symm, bmsUb_apply, bmsLb_apply]
      norm_num
    have hB_lu : block (csgProbeLU bmsLb bmsUb i) = 25 / 2048 := by
      dsimp [block]
      rw [schw2_def, csgProbeLU_apply, ite_eq_left rfl,
        csgProbeLU_apply, ite_eq_right hpq.symm, bmsLb_apply, bmsUb_apply]
      norm_num
    have hB_llh : block (coordReplace bmsLb i (1 / 2)) = 1525 / 2048 := by
      dsimp [block]; rw [schw2_def, coordReplace_same, coordReplace_ne _ _ hpq.symm, bmsLb_apply]
      norm_num
    have hB_ulh : block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) = 1028 / 2048 := by
      dsimp [block]
      rw [schw2_def, coordReplace_same, coordReplace_ne _ _ hpq.symm, csgProbeUL_apply,
        ite_eq_right hpq.symm, bmsLb_apply]; norm_num
    have hB_luh : block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) = 1049 / 2048 := by
      dsimp [block]
      rw [schw2_def, coordReplace_same, coordReplace_ne _ _ hpq.symm, csgProbeLU_apply,
        ite_eq_right hpq.symm, bmsUb_apply]; norm_num
    have hB_uuh : block (coordReplace bmsUb i (39 / 64)) = 650 / 2048 := by
      dsimp [block]; rw [schw2_def, coordReplace_same, coordReplace_ne _ _ hpq.symm, bmsUb_apply]
      norm_num
    have hF13_b1 : (1 / 10000 : ℝ) < csgBeta1 block bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hB_ll, hB_ul, hB_lu, hB_uu]; norm_num
    have hF13_b2 : (1 / 10000 : ℝ) < msvdBeta2 block bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, prop1Extract_def, prop1Extract_def,
        prop1Extract_def, prop1Extract_def, bmsLb_apply, bmsUb_apply, csgProbeUL_apply,
        csgProbeLU_apply, ite_eq_left rfl, ite_eq_left rfl, bmsUb_apply,
        bmsLb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hB_ll, hB_llh, hB_ul, hB_ulh,
        hB_lu, hB_luh, hB_uu, hB_uuh]
      refine msvd_log_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ?_)
      norm_num
    have hF15_b1 : (1 / 10000 : ℝ) < csgBeta1 fLog bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def]
      dsimp only [fLog]; rw [hR_ul, hR_lu, hC_lo, hC_hi, hB_ll, hB_ul, hB_lu, hB_uu]
      have hD : (Real.log (1 + (53 / 2048 + 53 / 2048)) - Real.log (1 + (53 / 2048 + 53 / 2048))) -
          (Real.log (1 + (221 / 2048 + 221 / 2048)) - Real.log (1 + (25 / 2048 + 221 / 2048))) =
          -(Real.log (1 + (221 / 2048 + 221 / 2048)) -
            Real.log (1 + (25 / 2048 + 221 / 2048))) := by
        ring
      rw [hD, abs_neg]
      exact log_div_gt_ten_thousandth (by norm_num) (by norm_num)
    have hF15_b2 : (1 / 10000 : ℝ) < msvdBeta2 fLog bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
      have h1 : prop1Extract fLog i bmsLb = -Real.log (1813 / 1077) := by
        rw [prop1Extract_def, bmsLb_apply]; dsimp only [fLog]
        rw [hR_h, hC_lo, hB_ll, hB_llh, ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
        norm_num
      have h2 : prop1Extract fLog i (csgProbeUL bmsLb bmsUb i) = -Real.log (1043 / 718) := by
        rw [prop1Extract_def, csgProbeUL_apply, ite_eq_left rfl, bmsUb_apply,
          show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fLog]; rw [hR_h, hR_ul, hC_lo, hB_ul, hB_ulh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have h3 : prop1Extract fLog i (csgProbeLU bmsLb bmsUb i) = -Real.log (1659 / 1147) := by
        rw [prop1Extract_def, csgProbeLU_apply, ite_eq_left rfl, bmsLb_apply]
        dsimp only [fLog]; rw [hR_h, hR_lu, hC_hi, hB_lu, hB_luh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have h4 : prop1Extract fLog i bmsUb = -Real.log (973 / 830) := by
        rw [prop1Extract_def, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fLog]; rw [hR_h, hC_hi, hB_uu, hB_uuh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hb1 := schw_log_interval (r := (1813 / 1077 : ℝ)) (a := 51 / 100) (b := 53 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb2 := schw_log_interval (r := (1043 / 718 : ℝ)) (a := 9 / 25) (b := 19 / 50)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb3 := schw_log_interval (r := (1659 / 1147 : ℝ)) (a := 9 / 25) (b := 19 / 50)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb4 := schw_log_interval (r := (973 / 830 : ℝ)) (a := 3 / 20) (b := 17 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [h1, h2, h3, h4]
      refine msvd_log_ratio (by norm_num [Real.log_eq_zero]) (by norm_num [Real.log_eq_zero])
        (by norm_num [Real.log_eq_zero]) (by norm_num [Real.log_eq_zero]) (Or.inr ?_)
      simp only [abs_neg, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1813 / 1077)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1043 / 718)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1659 / 1147)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 973 / 830))]
      rw [lt_div_iff₀ (mul_pos (by linarith [hb1.1]) (by linarith [hb4.1]))]
      nlinarith [hb2.1, hb3.1, hb1.2, hb4.2]
    exact ⟨⟨hF13_b1, hF13_b2⟩, ⟨hF15_b1, hF15_b2⟩⟩
  | inr hiq =>
    subst hiq
    have hB_ul : block (csgProbeUL bmsLb bmsUb i) = 25 / 2048 := by
      dsimp [block]
      rw [schw2_def, csgProbeUL_apply, ite_eq_right hpq,
        csgProbeUL_apply, ite_eq_left rfl, bmsLb_apply, bmsUb_apply]
      norm_num
    have hB_lu : block (csgProbeLU bmsLb bmsUb i) = 53 / 2048 := by
      dsimp [block]
      rw [schw2_def, csgProbeLU_apply, ite_eq_right hpq,
        csgProbeLU_apply, ite_eq_left rfl, bmsUb_apply, bmsLb_apply]
      norm_num
    have hB_llh : block (coordReplace bmsLb i (1 / 2)) = 853 / 2048 := by
      dsimp [block]; rw [schw2_def, coordReplace_ne _ _ hpq, coordReplace_same, bmsLb_apply]
      norm_num
    have hB_ulh : block (coordReplace (csgProbeUL bmsLb bmsUb i) i (39 / 64)) = 1181 / 4096 := by
      dsimp [block]
      rw [schw2_def, coordReplace_ne _ _ hpq, coordReplace_same, csgProbeUL_apply,
        ite_eq_right hpq, bmsLb_apply]; norm_num
    have hB_luh : block (coordReplace (csgProbeLU bmsLb bmsUb i) i (1 / 2)) = 810 / 4096 := by
      dsimp [block]
      rw [schw2_def, coordReplace_ne _ _ hpq, coordReplace_same, csgProbeLU_apply,
        ite_eq_right hpq, bmsUb_apply]; norm_num
    have hB_uuh : block (coordReplace bmsUb i (39 / 64)) = 481 / 4096 := by
      dsimp [block]; rw [schw2_def, coordReplace_ne _ _ hpq, coordReplace_same, bmsUb_apply]
      norm_num
    have hF13_b1 : (1 / 10000 : ℝ) < csgBeta1 block bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def, hB_ll, hB_ul, hB_lu, hB_uu]; norm_num
    have hF13_b2 : (1 / 10000 : ℝ) < msvdBeta2 block bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def, prop1Extract_def, prop1Extract_def,
        prop1Extract_def, prop1Extract_def, bmsLb_apply, bmsUb_apply, csgProbeUL_apply,
        csgProbeLU_apply, ite_eq_left rfl, ite_eq_left rfl, bmsUb_apply,
        bmsLb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num, hB_ll, hB_llh, hB_ul, hB_ulh,
        hB_lu, hB_luh, hB_uu, hB_uuh]
      refine msvd_log_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ?_)
      norm_num
    have hF15_b1 : (1 / 10000 : ℝ) < csgBeta1 fLog bmsLb bmsUb i := by
      rw [csgBeta1_def, csgDelta1_def, csgDelta2_def]
      dsimp only [fLog]; rw [hR_ul, hR_lu, hC_lo, hC_hi, hB_ll, hB_ul, hB_lu, hB_uu]
      have hNeg : (Real.log (1 + (25 / 2048 + 53 / 2048)) -
            Real.log (1 + (53 / 2048 + 53 / 2048))) -
          (Real.log (1 + (221 / 2048 + 221 / 2048)) - Real.log (1 + (53 / 2048 + 221 / 2048))) =
          -(Real.log ((1 + (53 / 2048 + 53 / 2048)) * (1 + (221 / 2048 + 221 / 2048))) -
            Real.log ((1 + (25 / 2048 + 53 / 2048)) * (1 + (53 / 2048 + 221 / 2048)))) := by
        rw [Real.log_mul (by norm_num) (by norm_num),
          Real.log_mul (by norm_num) (by norm_num)]; ring
      rw [hNeg, abs_neg]
      exact log_div_gt_ten_thousandth (by positivity) (by norm_num)
    have hF15_b2 : (1 / 10000 : ℝ) < msvdBeta2 fLog bmsLb bmsUb i := by
      rw [msvdBeta2_def, msvdDelta1_def, msvdDelta2_def]
      have h1 : prop1Extract fLog i bmsLb = -Real.log (1477 / 1077) := by
        rw [prop1Extract_def, bmsLb_apply]; dsimp only [fLog]
        rw [hR_h, hC_lo, hB_ll, hB_llh, ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
        norm_num
      have h2 : prop1Extract fLog i (csgProbeUL bmsLb bmsUb i) = -Real.log (5383 / 4252) := by
        rw [prop1Extract_def, csgProbeUL_apply, ite_eq_left rfl, bmsUb_apply,
          show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fLog]; rw [hR_h, hR_ul, hC_lo, hB_ul, hB_ulh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have h3 : prop1Extract fLog i (csgProbeLU bmsLb bmsUb i) = -Real.log (1337 / 1161) := by
        rw [prop1Extract_def, csgProbeLU_apply, ite_eq_left rfl, bmsLb_apply]
        dsimp only [fLog]; rw [hR_h, hR_lu, hC_hi, hB_lu, hB_luh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have h4 : prop1Extract fLog i bmsUb = -Real.log (1673 / 1660) := by
        rw [prop1Extract_def, bmsUb_apply, show (39 / 32 : ℝ) / 2 = 39 / 64 by norm_num]
        dsimp only [fLog]; rw [hR_h, hC_hi, hB_uu, hB_uuh,
          ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]; norm_num
      have hb1 := schw_log_interval (r := (1477 / 1077 : ℝ)) (a := 3 / 10) (b := 33 / 100)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb2 := schw_log_interval (r := (5383 / 4252 : ℝ)) (a := 11 / 50) (b := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb3 := schw_log_interval (r := (1337 / 1161 : ℝ)) (a := 13 / 100) (b := 3 / 20)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb4 := schw_log_interval (r := (1673 / 1660 : ℝ)) (a := 7 / 1000) (b := 9 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [h1, h2, h3, h4]
      refine msvd_log_ratio (by norm_num [Real.log_eq_zero]) (by norm_num [Real.log_eq_zero])
        (by norm_num [Real.log_eq_zero]) (by norm_num [Real.log_eq_zero]) (Or.inr ?_)
      simp only [abs_neg, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1477 / 1077)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 5383 / 4252)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1337 / 1161)),
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 1673 / 1660))]
      rw [lt_div_iff₀ (mul_pos (by linarith [hb1.1]) (by linarith [hb4.1]))]
      nlinarith [hb2.1, hb3.1, hb1.2, hb4.2]
    exact ⟨⟨hF13_b1, hF13_b2⟩, ⟨hF15_b1, hF15_b2⟩⟩

/-- Stage 1–2 calibration for `Q0` Schwefel 1.2 blocks `{3, 8}` and `{13, 2}`: both `q0SchwSum`
(`bmsF13`) and `q0SchwLog` (`bmsF15Shifted`) satisfy `1 / 10000 < csgBeta1` and
`1 / 10000 < msvdBeta2`. -/
theorem bmsQ0_schw_stage12 :
    ∀ i : Fin 16, i = 3 ∨ i = 8 ∨ i = 13 ∨ i = 2 →
      ((1 / 10000 : ℝ) < csgBeta1 q0SchwSum bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 q0SchwSum bmsLb bmsUb i) ∧
      ((1 / 10000 : ℝ) < csgBeta1 q0SchwLog bmsLb bmsUb i ∧
        (1 / 10000 : ℝ) < msvdBeta2 q0SchwLog bmsLb bmsUb i) := by
  intro i hi
  rcases hi with rfl | rfl | rfl | rfl
  · let R₁ : (Fin 16 → ℝ) → ℝ := fun x ↦ schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)
    have hRdep : DependsOnlyOn ({(3 : Fin 16)}ᶜ : Set (Fin 16)) R₁ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₁]; rw [hxy 13 (by decide), hxy 2 (by decide)]
    have hG := schw_stage12_generic (p₀ := 3) (q₀ := 8) (i := 3) (by decide) (Or.inl rfl) R₁
      hRdep (by dsimp [R₁, schw2]; simp; norm_num) (by dsimp [R₁, schw2]; simp; norm_num)
    have hS1 := additive_summand_csgBeta1_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 3) (fun x ↦ q0SchwSum_def x) hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 3) (fun x ↦ q0SchwSum_def x) hRdep
    rw [hS1, hS2]; exact hG
  · let R₁ : (Fin 16 → ℝ) → ℝ := fun x ↦ schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)
    have hRdep : DependsOnlyOn ({(8 : Fin 16)}ᶜ : Set (Fin 16)) R₁ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₁]; rw [hxy 13 (by decide), hxy 2 (by decide)]
    have hG := schw_stage12_generic (p₀ := 3) (q₀ := 8) (i := 8) (by decide) (Or.inr rfl) R₁
      hRdep (by dsimp [R₁, schw2]; simp; norm_num) (by dsimp [R₁, schw2]; simp; norm_num)
    have hS1 := additive_summand_csgBeta1_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 8) (fun x ↦ q0SchwSum_def x) hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 3 - 69 / 64) (x 8 - 17 / 16)) (R := R₁)
      (lb := bmsLb) (ub := bmsUb) (i := 8) (fun x ↦ q0SchwSum_def x) hRdep
    rw [hS1, hS2]; exact hG
  · let R₀ : (Fin 16 → ℝ) → ℝ := fun x ↦ schw2 (x 3 - 69 / 64) (x 8 - 17 / 16)
    have hRdep : DependsOnlyOn ({(13 : Fin 16)}ᶜ : Set (Fin 16)) R₀ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₀]; rw [hxy 3 (by decide), hxy 8 (by decide)]
    have hG := schw_stage12_generic (p₀ := 13) (q₀ := 2) (i := 13) (by decide) (Or.inl rfl) R₀
      hRdep (by dsimp [R₀, schw2]; simp; norm_num) (by dsimp [R₀, schw2]; simp; norm_num)
    have hSum : ∀ x, q0SchwSum x = schw2 (x 13 - 69 / 64) (x 2 - 17 / 16) + R₀ x :=
      fun x ↦ by rw [q0SchwSum_def, add_comm]
    have hLog : q0SchwLog = fun x ↦ Real.log (1 + (schw2 (x 13 - 69 / 64) (x 2 - 17 / 16) +
      R₀ x)) := funext fun x ↦ by rw [q0SchwLog_def, hSum x]
    have hS1 := additive_summand_csgBeta1_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 13) hSum hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 13) hSum hRdep
    rw [hS1, hS2, hLog]; exact hG
  · let R₀ : (Fin 16 → ℝ) → ℝ := fun x ↦ schw2 (x 3 - 69 / 64) (x 8 - 17 / 16)
    have hRdep : DependsOnlyOn ({(2 : Fin 16)}ᶜ : Set (Fin 16)) R₀ :=
      dependsOnlyOn_iff.mpr fun x y hxy ↦ by dsimp [R₀]; rw [hxy 3 (by decide), hxy 8 (by decide)]
    have hG := schw_stage12_generic (p₀ := 13) (q₀ := 2) (i := 2) (by decide) (Or.inr rfl) R₀
      hRdep (by dsimp [R₀, schw2]; simp; norm_num) (by dsimp [R₀, schw2]; simp; norm_num)
    have hSum : ∀ x, q0SchwSum x = schw2 (x 13 - 69 / 64) (x 2 - 17 / 16) + R₀ x :=
      fun x ↦ by rw [q0SchwSum_def, add_comm]
    have hLog : q0SchwLog = fun x ↦ Real.log (1 + (schw2 (x 13 - 69 / 64) (x 2 - 17 / 16) +
      R₀ x)) := funext fun x ↦ by rw [q0SchwLog_def, hSum x]
    have hS1 := additive_summand_csgBeta1_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 2) hSum hRdep
    have hS2 := additive_summand_msvdBeta2_eq (f := q0SchwSum)
      (g := fun x ↦ schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)) (R := R₀)
      (lb := bmsLb) (ub := bmsUb) (i := 2) hSum hRdep
    rw [hS1, hS2, hLog]; exact hG

end Q0SchwStage12

/-! ### 3. `Q0` Schwefel 1.2 Stage 3–4 (`bmsQ0_schw_stage34`) -/

section Q0SchwStage34

private lemma schw_odd_unimodal {z₁ : ℝ} (hz₁ : |z₁| ≤ 3 / 64) :
    GoldenSection.IsStrictlyUnimodalOn
      (fun t ↦ -schw2 (t - 69 / 64) z₁) 1 (39 / 32) (69 / 64 - z₁ / 2) := by
  have hB := abs_le.mp hz₁
  have hMem : 69 / 64 - z₁ / 2 ∈ Set.Icc (1 : ℝ) (39 / 32) := ⟨by linarith, by linarith⟩
  have hEq : ∀ t, -schw2 (t - 69 / 64) z₁ =
      -(z₁ ^ 2 / 2) + 2 * -(t - (69 / 64 - z₁ / 2)) ^ 2 := fun t ↦ by
    rw [schw2_def]; ring
  have hSq := GoldenSection.isStrictlyUnimodalOn_neg_sq_sub hMem
  refine ⟨hMem, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have h := hSq.2.1 hx hy hxy; dsimp only at h ⊢; rw [hEq x, hEq y]; linarith
  · have h := hSq.2.2 hx hy hxy; dsimp only at h ⊢; rw [hEq x, hEq y]; linarith

private lemma schw_even_unimodal {z₀ : ℝ} (hz₀ : |z₀| ≤ 3 / 64) :
    GoldenSection.IsStrictlyUnimodalOn
      (fun t ↦ -schw2 z₀ (t - 17 / 16)) 1 (39 / 32) (17 / 16 - z₀) := by
  have hB := abs_le.mp hz₀
  have hMem : 17 / 16 - z₀ ∈ Set.Icc (1 : ℝ) (39 / 32) := ⟨by linarith, by linarith⟩
  have hEq : ∀ t, -schw2 z₀ (t - 17 / 16) = -(z₀ ^ 2) + -(t - (17 / 16 - z₀)) ^ 2 := fun t ↦ by
    rw [schw2_def]; ring
  have hSq := GoldenSection.isStrictlyUnimodalOn_neg_sq_sub hMem
  refine ⟨hMem, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have h := hSq.2.1 hx hy hxy; dsimp only at h ⊢; rw [hEq x, hEq y]; linarith
  · have h := hSq.2.2 hx hy hxy; dsimp only at h ⊢; rw [hEq x, hEq y]; linarith

private lemma schw_stage34_classify {f R_sep : (Fin 16 → ℝ) → ℝ} {H : ℝ → ℝ}
    {cArc : Fin 16 → Fin 16 → ℝ}
    (hf : ∀ x, f x = R_sep x + H (q0SchwSum x))
    (hR : DependsOnlyOn (({2, 3, 8, 13} : Finset (Fin 16)) : Set (Fin 16))ᶜ R_sep)
    (hH : StrictMonoOn H (Set.Ici 0))
    (hc13_t13 : |cArc 13 13 - (69 / 64 - (cArc 13 2 - 17 / 16) / 2)| ≤ 1 / 20000)
    (hc13_shift : |cArc 13 13 - 69 / 64| ≤ 3 / 64)
    (hc8_t8 : |cArc 8 8 - (17 / 16 - (cArc 8 3 - 69 / 64))| ≤ 1 / 20000)
    (hc8_shift : |cArc 8 8 - 17 / 16| ≤ 3 / 64)
    (hc3_t3 : |cArc 3 3 - (69 / 64 - (cArc 3 8 - 17 / 16) / 2)| ≤ 1 / 20000)
    (hc3_shift : |cArc 3 3 - 69 / 64| ≤ 1 / 20)
    (hc2_t2 : |cArc 2 2 - (17 / 16 - (cArc 2 13 - 69 / 64))| ≤ 1 / 20000)
    (hc2_shift : |cArc 2 2 - 17 / 16| ≤ 1 / 20)
    (W : Finset (Fin 16)) (i : Fin 16) (hi : i ∈ ({2, 3, 8, 13} : Finset (Fin 16))) (hiW : i ∉ W) :
    let mate : Fin 16 := if i = 3 then 8 else if i = 8 then 3 else if i = 13 then 2 else 13
    let base := coordSplice (W : Set (Fin 16)) (cArc i) bmsUb
    bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i ∧
      f (coordReplace base i (base i - 1 / 500)) - f base ≠ 0 ∧
      f (coordReplace base i (base i + 1 / 500)) - f base ≠ 0 ∧
      (mate ∈ W →
        f (coordReplace base i (base i - 1 / 500)) - f base < 0 ∧
        0 < f (coordReplace base i (base i + 1 / 500)) - f base) ∧
      (mate ∉ W →
        0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
        0 < f (coordReplace base i (base i + 1 / 500)) - f base) := by
  intro mate base
  have hiCases : i = 2 ∨ i = 3 ∨ i = 8 ∨ i = 13 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  have hIn : bmsLb i ≤ cArc i i - 1 / 500 ∧ cArc i i + 1 / 500 ≤ bmsUb i := by
    rw [bmsLb_apply, bmsUb_apply]
    rcases hiCases with rfl | rfl | rfl | rfl
    · have h := abs_le.mp hc2_shift; exact ⟨by linarith, by linarith⟩
    · have h := abs_le.mp hc3_shift; exact ⟨by linarith, by linarith⟩
    · have h := abs_le.mp hc8_shift; exact ⟨by linarith, by linarith⟩
    · have h := abs_le.mp hc13_shift; exact ⟨by linarith, by linarith⟩
  have hL_diff := q0_lift_diff schw2_nonneg hf hR hH hi base (base i - 1 / 500)
  have hR_diff := q0_lift_diff schw2_nonneg hf hR hH hi base (base i + 1 / 500)
  have hBaseI : base i = cArc i i := by simp [base, hiW]
  have hOdd_ub : ∀ {z₀ : ℝ}, |z₀| ≤ 1 / 20 →
      schw2 (z₀ - 1 / 500) (5 / 32) - schw2 z₀ (5 / 32) < 0 ∧
      0 < schw2 (z₀ + 1 / 500) (5 / 32) - schw2 z₀ (5 / 32) := fun {z₀} hz₀ ↦ by
    have hB := abs_le.mp hz₀; simp only [schw2_def]; constructor <;> nlinarith
  have hEven_ub : ∀ {z₁ : ℝ}, |z₁| ≤ 1 / 20 →
      schw2 (9 / 64) (z₁ - 1 / 500) - schw2 (9 / 64) z₁ < 0 ∧
      0 < schw2 (9 / 64) (z₁ + 1 / 500) - schw2 (9 / 64) z₁ := fun {z₁} hz₁ ↦ by
    have hB := abs_le.mp hz₁; simp only [schw2_def]; constructor <;> nlinarith
  have hOdd_out : ∀ {x tstar z₁ : ℝ}, tstar = 69 / 64 - z₁ / 2 → |x - tstar| ≤ 1 / 20000 →
      0 < schw2 (x - 1 / 500 - 69 / 64) z₁ - schw2 (x - 69 / 64) z₁ ∧
      0 < schw2 (x + 1 / 500 - 69 / 64) z₁ - schw2 (x - 69 / 64) z₁ := by
    intro x tstar z₁ ht hx; subst ht; have hB := abs_le.mp hx
    simp only [schw2_def]
    have hSqL : (x - 1 / 500 - (69 / 64 - z₁ / 2)) ^ 2 > (x - (69 / 64 - z₁ / 2)) ^ 2 := by
      nlinarith
    have hSqR : (x + 1 / 500 - (69 / 64 - z₁ / 2)) ^ 2 > (x - (69 / 64 - z₁ / 2)) ^ 2 := by
      nlinarith
    constructor <;> linarith [show (x - 1 / 500 - 69 / 64) ^ 2 + (x - 1 / 500 - 69 / 64 + z₁) ^ 2 =
      2 * (x - 1 / 500 - (69 / 64 - z₁ / 2)) ^ 2 + z₁ ^ 2 / 2 by ring,
      show (x + 1 / 500 - 69 / 64) ^ 2 + (x + 1 / 500 - 69 / 64 + z₁) ^ 2 =
      2 * (x + 1 / 500 - (69 / 64 - z₁ / 2)) ^ 2 + z₁ ^ 2 / 2 by ring,
      show (x - 69 / 64) ^ 2 + (x - 69 / 64 + z₁) ^ 2 =
      2 * (x - (69 / 64 - z₁ / 2)) ^ 2 + z₁ ^ 2 / 2 by ring]
  have hEven_out : ∀ {x tstar z₀ : ℝ}, tstar = 17 / 16 - z₀ → |x - tstar| ≤ 1 / 20000 →
      0 < schw2 z₀ (x - 1 / 500 - 17 / 16) - schw2 z₀ (x - 17 / 16) ∧
      0 < schw2 z₀ (x + 1 / 500 - 17 / 16) - schw2 z₀ (x - 17 / 16) := by
    intro x tstar z₀ ht hx; subst ht; have hB := abs_le.mp hx
    simp only [schw2_def]; constructor <;> nlinarith
  have hCasesSign : (mate ∈ W →
      f (coordReplace base i (base i - 1 / 500)) - f base < 0 ∧
      0 < f (coordReplace base i (base i + 1 / 500)) - f base) ∧
      (mate ∉ W →
      0 < f (coordReplace base i (base i - 1 / 500)) - f base ∧
      0 < f (coordReplace base i (base i + 1 / 500)) - f base) := by
    rcases hiCases with rfl | rfl | rfl | rfl
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · have hm' : 13 ∈ W := by simpa [mate] using hm
        have hs := hEven_ub (z₁ := base 2 - 17 / 16) (hBaseI ▸ hc2_shift)
        have hM : base 13 - 69 / 64 = 9 / 64 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        rw [← hM, show base 2 - 17 / 16 - 1 / 500 = base 2 - 1 / 500 - 17 / 16 by ring,
          show base 2 - 17 / 16 + 1 / 500 = base 2 + 1 / 500 - 17 / 16 by ring] at hs
        exact ⟨hL_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
      · have hm' : 13 ∉ W := by simpa [mate] using hm
        have hM : base 13 = cArc 2 13 := by dsimp only [base]; exact coordSplice_of_notMem _ _ hm'
        have hs := hEven_out (x := base 2) (z₀ := base 13 - 69 / 64) rfl (hM ▸ hBaseI ▸ hc2_t2)
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · have hm' : 8 ∈ W := by simpa [mate] using hm
        have hs := hOdd_ub (z₀ := base 3 - 69 / 64) (hBaseI ▸ hc3_shift)
        have hM : base 8 - 17 / 16 = 5 / 32 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        rw [← hM, show base 3 - 69 / 64 - 1 / 500 = base 3 - 1 / 500 - 69 / 64 by ring,
          show base 3 - 69 / 64 + 1 / 500 = base 3 + 1 / 500 - 69 / 64 by ring] at hs
        exact ⟨hL_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
      · have hm' : 8 ∉ W := by simpa [mate] using hm
        have hM : base 8 = cArc 3 8 := by dsimp only [base]; exact coordSplice_of_notMem _ _ hm'
        have hs := hOdd_out (x := base 3) (z₁ := base 8 - 17 / 16) rfl (hM ▸ hBaseI ▸ hc3_t3)
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · have hm' : 3 ∈ W := by simpa [mate] using hm
        have hs := hEven_ub (z₁ := base 8 - 17 / 16) (hBaseI ▸ hc8_shift.trans (by norm_num))
        have hM : base 3 - 69 / 64 = 9 / 64 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        rw [← hM, show base 8 - 17 / 16 - 1 / 500 = base 8 - 1 / 500 - 17 / 16 by ring,
          show base 8 - 17 / 16 + 1 / 500 = base 8 + 1 / 500 - 17 / 16 by ring] at hs
        exact ⟨hL_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
      · have hm' : 3 ∉ W := by simpa [mate] using hm
        have hM : base 3 = cArc 8 3 := by dsimp only [base]; exact coordSplice_of_notMem _ _ hm'
        have hs := hEven_out (x := base 8) (z₀ := base 3 - 69 / 64) rfl (hM ▸ hBaseI ▸ hc8_t8)
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · have hm' : 2 ∈ W := by simpa [mate] using hm
        have hs := hOdd_ub (z₀ := base 13 - 69 / 64) (hBaseI ▸ hc13_shift.trans (by norm_num))
        have hM : base 2 - 17 / 16 = 5 / 32 := by
          dsimp only [base]; rw [coordSplice_of_mem _ _ hm', bmsUb_apply]; norm_num
        rw [← hM, show base 13 - 69 / 64 - 1 / 500 = base 13 - 1 / 500 - 69 / 64 by ring,
          show base 13 - 69 / 64 + 1 / 500 = base 13 + 1 / 500 - 69 / 64 by ring] at hs
        exact ⟨hL_diff.2.2.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
      · have hm' : 2 ∉ W := by simpa [mate] using hm
        have hM : base 2 = cArc 13 2 := by dsimp only [base]; exact coordSplice_of_notMem _ _ hm'
        have hs := hOdd_out (x := base 13) (z₁ := base 2 - 17 / 16) rfl (hM ▸ hBaseI ▸ hc13_t13)
        exact ⟨hL_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.1),
          hR_diff.2.1.mpr (by simpa [coordReplace_same, coordReplace_ne] using hs.2)⟩
  have hNe : f (coordReplace base i (base i - 1 / 500)) - f base ≠ 0 ∧
      f (coordReplace base i (base i + 1 / 500)) - f base ≠ 0 := by
    by_cases hm : mate ∈ W
    · obtain ⟨hl, hr⟩ := hCasesSign.1 hm; exact ⟨hl.ne, hr.ne'⟩
    · obtain ⟨hl, hr⟩ := hCasesSign.2 hm; exact ⟨hl.ne', hr.ne'⟩
  exact ⟨hIn.1, hIn.2, hNe.1, hNe.2, hCasesSign.1, hCasesSign.2⟩

/-- Stage 3–4 calibration for `Q0` Schwefel 1.2 blocks `{3, 8}` and `{13, 2}` (`bmsF13` and
`bmsF15Shifted`): establishes `gsvdPred = false` and exact `rgdInteractsOn = nvgSetInteracts bmsAdj`
for any objective `f x = R_sep x + H (q0SchwSum x)` with `StrictMonoOn H (Set.Ici 0)`. -/
theorem bmsQ0_schw_stage34 {f R_sep : (Fin 16 → ℝ) → ℝ} {H : ℝ → ℝ}
    (hf : ∀ x, f x = R_sep x + H (q0SchwSum x))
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
      H (schw2 (x 3 - 69 / 64) (x 8 - 17 / 16) + schw2 (x 13 - 69 / 64) (x 2 - 17 / 16)) :=
    fun x ↦ by rw [hf x, q0SchwSum_def]
  obtain ⟨cv13, _, hc13Eq, hc13Lt, _⟩ := hSpec.2.2.2 13 (hNotSep 13 (by decide))
  have hm13 : st.cArc 13 2 = 71 / 64 := by
    have h2 : cv13 2 = midpointContext bmsLb bmsUb 2 := hc13Lt 2 (by decide)
    simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at h2
    rw [hc13Eq, coordReplace_ne _ _ (by decide), h2]; norm_num
  have hc13_t13 : |st.cArc 13 13 - (69 / 64 - (st.cArc 13 2 - 17 / 16) / 2)| ≤ 1 / 20000 := by
    have hUni13 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (13 : Fin 16).1 % 2 = 1 then
        schw2 (t - 69 / 64) (cv13 (if (13 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else schw2 (cv13 (if (13 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) (69 / 64 - (cv13 2 - 17 / 16) / 2) := by
      have h2 := hc13Lt 2 (by decide)
      simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at h2
      simpa [show ((13 : Fin 16).1 % 2 = 1) from rfl,
        show (if (13 : Fin 16) = 3 then (8 : Fin 16) else 2) = 2 by decide] using
        schw_odd_unimodal (z₁ := cv13 2 - 17 / 16) (by rw [h2]; norm_num)
    have hLift := csgGssMin_lift_unimodal schw2_nonneg hfn hR hH (by decide : (13 : Fin 16) ∈ _)
      cv13 hUni13
    have hcv13 : cv13 2 = st.cArc 13 2 := by rw [hc13Eq, coordReplace_ne _ _ (by decide)]
    rw [← hcv13, hc13Eq, coordReplace_same]; exact hLift
  have hc13_shift : |st.cArc 13 13 - 69 / 64| ≤ 3 / 64 := by
    have hB := abs_le.mp hc13_t13; rw [hm13] at hB
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨cv8, _, hc8Eq, hc8Lt, _⟩ := hSpec.2.2.2 8 (hNotSep 8 (by decide))
  have hm8 : st.cArc 8 3 = 71 / 64 := by
    have h3 : cv8 3 = midpointContext bmsLb bmsUb 3 := hc8Lt 3 (by decide)
    simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at h3
    rw [hc8Eq, coordReplace_ne _ _ (by decide), h3]; norm_num
  have hc8_t8 : |st.cArc 8 8 - (17 / 16 - (st.cArc 8 3 - 69 / 64))| ≤ 1 / 20000 := by
    have hUni8 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (8 : Fin 16).1 % 2 = 1 then
        schw2 (t - 69 / 64) (cv8 (if (8 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else schw2 (cv8 (if (8 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) (17 / 16 - (cv8 3 - 69 / 64)) := by
      have h3 := hc8Lt 3 (by decide)
      simp only [midpointContext_apply, bmsLb_apply, bmsUb_apply] at h3
      simpa [show ¬((8 : Fin 16).1 % 2 = 1) by decide,
        show (if (8 : Fin 16) = 8 then (3 : Fin 16) else 13) = 3 by decide] using
        schw_even_unimodal (z₀ := cv8 3 - 69 / 64) (by rw [h3]; norm_num)
    have hLift := csgGssMin_lift_unimodal schw2_nonneg hfn hR hH (by decide : (8 : Fin 16) ∈ _)
      cv8 hUni8
    have hcv8 : cv8 3 = st.cArc 8 3 := by rw [hc8Eq, coordReplace_ne _ _ (by decide)]
    rw [← hcv8, hc8Eq, coordReplace_same]; exact hLift
  have hc8_shift : |st.cArc 8 8 - 17 / 16| ≤ 3 / 64 := by
    have hB := abs_le.mp hc8_t8; rw [hm8] at hB
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨cv3, _, hc3Eq, _, hc3Gt⟩ := hSpec.2.2.2 3 (hNotSep 3 (by decide))
  have hm3 : st.cArc 3 8 = st.cArc 8 8 := by
    have h8 : cv3 8 = st.cv 8 := hc3Gt 8 (by decide)
    rw [hSpec.2.2.1 8,
      ite_eq_right (show (8 : Fin 16) ∉ st.s1 ∪ st.s2 from hNotSep 8 (by decide))] at h8
    rw [hc3Eq, coordReplace_ne _ _ (by decide), h8]
  have hc3_t3 : |st.cArc 3 3 - (69 / 64 - (st.cArc 3 8 - 17 / 16) / 2)| ≤ 1 / 20000 := by
    have hcv3 : cv3 8 = st.cArc 3 8 := by rw [hc3Eq, coordReplace_ne _ _ (by decide)]
    have hUni3 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (3 : Fin 16).1 % 2 = 1 then
        schw2 (t - 69 / 64) (cv3 (if (3 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else schw2 (cv3 (if (3 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) (69 / 64 - (cv3 8 - 17 / 16) / 2) := by
      simpa [show ((3 : Fin 16).1 % 2 = 1) from rfl,
        show (if (3 : Fin 16) = 3 then (8 : Fin 16) else 2) = 8 by decide] using
        schw_odd_unimodal (z₁ := cv3 8 - 17 / 16) (by simpa [hcv3, hm3] using hc8_shift)
    have hLift := csgGssMin_lift_unimodal schw2_nonneg hfn hR hH (by decide : (3 : Fin 16) ∈ _)
      cv3 hUni3
    rw [← hcv3, hc3Eq, coordReplace_same]; exact hLift
  have hc3_shift : |st.cArc 3 3 - 69 / 64| ≤ 1 / 20 := by
    have hB := abs_le.mp hc3_t3; have hmB := abs_le.mp (hm3 ▸ hc8_shift)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨cv2, _, hc2Eq, _, hc2Gt⟩ := hSpec.2.2.2 2 (hNotSep 2 (by decide))
  have hm2 : st.cArc 2 13 = st.cArc 13 13 := by
    have h13 : cv2 13 = st.cv 13 := hc2Gt 13 (by decide)
    rw [hSpec.2.2.1 13,
      ite_eq_right (show (13 : Fin 16) ∉ st.s1 ∪ st.s2 from hNotSep 13 (by decide))] at h13
    rw [hc2Eq, coordReplace_ne _ _ (by decide), h13]
  have hc2_t2 : |st.cArc 2 2 - (17 / 16 - (st.cArc 2 13 - 69 / 64))| ≤ 1 / 20000 := by
    have hcv2 : cv2 13 = st.cArc 2 13 := by rw [hc2Eq, coordReplace_ne _ _ (by decide)]
    have hUni2 : GoldenSection.IsStrictlyUnimodalOn (fun t ↦ -(if (2 : Fin 16).1 % 2 = 1 then
        schw2 (t - 69 / 64) (cv2 (if (2 : Fin 16) = 3 then 8 else 2) - 17 / 16)
        else schw2 (cv2 (if (2 : Fin 16) = 8 then 3 else 13) - 69 / 64) (t - 17 / 16)))
        1 (39 / 32) (17 / 16 - (cv2 13 - 69 / 64)) := by
      simpa [show ¬((2 : Fin 16).1 % 2 = 1) by decide,
        show (if (2 : Fin 16) = 8 then (3 : Fin 16) else 13) = 13 by decide] using
        schw_even_unimodal (z₀ := cv2 13 - 69 / 64) (by simpa [hcv2, hm2] using hc13_shift)
    have hLift := csgGssMin_lift_unimodal schw2_nonneg hfn hR hH (by decide : (2 : Fin 16) ∈ _)
      cv2 hUni2
    rw [← hcv2, hc2Eq, coordReplace_same]; exact hLift
  have hc2_shift : |st.cArc 2 2 - 17 / 16| ≤ 1 / 20 := by
    have hB := abs_le.mp hc2_t2; have hmB := abs_le.mp (hm2 ▸ hc13_shift)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hClassify := schw_stage34_classify hf hR hH hc13_t13 hc13_shift hc8_t8
    hc8_shift hc3_t3 hc3_shift hc2_t2 hc2_shift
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
    exact decide_eq_false fun ⟨h1, _⟩ ↦ (hC.2.2.2.2.1 hMateIn).1.not_gt h1
  · have hxU : x ∉ U := fun h ↦ (Finset.mem_sdiff.mp (hU h)).2 (Finset.mem_singleton_self x)
    have hC := hClassify U x hx hxU
    dsimp only at hC
    rw [rgdInteractsOn_eq_decide_of_inBounds hxU hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1]
    have hxCases : x = 2 ∨ x = 3 ∨ x = 8 ∨ x = 13 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    by_cases hm : (if x = 3 then 8 else if x = 8 then 3 else if x = 13 then 2 else 13) ∈ U
    · have hNvg : nvgSetInteracts bmsAdj x U = true := nvgSetInteracts_eq_true_iff.mpr (by
        rcases hxCases with rfl | rfl | rfl | rfl
        · exact ⟨13, hm, by rw [bmsAdj_def]; decide⟩
        · exact ⟨8, hm, by rw [bmsAdj_def]; decide⟩
        · exact ⟨3, hm, by rw [bmsAdj_def]; decide⟩
        · exact ⟨2, hm, by rw [bmsAdj_def]; decide⟩)
      rw [hNvg, decide_eq_true (Or.inl (hC.2.2.2.2.1 hm).1)]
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

end Q0SchwStage34

end Papers.arxiv_2403_01192
