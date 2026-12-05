module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Simone Sagratella,
   Valerio Giuseppe Sasso, Vladimir Shikhman, "Scalarization via utility functions in
   multi-objective optimization", arXiv:2401.13831, https://arxiv.org/abs/2401.13831. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import Papers.arxiv_2401_13831.CES
public import Papers.arxiv_2401_13831.CESCharacterization
public import Papers.arxiv_2401_13831.CobbDouglas
public import Papers.arxiv_2401_13831.CobbDouglasSol
public import Papers.arxiv_2401_13831.Defs
public import Papers.arxiv_2401_13831.Framework
public import Papers.arxiv_2401_13831.Leontief

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3 Errata Counterexamples

Compiling counterexamples on genuine `Mathlib`/`TauCeti`/`PaperLib` carriers demonstrating the
necessity of each repaired Section 3 hypothesis in `README.md#formalization-notes` under
standard Lean axioms. (The counterexample for `\label{prop: ces mono1}` (iii) is
`Papers.arxiv_2401_13831.not_isUtilityStrictMonoOn_uCES_nonnegOrthant_of_neg` in
`Papers/arxiv_2401_13831/CES.lean`, and Section 4 algorithmic counterexamples live in
`Papers/arxiv_2401_13831/AlgorithmCounterexamples.lean`.)

## Main declarations

- `Papers.arxiv_2401_13831.not_scalarOpt_unitDisk_uCD` (`\label{thm:w-cd}` (ii)).
- `Papers.arxiv_2401_13831.not_scalarOpt_unitDisk_uCES` (`\label{thm:w-ces-neg}` (ii),
  `\label{thm:w-ces-pos}` (i)).
- `Papers.arxiv_2401_13831.not_scalarOpt_uCES_boundary_of_pos_rho_lt_one`
  (`\label{thm:w-ces-pos}` (i) when `0 < ρ < 1`).
- `Papers.arxiv_2401_13831.counterexample_omitted_slater` (omitted `SatisfiesDisagSlater` in
  Sections 3.1–3.3).
- `Papers.arxiv_2401_13831.counterexample_ces_uniqueness_rho_one` (Section 3.3 CES objective
  uniqueness fails at `ρ = 1`).
- `Papers.arxiv_2401_13831.counterexample_leontief_proof_min_ne`
  (`\label{thm:w-min}` (i) proof identity).

## Source correspondence

- `main3.tex` (`arXiv:2401.13831`, Section 3).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_13831

open Filter Set Topology

section Counterexamples

private lemma convex_unitDiskFin2 :
    Convex ℝ ({v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}) := by
  rintro x hx y hy c₁ c₂ hc₁ hc₂ hcomb
  obtain rfl : c₁ = 1 - c₂ := by linarith
  change ((1 - c₂) * x 0 + c₂ * y 0) ^ 2 + ((1 - c₂) * x 1 + c₂ * y 1) ^ 2 ≤ 1
  have hx' : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 := hx
  have hy' : (y 0) ^ 2 + (y 1) ^ 2 ≤ 1 := hy
  have hdiff : ((1 - c₂) * (x 0 ^ 2 + x 1 ^ 2) + c₂ * (y 0 ^ 2 + y 1 ^ 2)) -
      (((1 - c₂) * x 0 + c₂ * y 0) ^ 2 + ((1 - c₂) * x 1 + c₂ * y 1) ^ 2) =
      c₂ * (1 - c₂) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
  have hpos : 0 ≤ c₂ * (1 - c₂) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) :=
    mul_nonneg (mul_nonneg hc₂ hc₁) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith

private lemma isClosed_unitDiskFin2 :
    IsClosed ({v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}) :=
  isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const

private lemma isBounded_unitDiskFin2 :
    Bornology.IsBounded ({v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hv' : (v 0) ^ 2 + (v 1) ^ 2 ≤ 1 := hv
  fin_cases i <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> simp <;> nlinarith

private lemma exists_gt_on_unitDisk_of_hasFDerivAt {u : (Fin 2 → ℝ) → EReal}
    (hu_dom : HasNonnegOrthantDom u) {L : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hfd : HasFDerivAt (fun y ↦ (u y).toReal) L ![2, 1]) (hL : 0 < L ![0, 2]) :
    ¬ IsScalarOpt ({v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1})
        (scalarObj u ![1, 1] id) ![-1, 0] := by
  intro hopt
  let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![-(1 - t ^ 2) / (1 + t ^ 2), -2 * t / (1 + t ^ 2)]
  have hγ_mem : ∀ t : ℝ, γ t ∈ ({v : Fin 2 → ℝ | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}) := fun t ↦ by
    change (γ t 0) ^ 2 + (γ t 1) ^ 2 ≤ 1
    have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have heq : (-(1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (-2 * t / (1 + t ^ 2)) ^ 2 = 1 := by
      field_simp [hden]; ring
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, heq, le_rfl]
  have hγ_deriv : HasDerivAt γ ![0, -2] 0 := by
    have hden0 : (1 + (0 : ℝ) ^ 2) ≠ 0 := by norm_num
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ)) (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
    have h0 : HasDerivAt (fun t : ℝ ↦ -(1 - t ^ 2) / (1 + t ^ 2)) 0 (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ ↦ -(1 - t ^ 2)) 0 (0 : ℝ) := by
        simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hsq).fun_neg
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsq
      simpa using hn.fun_div hd hden0
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t / (1 + t ^ 2)) (-2) (0 : ℝ) := by
      have hn : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      have hd : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hsq
      simpa using hn.fun_div hd hden0
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [γ] using h0
    · simpa [γ] using h1
  have hdiff : HasDerivAt (fun t : ℝ ↦ ![1, 1] - γ t) ![0, 2] 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (![1, 1] : Fin 2 → ℝ)).sub hγ_deriv
    convert h using 2
    ext i; fin_cases i <;> simp
  have hγ0 : ![1, 1] - γ 0 = ![2, 1] := by
    ext i; fin_cases i
    · simp [γ]; norm_num
    · simp [γ]
  have hcomp := (hγ0 ▸ hfd).comp_hasDerivAt 0 hdiff
  have hpos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < ((u (![1, 1] - γ t)).toReal - (u (![1, 1] - γ 0)).toReal) / t := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    filter_upwards [hlim (Ioi_mem_nhds hL)] with t ht
    simpa [slope_def_field] using ht
  have hIoo : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hgt0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht_pos, ht_Ioo, ht_sl⟩ := (hpos_ev.and (hIoo.and hgt0)).exists
  have hgt_real : (u (![1, 1] - γ 0)).toReal < (u (![1, 1] - γ t)).toReal := by
    have := (lt_div_iff₀ ht_sl).mp ht_pos
    linarith
  have hnn0 : ![1, 1] - γ 0 ∈ nonnegOrthant (Fin 2) := mem_nonnegOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> simp [γ]
  have hnnt : ![1, 1] - γ t ∈ nonnegOrthant (Fin 2) := mem_nonnegOrthant_iff.mpr <|
    Fin.forall_fin_two.mpr <| by
      have hden : 0 < 1 + t ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · simp only [γ, Pi.sub_apply, Matrix.cons_val_zero]
        rw [sub_nonneg, div_le_one hden]; nlinarith [ht_Ioo.1, ht_Ioo.2]
      · simp only [γ, Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [sub_nonneg, div_le_one hden]; nlinarith [ht_Ioo.1, ht_Ioo.2]
  have hlt_ereal : scalarObj u ![1, 1] id ![-1, 0] < scalarObj u ![1, 1] id (γ t) := by
    have hγ0_pt : γ 0 = ![-1, 0] := by ext i; fin_cases i <;> simp [γ]
    rw [← hγ0_pt, scalarObj_apply, scalarObj_apply, id_eq, id_eq, ← hu_dom.coe_toReal hnn0,
      ← hu_dom.coe_toReal hnnt, EReal.coe_lt_coe_iff]
    exact hgt_real
  exact not_lt_of_ge (hopt.le (hγ_mem t)) hlt_ereal

/-- Counterexample for `\label{thm:w-cd}` (ii): on the unit disk with `f = id` and
`a = ![1, 1]`, `xHat = ![-1, 0]` is Pareto optimal (`IsEfficient`) and a Slater point
(`IsSlaterPoint`), yet is NOT Geoffrion properly efficient (`¬ IsGeoffrionProperlyEfficient`),
and maximizes `scalarObj (uCD α) a f` for NO strictly positive weights `α`. -/
theorem not_scalarOpt_unitDisk_uCD :
    let K : Set (Fin 2 → ℝ) := {v | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded K ∧
      IsSlaterPoint K id ![1, 1] ![-1, 0] ∧
      Multiobjective.IsEfficient K id ![-1, 0] ∧
      ¬ Multiobjective.IsGeoffrionProperlyEfficient K id ![-1, 0] ∧
      ∀ α : Fin 2 → ℝ, (∀ j, 0 < α j) →
        ¬ IsScalarOpt K (scalarObj (uCD α) ![1, 1] id) ![-1, 0] := by
  intro K
  refine ⟨isClosed_unitDiskFin2, convex_unitDiskFin2, isBounded_unitDiskFin2,
    isSlaterPoint_iff.mpr ⟨by norm_num [K], fun j ↦ by fin_cases j <;> norm_num⟩,
    Multiobjective.isEfficient_unitDisk_negOne_zero,
    Multiobjective.not_isGeoffrionProperlyEfficient_unitDisk_negOne_zero, fun α hα ↦ ?_⟩
  have hy0 : (![2, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := mem_posOrthant_iff.mpr fun j ↦ by
    fin_cases j <;> norm_num
  have hfd := hasFDerivAt_uCD_toReal α hy0
  have hL_pos : 0 < ((uCD α ![2, 1]).toReal •
      ∑ j, (α j / (![2, 1] : Fin 2 → ℝ) j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) ![0, 2] := by
    rw [smul_apply, FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two]
    simp only [smul_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, div_one, smul_eq_mul, mul_zero, zero_add]
    rw [uCD_toReal_of_mem (posOrthant_subset_nonnegOrthant (Fin 2) hy0), Fin.prod_univ_two]
    have hpow2 : 0 < (2 : ℝ) ^ α 0 := Real.rpow_pos_of_pos (by norm_num) _
    have hpow1 : 0 < (1 : ℝ) ^ α 1 := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : 0 < α 1 * 2 := mul_pos (hα 1) (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_pos (mul_pos hpow2 hpow1) h1
  exact exists_gt_on_unitDisk_of_hasFDerivAt (hasNonnegOrthantDom_uCD α) hfd hL_pos

/-- Counterexample for `\label{thm:w-ces-neg}` (ii) and `\label{thm:w-ces-pos}` (i): on the unit
disk with `f = id` and `a = ![1, 1]`, the non-Geoffrion-properly-efficient Slater Pareto point
`xHat = ![-1, 0]` maximizes `scalarObj (uCES α κ ρ) a f` for NO strictly positive weights `α`
(`0 < κ`, `ρ ≠ 0`). -/
theorem not_scalarOpt_unitDisk_uCES :
    let K : Set (Fin 2 → ℝ) := {v | (v 0) ^ 2 + (v 1) ^ 2 ≤ 1}
    ∀ α : Fin 2 → ℝ, ∀ κ ρ : ℝ, (∀ j, 0 < α j) → 0 < κ → ρ ≠ 0 →
      ¬ IsScalarOpt K (scalarObj (uCES α κ ρ) ![1, 1] id) ![-1, 0] := by
  intro K α κ ρ hα hκ hρ0
  have hy0 : (![2, 1] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := mem_posOrthant_iff.mpr fun j ↦ by
    fin_cases j <;> norm_num
  have hfd := hasFDerivAt_uCES_toReal (fun j ↦ (hα j).le) κ hρ0 hy0
  have hL_pos : 0 < (uCESFDeriv α κ ρ ![2, 1]) ![0, 2] := by
    rw [uCESFDeriv_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.one_rpow, mul_one,
      zero_add]
    have hsum_pos : 0 < α 0 * (2 : ℝ) ^ ρ + α 1 := by
      have : 0 < α 0 * (2 : ℝ) ^ ρ := mul_pos (hα 0) (Real.rpow_pos_of_pos (by norm_num) _)
      linarith [hα 1]
    exact mul_pos (mul_pos hκ (Real.rpow_pos_of_pos hsum_pos _)) (mul_pos (hα 1) (by norm_num))
  exact exists_gt_on_unitDisk_of_hasFDerivAt (hasNonnegOrthantDom_uCES α κ ρ) hfd hL_pos

/-- Counterexample for `\label{thm:w-ces-pos}` (i) when `0 < ρ < 1`: on `K = [0, 2]` with
`f x = ![x, 2 - x]` and `a = ![1, 2]`, `xHat = 1` is feasible, satisfies `SatisfiesDisagSlater`,
and is Geoffrion properly efficient, yet maximizes `scalarObj (uCES α κ ρ) a f` for NO strictly
positive weights `α`. -/
theorem not_scalarOpt_uCES_boundary_of_pos_rho_lt_one :
    let K : Set ℝ := Icc 0 2
    let f : ℝ → Fin 2 → ℝ := fun x ↦ ![x, 2 - x]
    let a : Fin 2 → ℝ := ![1, 2]
    let xHat : ℝ := 1
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      SatisfiesDisagSlater K f a ∧ xHat ∈ disagFeasibleSet K f a ∧
      Multiobjective.IsGeoffrionProperlyEfficient K f xHat ∧ ¬ IsSlaterPoint K f a xHat ∧
      ∀ α : Fin 2 → ℝ, ∀ κ ρ : ℝ, (∀ j, 0 < α j) → 0 < κ → 0 < ρ → ρ < 1 →
        ¬ IsScalarOpt K (scalarObj (uCES α κ ρ) a f) xHat := by
  intro K f a xHat
  have hG : Multiobjective.IsGeoffrionProperlyEfficient K f xHat := by
    refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![1, 1])
      ⟨by norm_num, by norm_num⟩ (fun j ↦ by fin_cases j <;> norm_num) fun x hx ↦ ?_
    simp [f, xHat]
  have hsl : SatisfiesDisagSlater K f a :=
    satisfiesDisagSlater_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun j ↦ by
      fin_cases j
      · simp [f, a]; norm_num
      · simp [f, a]⟩
  have hxHat_feas : xHat ∈ disagFeasibleSet K f a :=
    mem_disagFeasibleSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun j ↦ by
      fin_cases j <;> simp [f, a, xHat]⟩
  have hns : ¬ IsSlaterPoint K f a xHat := fun hs ↦ by
    have := (isSlaterPoint_iff.mp hs).2 0
    simp [f, a, xHat] at this
  refine ⟨isClosed_Icc, convex_Icc 0 2,
    (Metric.isBounded_Icc 0 2).subset disagFeasibleSet_subset, hsl, hxHat_feas, hG, hns, ?_⟩
  intro α κ ρ hα hκ hρ0 hρ1 hopt
  let q : ℝ := α 0 / (2 * α 1)
  let r : ℝ := q ^ (1 / (1 - ρ))
  let t : ℝ := min (1 / 2) r
  have hq_pos : 0 < q := div_pos (hα 0) (by linarith [hα 1])
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos _
  have ht_pos : 0 < t := lt_min (by norm_num) hr_pos
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_half (by norm_num)
  have ht_rpow : t ^ (1 - ρ) ≤ α 0 / (2 * α 1) := by
    calc t ^ (1 - ρ) ≤ r ^ (1 - ρ) :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) (sub_pos.mpr hρ1).le
      _ = q := by
          dsimp [r]; rw [one_div]; exact Real.rpow_inv_rpow hq_pos.le (sub_pos.mpr hρ1).ne'
      _ = α 0 / (2 * α 1) := rfl
  have hterm0 : 2 * α 1 * t ≤ α 0 * t ^ ρ := by
    have hmul : 2 * α 1 * (t ^ (1 - ρ) * t ^ ρ) ≤ α 0 * t ^ ρ := by
      calc 2 * α 1 * (t ^ (1 - ρ) * t ^ ρ)
          ≤ 2 * α 1 * ((α 0 / (2 * α 1)) * t ^ ρ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_rpow
              (Real.rpow_pos_of_pos ht_pos ρ).le) (by linarith [hα 1])
        _ = α 0 * t ^ ρ := by field_simp [(hα 1).ne']
    have hadd_p : t ^ (1 - ρ) * t ^ ρ = t ^ ((1 - ρ) + ρ) := (Real.rpow_add ht_pos _ _).symm
    simpa [hadd_p] using hmul
  have hterm1 : 1 - t ≤ (1 - t) ^ ρ := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < 1 - t)
      (by linarith : 1 - t ≤ 1) hρ1.le
    simpa only [Real.rpow_one] using h
  have hsum_lt : α 0 * (0 : ℝ) ^ ρ + α 1 * (1 : ℝ) ^ ρ <
      α 0 * t ^ ρ + α 1 * (1 - t) ^ ρ := by
    rw [Real.zero_rpow hρ0.ne', mul_zero, zero_add, Real.one_rpow, mul_one]
    have h_a1 : α 1 * (1 - t) ≤ α 1 * (1 - t) ^ ρ := mul_le_mul_of_nonneg_left hterm1 (hα 1).le
    nlinarith [mul_pos (hα 1) ht_pos]
  have hxt_K : 1 - t ∈ K := ⟨by linarith, by linarith⟩
  have hxt_nn : a - f (1 - t) ∈ nonnegOrthant (Fin 2) := mem_nonnegOrthant_iff.mpr fun j ↦ by
    fin_cases j <;> simp [f, a] <;> linarith
  have hxHat_nn : a - f xHat ∈ nonnegOrthant (Fin 2) :=
    (mem_disagFeasibleSet_iff_nonnegOrthant.mp hxHat_feas).2
  have hval_lt : uCESVal α κ ρ (a - f xHat) < uCESVal α κ ρ (a - f (1 - t)) := by
    rw [uCESVal_of_nonneg_rho α κ hρ0.le, uCESVal_of_nonneg_rho α κ hρ0.le]
    refine Real.rpow_lt_rpow ?_ ?_ (div_pos hκ hρ0)
    · rw [Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg (hα 0).le (Real.rpow_nonneg (by simp [a, f, xHat]) _))
        (mul_nonneg (hα 1).le (Real.rpow_nonneg (by simp [a, f, xHat]) _))
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simpa [f, a, xHat] using hsum_lt
  have hlt_ereal : scalarObj (uCES α κ ρ) a f xHat < scalarObj (uCES α κ ρ) a f (1 - t) := by
    rw [scalarObj_apply, scalarObj_apply, uCES_apply_of_mem α κ ρ hxHat_nn,
      uCES_apply_of_mem α κ ρ hxt_nn, EReal.coe_lt_coe_iff]
    exact hval_lt
  exact not_lt_of_ge (hopt.le hxt_K) hlt_ereal

/-- Counterexample for omitted `SatisfiesDisagSlater K f a` in `prop:sol-cd` (iii), CD objective
uniqueness, CD Pareto recovery (ii), `prop:sol-min` (iii), `prop:sol-ces` (iii), CES objective
uniqueness (`ρ < 0`), and CES Pareto recovery (ii) (`ρ < 0`). -/
theorem counterexample_omitted_slater :
    let K : Set ℝ := Icc 0 1
    let f : ℝ → Fin 2 → ℝ := fun x ↦ ![0, x]
    let a : Fin 2 → ℝ := ![0, 1]
    let α : Fin 2 → ℝ := ![1, 1]
    let xHat : ℝ := 0
    let xTilde : ℝ := 1
    IsClosed K ∧ Convex ℝ K ∧ (disagFeasibleSet K f a).Nonempty ∧
      Bornology.IsBounded (disagFeasibleSet K f a) ∧ ¬ SatisfiesDisagSlater K f a ∧
      (∀ j, 0 < α j) ∧
      IsScalarOpt K (scalarObj (uCD α) a f) xHat ∧ IsScalarOpt K (scalarObj (uCD α) a f) xTilde ∧
      IsScalarOpt K (scalarObj (uMIN α) a f) xHat ∧ IsScalarOpt K (scalarObj (uMIN α) a f) xTilde ∧
      IsScalarOpt K (scalarObj (uCES α (1 / 2) (-1)) a f) xHat ∧
      IsScalarOpt K (scalarObj (uCES α (1 / 2) (-1)) a f) xTilde ∧
      ¬ IsSlaterPoint K f a xTilde ∧ f xHat ≠ f xTilde ∧
      ¬ Multiobjective.IsEfficient K f xTilde := by
  intro K f a α xHat xTilde
  have hK_eq : disagFeasibleSet K f a = K := by
    ext x
    rw [mem_disagFeasibleSet_iff]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun j ↦ ?_⟩⟩
    fin_cases j
    · simp [f, a]
    · simp only [Fin.mk_one, Fin.isValue, f, a, Matrix.cons_val_one]; exact hx.2
  have hns : ¬ SatisfiesDisagSlater K f a := fun hsl ↦ by
    obtain ⟨xBar, _, hlt⟩ := satisfiesDisagSlater_iff.mp hsl
    have := hlt 0
    simp [f, a] at this
  have hcd_zero : ∀ x ∈ K, scalarObj (uCD α) a f x = (0 : EReal) := fun x hx ↦ by
    have hnn : a - f x ∈ nonnegOrthant (Fin 2) :=
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp (hK_eq ▸ hx)).2
    rw [scalarObj_apply, uCD_apply_of_mem hnn, Fin.prod_univ_two]
    simp [f, a, α]
  have hmin_zero : ∀ x ∈ K, scalarObj (uMIN α) a f x = (0 : EReal) := fun x hx ↦ by
    have hnn : a - f x ∈ nonnegOrthant (Fin 2) :=
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp (hK_eq ▸ hx)).2
    rw [scalarObj_apply, uMIN_apply_of_mem hnn]
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a - f x) j) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
      · calc Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a - f x) j)
            ≤ α 0 * (a - f x) 0 := Finset.inf'_le _ (Finset.mem_univ 0)
          _ = 0 := by simp [f, a]
      · fin_cases j
        · simp [f, a]
        · simp only [Fin.mk_one, Fin.isValue, Pi.sub_apply, f, a, α, Matrix.cons_val_one,
            Matrix.cons_val_zero, one_mul, sub_nonneg]; exact hx.2
    rw [hinf, EReal.coe_zero]
  have hces_zero : ∀ x ∈ K, scalarObj (uCES α (1 / 2) (-1)) a f x = (0 : EReal) := fun x hx ↦ by
    have hnn : a - f x ∈ nonnegOrthant (Fin 2) :=
      (mem_disagFeasibleSet_iff_nonnegOrthant.mp (hK_eq ▸ hx)).2
    rw [scalarObj_apply, uCES_apply_of_mem α (1 / 2) (-1) hnn,
      uCESVal_eq_zero_of_neg_rho_of_exists α (1 / 2) (by norm_num) ⟨0, by norm_num [α], by
        simp [f, a]⟩, EReal.coe_zero]
  have hxHatK : xHat ∈ K := ⟨le_rfl, zero_le_one⟩
  have hxTildeK : xTilde ∈ K := ⟨zero_le_one, le_rfl⟩
  have hne_f : f xHat ≠ f xTilde := fun h ↦ by
    have := congr_fun h 1
    simp [f, xHat, xTilde] at this
  have hne_eff : ¬ Multiobjective.IsEfficient K f xTilde := fun heff ↦ by
    have hlt : f xHat < f xTilde := Pi.lt_def.mpr ⟨fun j ↦ by
      fin_cases j <;> simp [f, xHat, xTilde], 1, by simp [f, xHat, xTilde]⟩
    exact heff.not_lt hxHatK hlt
  refine ⟨isClosed_Icc, convex_Icc 0 1,
    ⟨xHat, show xHat ∈ disagFeasibleSet K f a by rw [hK_eq]; exact hxHatK⟩,
    (Metric.isBounded_Icc 0 1).subset disagFeasibleSet_subset, hns,
    fun j ↦ by fin_cases j <;> norm_num [α],
    isScalarOpt_iff.mpr ⟨hxHatK, fun x hx ↦ by rw [hcd_zero x hx, hcd_zero xHat hxHatK]⟩,
    isScalarOpt_iff.mpr ⟨hxTildeK, fun x hx ↦ by rw [hcd_zero x hx, hcd_zero xTilde hxTildeK]⟩,
    isScalarOpt_iff.mpr ⟨hxHatK, fun x hx ↦ by rw [hmin_zero x hx, hmin_zero xHat hxHatK]⟩,
    isScalarOpt_iff.mpr ⟨hxTildeK, fun x hx ↦ by rw [hmin_zero x hx, hmin_zero xTilde hxTildeK]⟩,
    isScalarOpt_iff.mpr ⟨hxHatK, fun x hx ↦ by rw [hces_zero x hx, hces_zero xHat hxHatK]⟩,
    isScalarOpt_iff.mpr ⟨hxTildeK, fun x hx ↦ by rw [hces_zero x hx, hces_zero xTilde hxTildeK]⟩,
    fun hs ↦ by have := (isSlaterPoint_iff.mp hs).2 0; simp [f, a] at this, hne_f, hne_eff⟩

/-- Counterexample for Section 3.3 objective uniqueness at `ρ = 1`: even under
`SatisfiesDisagSlater`, compactness, convexity, `∀ j, α j > 0`, and `κ ∈ (0, 1)`, `uCES α κ 1`
admits scalar solutions with distinct objective vectors. -/
theorem counterexample_ces_uniqueness_rho_one :
    let K : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2}
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let a : Fin 2 → ℝ := ![2, 2]
    let α : Fin 2 → ℝ := ![1, 1]
    let κ : ℝ := 1 / 2
    let xHat : Fin 2 → ℝ := ![1, 0]
    let xTilde : Fin 2 → ℝ := ![0, 1]
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      (∀ j, ConvexOn ℝ K (fun x ↦ f x j)) ∧ SatisfiesDisagSlater K f a ∧
      IsScalarOpt K (scalarObj (uCES α κ 1) a f) xHat ∧
      IsScalarOpt K (scalarObj (uCES α κ 1) a f) xTilde ∧
      f xHat ≠ f xTilde := by
  intro K f a α κ xHat xTilde
  have hK_closed : IsClosed K := by
    have heq : K = {x : Fin 2 → ℝ | 0 ≤ x 0} ∩ {x | 0 ≤ x 1} ∩
        {x | 1 ≤ x 0 + x 1} ∩ {x | x 0 + x 1 ≤ 2} := by
      ext x; simp [K, and_assoc]
    rw [heq]
    have h0 : Continuous fun x : Fin 2 → ℝ ↦ x 0 := continuous_apply 0
    have h1 : Continuous fun x : Fin 2 → ℝ ↦ x 1 := continuous_apply 1
    exact (((isClosed_le continuous_const h0).inter (isClosed_le continuous_const h1)).inter
      (isClosed_le continuous_const (h0.add h1))).inter (isClosed_le (h0.add h1) continuous_const)
  have hK_conv : Convex ℝ K := by
    rintro x ⟨hx0, hx1, hxl, hxu⟩ y ⟨hy0, hy1, hyl, hyu⟩ c₁ c₂ hc₁ hc₂ hcomb
    refine ⟨add_nonneg (mul_nonneg hc₁ hx0) (mul_nonneg hc₂ hy0),
      add_nonneg (mul_nonneg hc₁ hx1) (mul_nonneg hc₂ hy1), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
  have hbdd : Bornology.IsBounded (disagFeasibleSet K f a) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 2)).subset fun x hx ↦ ?_
    have hxK := disagFeasibleSet_subset hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num),
      Fin.forall_fin_two]
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨⟨by linarith [hxK.1, hxK.2.1], by linarith [hxK.1, hxK.2.1, hxK.2.2.2]⟩,
      ⟨by linarith [hxK.1, hxK.2.1], by linarith [hxK.1, hxK.2.1, hxK.2.2.2]⟩⟩
  have hf_conv : ∀ j, ConvexOn ℝ K (fun x ↦ f x j) := fun j ↦
    ⟨hK_conv, fun x _ y _ c₁ c₂ _ _ _ ↦ by simp [f]⟩
  have hsl : SatisfiesDisagSlater K f a :=
    satisfiesDisagSlater_iff.mpr ⟨![1, 1], ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
      fun j ↦ by fin_cases j <;> norm_num [f, a]⟩
  have hopt_of_sum : ∀ y ∈ K, y 0 + y 1 = 1 →
      IsScalarOpt K (scalarObj (uCES α κ 1) a f) y := fun y hy hy_sum ↦ by
    refine isScalarOpt_iff.mpr ⟨hy, fun x hxK ↦ ?_⟩
    have hx_nn : a - f x ∈ nonnegOrthant (Fin 2) := mem_nonnegOrthant_iff.mpr fun j ↦ by
      fin_cases j <;> simp [f, a] <;> linarith [hxK.1, hxK.2.1, hxK.2.2.2]
    have hy_nn : a - f y ∈ nonnegOrthant (Fin 2) := mem_nonnegOrthant_iff.mpr fun j ↦ by
      fin_cases j <;> simp [f, a] <;> linarith [hy.1, hy.2.1, hy.2.2.2]
    rw [scalarObj_apply, scalarObj_apply, uCES_apply_of_mem α κ 1 hx_nn,
      uCES_apply_of_mem α κ 1 hy_nn, EReal.coe_le_coe_iff,
      uCESVal_of_nonneg_rho α κ zero_le_one, uCESVal_of_nonneg_rho α κ zero_le_one]
    simp only [Real.rpow_one, div_one, Fin.sum_univ_two, Pi.sub_apply, f, id_eq, a, α,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    refine Real.rpow_le_rpow (by linarith [hxK.2.2.2]) (by linarith [hxK.2.2.1, hy_sum])
      (by norm_num [κ])
  have hxHatK : xHat ∈ K := by simp [K, xHat]
  have hxTildeK : xTilde ∈ K := by simp [K, xTilde]
  have hne : f xHat ≠ f xTilde := fun h ↦ by
    have := congr_fun h 0
    simp [f, xHat, xTilde] at this
  exact ⟨hK_closed, hK_conv, hbdd, hf_conv, hsl, hopt_of_sum xHat hxHatK (by norm_num [xHat]),
    hopt_of_sum xTilde hxTildeK (by norm_num [xTilde]), hne⟩

/-- Counterexample showing that the proof construction in `\label{thm:w-min}` (i)
(`α_j = 1 / (a_j - f_j(xHat))` for `j ∈ J_>(xHat)` and `0` otherwise) violates the claimed
identity `\eqref{eq:contra-min}` whenever an active constraint `f_j(xHat) = a_j` exists, even
under all standing hypotheses and `SatisfiesDisagSlater K f a`. -/
theorem counterexample_leontief_proof_min_ne :
    let K : Set ℝ := Icc 0 1
    let f : ℝ → Fin 2 → ℝ := fun x ↦ ![x, 1 - x]
    let a : Fin 2 → ℝ := ![1, 1]
    let xHat : ℝ := 1
    let α : Fin 2 → ℝ := fun j ↦ if f xHat j < a j then 1 / (a j - f xHat j) else 0
    IsClosed K ∧ Convex ℝ K ∧ Bornology.IsBounded (disagFeasibleSet K f a) ∧
      (∀ j, ConvexOn ℝ K (fun x ↦ f x j)) ∧ SatisfiesDisagSlater K f a ∧
      xHat ∈ disagFeasibleSet K f a ∧ Multiobjective.IsEfficient K f xHat ∧
      f xHat 1 < a 1 ∧
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a j - f xHat j)) ≠
        α 1 * (a 1 - f xHat 1) := by
  intro K f a xHat α
  have hK_conv : Convex ℝ K := convex_Icc 0 1
  have hf_conv : ∀ j : Fin 2, ConvexOn ℝ K (fun x ↦ f x j) := fun j ↦ by
    refine ⟨hK_conv, fun x _ y _ c₁ c₂ _ _ hcomb ↦ ?_⟩
    fin_cases j
    · simp [f, smul_eq_mul]
    · simp [f, smul_eq_mul]; linarith [hcomb]
  have hsl : SatisfiesDisagSlater K f a :=
    satisfiesDisagSlater_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun j ↦ by
      fin_cases j
      · simp [f, a]; norm_num
      · simp [f, a]⟩
  have hxHat_feas : xHat ∈ disagFeasibleSet K f a :=
    mem_disagFeasibleSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, fun j ↦ by
      fin_cases j <;> simp [f, a, xHat]⟩
  have heff : Multiobjective.IsEfficient K f xHat := by
    refine Multiobjective.isEfficient_iff_eq_of_le.mpr
      ⟨⟨by norm_num, by norm_num⟩, fun x hx hle ↦ ?_⟩
    have h1 := hle 1
    simp [f, xHat] at h1
    have hx1 : x = 1 := le_antisymm hx.2 (by linarith)
    subst hx1; rfl
  have hα0 : α 0 = 0 := by simp [α, f, a, xHat]
  have hα1 : α 1 = 1 := by simp [α, f, a, xHat]
  have hle : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a j - f xHat j)) ≤ 0 :=
    calc Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a j - f xHat j))
        ≤ α 0 * (a 0 - f xHat 0) := Finset.inf'_le _ (Finset.mem_univ 0)
      _ = 0 := by simp [hα0]
  have hge : 0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a j - f xHat j)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
      fin_cases j <;> simp [hα0, hα1, f, a, xHat]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin 2 ↦ α j * (a j - f xHat j)) = 0 :=
    le_antisymm hle hge
  refine ⟨isClosed_Icc, hK_conv, (Metric.isBounded_Icc 0 1).subset disagFeasibleSet_subset,
    hf_conv, hsl, hxHat_feas, heff, by simp [f, a, xHat], ?_⟩
  rw [hinf, hα1]
  simp [f, a, xHat]

end Counterexamples

end Papers.arxiv_2401_13831
