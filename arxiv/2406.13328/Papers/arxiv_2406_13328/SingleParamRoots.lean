module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   Naveen Kumari, "Radii for sections of functions convex in one direction", arXiv:2406.13328,
   https://arxiv.org/abs/2406.13328. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13328.CharacteristicRoots

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Parameter Characteristic Roots, Uniqueness, and Rational Enclosures

Single-parameter specializations at $(\alpha, \beta) = (1, 0)$ of the characteristic radius
functions for the sections $s_n(z; f)$ of functions in $\mathcal{G} = \mathcal{G}(1)$ in *"Radii
for sections of functions convex in one direction"* (`arXiv:2406.13328`):

- Single-parameter characteristic functions `funcI1`, `funcJ1`, `funcK1` and their algebraic
  identities with `funcI 1 0`, `funcJ 1 0`, `funcK 1 0`.
- Exact root uniqueness of `funcI1` and `funcK1` on `[0, 1)` (`funcI1_eq_zero_iff`,
  `existsUnique_root_funcI1_Ico`, `funcK1_eq_zero_iff`, `existsUnique_root_funcK1_Ico`), and the
  closed form `radiusCloseToConvex 1 0 = 1 - Real.exp (-1)` (`radiusCloseToConvex_one_zero`).
- Disproof of literal `[0, 1)` root uniqueness for `funcJ1` (`funcJ1_zero`,
  `not_existsUnique_root_funcJ1_Ico`) paired with strict root uniqueness on `(0, 1)`
  (`funcJ1_eq_zero_iff`, `existsUnique_root_funcJ1_Ioo`).
- Four-decimal rational enclosures for all three radii (`radiusConvex_one_zero_bounds`,
  `radiusStarlike_one_zero_bounds`, `radiusCloseToConvex_one_zero_bounds`).

## Main declarations

- `Papers.arxiv_2406_13328.funcI1`, `Papers.arxiv_2406_13328.funcI_one_zero_eq_neg_funcI1`,
  `Papers.arxiv_2406_13328.funcI1_eq_zero_iff`,
  `Papers.arxiv_2406_13328.existsUnique_root_funcI1_Ico`,
  `Papers.arxiv_2406_13328.radiusConvex_one_zero_bounds`
- `Papers.arxiv_2406_13328.funcJ1`, `Papers.arxiv_2406_13328.funcJ_one_zero_eq`,
  `Papers.arxiv_2406_13328.not_existsUnique_root_funcJ1_Ico`,
  `Papers.arxiv_2406_13328.funcJ1_eq_zero_iff`,
  `Papers.arxiv_2406_13328.existsUnique_root_funcJ1_Ioo`,
  `Papers.arxiv_2406_13328.radiusStarlike_one_zero_bounds`
- `Papers.arxiv_2406_13328.funcK1`, `Papers.arxiv_2406_13328.funcK_one_zero_eq_funcK1`,
  `Papers.arxiv_2406_13328.radiusCloseToConvex_one_zero`,
  `Papers.arxiv_2406_13328.funcK1_eq_zero_iff`,
  `Papers.arxiv_2406_13328.existsUnique_root_funcK1_Ico`,
  `Papers.arxiv_2406_13328.radiusCloseToConvex_one_zero_bounds`

## Source correspondence

In `maing.tex`:
- Section 3.1: `funcI1`, `funcJ1`, `funcK1`, root
  uniqueness theorems, closed form, and rational bounds near `0.3578`, `0.5698`, and `0.6321`.

## Formalization Notes

In Corollary 3.2 (`\label{c2}`, `maing.tex:366-369`), $J(\rho) = \rho - \rho^2 + (2 - 3\rho)
\ln(1 - \rho)$ satisfies $J(0) = 0$ (`funcJ1_zero`), so `[0, 1)` contains two roots `0` and
`radiusStarlike 1 0` (`not_existsUnique_root_funcJ1_Ico`); uniqueness holds strictly on `(0, 1)`
(`funcJ1_eq_zero_iff`, `existsUnique_root_funcJ1_Ioo`).
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2406_13328

/-- Taylor partial-sum lower and geometric-remainder upper bounds for $-\ln(1 - x)$ on
`[0, 1)`. -/
private lemma neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1)) ≤ -Real.log (1 - x) ∧
      -Real.log (1 - x) ≤
        (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1)) +
          x ^ (N + 1) / (((N : ℝ) + 1) * (1 - x)) := by
  have habs : |x| < 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hlog : HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hshift := (hasSum_nat_add_iff' N).mpr hlog
  have htail : HasSum (fun k : ℕ ↦ x ^ (k + N + 1) / ((k + N : ℝ) + 1))
      (-Real.log (1 - x) - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1)) := by
    refine hshift.congr_fun fun k ↦ ?_
    simp [Nat.add_assoc, Nat.cast_add]
  have hnonneg : 0 ≤ -Real.log (1 - x) - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) :=
    htail.nonneg fun k ↦ by positivity
  have hgeom : HasSum (fun k : ℕ ↦ (x ^ (N + 1) / ((N : ℝ) + 1)) * x ^ k)
      ((x ^ (N + 1) / ((N : ℝ) + 1)) * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left _
  have hterm (k : ℕ) :
      x ^ (k + N + 1) / ((k : ℝ) + (N : ℝ) + 1) ≤ (x ^ (N + 1) / ((N : ℝ) + 1)) * x ^ k := by
    have hexp : k + N + 1 = (N + 1) + k := by omega
    rw [hexp, pow_add, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 k)
    refine div_le_div_of_nonneg_left (pow_nonneg hx0 (N + 1)) (by positivity) ?_
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hdiff_nonneg : 0 ≤ (x ^ (N + 1) / ((N : ℝ) + 1)) * (1 - x)⁻¹ -
      (-Real.log (1 - x) - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1)) :=
    (hgeom.sub htail).nonneg fun k ↦ sub_nonneg.mpr (hterm k)
  have hrem_eq : (x ^ (N + 1) / ((N : ℝ) + 1)) * (1 - x)⁻¹ =
      x ^ (N + 1) / (((N : ℝ) + 1) * (1 - x)) := by
    rw [← div_eq_mul_inv, div_div]
  refine ⟨by linarith, by linarith⟩

private lemma hasDerivAt_one_sub (ρ : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ρ := by
  simpa using (hasDerivAt_id' ρ).const_sub 1

private lemma hasDerivAt_log_one_sub {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - ρ)) ρ := by
  simpa [neg_div] using (hasDerivAt_one_sub ρ).log (sub_pos.mpr hρ).ne'

/-! ### 1. Convexity characteristic function $I(\rho) = 1 - 2\rho + (1 - \rho)\ln(1 - \rho)$ -/

/-- The single-parameter convexity characteristic function
$I(\rho) = 1 - 2\rho + (1 - \rho)\ln(1 - \rho)$ for $\mathcal{G} = \mathcal{G}(1)$. -/
noncomputable def funcI1 (ρ : ℝ) : ℝ :=
  1 - 2 * ρ + (1 - ρ) * Real.log (1 - ρ)

theorem funcI1_def (ρ : ℝ) :
    funcI1 ρ = 1 - 2 * ρ + (1 - ρ) * Real.log (1 - ρ) := by rfl

/-- Specialization `funcI 1 0 ρ = -funcI1 ρ`. -/
theorem funcI_one_zero_eq_neg_funcI1 (ρ : ℝ) : funcI 1 0 ρ = -funcI1 ρ := by
  rw [funcI_def, funcI1_def, Real.rpow_one]
  ring

theorem funcI1_zero : funcI1 0 = 1 := by
  simp [funcI1]

theorem continuousOn_funcI1 : ContinuousOn funcI1 (Set.Ico 0 1) := by
  have heq : funcI1 = fun ρ ↦ -funcI 1 0 ρ := by
    ext ρ
    rw [funcI_one_zero_eq_neg_funcI1, neg_neg]
  rw [heq]
  exact (continuousOn_funcI 1 0).neg

/-- `radiusConvex 1 0` is a root of `funcI1`. -/
theorem funcI1_radiusConvex_one_zero : funcI1 (radiusConvex 1 0) = 0 := by
  have h := (radiusConvex_spec zero_lt_one zero_lt_one).2.1
  rw [funcI_one_zero_eq_neg_funcI1, neg_eq_zero] at h
  exact h

private lemma hasDerivAt_funcI1 {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt funcI1 (-3 - Real.log (1 - ρ)) ρ := by
  unfold funcI1
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) ρ := by
    simpa using ((hasDerivAt_id' ρ).const_mul 2).const_sub 1
  refine (hlin.add ((hasDerivAt_one_sub ρ).mul (hasDerivAt_log_one_sub hρ))).congr_deriv ?_
  field_simp [h1ρ]
  ring

private lemma strictAntiOn_funcI1_Icc :
    StrictAntiOn funcI1 (Set.Icc 0 (1 - Real.exp (-3))) := by
  have hc_lt : 1 - Real.exp (-3) < 1 := by linarith [Real.exp_pos (-3)]
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 - Real.exp (-3)))
    (continuousOn_funcI1.mono (Set.Icc_subset_Ico_right hc_lt)) fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  have hρ1 : ρ < 1 := hρ.2.trans hc_lt
  rw [(hasDerivAt_funcI1 hρ1).deriv]
  have hexp_lt : Real.exp (-3) < 1 - ρ := by linarith [hρ.2]
  have hlog_gt : -3 < Real.log (1 - ρ) := by
    rw [← Real.log_exp (-3)]
    exact Real.log_lt_log (Real.exp_pos (-3)) hexp_lt
  linarith

private lemma funcI1_neg_on_Ico_exp :
    ∀ ρ ∈ Set.Ico (1 - Real.exp (-3)) 1, funcI1 ρ < 0 := by
  intro ρ hρ
  have hu_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hu_le : 1 - ρ ≤ Real.exp (-3) := by linarith [hρ.1]
  have hlog_le : Real.log (1 - ρ) ≤ -3 := by
    calc
      Real.log (1 - ρ) ≤ Real.log (Real.exp (-3)) := Real.log_le_log hu_pos hu_le
      _ = -3 := Real.log_exp (-3)
  have hid : funcI1 ρ = -1 + (1 - ρ) * (2 + Real.log (1 - ρ)) := by
    rw [funcI1_def]
    ring
  rw [hid]
  nlinarith

/-- On `[0, radiusConvex 1 0)`, `funcI1` is strictly positive. -/
theorem funcI1_pos_of_lt {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < radiusConvex 1 0) : 0 < funcI1 ρ := by
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · rw [funcI1_zero]
    exact zero_lt_one
  · have h := (radiusConvex_spec zero_lt_one zero_lt_one).2.2 ρ ⟨hpos, hρ⟩
    rw [funcI_one_zero_eq_neg_funcI1] at h
    linarith

/-- On `(radiusConvex 1 0, 1)`, `funcI1` is strictly negative. -/
theorem funcI1_neg_of_gt {ρ : ℝ} (hρ : radiusConvex 1 0 < ρ) (h1 : ρ < 1) : funcI1 ρ < 0 := by
  have hr_mem := (radiusConvex_spec zero_lt_one zero_lt_one).1
  have hr_le : radiusConvex 1 0 < 1 - Real.exp (-3) := by
    by_contra hge
    push Not at hge
    exact (funcI1_neg_on_Ico_exp _ ⟨hge, hr_mem.2⟩).ne funcI1_radiusConvex_one_zero
  by_cases hρ_le : ρ ≤ 1 - Real.exp (-3)
  · have hlt := strictAntiOn_funcI1_Icc ⟨hr_mem.1.le, hr_le.le⟩ ⟨(hr_mem.1.trans hρ).le, hρ_le⟩ hρ
    rwa [funcI1_radiusConvex_one_zero] at hlt
  · push Not at hρ_le
    exact funcI1_neg_on_Ico_exp ρ ⟨hρ_le.le, h1⟩

/-- Unique-root characterization of `funcI1` on `Set.Ico 0 1`:
`funcI1 ρ = 0 ↔ ρ = radiusConvex 1 0` for all `ρ ∈ [0, 1)`. -/
theorem funcI1_eq_zero_iff {ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 1) :
    funcI1 ρ = 0 ↔ ρ = radiusConvex 1 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ funcI1_radiusConvex_one_zero⟩
  rcases lt_trichotomy ρ (radiusConvex 1 0) with hlt | heq | hgt
  · exact absurd h0 (funcI1_pos_of_lt hρ.1 hlt).ne'
  · exact heq
  · exact absurd h0 (funcI1_neg_of_gt hgt hρ.2).ne

/-- Existence and uniqueness of the root of `funcI1` in `Set.Ico 0 1`. -/
theorem existsUnique_root_funcI1_Ico : ∃! ρ : ℝ, ρ ∈ Set.Ico 0 1 ∧ funcI1 ρ = 0 := by
  have hr := (radiusConvex_spec zero_lt_one zero_lt_one).1
  exact ⟨radiusConvex 1 0, ⟨⟨hr.1.le, hr.2⟩, funcI1_radiusConvex_one_zero⟩,
    fun ρ ⟨hρ, h0⟩ ↦ (funcI1_eq_zero_iff hρ).mp h0⟩

private lemma funcI1_3577_pos : 0 < funcI1 (3577 / 10000) := by
  have hlog := (neg_log_one_sub_bounds (x := 3577 / 10000) (by norm_num) (by norm_num) 8).2
  rw [funcI1_def]
  norm_num [Finset.sum_range_succ] at hlog ⊢
  linarith

private lemma funcI1_3579_neg : funcI1 (3579 / 10000) < 0 := by
  have hlog := (neg_log_one_sub_bounds (x := 3579 / 10000) (by norm_num) (by norm_num) 8).1
  rw [funcI1_def]
  norm_num [Finset.sum_range_succ] at hlog ⊢
  linarith

/-- Four-decimal rational enclosure `3577 / 10000 < radiusConvex 1 0 < 3579 / 10000`. -/
theorem radiusConvex_one_zero_bounds :
    3577 / 10000 < radiusConvex 1 0 ∧ radiusConvex 1 0 < 3579 / 10000 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact funcI1_3577_pos.ne' (heq ▸ funcI1_radiusConvex_one_zero)
    · exact (funcI1_neg_of_gt hlt (by norm_num)).not_gt funcI1_3577_pos
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact funcI1_3579_neg.ne (heq.symm ▸ funcI1_radiusConvex_one_zero)
    · exact (funcI1_pos_of_lt (by norm_num) hlt).not_gt funcI1_3579_neg

/-! ### 2. Starlikeness characteristic function $J(\rho)$ -/

/-- The single-parameter starlikeness characteristic function
$J(\rho) = \rho - \rho^2 + (2 - 3\rho)\ln(1 - \rho)$ for $\mathcal{G} = \mathcal{G}(1)$. -/
noncomputable def funcJ1 (ρ : ℝ) : ℝ :=
  ρ - ρ ^ 2 + (2 - 3 * ρ) * Real.log (1 - ρ)

theorem funcJ1_def (ρ : ℝ) :
    funcJ1 ρ = ρ - ρ ^ 2 + (2 - 3 * ρ) * Real.log (1 - ρ) := by rfl

/-- Specialization `funcJ 1 0 ρ = -2 * (2 - ρ) * funcJ1 ρ`. -/
theorem funcJ_one_zero_eq (ρ : ℝ) : funcJ 1 0 ρ = -2 * (2 - ρ) * funcJ1 ρ := by
  have hexp : (1 : ℝ) + 1 = (2 : ℝ) := by norm_num
  rw [funcJ_def, funcJ1_def, hexp, Real.rpow_two]
  ring

/-- `funcJ1` vanishes at `0` (in addition to `radiusStarlike 1 0`). -/
theorem funcJ1_zero : funcJ1 0 = 0 := by
  simp [funcJ1]

theorem continuousOn_funcJ1 : ContinuousOn funcJ1 (Set.Ico 0 1) := by
  unfold funcJ1
  intro ρ hρ
  have h1ρ : (1 - ρ : ℝ) ≠ 0 := by linarith [hρ.2]
  have hsub : ContinuousWithinAt (fun t ↦ 1 - t) (Set.Ico 0 1) ρ :=
    (continuous_const.sub continuous_id).continuousWithinAt
  have hlog : ContinuousWithinAt (fun t ↦ Real.log (1 - t)) (Set.Ico 0 1) ρ :=
    (Real.continuousAt_log h1ρ).continuousWithinAt.comp hsub (mapsTo_univ _ _)
  exact ((continuous_id.sub (continuous_id.pow 2)).continuousWithinAt).add
    (((continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt).mul hlog)

/-- `radiusStarlike 1 0` is a positive root of `funcJ1`. -/
theorem funcJ1_radiusStarlike_one_zero : funcJ1 (radiusStarlike 1 0) = 0 := by
  obtain ⟨hr_mem, hr_eq, _⟩ := radiusStarlike_spec zero_lt_one le_rfl zero_lt_one
  rw [funcJ_one_zero_eq] at hr_eq
  have hfac : -2 * (2 - radiusStarlike 1 0) ≠ 0 := by linarith [hr_mem.2]
  exact (mul_eq_zero.mp hr_eq).resolve_left hfac

/-- `radiusStarlike 1 0` is nonzero. -/
theorem radiusStarlike_one_zero_ne_zero : radiusStarlike 1 0 ≠ 0 :=
  (radiusStarlike_spec zero_lt_one le_rfl zero_lt_one).1.1.ne'

/-- Counterexample to literal root uniqueness of `funcJ1` on `Set.Ico 0 1`: both `0` and
`radiusStarlike 1 0` belong to `[0, 1)` and satisfy `funcJ1 ρ = 0`. -/
theorem not_existsUnique_root_funcJ1_Ico : ¬ ∃! ρ : ℝ, ρ ∈ Set.Ico 0 1 ∧ funcJ1 ρ = 0 := by
  rintro ⟨r, _, hr_uniq⟩
  have h0 : 0 = r := hr_uniq 0 ⟨⟨le_rfl, zero_lt_one⟩, funcJ1_zero⟩
  have hr_mem := (radiusStarlike_spec zero_lt_one le_rfl zero_lt_one).1
  have hrs : radiusStarlike 1 0 = r :=
    hr_uniq (radiusStarlike 1 0) ⟨⟨hr_mem.1.le, hr_mem.2⟩, funcJ1_radiusStarlike_one_zero⟩
  exact radiusStarlike_one_zero_ne_zero (hrs.trans h0.symm)

private noncomputable def derivFuncJ1 (ρ : ℝ) : ℝ :=
  (2 * ρ ^ 2 - 1) / (1 - ρ) - 3 * Real.log (1 - ρ)

private lemma hasDerivAt_funcJ1 {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt funcJ1 (derivFuncJ1 ρ) ρ := by
  unfold funcJ1 derivFuncJ1
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 - 3 * t) (-3) ρ := by
    simpa using ((hasDerivAt_id' ρ).const_mul 3).const_sub 2
  refine (((hasDerivAt_id' ρ).sub (hasDerivAt_pow 2 ρ)).add
    (hlin.mul (hasDerivAt_log_one_sub hρ))).congr_deriv ?_
  field_simp [h1ρ]
  ring

private lemma hasDerivAt_derivFuncJ1 {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt derivFuncJ1 ((2 + ρ - 2 * ρ ^ 2) / (1 - ρ) ^ 2) ρ := by
  unfold derivFuncJ1
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 - 1) (4 * ρ) ρ := by
    refine (((hasDerivAt_pow 2 ρ).const_mul 2).sub_const 1).congr_deriv ?_
    ring
  have hquot : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2 - 1) / (1 - t))
      ((4 * ρ * (1 - ρ) - (2 * ρ ^ 2 - 1) * (-1)) / (1 - ρ) ^ 2) ρ :=
    hnum.div (hasDerivAt_one_sub ρ) h1ρ
  refine (hquot.sub ((hasDerivAt_log_one_sub hρ).const_mul 3)).congr_deriv ?_
  field_simp [h1ρ]
  ring

private lemma strictMonoOn_derivFuncJ1_Ioo : StrictMonoOn derivFuncJ1 (Set.Ioo 0 1) := by
  have hdiff : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ derivFuncJ1 ρ :=
    fun ρ hρ ↦ (hasDerivAt_derivFuncJ1 hρ.2).differentiableAt
  have hcont : ContinuousOn derivFuncJ1 (Set.Ioo 0 1) :=
    fun ρ hρ ↦ (hdiff ρ hρ).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hcont fun ρ hρ ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hρ
  rw [(hasDerivAt_derivFuncJ1 hρ.2).deriv]
  have hnum : 0 < 2 + ρ - 2 * ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hden : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ.2)
  exact div_pos hnum hden

private lemma eq_of_mem_Ioo_of_funcJ1_eq_zero {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1)
    (hr₂ : r₂ ∈ Set.Ioo 0 1) (hz₁ : funcJ1 r₁ = 0) (hz₂ : funcJ1 r₂ = 0) : r₁ = r₂ := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · exact (this hr₂ hr₁ hz₂ hz₁ hgt).symm
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope funcJ1 derivFuncJ1 hr₁.1
    (continuousOn_funcJ1.mono (Set.Icc_subset_Ico_right hr₁.2))
    fun x hx ↦ hasDerivAt_funcJ1 (hx.2.trans hr₁.2)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope funcJ1 derivFuncJ1 hlt
    (continuousOn_funcJ1.mono
      (fun x hx ↦ ⟨(hr₁.1.trans_le hx.1).le, hx.2.trans_lt hr₂.2⟩))
    fun x hx ↦ hasDerivAt_funcJ1 (hx.2.trans hr₂.2)
  rw [hz₁, funcJ1_zero, sub_zero, zero_div] at hc₁_eq
  rw [hz₂, hz₁, sub_self, zero_div] at hc₂_eq
  have hc₁_Ioo : c₁ ∈ Set.Ioo 0 1 := ⟨hc₁_mem.1, hc₁_mem.2.trans hr₁.2⟩
  have hc₂_Ioo : c₂ ∈ Set.Ioo 0 1 := ⟨hr₁.1.trans hc₂_mem.1, hc₂_mem.2.trans hr₂.2⟩
  have hc_lt : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
  have hmono := strictMonoOn_derivFuncJ1_Ioo hc₁_Ioo hc₂_Ioo hc_lt
  linarith

/-- Unique-root characterization of `funcJ1` on `Set.Ioo 0 1`:
`funcJ1 ρ = 0 ↔ ρ = radiusStarlike 1 0` for all `ρ ∈ (0, 1)`. -/
theorem funcJ1_eq_zero_iff {ρ : ℝ} (hρ : ρ ∈ Set.Ioo 0 1) :
    funcJ1 ρ = 0 ↔ ρ = radiusStarlike 1 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ funcJ1_radiusStarlike_one_zero⟩
  exact eq_of_mem_Ioo_of_funcJ1_eq_zero hρ
    (radiusStarlike_spec zero_lt_one le_rfl zero_lt_one).1 h0 funcJ1_radiusStarlike_one_zero

/-- Existence and uniqueness of the root of `funcJ1` on the open interval `Set.Ioo 0 1`. -/
theorem existsUnique_root_funcJ1_Ioo : ∃! ρ : ℝ, ρ ∈ Set.Ioo 0 1 ∧ funcJ1 ρ = 0 := by
  have hr := (radiusStarlike_spec zero_lt_one le_rfl zero_lt_one).1
  exact ⟨radiusStarlike 1 0, ⟨hr, funcJ1_radiusStarlike_one_zero⟩,
    fun ρ ⟨hρ, h0⟩ ↦ (funcJ1_eq_zero_iff hρ).mp h0⟩

/-- On `(0, radiusStarlike 1 0)`, `funcJ1` is strictly negative. -/
theorem funcJ1_neg_of_lt {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ < radiusStarlike 1 0) : funcJ1 ρ < 0 := by
  obtain ⟨hr_mem, _, hpos⟩ := radiusStarlike_spec zero_lt_one le_rfl zero_lt_one
  have hJ := hpos ρ ⟨h0, hρ⟩
  rw [funcJ_one_zero_eq] at hJ
  have h2ρ : 0 < 2 - ρ := by linarith [hρ, hr_mem.2]
  nlinarith

/-- On `(radiusStarlike 1 0, 1)`, `funcJ1` is strictly positive. -/
theorem funcJ1_pos_of_gt {ρ : ℝ} (hρ : radiusStarlike 1 0 < ρ) (h1 : ρ < 1) : 0 < funcJ1 ρ := by
  have hr_mem := (radiusStarlike_spec zero_lt_one le_rfl zero_lt_one).1
  have hρ0 : 0 < ρ := hr_mem.1.trans hρ
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hneg
  · exact hρ.ne' ((funcJ1_eq_zero_iff ⟨hρ0, h1⟩).mp h0)
  · set t : ℝ := max ((ρ + 1) / 2) (1 - Real.exp (-4))
    have ht_gt_ρ : ρ < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht_lt_1 : t < 1 := max_lt (by linarith) (by linarith [Real.exp_pos (-4)])
    have ht_ge_exp : 1 - Real.exp (-4) ≤ t := le_max_right _ _
    have hexp4_gt : (16 : ℝ) < Real.exp 4 := by
      have he1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hp4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [Real.exp_one_pow 4] at hp4
      norm_num at hp4
      exact hp4
    have hexp_neg4_lt : Real.exp (-4) < 1 / 16 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) hexp4_gt
    have ht_gt_56 : 5 / 6 < t := by linarith
    have hlog_le : Real.log (1 - t) ≤ -4 := by
      calc
        Real.log (1 - t) ≤ Real.log (Real.exp (-4)) :=
          Real.log_le_log (sub_pos.mpr ht_lt_1) (by linarith)
        _ = -4 := Real.log_exp (-4)
    have hft_pos : 0 < funcJ1 t := by
      rw [funcJ1_def]
      have ht_quad : 0 < t - t ^ 2 := by nlinarith [hρ0.trans ht_gt_ρ, ht_lt_1]
      have hcoef : 2 - 3 * t < -(1 / 2 : ℝ) := by linarith
      nlinarith
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc ht_gt_ρ.le
      (continuousOn_funcJ1.mono (fun x hx ↦ ⟨(hρ0.trans_le hx.1).le, hx.2.trans_lt ht_lt_1⟩))
      ⟨hneg.le, hft_pos.le⟩
    have hr₂_Ioo : r₂ ∈ Set.Ioo 0 1 := ⟨hρ0.trans_le hr₂_mem.1, hr₂_mem.2.trans_lt ht_lt_1⟩
    have heq := (funcJ1_eq_zero_iff hr₂_Ioo).mp hr₂_eq
    linarith [hr₂_mem.1]

private lemma funcJ1_5697_neg : funcJ1 (5697 / 10000) < 0 := by
  have hlog := (neg_log_one_sub_bounds (x := 5697 / 10000) (by norm_num) (by norm_num) 14).1
  rw [funcJ1_def]
  norm_num [Finset.sum_range_succ] at hlog ⊢
  linarith

private lemma funcJ1_5699_pos : 0 < funcJ1 (5699 / 10000) := by
  have hlog := (neg_log_one_sub_bounds (x := 5699 / 10000) (by norm_num) (by norm_num) 14).2
  rw [funcJ1_def]
  norm_num [Finset.sum_range_succ] at hlog ⊢
  linarith

/-- Four-decimal rational enclosure `5697 / 10000 < radiusStarlike 1 0 < 5699 / 10000`. -/
theorem radiusStarlike_one_zero_bounds :
    5697 / 10000 < radiusStarlike 1 0 ∧ radiusStarlike 1 0 < 5699 / 10000 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact funcJ1_5697_neg.ne (heq ▸ funcJ1_radiusStarlike_one_zero)
    · exact (funcJ1_pos_of_gt hlt (by norm_num)).not_gt funcJ1_5697_neg
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact funcJ1_5699_pos.ne' (heq.symm ▸ funcJ1_radiusStarlike_one_zero)
    · exact (funcJ1_neg_of_lt (by norm_num) hlt).not_gt funcJ1_5699_pos

/-! ### 3. Close-to-convexity characteristic function $K(\rho) = 1 + \ln(1 - \rho)$ -/

/-- The single-parameter close-to-convexity characteristic function $K(\rho) = 1 + \ln(1 - \rho)$
for $\mathcal{G} = \mathcal{G}(1)$. -/
noncomputable def funcK1 (ρ : ℝ) : ℝ :=
  1 + Real.log (1 - ρ)

theorem funcK1_def (ρ : ℝ) : funcK1 ρ = 1 + Real.log (1 - ρ) := by rfl

/-- Specialization `funcK 1 0 ρ = funcK1 ρ`. -/
theorem funcK_one_zero_eq_funcK1 (ρ : ℝ) : funcK 1 0 ρ = funcK1 ρ := by
  rw [funcK_def, funcK1_def, Real.rpow_one]
  ring

theorem funcK1_zero : funcK1 0 = 1 := by
  simp [funcK1]

theorem continuousOn_funcK1 : ContinuousOn funcK1 (Set.Ico 0 1) := by
  have heq : funcK1 = funcK 1 0 := by
    ext ρ
    exact (funcK_one_zero_eq_funcK1 ρ).symm
  rw [heq]
  exact continuousOn_funcK 1 0

/-- `radiusCloseToConvex 1 0` is a root of `funcK1`. -/
theorem funcK1_radiusCloseToConvex_one_zero : funcK1 (radiusCloseToConvex 1 0) = 0 := by
  have h := (radiusCloseToConvex_spec zero_lt_one zero_lt_one).2.1
  rwa [funcK_one_zero_eq_funcK1] at h

/-- Closed form `radiusCloseToConvex 1 0 = 1 - Real.exp (-1)`. -/
theorem radiusCloseToConvex_one_zero : radiusCloseToConvex 1 0 = 1 - Real.exp (-1) := by
  have hr_mem := (radiusCloseToConvex_spec zero_lt_one zero_lt_one).1
  have h0 := funcK1_radiusCloseToConvex_one_zero
  rw [funcK1_def] at h0
  have hlog : Real.log (1 - radiusCloseToConvex 1 0) = -1 := by linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log (sub_pos.mpr hr_mem.2)] at hexp
  linarith

/-- On `[0, radiusCloseToConvex 1 0)`, `funcK1` is strictly positive. -/
theorem funcK1_pos_of_lt {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < radiusCloseToConvex 1 0) :
    0 < funcK1 ρ := by
  have h := (radiusCloseToConvex_spec zero_lt_one zero_lt_one).2.2 ρ ⟨h0, hρ⟩
  rwa [funcK_one_zero_eq_funcK1] at h

/-- On `(radiusCloseToConvex 1 0, 1)`, `funcK1` is strictly negative. -/
theorem funcK1_neg_of_gt {ρ : ℝ} (hρ : radiusCloseToConvex 1 0 < ρ) (h1 : ρ < 1) :
    funcK1 ρ < 0 := by
  rw [radiusCloseToConvex_one_zero] at hρ
  rw [funcK1_def]
  have hlt : 1 - ρ < Real.exp (-1) := by linarith
  have hlog : Real.log (1 - ρ) < -1 := by
    calc
      Real.log (1 - ρ) < Real.log (Real.exp (-1)) := Real.log_lt_log (sub_pos.mpr h1) hlt
      _ = -1 := Real.log_exp (-1)
  linarith

/-- Unique-root characterization of `funcK1` on `Set.Ico 0 1`:
`funcK1 ρ = 0 ↔ ρ = radiusCloseToConvex 1 0` for all `ρ ∈ [0, 1)`. -/
theorem funcK1_eq_zero_iff {ρ : ℝ} (hρ : ρ ∈ Set.Ico 0 1) :
    funcK1 ρ = 0 ↔ ρ = radiusCloseToConvex 1 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ funcK1_radiusCloseToConvex_one_zero⟩
  rcases lt_trichotomy ρ (radiusCloseToConvex 1 0) with hlt | heq | hgt
  · exact absurd h0 (funcK1_pos_of_lt hρ.1 hlt).ne'
  · exact heq
  · exact absurd h0 (funcK1_neg_of_gt hgt hρ.2).ne

/-- Existence and uniqueness of the root of `funcK1` in `Set.Ico 0 1`. -/
theorem existsUnique_root_funcK1_Ico : ∃! ρ : ℝ, ρ ∈ Set.Ico 0 1 ∧ funcK1 ρ = 0 := by
  have hr := (radiusCloseToConvex_spec zero_lt_one zero_lt_one).1
  exact ⟨radiusCloseToConvex 1 0, ⟨⟨hr.1.le, hr.2⟩, funcK1_radiusCloseToConvex_one_zero⟩,
    fun ρ ⟨hρ, h0⟩ ↦ (funcK1_eq_zero_iff hρ).mp h0⟩

/-- Four-decimal rational enclosure `6321 / 10000 < radiusCloseToConvex 1 0 < 6322 / 10000`. -/
theorem radiusCloseToConvex_one_zero_bounds :
    6321 / 10000 < radiusCloseToConvex 1 0 ∧ radiusCloseToConvex 1 0 < 6322 / 10000 := by
  rw [radiusCloseToConvex_one_zero, Real.exp_neg]
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hinv_hi : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he_lo
  have hinv_lo : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ :=
    inv_strictAnti₀ (Real.exp_pos 1) he_hi
  refine ⟨?_, ?_⟩ <;> linarith [show (2.7182818283 : ℝ)⁻¹ < 3679 / 10000 by norm_num,
    show (3678 / 10000 : ℝ) < (2.7182818286 : ℝ)⁻¹ by norm_num]

end Papers.arxiv_2406_13328
