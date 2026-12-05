module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2408_01913.Potential

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2408_01913.SobolevNorm

/-!
# Induction Parameters and Exponent-Comparison Toolkit

This module formalizes the multi-scale induction parameter sequences `δ_s` and `N_s` of
`arXiv:2408.01913v1`, together with a unified exponent-comparison toolkit establishing all
scale and resonance inequalities used across the base step, induction step, localization,
integrated density of states, and absence of eigenvalues.

## Main declarations

* `deltaSeq`, `scaleN`: the induction sequences `δ_s` and `N_s`.
* `gamma_le_half_of_isDiophantine`: Diophantine frequencies in `ℝ^d` (`d ≥ 1`) satisfy
  `γ ≤ 1 / 2`.
* `deltaSeq_closed_form`, `deltaSeq_strictAnti`,
  `deltaSeq_tendsto_zero`, `scaleN_strictMono`,
  `scaleN_tendsto_atTop`: monotonicity, closed form, and asymptotics of `δ_s` and `N_s`.
* `delta_scale_ineq`, `exists_delta_scale_ineq`,
  `exists_delta_scale_ineq_succ`: master exponent-comparison lemmas reducing products of
  powers of `N_{s-1}, N_s, N_{s+1}, δ_s, δ_{s+1}` to linear inequalities in the exponent of
  `γ / δ_s`.
* `superexp_delta_lt_one`, `two_pow_delta_half_lt_one`,
  `scaleN_five_lt_div_ten`, `diophantine_sep_gt_scaleN_five`,
  `diophantine_lower_bound_cube`, `diophantine_lower_bound_fifth`,
  `resolvent_decay_bound`, `scaleN_smoothing_bound`,
  `step2_perturbation_bound_c1`, `step2_perturbation_bound_c2`,
  `leftInv_perturbation_bound`, `psqs_sobolev_bound`,
  `good_sobolev_bound`, `good_zero_bound`,
  `good_prev_zero_bound`, `summable_scaleN_mul_deltaSeq`,
  `loc_decay_bound`, `errata_loc_decay_bound_counterexample`,
  `errata_loc_decay_bound_amo_counterexample`, `dyn_loc_decay_bound`,
  `loc_annulus_decay_bound`: all paper-specific parameter inequalities and counterexamples.

## Source correspondence

Formalizes the induction parameters `\eqref{indpa}` (Section 2 and Section 4.1) and the parameter
inequalities used throughout Sections 4–8 (including lines 898, 916, 1032, 1408, 1707, 1810, 1834,
1896, 1971, 2014, 2113, 2151, 2156, 2261, 2522, 2569, 2644, 2669, 2719, 2724, 2804, 2845, 3015,
3047, 3122, 3127) of Yunfeng Shi and Li Wen, *Green's function estimates for quasi-periodic
operators on $\mathbb{Z}^d$ with power-law long-range hopping* (`arXiv:2408.01913v1`).

## Formalization notes

In `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), lines 2719/2724 (`-α₁ + 2 d`) and lines
3122/3127 (`-α₁ + d`, Theorem `\ref{aps}`) assert the intermediate decay bound
`(N_s^{29})^{-α₁ + 2d} ζ_s^{α₁} δ_s^{-14/3} < δ_s^{α₁ / 36}` (resp. `-α₁ + d`, used solely to
conclude convergence to `0` as `s → ∞`). Because `N_s ≈ (γ / δ_s)^{1 / (900 τ)}` carries a
factor of `1 / τ` in the exponent, the left-hand side decays like
`δ_s^{(24 α₁ - 58 d)/(900 τ) - 14/3}` (resp. `(24 α₁ - 29 d)/(900 τ) - 14/3`), and
`24 / (900 τ) ≤ 24 / 900 = 2 / 75 < 1 / 36` holds for every `τ ≥ 1`, so `δ_{s+1}^{α₁ / 36}`
is strictly smaller than the left-hand side for all `s : ℕ` when `ε₀` is sufficiently small
(`errata_loc_decay_bound_counterexample` and concrete `d = 1, τ = 2, γ = 1 / 4, α₁ = 5000, C = 1`
corollary `errata_loc_decay_bound_amo_counterexample`). Replacing `δ_s^{α₁ / 36}` with
`δ_s^{α₁ / (45 τ)}` (`loc_decay_bound`) restores the strict inequality for all
`0 < d < α₀ < τ`, `α₁ > 2200 τ` while preserving convergence to `0` as `s → ∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open Filter Set Topology

/-! ### 1. Induction Parameter Definitions and Basic Properties -/

/-- The resonance-strength sequence `δ_s` defined recursively by `δ_0 = ε₀^{1/30}` and
`δ_{s+1} = γ * (δ_s / γ)^{30}` (equivalently `γ / δ_{s+1} = (γ / δ_s)^{30}`). -/
def deltaSeq (γ ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀ ^ ((1 : ℝ) / 30)
  | s + 1 => γ * (deltaSeq γ ε₀ s / γ) ^ (30 : ℕ)

@[simp, grind =] theorem deltaSeq_zero (γ ε₀ : ℝ) :
    deltaSeq γ ε₀ 0 = ε₀ ^ ((1 : ℝ) / 30) := by rfl

@[simp, grind =] theorem deltaSeq_succ (γ ε₀ : ℝ) (s : ℕ) :
    deltaSeq γ ε₀ (s + 1) = γ * (deltaSeq γ ε₀ s / γ) ^ (30 : ℕ) := by rfl

/-- The resonant-block scale sequence `N_s` defined by `N_0 = 1` and
`N_{s+1} = ⌊(γ / δ_s)^{1 / (30 τ)}⌋`. -/
def scaleN (τ γ ε₀ : ℝ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => Nat.floor ((γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)))

@[simp, grind =] theorem scaleN_zero (τ γ ε₀ : ℝ) : scaleN τ γ ε₀ 0 = 1 := by rfl

@[simp, grind =] theorem scaleN_succ (τ γ ε₀ : ℝ) (s : ℕ) :
    scaleN τ γ ε₀ (s + 1) = Nat.floor ((γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ))) := by rfl

/-- Any Diophantine frequency vector `ω ∈ DC_{τ, γ}` in dimension `d ≥ 1` satisfies `γ ≤ 1 / 2`. -/
theorem gamma_le_half_of_isDiophantine {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} {ω : Fin d → ℝ}
    (hω : IsDiophantine τ γ ω) : γ ≤ 1 / 2 := by
  classical
  let e₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have he₀ : e₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₀] using congrFun h ⟨0, hd⟩)
  have hnorm : ‖e₀‖ = 1 := by
    rw [Pi.norm_def]
    have hsup : Finset.univ.sup (fun i : Fin d ↦ ‖e₀ i‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · by_cases hi : i = ⟨0, hd⟩
        · subst hi; simp [e₀]
        · simp [e₀, Pi.single_eq_of_ne hi]
      · exact (by simp [e₀] : (1 : NNReal) = ‖e₀ ⟨0, hd⟩‖₊).trans_le
          (Finset.le_sup (f := fun i : Fin d ↦ ‖e₀ i‖₊) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))
    simp [hsup]
  have hdio := (isDiophantine_def τ γ ω).mp hω |>.2 e₀ he₀
  rw [hnorm, Real.one_rpow, div_one] at hdio
  exact hdio.trans (torusRealNorm_le_half _)

/-- Positivity of `deltaSeq γ ε₀ s` whenever `0 < γ` and `0 < ε₀`. -/
theorem deltaSeq_pos {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (s : ℕ) :
    0 < deltaSeq γ ε₀ s := by
  induction s with
  | zero => exact Real.rpow_pos_of_pos hε₀ _
  | succ s ih => rw [deltaSeq_succ]; positivity

/-- Closed form `γ / δ_s = (γ / δ_0)^{30^s}` for all `s : ℕ`. -/
theorem deltaSeq_closed_form {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (s : ℕ) :
    γ / deltaSeq γ ε₀ s = (γ / deltaSeq γ ε₀ 0) ^ (30 ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hds := (deltaSeq_pos hγ hε₀ s).ne'
    have hγn := hγ.ne'
    rw [deltaSeq_succ, pow_succ 30 s, pow_mul, ← ih, div_pow, div_pow]
    field_simp [hγn, hds]

/-- Equivalent closed form `δ_s = γ / (γ / δ_0)^{30^s}`. -/
theorem deltaSeq_eq_gamma_div {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (s : ℕ) :
    deltaSeq γ ε₀ s = γ / (γ / deltaSeq γ ε₀ 0) ^ (30 ^ s) := by
  have hds := (deltaSeq_pos hγ hε₀ s).ne'
  rw [← deltaSeq_closed_form hγ hε₀ s, div_div_cancel₀ hγ.ne']

/-- Step ratio identity `γ / δ_{s+1} = (γ / δ_s)^{30}`. -/
theorem ratio_deltaSeq_succ {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (s : ℕ) :
    γ / deltaSeq γ ε₀ (s + 1) = (γ / deltaSeq γ ε₀ s) ^ (30 : ℕ) := by
  rw [deltaSeq_closed_form hγ hε₀ (s + 1), deltaSeq_closed_form hγ hε₀ s, pow_succ, pow_mul]

/-- If `1 < γ / δ_0`, then `1 < γ / δ_s` for all `s : ℕ`. -/
theorem one_lt_ratio_deltaSeq {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h1 : 1 < γ / deltaSeq γ ε₀ 0) (s : ℕ) : 1 < γ / deltaSeq γ ε₀ s := by
  rw [deltaSeq_closed_form hγ hε₀ s]
  exact one_lt_pow₀ h1 (by positivity)

/-- Monotonicity of the ratio `γ / δ_0 ≤ γ / δ_s` whenever `1 ≤ γ / δ_0`. -/
theorem ratio_zero_le_ratio_deltaSeq {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h1 : 1 ≤ γ / deltaSeq γ ε₀ 0) (s : ℕ) :
    γ / deltaSeq γ ε₀ 0 ≤ γ / deltaSeq γ ε₀ s := by
  rw [deltaSeq_closed_form hγ hε₀ s]
  exact le_self_pow₀ h1 (by positivity)

/-- If `δ_0 < γ`, then `δ_s < γ` for all `s : ℕ`. -/
theorem deltaSeq_lt_gamma {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) : deltaSeq γ ε₀ s < γ := by
  have h1 : 1 < γ / deltaSeq γ ε₀ 0 := (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0
  have hs := one_lt_ratio_deltaSeq hγ hε₀ h1 s
  exact (one_lt_div (deltaSeq_pos hγ hε₀ s)).mp hs

/-- If `γ ≤ 1` and `δ_0 < γ`, then `δ_s < 1` for all `s : ℕ`. -/
theorem deltaSeq_lt_one {γ ε₀ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) : deltaSeq γ ε₀ s < 1 :=
  (deltaSeq_lt_gamma hγ hε₀ h0 s).trans_le hγ1

/-- Strict one-step decay `δ_{s+1} < δ_s` when `δ_0 < γ`. -/
theorem deltaSeq_succ_lt {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) : deltaSeq γ ε₀ (s + 1) < deltaSeq γ ε₀ s := by
  have hds := deltaSeq_pos hγ hε₀ s
  have hlt : deltaSeq γ ε₀ s / γ < 1 := (div_lt_one hγ).mpr (deltaSeq_lt_gamma hγ hε₀ h0 s)
  have hpos : 0 < deltaSeq γ ε₀ s / γ := div_pos hds hγ
  rw [deltaSeq_succ]
  calc γ * (deltaSeq γ ε₀ s / γ) ^ (30 : ℕ)
      < γ * (deltaSeq γ ε₀ s / γ) := by
        gcongr
        exact pow_lt_self_of_lt_one₀ hpos hlt (by norm_num)
    _ = deltaSeq γ ε₀ s := mul_div_cancel₀ _ hγ.ne'

/-- `deltaSeq γ ε₀` is strictly antitone when `δ_0 < γ`. -/
theorem deltaSeq_strictAnti {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) : StrictAnti (deltaSeq γ ε₀) :=
  strictAnti_nat_of_succ_lt (deltaSeq_succ_lt hγ hε₀ h0)

/-- `deltaSeq γ ε₀` is antitone when `δ_0 < γ`. -/
theorem deltaSeq_antitone {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) : Antitone (deltaSeq γ ε₀) :=
  (deltaSeq_strictAnti hγ hε₀ h0).antitone

private lemma le_thirty_pow (s : ℕ) : s ≤ 30 ^ s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have : 1 ≤ 30 ^ s := Nat.one_le_pow s 30 (by norm_num)
    rw [pow_succ]; omega

/-- `deltaSeq γ ε₀ s → 0` as `s → ∞` whenever `δ_0 < γ`. -/
theorem deltaSeq_tendsto_zero {γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) : Tendsto (deltaSeq γ ε₀) atTop (nhds 0) := by
  have hq0 : 0 ≤ deltaSeq γ ε₀ 0 / γ := div_nonneg (deltaSeq_pos hγ hε₀ 0).le hγ.le
  have hq1 : deltaSeq γ ε₀ 0 / γ < 1 := (div_lt_one hγ).mpr h0
  have hgeom : Tendsto (fun s : ℕ ↦ γ * (deltaSeq γ ε₀ 0 / γ) ^ s) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul γ
  refine squeeze_zero (fun s ↦ (deltaSeq_pos hγ hε₀ s).le) (fun s ↦ ?_) hgeom
  rw [deltaSeq_eq_gamma_div hγ hε₀ s, div_eq_mul_inv, ← inv_pow, inv_div]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (le_thirty_pow s)) hγ.le

/-- Upper bound `N_{s+1} ≤ (γ / δ_s)^{1 / (30 τ)}`. -/
theorem scaleN_le_rpow {τ γ ε₀ : ℝ} (hγ : 0 < γ) (hε₀ : 0 < ε₀) (s : ℕ) :
    (scaleN τ γ ε₀ (s + 1) : ℝ) ≤ (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) := by
  rw [scaleN_succ]
  exact Nat.floor_le (Real.rpow_nonneg (div_pos hγ (deltaSeq_pos hγ hε₀ s)).le _)

/-- Lower bound `1 ≤ N_s` for all `s : ℕ` whenever `0 < τ` and `δ_0 < γ`. -/
theorem scaleN_pos {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) : 0 < scaleN τ γ ε₀ s := by
  cases s with
  | zero => simp
  | succ s =>
    rw [scaleN_succ]
    refine Nat.floor_pos.mpr ?_
    have h1 : 1 ≤ γ / deltaSeq γ ε₀ s :=
      (one_lt_ratio_deltaSeq hγ hε₀ ((one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0) s).le
    exact Real.one_le_rpow h1 (by positivity)

/-- Two-sided floor bound `(γ / δ_s)^{1 / (30 τ)} ≤ 2 * N_{s+1}` when `δ_0 < γ`. -/
theorem rpow_le_two_mul_scaleN {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) ≤ 2 * (scaleN τ γ ε₀ (s + 1) : ℝ) := by
  have hpos : 1 ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hlt : (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) < (scaleN τ γ ε₀ (s + 1) : ℝ) + 1 := by
    rw [scaleN_succ]; exact Nat.lt_floor_add_one _
  linarith

/-- Uniform upper bound `N_s ≤ (γ / δ_s)^{1 / (900 τ)}` valid for all `s : ℕ`. -/
theorem scaleN_le_rpow_self {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (scaleN τ γ ε₀ s : ℝ) ≤ (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (900 * τ)) := by
  cases s with
  | zero =>
    rw [scaleN_zero, Nat.cast_one]
    have h1 : 1 ≤ γ / deltaSeq γ ε₀ 0 := ((one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0).le
    exact Real.one_le_rpow h1 (by positivity)
  | succ s =>
    refine (scaleN_le_rpow hγ hε₀ s).trans_eq ?_
    rw [ratio_deltaSeq_succ hγ hε₀ s, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos hγ (deltaSeq_pos hγ hε₀ s)).le]
    congr 1
    field_simp [hτ.ne']
    norm_num

/-- Uniform upper bound `N_{s-1} ≤ (γ / δ_s)^{1 / (27000 τ)}` for all `s ≥ 1`. -/
theorem scaleN_pred_le_rpow_self {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (scaleN τ γ ε₀ s : ℝ) ≤ (γ / deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / (27000 * τ)) := by
  refine (scaleN_le_rpow_self hτ hγ hε₀ h0 s).trans_eq ?_
  rw [ratio_deltaSeq_succ hγ hε₀ s, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_pos hγ (deltaSeq_pos hγ hε₀ s)).le]
  congr 1
  field_simp [hτ.ne']
  norm_num

/-- Lower bound `(1 / 2) * (γ / δ_{s+1})^{1 / (900 τ)} ≤ N_{s+1}` for all `s : ℕ`. -/
theorem half_rpow_self_le_scaleN_succ {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h0 : deltaSeq γ ε₀ 0 < γ) (s : ℕ) :
    (1 / 2) * (γ / deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / (900 * τ)) ≤
      (scaleN τ γ ε₀ (s + 1) : ℝ) := by
  have h1 := rpow_le_two_mul_scaleN hτ hγ hε₀ h0 s
  have heq : (γ / deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / (900 * τ)) =
      (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) := by
    rw [ratio_deltaSeq_succ hγ hε₀ s, ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos hγ (deltaSeq_pos hγ hε₀ s)).le]
    congr 1
    field_simp [hτ.ne']
    norm_num
  rw [heq]; linarith

/-- Strict monotonicity of `scaleN τ γ ε₀` when `2 ^ (30 * τ) ≤ γ / δ_0`. -/
theorem scaleN_strictMono {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h2 : (2 : ℝ) ^ (30 * τ) ≤ γ / deltaSeq γ ε₀ 0) : StrictMono (scaleN τ γ ε₀) := by
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ (30 * τ) := Real.one_lt_rpow (by norm_num) (by positivity)
  have h1 : 1 < γ / deltaSeq γ ε₀ 0 := h2gt.trans_le h2
  have h0 : deltaSeq γ ε₀ 0 < γ := (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mp h1
  refine strictMono_nat_of_lt_succ fun s ↦ ?_
  cases s with
  | zero =>
    rw [scaleN_zero, scaleN_succ]
    refine Nat.lt_of_lt_of_le (by norm_num : 1 < 2) (Nat.le_floor ?_)
    calc (2 : ℝ) = ((2 : ℝ) ^ (30 * τ)) ^ ((1 : ℝ) / (30 * τ)) := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp [hτ.ne']; simp
      _ ≤ (γ / deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / (30 * τ)) :=
          Real.rpow_le_rpow (by positivity) h2 (by positivity)
  | succ s =>
    have hX : 2 ≤ (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (30 * τ)) ^ ((1 : ℝ) / (30 * τ)) := by
            rw [← Real.rpow_mul (by norm_num)]; field_simp [hτ.ne']; simp
        _ ≤ (γ / deltaSeq γ ε₀ 0) ^ ((1 : ℝ) / (30 * τ)) :=
            Real.rpow_le_rpow (by positivity) h2 (by positivity)
        _ ≤ (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) :=
            Real.rpow_le_rpow (by positivity) (ratio_zero_le_ratio_deltaSeq hγ hε₀ h1.le s)
              (by positivity)
    have hpow : (γ / deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / (30 * τ)) =
        ((γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ))) ^ (30 : ℕ) := by
      rw [ratio_deltaSeq_succ hγ hε₀ s, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_pos hγ (deltaSeq_pos hγ hε₀ s)).le,
        ← Real.rpow_natCast _ 30, ← Real.rpow_mul (div_pos hγ (deltaSeq_pos hγ hε₀ s)).le,
        mul_comm]
    have hgt : (scaleN τ γ ε₀ (s + 1) : ℝ) + 1 ≤
        (γ / deltaSeq γ ε₀ (s + 1)) ^ ((1 : ℝ) / (30 * τ)) := by
      have hle := scaleN_le_rpow (τ := τ) hγ hε₀ s
      have hpos : 0 < (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ)) := by linarith
      set u : ℝ := (γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ))
      have hu2 : 2 * u ≤ u ^ (30 : ℕ) := by
        have h1u : (2 : ℝ) ≤ u ^ (29 : ℕ) :=
          le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (29 : ℕ)) (pow_le_pow_left₀ (by norm_num) hX 29)
        calc 2 * u ≤ u ^ (29 : ℕ) * u := mul_le_mul_of_nonneg_right h1u hpos.le
          _ = u ^ (30 : ℕ) := by ring
      rw [hpow]; linarith
    have hfloor : scaleN τ γ ε₀ (s + 1) + 1 ≤ scaleN τ γ ε₀ (s + 1 + 1) := by
      rw [scaleN_succ]
      exact Nat.le_floor (by push_cast; exact hgt)
    omega

/-- `scaleN τ γ ε₀ s → ∞` as `s → ∞` when `2 ^ (30 * τ) ≤ γ / δ_0`. -/
theorem scaleN_tendsto_atTop {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (h2 : (2 : ℝ) ^ (30 * τ) ≤ γ / deltaSeq γ ε₀ 0) :
    Tendsto (scaleN τ γ ε₀) atTop atTop :=
  (scaleN_strictMono hτ hγ hε₀ h2).tendsto_atTop

/-! ### 2. Master Exponent-Comparison Toolkit -/

/-- For any threshold `B : ℝ` and `γ > 0`, there exists `ε_bound > 0` such that every
`ε₀ ∈ (0, ε_bound]` satisfies `B < γ / δ_0` and `δ_0 < γ`. -/
theorem exists_eps_bound_of_ratio_bound {γ : ℝ} (hγ : 0 < γ) (B : ℝ) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound →
      B < γ / deltaSeq γ ε₀ 0 ∧ deltaSeq γ ε₀ 0 < γ := by
  let M : ℝ := max 1 B + 1
  have hM1 : 1 < M := by dsimp only [M]; linarith [le_max_left (1 : ℝ) B]
  have hMB : B < M := by dsimp only [M]; linarith [le_max_right (1 : ℝ) B]
  have hMpos : 0 < M := zero_lt_one.trans hM1
  refine ⟨(γ / M) ^ (30 : ℕ), by positivity, fun ε₀ hε₀ hle ↦ ?_⟩
  have hd0 : deltaSeq γ ε₀ 0 ≤ γ / M := by
    rw [deltaSeq_zero]
    calc ε₀ ^ ((1 : ℝ) / 30) ≤ ((γ / M) ^ (30 : ℕ)) ^ ((1 : ℝ) / 30) :=
          Real.rpow_le_rpow hε₀.le hle (by positivity)
      _ = γ / M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hrat : M ≤ γ / deltaSeq γ ε₀ 0 := by
    rw [le_div_iff₀ (deltaSeq_pos hγ hε₀ 0)]
    calc M * deltaSeq γ ε₀ 0 ≤ M * (γ / M) := mul_le_mul_of_nonneg_left hd0 hMpos.le
      _ = γ := mul_div_cancel₀ γ hMpos.ne'
  exact ⟨hMB.trans_le hrat, (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mp (hM1.trans_le hrat)⟩

/-- Core ratio bound: if `C > 0`, `η > 0`, and `C ^ (1 / η) < X`, then `C * X ^ (-η) < 1`. -/
private lemma mul_rpow_neg_lt_one {C η X : ℝ} (hC : 0 < C) (hη : 0 < η) (hX : C ^ (1 / η) < X) :
    C * X ^ (-η) < 1 := by
  have hXpos : 0 < X := (Real.rpow_pos_of_pos hC _).trans hX
  have hpow : C < X ^ η := by
    calc C = (C ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul hC.le, one_div_mul_cancel hη.ne', Real.rpow_one]
      _ < X ^ η := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hC _).le hX hη
  rw [Real.rpow_neg hXpos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hXpos η)]
  exact hpow

/-- Two-sided power comparison for `u ∈ [(1 / 2) * w, w]` and any real exponent `r`. -/
private lemma rpow_le_two_side {u w r : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hlb : (1 / 2) * w ≤ u) (hub : u ≤ w) :
    u ^ r ≤ max 1 ((2 : ℝ) ^ (-r)) * w ^ r := by
  by_cases hr : 0 ≤ r
  · calc u ^ r ≤ 1 * w ^ r := by rw [one_mul]; exact Real.rpow_le_rpow hu.le hub hr
      _ ≤ max 1 ((2 : ℝ) ^ (-r)) * w ^ r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hw _).le
  · push Not at hr
    have hposL : 0 < (1 / 2) * w := by positivity
    have hneg := Real.rpow_le_rpow hposL.le hlb (by linarith : 0 ≤ -r)
    rw [Real.rpow_neg hu.le, Real.rpow_neg hposL.le] at hneg
    have hinv : u ^ r ≤ ((1 / 2) * w) ^ r :=
      (inv_le_inv₀ (Real.rpow_pos_of_pos hposL r) (Real.rpow_pos_of_pos hu r)).mp hneg
    calc u ^ r ≤ ((1 / 2) * w) ^ r := hinv
      _ = (2 : ℝ) ^ (-r) * w ^ r := by
          rw [Real.mul_rpow (by norm_num) hw.le, one_div, Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num)]
      _ ≤ max 1 ((2 : ℝ) ^ (-r)) * w ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hw _).le

/-- Master exponent-comparison lemma (all `s : ℕ`, requiring `0 ≤ a`).
If `a / (900 τ) + b / (30 τ) - c - 30 e < 0`, then whenever `γ / δ_0` exceeds the explicit
threshold determined by `(τ, γ, C, a, b, c, e)`, we have
`C * N_s^a * N_{s+1}^b * δ_s^c * δ_{s+1}^e < 1` for every `s : ℕ`. -/
theorem delta_scale_ineq {τ γ ε₀ C a b c e : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀)
    (hC : 0 < C) (ha : 0 ≤ a)
    (hexp : a / (900 * τ) + b / (30 * τ) - c - 30 * e < 0)
    (h0 : deltaSeq γ ε₀ 0 < γ)
    (hX : (C * max 1 ((2 : ℝ) ^ (-b)) * γ ^ (c + e)) ^
        (1 / -(a / (900 * τ) + b / (30 * τ) - c - 30 * e)) < γ / deltaSeq γ ε₀ 0)
    (s : ℕ) :
    C * (scaleN τ γ ε₀ s : ℝ) ^ a * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ b *
      (deltaSeq γ ε₀ s) ^ c * (deltaSeq γ ε₀ (s + 1)) ^ e < 1 := by
  set X : ℝ := γ / deltaSeq γ ε₀ s
  have hXpos : 0 < X := div_pos hγ (deltaSeq_pos hγ hε₀ s)
  have h10 : 1 < γ / deltaSeq γ ε₀ 0 := (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0
  have hXle : γ / deltaSeq γ ε₀ 0 ≤ X := ratio_zero_le_ratio_deltaSeq hγ hε₀ h10.le s
  have hNs : (scaleN τ γ ε₀ s : ℝ) ^ a ≤ X ^ (a / (900 * τ)) := by
    calc (scaleN τ γ ε₀ s : ℝ) ^ a
        ≤ (X ^ ((1 : ℝ) / (900 * τ))) ^ a :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (scaleN_le_rpow_self hτ hγ hε₀ h0 s) ha
      _ = X ^ (a / (900 * τ)) := by
          rw [← Real.rpow_mul hXpos.le]; congr 1; ring
  have hNs1 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ b ≤ max 1 ((2 : ℝ) ^ (-b)) * X ^ (b / (30 * τ)) := by
    have h := rpow_le_two_side (r := b)
      (by exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)) (Real.rpow_pos_of_pos hXpos _)
      (by linarith [rpow_le_two_mul_scaleN hτ hγ hε₀ h0 s]) (scaleN_le_rpow hγ hε₀ s)
    rwa [← Real.rpow_mul hXpos.le, show (1 : ℝ) / (30 * τ) * b = b / (30 * τ) by ring] at h
  have hds : deltaSeq γ ε₀ s = γ * X ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; dsimp only [X]; field_simp [hγ.ne', (deltaSeq_pos hγ hε₀ s).ne']
  have hds1 : deltaSeq γ ε₀ (s + 1) = γ * X ^ (-30 : ℝ) := by
    have hr := ratio_deltaSeq_succ hγ hε₀ s
    rw [show X ^ (-30 : ℝ) = (X ^ (30 : ℕ))⁻¹ by
      rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hXpos.le, Real.rpow_natCast]]
    dsimp only [X] at *; rw [← hr]
    field_simp [hγ.ne', (deltaSeq_pos hγ hε₀ (s + 1)).ne']
  have hdel : (deltaSeq γ ε₀ s) ^ c * (deltaSeq γ ε₀ (s + 1)) ^ e =
      γ ^ (c + e) * X ^ (-c - 30 * e) := by
    rw [hds, hds1, Real.mul_rpow hγ.le (Real.rpow_pos_of_pos hXpos _).le,
      Real.mul_rpow hγ.le (Real.rpow_pos_of_pos hXpos _).le,
      ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le,
      show γ ^ c * X ^ ((-1 : ℝ) * c) * (γ ^ e * X ^ ((-30 : ℝ) * e)) =
        (γ ^ c * γ ^ e) * (X ^ ((-1 : ℝ) * c) * X ^ ((-30 : ℝ) * e)) by ring,
      ← Real.rpow_add hγ, ← Real.rpow_add hXpos]
    congr 2; ring
  set K : ℝ := C * max 1 ((2 : ℝ) ^ (-b)) * γ ^ (c + e)
  set η : ℝ := -(a / (900 * τ) + b / (30 * τ) - c - 30 * e)
  have hKpos : 0 < K := by positivity
  have hηpos : 0 < η := neg_pos.mpr hexp
  have hprod : C * (scaleN τ γ ε₀ s : ℝ) ^ a * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ b *
      (deltaSeq γ ε₀ s) ^ c * (deltaSeq γ ε₀ (s + 1)) ^ e ≤ K * X ^ (-η) := by
    rw [mul_assoc (C * (scaleN τ γ ε₀ s : ℝ) ^ a * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ b), hdel]
    have h1 := mul_le_mul hNs hNs1 (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ γ ^ (c + e) * X ^ (-c - 30 * e))
    refine (by linarith : C * (scaleN τ γ ε₀ s : ℝ) ^ a * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ b *
        (γ ^ (c + e) * X ^ (-c - 30 * e)) ≤
        C * (X ^ (a / (900 * τ)) * (max 1 ((2 : ℝ) ^ (-b)) * X ^ (b / (30 * τ)))) *
        (γ ^ (c + e) * X ^ (-c - 30 * e))).trans_eq ?_
    have hXsum : X ^ (a / (900 * τ)) * X ^ (b / (30 * τ)) * X ^ (-c - 30 * e) = X ^ (-η) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; dsimp only [η]; ring
    dsimp only [K]; rw [← hXsum]; ring
  exact hprod.trans_lt (mul_rpow_neg_lt_one hKpos hηpos (hX.trans_le hXle))

/-- Existential small-`ε₀` wrapper for `delta_scale_ineq` (also yielding `δ_0 < γ`). -/
theorem exists_delta_scale_ineq {τ γ C a b c e : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hC : 0 < C)
    (ha : 0 ≤ a) (hexp : a / (900 * τ) + b / (30 * τ) - c - 30 * e < 0) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → deltaSeq γ ε₀ 0 < γ ∧ ∀ s : ℕ,
      C * (scaleN τ γ ε₀ s : ℝ) ^ a * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ b *
        (deltaSeq γ ε₀ s) ^ c * (deltaSeq γ ε₀ (s + 1)) ^ e < 1 := by
  obtain ⟨ε_bound, hεb, hbd⟩ := exists_eps_bound_of_ratio_bound hγ
    ((C * max 1 ((2 : ℝ) ^ (-b)) * γ ^ (c + e)) ^
      (1 / -(a / (900 * τ) + b / (30 * τ) - c - 30 * e)))
  exact ⟨ε_bound, hεb, fun ε₀ hε₀ hle ↦ ⟨(hbd ε₀ hε₀ hle).2, fun s ↦
    delta_scale_ineq hτ hγ hε₀ hC ha hexp (hbd ε₀ hε₀ hle).2 (hbd ε₀ hε₀ hle).1 s⟩⟩

/-- Master exponent-comparison lemma shifted to `(s, s + 1, s + 2)` (so `N_{s+1}` may carry a
negative exponent while `N_s` carries a nonnegative exponent `p ≥ 0`).
If `p / (27000 τ) + a / (900 τ) + b / (30 τ) - c - 30 e < 0`, then for sufficiently small `ε₀ > 0`,
`δ_0 < γ` and `C * N_s^p * N_{s+1}^a * N_{s+2}^b * δ_{s+1}^c * δ_{s+2}^e < 1` for every `s : ℕ`. -/
theorem exists_delta_scale_ineq_succ {τ γ C p a b c e : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hC : 0 < C) (hp : 0 ≤ p)
    (hexp : p / (27000 * τ) + a / (900 * τ) + b / (30 * τ) - c - 30 * e < 0) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → deltaSeq γ ε₀ 0 < γ ∧ ∀ s : ℕ,
      C * (scaleN τ γ ε₀ s : ℝ) ^ p * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ a *
        (scaleN τ γ ε₀ (s + 2) : ℝ) ^ b * (deltaSeq γ ε₀ (s + 1)) ^ c *
        (deltaSeq γ ε₀ (s + 2)) ^ e < 1 := by
  set η : ℝ := -(p / (27000 * τ) + a / (900 * τ) + b / (30 * τ) - c - 30 * e)
  set K : ℝ := C * max 1 ((2 : ℝ) ^ (-a)) * max 1 ((2 : ℝ) ^ (-b)) * γ ^ (c + e)
  have hηpos : 0 < η := neg_pos.mpr hexp
  have hKpos : 0 < K := by positivity
  obtain ⟨ε_bound, hεb, hbd⟩ := exists_eps_bound_of_ratio_bound hγ (K ^ (1 / η))
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle ↦ ⟨(hbd ε₀ hε₀ hle).2, fun s ↦ ?_⟩⟩
  have ⟨hX0, h0⟩ := hbd ε₀ hε₀ hle
  set X : ℝ := γ / deltaSeq γ ε₀ (s + 1)
  have hXpos : 0 < X := div_pos hγ (deltaSeq_pos hγ hε₀ (s + 1))
  have h10 : 1 < γ / deltaSeq γ ε₀ 0 := (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0
  have hXle : γ / deltaSeq γ ε₀ 0 ≤ X := ratio_zero_le_ratio_deltaSeq hγ hε₀ h10.le (s + 1)
  have hNpred : (scaleN τ γ ε₀ s : ℝ) ^ p ≤ X ^ (p / (27000 * τ)) := by
    calc (scaleN τ γ ε₀ s : ℝ) ^ p
        ≤ (X ^ ((1 : ℝ) / (27000 * τ))) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (scaleN_pred_le_rpow_self hτ hγ hε₀ h0 s) hp
      _ = X ^ (p / (27000 * τ)) := by rw [← Real.rpow_mul hXpos.le]; congr 1; ring
  have hNs1 : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ a ≤
      max 1 ((2 : ℝ) ^ (-a)) * X ^ (a / (900 * τ)) := by
    have h := rpow_le_two_side (r := a)
      (by exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)) (Real.rpow_pos_of_pos hXpos _)
      (half_rpow_self_le_scaleN_succ hτ hγ hε₀ h0 s) (scaleN_le_rpow_self hτ hγ hε₀ h0 (s + 1))
    rwa [← Real.rpow_mul hXpos.le, show (1 : ℝ) / (900 * τ) * a = a / (900 * τ) by ring] at h
  have hNs2 : (scaleN τ γ ε₀ (s + 2) : ℝ) ^ b ≤
      max 1 ((2 : ℝ) ^ (-b)) * X ^ (b / (30 * τ)) := by
    have h := rpow_le_two_side (r := b)
      (by exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 2)) (Real.rpow_pos_of_pos hXpos _)
      (by linarith [rpow_le_two_mul_scaleN hτ hγ hε₀ h0 (s + 1)]) (scaleN_le_rpow hγ hε₀ (s + 1))
    rwa [← Real.rpow_mul hXpos.le, show (1 : ℝ) / (30 * τ) * b = b / (30 * τ) by ring] at h
  have hds1 : deltaSeq γ ε₀ (s + 1) = γ * X ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; dsimp only [X]; field_simp [hγ.ne', (deltaSeq_pos hγ hε₀ (s + 1)).ne']
  have hds2 : deltaSeq γ ε₀ (s + 2) = γ * X ^ (-30 : ℝ) := by
    have hr := ratio_deltaSeq_succ hγ hε₀ (s + 1)
    rw [show X ^ (-30 : ℝ) = (X ^ (30 : ℕ))⁻¹ by
      rw [show (-30 : ℝ) = -((30 : ℕ) : ℝ) by norm_num, Real.rpow_neg hXpos.le, Real.rpow_natCast]]
    dsimp only [X] at *; rw [← hr]
    field_simp [hγ.ne', (deltaSeq_pos hγ hε₀ (s + 2)).ne']
  have hdel : (deltaSeq γ ε₀ (s + 1)) ^ c * (deltaSeq γ ε₀ (s + 2)) ^ e =
      γ ^ (c + e) * X ^ (-c - 30 * e) := by
    rw [hds1, hds2, Real.mul_rpow hγ.le (Real.rpow_pos_of_pos hXpos _).le,
      Real.mul_rpow hγ.le (Real.rpow_pos_of_pos hXpos _).le,
      ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hXpos.le,
      show γ ^ c * X ^ ((-1 : ℝ) * c) * (γ ^ e * X ^ ((-30 : ℝ) * e)) =
        (γ ^ c * γ ^ e) * (X ^ ((-1 : ℝ) * c) * X ^ ((-30 : ℝ) * e)) by ring,
      ← Real.rpow_add hγ, ← Real.rpow_add hXpos]
    congr 2; ring
  have hprod : C * (scaleN τ γ ε₀ s : ℝ) ^ p * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ a *
      (scaleN τ γ ε₀ (s + 2) : ℝ) ^ b * (deltaSeq γ ε₀ (s + 1)) ^ c *
      (deltaSeq γ ε₀ (s + 2)) ^ e ≤ K * X ^ (-η) := by
    rw [mul_assoc (C * (scaleN τ γ ε₀ s : ℝ) ^ p * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ a *
      (scaleN τ γ ε₀ (s + 2) : ℝ) ^ b), hdel]
    have h1 := mul_le_mul (mul_le_mul hNpred hNs1 (by positivity) (by positivity)) hNs2
      (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le)
      (by positivity : 0 ≤ γ ^ (c + e) * X ^ (-c - 30 * e))
    refine (by linarith : C * (scaleN τ γ ε₀ s : ℝ) ^ p * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ a *
        (scaleN τ γ ε₀ (s + 2) : ℝ) ^ b * (γ ^ (c + e) * X ^ (-c - 30 * e)) ≤
        C * (X ^ (p / (27000 * τ)) * (max 1 ((2 : ℝ) ^ (-a)) * X ^ (a / (900 * τ))) *
        (max 1 ((2 : ℝ) ^ (-b)) * X ^ (b / (30 * τ)))) *
        (γ ^ (c + e) * X ^ (-c - 30 * e))).trans_eq ?_
    have hXsum : X ^ (p / (27000 * τ)) * X ^ (a / (900 * τ)) * X ^ (b / (30 * τ)) *
        X ^ (-c - 30 * e) = X ^ (-η) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      congr 1; dsimp only [η]; ring
    dsimp only [K]; rw [← hXsum]; ring
  exact hprod.trans_lt (mul_rpow_neg_lt_one hKpos hηpos (hX0.trans_le hXle))

/-! ### 3. Paper-Specific Scale and Resonance Inequalities -/

/-- Super-exponential determinant/cofactor bound: for any `C > 0`, `M ≥ 1`, and `η > 0`, there
exists `ε_bound > 0` such that `C * (2^{s+1})^2 * (4 M)^{2^{s+1}} * δ_s^η < 1` for all `s : ℕ`. -/
theorem superexp_delta_lt_one {γ C M η : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hM : 1 ≤ M) (hη : 0 < η) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * M) ^ (2 ^ (s + 1)) * (deltaSeq γ ε₀ s) ^ η < 1 := by
  let B₀ : ℝ := max 1 (C * γ ^ η) * 4 * (4 * M)
  have hB₀ : 1 < B₀ := by
    have h1 : 1 ≤ max 1 (C * γ ^ η) := le_max_left _ _
    dsimp only [B₀]; nlinarith
  obtain ⟨ε_bound, hεb, hbd⟩ := exists_eps_bound_of_ratio_bound hγ (B₀ ^ (2 / η))
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨hX0, _⟩ := hbd ε₀ hε₀ hle
  set X₀ : ℝ := γ / deltaSeq γ ε₀ 0
  have hX0pos : 0 < X₀ := div_pos hγ (deltaSeq_pos hγ hε₀ 0)
  have hbase : B₀ < X₀ ^ (η / 2) := by
    calc B₀ = (B₀ ^ (2 / η)) ^ (η / 2) := by
          rw [← Real.rpow_mul (by linarith), show 2 / η * (η / 2) = 1 by field_simp [hη.ne'],
            Real.rpow_one]
      _ < X₀ ^ (η / 2) := Real.rpow_lt_rpow (by positivity) hX0 (by positivity)
  have h2_le_30 : 2 ^ (s + 1) ≤ 2 * 30 ^ s := by
    rw [pow_succ', show (30 : ℕ) = 15 * 2 by norm_num, mul_pow]
    have h15 : 1 ≤ 15 ^ s := Nat.one_le_pow s 15 (by norm_num)
    nlinarith [Nat.one_le_pow s 2 (by norm_num)]
  have hs_le_pow : s + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self (n := s + 1)).le
  have h2pow_pos : 0 < 2 ^ (s + 1) := by positivity
  have hCγ : C * γ ^ η ≤ max 1 (C * γ ^ η) ^ (2 ^ (s + 1)) :=
    (le_max_right 1 _).trans (le_self_pow₀ (le_max_left _ _) h2pow_pos.ne')
  have hsq : ((2 : ℝ) ^ (s + 1)) ^ 2 ≤ (4 : ℝ) ^ (2 ^ (s + 1)) := by
    rw [show ((2 : ℝ) ^ (s + 1)) ^ 2 = (4 : ℝ) ^ (s + 1) by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) hs_le_pow
  have hnum : C * γ ^ η * ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * M) ^ (2 ^ (s + 1)) ≤
      B₀ ^ (2 ^ (s + 1)) := by
    dsimp only [B₀]
    rw [mul_pow (max 1 (C * γ ^ η) * 4), mul_pow (max 1 (C * γ ^ η))]
    have h0 : 0 ≤ C * γ ^ η := mul_nonneg hC.le (Real.rpow_pos_of_pos hγ η).le
    have h1 : ((2 : ℝ) ^ (s + 1)) ^ 2 * (C * γ ^ η) ≤
        (4 : ℝ) ^ (2 ^ (s + 1)) * max 1 (C * γ ^ η) ^ (2 ^ (s + 1)) :=
      mul_le_mul hsq hCγ h0 (by positivity)
    calc C * γ ^ η * ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * M) ^ (2 ^ (s + 1))
        = ((2 : ℝ) ^ (s + 1)) ^ 2 * (C * γ ^ η) * (4 * M) ^ (2 ^ (s + 1)) := by ring
      _ ≤ (4 : ℝ) ^ (2 ^ (s + 1)) * max 1 (C * γ ^ η) ^ (2 ^ (s + 1)) * (4 * M) ^ (2 ^ (s + 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = max 1 (C * γ ^ η) ^ (2 ^ (s + 1)) * (4 : ℝ) ^ (2 ^ (s + 1)) *
          (4 * M) ^ (2 ^ (s + 1)) := by ring
  have hden : B₀ ^ (2 ^ (s + 1)) < (X₀ ^ (30 ^ s)) ^ η := by
    calc B₀ ^ (2 ^ (s + 1)) < (X₀ ^ (η / 2)) ^ (2 ^ (s + 1)) :=
          pow_lt_pow_left₀ hbase (by linarith) h2pow_pos.ne'
      _ ≤ (X₀ ^ (η / 2)) ^ (2 * 30 ^ s) :=
          pow_le_pow_right₀ (by linarith) h2_le_30
      _ = (X₀ ^ (30 ^ s)) ^ η := by
          rw [← Real.rpow_natCast _ (2 * 30 ^ s), ← Real.rpow_mul hX0pos.le,
            ← Real.rpow_natCast X₀ (30 ^ s), ← Real.rpow_mul hX0pos.le]
          congr 1; push_cast; ring
  have hd_eq : (deltaSeq γ ε₀ s) ^ η = γ ^ η / (X₀ ^ (30 ^ s)) ^ η := by
    rw [deltaSeq_eq_gamma_div hγ hε₀ s, Real.div_rpow hγ.le (by positivity)]
  rw [hd_eq, ← mul_div_assoc, div_lt_one (by positivity)]
  calc C * ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * M) ^ (2 ^ (s + 1)) * γ ^ η
      = C * γ ^ η * ((2 : ℝ) ^ (s + 1)) ^ 2 * (4 * M) ^ (2 ^ (s + 1)) := by ring
    _ ≤ B₀ ^ (2 ^ (s + 1)) := hnum
    _ < (X₀ ^ (30 ^ s)) ^ η := hden

/-- Corollary for `2^s * (4 M)^{2^s} * δ_s^{1/2} < 1`. -/
theorem two_pow_delta_half_lt_one {γ M : ℝ} (hγ : 0 < γ) (hM : 1 ≤ M) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      (2 : ℝ) ^ s * (4 * M) ^ (2 ^ s) * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 2) < 1 := by
  obtain ⟨ε_bound, hεb, h⟩ := superexp_delta_lt_one hγ one_pos hM (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ lt_of_le_of_lt ?_ (h ε₀ hε₀ hle s)⟩
  have h1 : (2 : ℝ) ^ s ≤ ((2 : ℝ) ^ (s + 1)) ^ 2 := by
    calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ s)
      _ ≤ ((2 : ℝ) ^ (s + 1)) ^ 2 := le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num)
  have h2 : (4 * M) ^ (2 ^ s) ≤ (4 * M) ^ (2 ^ (s + 1)) :=
    pow_le_pow_right₀ (by linarith) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
    (Real.rpow_nonneg (deltaSeq_pos hγ hε₀ s).le _)

/-- Scale growth inequality `50 * N_s^5 < N_{s+1} / 10` (hence `100 * N_s^5 < N_{s+1}`). -/
theorem scaleN_five_lt_div_ten {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 < (scaleN τ γ ε₀ (s + 1) : ℝ) / 10 := by
  have hexp : (5 : ℝ) / (900 * τ) + (-1 : ℝ) / (30 * τ) - 0 - 30 * 0 < 0 := by
    rw [sub_zero, mul_zero, sub_zero,
      show (5 : ℝ) / (900 * τ) + (-1 : ℝ) / (30 * τ) = -(1 : ℝ) / (36 * τ) by
        field_simp [hτ.ne']; ring]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ :=
    exists_delta_scale_ineq (C := 500) hτ hγ (by norm_num) (by norm_num) hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  have hpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  rw [Real.rpow_zero, Real.rpow_zero, mul_one, mul_one, Real.rpow_neg_one,
    show (scaleN τ γ ε₀ s : ℝ) ^ (5 : ℝ) = (scaleN τ γ ε₀ s : ℝ) ^ (5 : ℕ) by
      rw [← Real.rpow_natCast]; norm_num] at hs
  have hmul := (mul_lt_mul_iff_left₀ hpos).mpr hs
  have hsimp : 500 * (scaleN τ γ ε₀ s : ℝ) ^ 5 * (scaleN τ γ ε₀ (s + 1) : ℝ)⁻¹ *
      (scaleN τ γ ε₀ (s + 1) : ℝ) = 500 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
  rw [hsimp, one_mul] at hmul; linarith

/-- Diophantine separation: `(γ / (20 * δ_s^{2/3}))^{1/τ} > 1000 * N_{s+1}^5` for all `s : ℕ`. -/
theorem diophantine_sep_gt_scaleN_five {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      1000 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5 <
        (γ / (20 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))) ^ (1 / τ) := by
  have hexp : (0 : ℝ) / (900 * τ) + (5 * τ) / (30 * τ) - (2 / 3 : ℝ) - 30 * 0 < 0 := by
    rw [zero_div, zero_add, mul_zero, sub_zero,
      show 5 * τ / (30 * τ) = 1 / 6 by field_simp [hτ.ne']; ring]
    norm_num
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := (1000 : ℝ) ^ τ * 20 / γ) hτ hγ
    (by positivity) le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hds := deltaSeq_pos hγ hε₀ s
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hpow : (1000 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ <
      γ / (20 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul hNpos.le, Nat.cast_ofNat, lt_div_iff₀ (by positivity)]
    have hmul := (mul_lt_mul_iff_left₀ hγ).mpr hs
    rw [one_mul] at hmul
    convert hmul using 1
    field_simp [hγ.ne']
  calc 1000 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5
      = ((1000 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ) ^ (1 / τ) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hτ.ne', Real.rpow_one]
    _ < (γ / (20 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3))) ^ (1 / τ) :=
        Real.rpow_lt_rpow (by positivity) hpow (by positivity)

/-- Unified Diophantine lower bound at scale `K * N_{s+1}^k` for `(k : ℝ) / 30 < r`. -/
private lemma diophantine_lower_bound_pow {τ γ K A r : ℝ} {k : ℕ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hK : 0 < K) (hA : 0 < A) (hr : (k : ℝ) / 30 < r) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k) ^ τ) <
        γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k) ^ τ - A * (deltaSeq γ ε₀ s) ^ r ∧
      (γ ^ (1 - (k : ℝ) / 30) / (2 * K ^ τ)) * (deltaSeq γ ε₀ s) ^ ((k : ℝ) / 30) ≤
        (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k) ^ τ) := by
  have hexp : (0 : ℝ) / (900 * τ) + ((k : ℝ) * τ) / (30 * τ) - r - 30 * 0 < 0 := by
    rw [zero_div, zero_add, mul_zero, sub_zero,
      show (k : ℝ) * τ / (30 * τ) = (k : ℝ) / 30 by field_simp [hτ.ne']]
    linarith
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := 2 * A * K ^ τ / γ) hτ hγ
    (by positivity) le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hds := deltaSeq_pos hγ hε₀ s
  have hpowN : (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k) ^ τ =
      K ^ τ * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ ((k : ℝ) * τ) := by
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast _ k, ← Real.rpow_mul hNpos.le]
  constructor
  · have hlt : A * (deltaSeq γ ε₀ s) ^ r <
        (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k) ^ τ) := by
      rw [hpowN, show (1 / 2 : ℝ) * (γ / (K ^ τ * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ ((k : ℝ) * τ))) =
          γ / (2 * K ^ τ * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ ((k : ℝ) * τ)) by ring,
        lt_div_iff₀ (by positivity)]
      have hmul := (mul_lt_mul_iff_left₀ hγ).mpr hs
      rw [one_mul] at hmul
      convert hmul using 1
      field_simp [hγ.ne']
    linarith
  · have hNub : (scaleN τ γ ε₀ (s + 1) : ℝ) ^ ((k : ℝ) * τ) ≤
        (γ / deltaSeq γ ε₀ s) ^ ((k : ℝ) / 30) := by
      calc (scaleN τ γ ε₀ (s + 1) : ℝ) ^ ((k : ℝ) * τ)
          ≤ ((γ / deltaSeq γ ε₀ s) ^ ((1 : ℝ) / (30 * τ))) ^ ((k : ℝ) * τ) :=
            Real.rpow_le_rpow hNpos.le (scaleN_le_rpow hγ hε₀ s) (by positivity)
        _ = (γ / deltaSeq γ ε₀ s) ^ ((k : ℝ) / 30) := by
            rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [hτ.ne']
    rw [hpowN]
    have hdiv : γ / (K ^ τ * (γ / deltaSeq γ ε₀ s) ^ ((k : ℝ) / 30)) ≤
        γ / (K ^ τ * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ ((k : ℝ) * τ)) :=
      div_le_div_of_nonneg_left hγ.le (by positivity)
        (mul_le_mul_of_nonneg_left hNub (by positivity))
    have heq : (γ ^ (1 - (k : ℝ) / 30) / (2 * K ^ τ)) * (deltaSeq γ ε₀ s) ^ ((k : ℝ) / 30) =
        (1 / 2) * (γ / (K ^ τ * (γ / deltaSeq γ ε₀ s) ^ ((k : ℝ) / 30))) := by
      have hγsplit : γ / γ ^ ((k : ℝ) / 30) = γ ^ (1 - (k : ℝ) / 30) := by
        rw [Real.rpow_sub hγ, Real.rpow_one]
      rw [Real.div_rpow hγ.le hds.le, ← hγsplit]
      field_simp [(Real.rpow_pos_of_pos hγ _).ne', (Real.rpow_pos_of_pos hK _).ne',
        (Real.rpow_pos_of_pos hds _).ne']
    rw [heq]; linarith

/-- Diophantine lower bound at cube scale `K * N_{s+1}^3`: for any `K > 0`, `A > 0`, `1/10 < r`,
and sufficiently small `ε₀ > 0`,
`(1/2) * (γ / (K * N_{s+1}^3)^τ) < γ / (K * N_{s+1}^3)^τ - A * δ_s^r` and
`(γ^{9/10} / (2 * K^τ)) * δ_s^{1/10} ≤ (1/2) * (γ / (K * N_{s+1}^3)^τ)`. -/
theorem diophantine_lower_bound_cube {τ γ K A r : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hK : 0 < K) (hA : 0 < A) (hr : 1 / 10 < r) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ) <
        γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ - A * (deltaSeq γ ε₀ s) ^ r ∧
      (γ ^ ((9 : ℝ) / 10) / (2 * K ^ τ)) * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 10) ≤
        (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ τ) := by
  obtain ⟨ε_bound, hεb, h⟩ := diophantine_lower_bound_pow (r := r) (k := 3) hτ hγ hK hA
    (by norm_num; exact hr)
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h1, h2⟩ := h ε₀ hε₀ hle s
  refine ⟨h1, ?_⟩
  rw [show (1 : ℝ) - ((3 : ℕ) : ℝ) / 30 = 9 / 10 by norm_num,
    show ((3 : ℕ) : ℝ) / 30 = 1 / 10 by norm_num] at h2
  exact h2

/-- Diophantine lower bound at fifth-power scale `K * N_{s+1}^5`: for any `K > 0`, `A > 0`,
`1/6 < r`, and sufficiently small `ε₀ > 0`,
`(1/2) * (γ / (K * N_{s+1}^5)^τ) < γ / (K * N_{s+1}^5)^τ - A * δ_s^r` and
`(γ^{5/6} / (2 * K^τ)) * δ_s^{1/6} ≤ (1/2) * (γ / (K * N_{s+1}^5)^τ)`. -/
theorem diophantine_lower_bound_fifth {τ γ K A r : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hK : 0 < K) (hA : 0 < A) (hr : 1 / 6 < r) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ) <
        γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ - A * (deltaSeq γ ε₀ s) ^ r ∧
      (γ ^ ((5 : ℝ) / 6) / (2 * K ^ τ)) * (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 6) ≤
        (1 / 2) * (γ / (K * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ τ) := by
  obtain ⟨ε_bound, hεb, h⟩ := diophantine_lower_bound_pow (r := r) (k := 5) hτ hγ hK hA
    (by norm_num; exact hr)
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h1, h2⟩ := h ε₀ hε₀ hle s
  refine ⟨h1, ?_⟩
  rw [show (1 : ℝ) - ((5 : ℕ) : ℝ) / 30 = 5 / 6 by norm_num,
    show ((5 : ℕ) : ℝ) / 30 = 1 / 6 by norm_num] at h2
  exact h2

/-- Resolvent decay in Step 1: `C * N_{s+1}^{-3 α₁} * N_s^{3 α₁} * δ_{s+1}^{-19/18} < δ_{s+1}^4`
for all `s : ℕ`. -/
theorem resolvent_decay_bound {τ γ α₁ C : ℝ} (hτ : 0 < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-(3 * α₁)) * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(19 : ℝ) / 18) < (deltaSeq γ ε₀ (s + 1)) ^ (4 : ℝ) := by
  have hexp : (3 * α₁) / (27000 * τ) + (-(3 * α₁)) / (900 * τ) + (0 : ℝ) / (30 * τ) -
      (-(91 : ℝ) / 18) - 30 * 0 < 0 := by
    have h1 : (3 * α₁) / (27000 * τ) + (-(3 * α₁)) / (900 * τ) + (0 : ℝ) / (30 * τ) -
        (-(91 : ℝ) / 18) - 30 * 0 = (-29 * α₁ + 45500 * τ) / (9000 * τ) := by
      field_simp [hτ.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq_succ (C := C) hτ hγ hC (by linarith) hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have hs := (h ε₀ hε₀ hle).2 s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hds := deltaSeq_pos hγ hε₀ (s + 1)
  have hsplit : (deltaSeq γ ε₀ (s + 1)) ^ (-(91 : ℝ) / 18) =
      (deltaSeq γ ε₀ (s + 1)) ^ (-(19 : ℝ) / 18) / (deltaSeq γ ε₀ (s + 1)) ^ (4 : ℝ) := by
    rw [← Real.rpow_sub hds]; congr 1; norm_num
  rw [hsplit, ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hds _)] at hs
  linarith

/-- Smoothing decay at base scale: `C * N_{s+1}^{-α₁ + α₀} ≤ 1 / 4` for all `s : ℕ`. -/
theorem scaleN_smoothing_bound {τ γ α₀ α₁ C : ℝ} (hτ : 0 < τ) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁ + α₀) ≤ 1 / 4 := by
  have hexp : (0 : ℝ) / (900 * τ) + (-α₁ + α₀) / (30 * τ) - 0 - 30 * 0 < 0 := by
    rw [zero_div, zero_add, mul_zero, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := 4 * C) hτ hγ (by positivity) le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have hs := (h ε₀ hε₀ hle).2 s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  linarith

/-- Unified Step 2 perturbation bound:
`C * (3 * N_{s+1}^{k₁})^{α₁} * (N_{s+1}^{k₂})^{-α₁ + α₀} * δ_{s+1}^{-7/3} ≤ 1 / 4`. -/
private lemma step2_perturbation_bound_pow {τ γ α₀ α₁ C : ℝ} {k₁ k₂ : ℕ} (hτ : 0 < τ)
    (hγ : 0 < γ) (hC : 0 < C)
    (hexp : (0 : ℝ) / (27000 * τ) + (((k₁ : ℝ) - k₂) * α₁ + k₂ * α₀) / (900 * τ) +
      (0 : ℝ) / (30 * τ) - (-(7 : ℝ) / 3) - 30 * 0 < 0) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k₁) ^ α₁ *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ k₂) ^ (-α₁ + α₀) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) ≤ 1 / 4 := by
  obtain ⟨ε_bound, hεb, h⟩ :=
    exists_delta_scale_ineq_succ (C := 4 * C * (3 : ℝ) ^ α₁) hτ hγ (by positivity) le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hrew : (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ k₁) ^ α₁ *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ k₂) ^ (-α₁ + α₀) =
      (3 : ℝ) ^ α₁ * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (((k₁ : ℝ) - k₂) * α₁ + k₂ * α₀) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast _ k₁,
      ← Real.rpow_natCast _ k₂, ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le,
      mul_assoc, ← Real.rpow_add hNpos]
    congr 2; ring
  rw [mul_assoc C, hrew]; linarith

/-- Step 2 perturbation bound (case C1):
`C * (3 * N_{s+1})^{α₁} * (N_{s+1}^3)^{-α₁ + α₀} * δ_{s+1}^{-7/3} ≤ 1 / 4` for all `s : ℕ`. -/
theorem step2_perturbation_bound_c1 {τ γ α₀ α₁ C : ℝ} (hτ : 0 < τ) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (3 * (scaleN τ γ ε₀ (s + 1) : ℝ)) ^ α₁ *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ (-α₁ + α₀) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) ≤ 1 / 4 := by
  simpa only [Nat.cast_one, pow_one] using step2_perturbation_bound_pow (k₁ := 1) (k₂ := 3)
    hτ hγ hC <| by
    have h1 : (0 : ℝ) / (27000 * τ) + (((1 : ℕ) - (3 : ℕ) : ℝ) * α₁ + (3 : ℕ) * α₀) / (900 * τ) +
        (0 : ℝ) / (30 * τ) - (-(7 : ℝ) / 3) - 30 * 0 =
        (-2 * α₁ + 3 * α₀ + 2100 * τ) / (900 * τ) := by
      field_simp [hτ.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Step 2 perturbation bound (case C2):
`C * (3 * N_{s+1}^3)^{α₁} * (N_{s+1}^5)^{-α₁ + α₀} * δ_{s+1}^{-7/3} ≤ 1 / 4` for all `s : ℕ`. -/
theorem step2_perturbation_bound_c2 {τ γ α₀ α₁ C : ℝ} (hτ : 0 < τ) (hα₀ : α₀ < τ)
    (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (3 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3) ^ α₁ *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ (-α₁ + α₀) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) ≤ 1 / 4 := by
  refine step2_perturbation_bound_pow (k₁ := 3) (k₂ := 5) hτ hγ hC ?_
  have h1 : (0 : ℝ) / (27000 * τ) + (((3 : ℕ) - (5 : ℕ) : ℝ) * α₁ + (5 : ℕ) * α₀) / (900 * τ) +
      (0 : ℝ) / (30 * τ) - (-(7 : ℝ) / 3) - 30 * 0 =
      (-2 * α₁ + 5 * α₀ + 2100 * τ) / (900 * τ) := by
    field_simp [hτ.ne']; ring
  rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Left-inverse perturbation bound (Lemmas `t'v1` & `t'v2`):
`C * N_{s+1}^{-α₁} * (N_s^3)^{α₁} * (N_s^5)^{α₀} * δ_s^{-7/3} * δ_{s+1}^{-31/15} < 1 / 2`
for all `s : ℕ`. -/
theorem leftInv_perturbation_bound {τ γ α₀ α₁ C : ℝ} (hτ : 0 < τ) (hα₀0 : 0 < α₀)
    (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) *
        ((scaleN τ γ ε₀ s : ℝ) ^ 3) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
        (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) * (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) <
        1 / 2 := by
  have hexp : (3 * α₁ + 5 * α₀) / (900 * τ) + (-α₁) / (30 * τ) - (-(7 : ℝ) / 3) -
      30 * (-(31 : ℝ) / 15) < 0 := by
    have h1 : (3 * α₁ + 5 * α₀) / (900 * τ) + (-α₁) / (30 * τ) - (-(7 : ℝ) / 3) -
        30 * (-(31 : ℝ) / 15) = (-27 * α₁ + 5 * α₀ + 57900 * τ) / (900 * τ) := by
      field_simp [hτ.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ :=
    exists_delta_scale_ineq (C := 2 * C) hτ hγ (by positivity) (by linarith) hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  have hNspos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 s
  have hrew : ((scaleN τ γ ε₀ s : ℝ) ^ 3) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ =
      (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁ + 5 * α₀) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul hNspos.le, ← Real.rpow_mul hNspos.le, ← Real.rpow_add hNspos]
    norm_cast
  have hmul : C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) *
      ((scaleN τ γ ε₀ s : ℝ) ^ 3) ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ *
      (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) * (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) =
      (1 / 2) * (2 * C * (scaleN τ γ ε₀ s : ℝ) ^ (3 * α₁ + 5 * α₀) *
        (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁) *
        (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3) * (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15)) := by
    rw [mul_assoc (C * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-α₁)), hrew]; ring
  rw [hmul]; linarith

/-- Theorem `psqs` Sobolev bound:
`C * (N_s^5)^{3 α₀} * δ_s^{-101/15} * δ_{s+1}^{-31/15} < δ_{s+1}^{-7/3}` for all `s : ℕ`. -/
theorem psqs_sobolev_bound {τ γ α₀ C : ℝ} (hτ : 0 < τ) (hα₀0 : 0 < α₀) (hα₀ : α₀ < τ)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (3 * α₀) *
        (deltaSeq γ ε₀ s) ^ (-(101 : ℝ) / 15) * (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) <
        (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) := by
  have hexp : (15 * α₀) / (900 * τ) + (0 : ℝ) / (30 * τ) - (-(101 : ℝ) / 15) -
      30 * ((4 : ℝ) / 15) < 0 := by
    have h1 : (15 * α₀) / (900 * τ) + (0 : ℝ) / (30 * τ) - (-(101 : ℝ) / 15) -
        30 * ((4 : ℝ) / 15) = (α₀ - 76 * τ) / (60 * τ) := by
      field_simp [hτ.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := C) hτ hγ hC (by positivity) hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one] at hs
  have hNspos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 s
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hNrew : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ (3 * α₀) = (scaleN τ γ ε₀ s : ℝ) ^ (15 * α₀) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hNspos.le]; congr 1; push_cast; ring
  have hsplit : (deltaSeq γ ε₀ (s + 1)) ^ ((4 : ℝ) / 15) =
      (deltaSeq γ ε₀ (s + 1)) ^ (-(31 : ℝ) / 15) / (deltaSeq γ ε₀ (s + 1)) ^ (-(7 : ℝ) / 3) := by
    rw [← Real.rpow_sub hds1]; congr 1; norm_num
  rw [hsplit, ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hds1 _)] at hs
  rw [hNrew]; exact hs

/-- Unified Step 3 bound for `C * (N_{s+1}^5)^p * δ_{s+1}^q < δ_{s+1}^r`. -/
private lemma scaleN_succ_pow_five_delta_bound {τ γ C p q r : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hC : 0 < C) (hexp : (0 : ℝ) / (900 * τ) + (5 * p) / (30 * τ) - 0 - 30 * (q - r) < 0) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ p * (deltaSeq γ ε₀ (s + 1)) ^ q <
        (deltaSeq γ ε₀ (s + 1)) ^ r := by
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := C) hτ hγ hC le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hNrew : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ p =
      (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (5 * p) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hNpos.le]; norm_cast
  have hsplit : (deltaSeq γ ε₀ (s + 1)) ^ (q - r) =
      (deltaSeq γ ε₀ (s + 1)) ^ q / (deltaSeq γ ε₀ (s + 1)) ^ r :=
    Real.rpow_sub hds1 q r
  rw [hsplit, ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hds1 _)] at hs
  rw [hNrew]; exact hs

/-- Theorem `s+1gt` Sobolev bound:
`C * (N_{s+1}^5)^{2 α₀} * δ_{s+1}^{-22/5} < δ_{s+1}^{-14/3}` for all `s : ℕ`. -/
theorem good_sobolev_bound {τ γ α₀ C : ℝ} (hτ : 0 < τ) (hα₀ : α₀ < τ) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ (2 * α₀) *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(22 : ℝ) / 5) <
        (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
  refine scaleN_succ_pow_five_delta_bound hτ hγ hC ?_
  have h1 : (0 : ℝ) / (900 * τ) + (5 * (2 * α₀)) / (30 * τ) - 0 -
      30 * (-(22 : ℝ) / 5 - -(14 : ℝ) / 3) = (α₀ - 24 * τ) / (3 * τ) := by
    field_simp [hτ.ne']; ring
  rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Step 3 zero-norm bound:
`C * (N_{s+1}^5)^{α₀} * δ_{s+1}^{-1/15} < δ_{s+1}^{-2/15}` for all `s : ℕ`. -/
theorem good_zero_bound {τ γ α₀ C : ℝ} (hτ : 0 < τ) (hα₀ : α₀ < τ) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₀ *
        (deltaSeq γ ε₀ (s + 1)) ^ (-(1 : ℝ) / 15) <
        (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) := by
  refine scaleN_succ_pow_five_delta_bound hτ hγ hC ?_
  have h1 : (0 : ℝ) / (900 * τ) + (5 * α₀) / (30 * τ) - 0 -
      30 * (-(1 : ℝ) / 15 - -(2 : ℝ) / 15) = (α₀ - 12 * τ) / (6 * τ) := by
    field_simp [hτ.ne']; ring
  rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Step 3 previous-scale zero-norm bound:
`C * (N_s^5)^{α₀} * δ_s^{-31/15} < δ_{s+1}^{-2/15}` for all `s : ℕ`. -/
theorem good_prev_zero_bound {τ γ α₀ C : ℝ} (hτ : 0 < τ) (hα₀0 : 0 < α₀) (hα₀ : α₀ < τ)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ * (deltaSeq γ ε₀ s) ^ (-(31 : ℝ) / 15) <
        (deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15) := by
  have hexp : (5 * α₀) / (900 * τ) + (0 : ℝ) / (30 * τ) - (-(31 : ℝ) / 15) -
      30 * ((2 : ℝ) / 15) < 0 := by
    have h1 : (5 * α₀) / (900 * τ) + (0 : ℝ) / (30 * τ) - (-(31 : ℝ) / 15) -
        30 * ((2 : ℝ) / 15) = (α₀ - 348 * τ) / (180 * τ) := by
      field_simp [hτ.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq (C := C) hτ hγ hC (by positivity) hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one] at hs
  have hNspos : (0 : ℝ) < (scaleN τ γ ε₀ s : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 s
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hNrew : ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₀ = (scaleN τ γ ε₀ s : ℝ) ^ (5 * α₀) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hNspos.le]; norm_cast
  have hinv : (deltaSeq γ ε₀ (s + 1)) ^ ((2 : ℝ) / 15) =
      ((deltaSeq γ ε₀ (s + 1)) ^ (-(2 : ℝ) / 15))⁻¹ := by
    rw [show -(2 : ℝ) / 15 = -((2 : ℝ) / 15) by ring, Real.rpow_neg hds1.le, inv_inv]
  rw [hinv, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hds1 _)] at hs
  rw [hNrew]; exact hs

/-- Borel–Cantelli summability (Lemma `\ref{0e}`): for `0 < d < τ`, `0 < γ`, and `δ_0 < γ`,
`∑' s, N_s^{29 d} * δ_s < ∞`. -/
theorem summable_scaleN_mul_deltaSeq {d : ℕ} {τ γ ε₀ : ℝ} (hτ : (d : ℝ) < τ)
    (hγ : 0 < γ) (hε₀ : 0 < ε₀) (h0 : deltaSeq γ ε₀ 0 < γ) :
    Summable fun s : ℕ ↦ (scaleN τ γ ε₀ s : ℝ) ^ (29 * d) * deltaSeq γ ε₀ s := by
  have hτpos : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) hτ
  let q : ℝ := (deltaSeq γ ε₀ 0 / γ) ^ ((1 : ℝ) / 2)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_pos (deltaSeq_pos hγ hε₀ 0) hγ).le _
  have hq1 : q < 1 := Real.rpow_lt_one (div_pos (deltaSeq_pos hγ hε₀ 0) hγ).le
    ((div_lt_one hγ).mpr h0) (by norm_num)
  have hgeom : Summable fun s : ℕ ↦ γ * q ^ s :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left γ
  refine Summable.of_nonneg_of_le
    (fun s ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (deltaSeq_pos hγ hε₀ s).le)
    (fun s ↦ ?_) hgeom
  set X : ℝ := γ / deltaSeq γ ε₀ s
  have hXpos : 0 < X := div_pos hγ (deltaSeq_pos hγ hε₀ s)
  have h10 : 1 < γ / deltaSeq γ ε₀ 0 := (one_lt_div (deltaSeq_pos hγ hε₀ 0)).mpr h0
  have hXgt1 : 1 < X := one_lt_ratio_deltaSeq hγ hε₀ h10 s
  have hNpow : (scaleN τ γ ε₀ s : ℝ) ^ (29 * d) ≤ X ^ ((29 * (d : ℝ)) / (900 * τ)) := by
    calc (scaleN τ γ ε₀ s : ℝ) ^ (29 * d)
        = (scaleN τ γ ε₀ s : ℝ) ^ ((29 * d : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (X ^ ((1 : ℝ) / (900 * τ))) ^ ((29 * d : ℕ) : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (scaleN_le_rpow_self hτpos hγ hε₀ h0 s)
            (Nat.cast_nonneg _)
      _ = X ^ ((29 * (d : ℝ)) / (900 * τ)) := by
          rw [← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
  have hexp_le : (29 * (d : ℝ)) / (900 * τ) - 1 ≤ -(1 : ℝ) / 2 := by
    have hlt : 29 * (d : ℝ) / (900 * τ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hd_eq : deltaSeq γ ε₀ s = γ * X ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; dsimp only [X]; field_simp [hγ.ne', (deltaSeq_pos hγ hε₀ s).ne']
  calc (scaleN τ γ ε₀ s : ℝ) ^ (29 * d) * deltaSeq γ ε₀ s
      ≤ X ^ ((29 * (d : ℝ)) / (900 * τ)) * (γ * X ^ (-1 : ℝ)) := by
        rw [← hd_eq]; exact mul_le_mul_of_nonneg_right hNpow (deltaSeq_pos hγ hε₀ s).le
    _ = γ * X ^ ((29 * (d : ℝ)) / (900 * τ) - 1) := by
        rw [mul_left_comm, ← Real.rpow_add hXpos]; rfl
    _ ≤ γ * X ^ (-(1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXgt1.le hexp_le) hγ.le
    _ = γ * q ^ (30 ^ s) := by
        congr 1
        dsimp only [X, q]
        rw [deltaSeq_closed_form hγ hε₀ s, ← Real.rpow_natCast _ (30 ^ s),
          ← Real.rpow_mul (div_pos hγ (deltaSeq_pos hγ hε₀ 0)).le,
          ← Real.rpow_natCast _ (30 ^ s),
          ← Real.rpow_mul (div_pos (deltaSeq_pos hγ hε₀ 0) hγ).le,
          show deltaSeq γ ε₀ 0 / γ = (γ / deltaSeq γ ε₀ 0)⁻¹ by rw [inv_div],
          Real.inv_rpow (div_pos hγ (deltaSeq_pos hγ hε₀ 0)).le,
          ← Real.rpow_neg (div_pos hγ (deltaSeq_pos hγ hε₀ 0)).le]
        congr 1; ring
    _ ≤ γ * q ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le (le_thirty_pow s)) hγ.le

/-- Unified localization product bound reducing `N_{s+1}^{29}` and `N_{s+1}^5` factors to
`exists_delta_scale_ineq_succ`. -/
private lemma loc_scale_product_bound {τ γ α₁ C p q : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hC : 0 < C)
    (hexp : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + p) / (900 * τ) + (0 : ℝ) / (30 * τ) - q -
      30 * 0 < 0) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      deltaSeq γ ε₀ 0 < γ ∧
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + p / 29) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ q < 1 := by
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq_succ (C := C) hτ hγ hC le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτ hγ hε₀ h0 (s + 1)
  have hNrew : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + p / 29) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ =
      (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-24 * α₁ + p) := by
    rw [← Real.rpow_natCast _ 29, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  exact ⟨h0, by rw [mul_assoc C, hNrew]; exact hs⟩

/-- Localization and absence-of-eigenvalues decay bound:
`C * (N_{s+1}^{29})^{-α₁ + 2 d} * (N_{s+1}^5)^{α₁} * δ_{s+1}^{-14/3} < δ_{s+1}^{α₁ / (45 τ)}`
for all `s : ℕ`. (This corrects the missing `1 / τ` factor in the manuscript's intermediate bound
`δ_s^{α₁ / 36}` while preserving convergence to `0` as `s → ∞`.) -/
theorem loc_decay_bound {d : ℕ} {τ γ α₁ C : ℝ} (hτ : (d : ℝ) < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) <
        (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / (45 * τ)) := by
  have hτpos : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) hτ
  have hexp : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + 58 * (d : ℝ)) / (900 * τ) +
      (0 : ℝ) / (30 * τ) - (-(14 : ℝ) / 3 - α₁ / (45 * τ)) - 30 * 0 < 0 := by
    have h1 : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + 58 * (d : ℝ)) / (900 * τ) +
        (0 : ℝ) / (30 * τ) - (-(14 : ℝ) / 3 - α₁ / (45 * τ)) - 30 * 0 =
        (-4 * α₁ + 58 * (d : ℝ) + 4200 * τ) / (900 * τ) := by
      field_simp [hτpos.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ :=
    loc_scale_product_bound (p := 58 * (d : ℝ)) (q := -(14 : ℝ) / 3 - α₁ / (45 * τ))
      hτpos hγ hC hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have hs := (h ε₀ hε₀ hle s).2
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hsplit : (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3 - α₁ / (45 * τ)) =
      (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) / (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / (45 * τ)) :=
    Real.rpow_sub hds1 _ _
  rw [hsplit, ← mul_div_assoc, div_lt_one (Real.rpow_pos_of_pos hds1 _)] at hs
  rw [show 2 * (d : ℝ) = 58 * (d : ℝ) / 29 by ring]; exact hs

/-- Counterexample showing that the intermediate decay bound `δ_{s+1}^{α₁ / 36}` written in
`ShiWen-manuscript.tex` (`arXiv:2408.01913v1`) lines 2719/2724 (`-α₁ + 2 d`) and 3122/3127
(`-α₁ + d`, Theorem `\ref{aps}`) fails strictly as an upper bound for all `s : ℕ` whenever
`ε₀ > 0` is sufficiently small, for any `1 ≤ d`, `1 ≤ τ`, `2200 * τ < α₁`, `0 < γ`, and `0 < C`
(because `24 / (900 * τ) ≤ 24 / 900 = 2 / 75 < 1 / 36`). -/
theorem errata_loc_decay_bound_counterexample {d : ℕ} {τ γ α₁ C : ℝ} (hd : 1 ≤ d)
    (hτ : 1 ≤ τ) (hα₁ : 2200 * τ < α₁) (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / 36) <
        C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) ∧
      (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / 36) <
        C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (d : ℝ)) *
          ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ *
          (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
  have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hd
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hexp : (0 : ℝ) / (27000 * τ) + (24 * α₁ - 29 * (d : ℝ)) / (900 * τ) +
      (0 : ℝ) / (30 * τ) - (14 / 3 + α₁ / 36) - 30 * 0 < 0 := by
    have h1 : (0 : ℝ) / (27000 * τ) + (24 * α₁ - 29 * (d : ℝ)) / (900 * τ) +
        (0 : ℝ) / (30 * τ) - (14 / 3 + α₁ / 36) - 30 * 0 =
        (-((25 * τ - 24) * α₁) - 29 * (d : ℝ) - 4200 * τ) / (900 * τ) := by
      field_simp [hτpos.ne']; ring
    have htau_coeff : 0 < (25 * τ - 24) * α₁ := mul_pos (by linarith) hα₁_pos
    rw [h1]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ :=
    exists_delta_scale_ineq_succ (C := C⁻¹) hτpos hγ (inv_pos.mpr hC) le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hNge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτpos hγ hε₀ h0 (s + 1)
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := zero_lt_one.trans_le hNge1
  have hds1 := deltaSeq_pos hγ hε₀ (s + 1)
  have hN29ge1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29 := one_le_pow₀ hNge1
  have hpow_d : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (d : ℝ)) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ =
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ (24 * α₁ - 29 * (d : ℝ)))⁻¹ := by
    rw [← Real.rpow_natCast _ 29, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]
    congr 1; push_cast; ring
  have hdel_split : (deltaSeq γ ε₀ (s + 1)) ^ ((14 : ℝ) / 3 + α₁ / 36) =
      (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / 36) * ((deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_neg hds1.le, ← Real.rpow_add hds1]
    congr 1; ring
  set R : ℝ :=
    C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (d : ℝ)) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3)
  have hRpos : 0 < R := by positivity
  have hs_div : (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / 36) / R < 1 := by
    refine lt_of_eq_of_lt ?_ hs
    dsimp only [R]
    rw [mul_assoc C, hpow_d, hdel_split]
    field_simp [hC.ne', (Real.rpow_pos_of_pos hNpos _).ne',
      (Real.rpow_pos_of_pos hds1 _).ne']
  have hd_bound : (deltaSeq γ ε₀ (s + 1)) ^ (α₁ / 36) < R :=
    (div_lt_one hRpos).mp hs_div
  have h2d_mono : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (d : ℝ)) ≤
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN29ge1 (by linarith)
  have h2d_le : R ≤
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
    dsimp only [R]
    gcongr
  exact ⟨hd_bound.trans_le h2d_le, hd_bound⟩

/-- Concrete `d = 1`, `τ = 2`, `γ = 1 / 4`, `α₁ = 5000`, `C = 1` corollary of
`errata_loc_decay_bound_counterexample`, matching the intended-domain parameters of the AMO model
in `ModelWitness.lean`. -/
theorem errata_loc_decay_bound_amo_counterexample :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      (deltaSeq (1 / 4) ε₀ (s + 1)) ^ ((5000 : ℝ) / 36) <
        ((scaleN 2 (1 / 4) ε₀ (s + 1) : ℝ) ^ 29) ^ (-4998 : ℝ) *
          ((scaleN 2 (1 / 4) ε₀ (s + 1) : ℝ) ^ 5) ^ (5000 : ℝ) *
          (deltaSeq (1 / 4) ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) ∧
      (deltaSeq (1 / 4) ε₀ (s + 1)) ^ ((5000 : ℝ) / 36) <
        ((scaleN 2 (1 / 4) ε₀ (s + 1) : ℝ) ^ 29) ^ (-4999 : ℝ) *
          ((scaleN 2 (1 / 4) ε₀ (s + 1) : ℝ) ^ 5) ^ (5000 : ℝ) *
          (deltaSeq (1 / 4) ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) := by
  simpa only [one_mul, Nat.cast_one, show -(5000 : ℝ) + 2 * 1 = -4998 by norm_num,
    show -(5000 : ℝ) + 1 = -4999 by norm_num] using
    errata_loc_decay_bound_counterexample (d := 1) (τ := 2) (γ := 1 / 4) (α₁ := 5000) (C := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Dynamical localization decay bound (line 2845):
`C * (N_{s+1}^{29})^{-α₁ + 2 d} * (N_{s+1}^5)^{α₁} * δ_{s+1}^{-14/3} < N_{s+1}^{-15 α₁}`
for all `s : ℕ`. -/
theorem dyn_loc_decay_bound {d : ℕ} {τ γ α₁ C : ℝ} (hτ : (d : ℝ) < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) <
        (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-15 * α₁) := by
  have hτpos : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) hτ
  have hexp : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + (15 * α₁ + 58 * (d : ℝ))) / (900 * τ) +
      (0 : ℝ) / (30 * τ) - (-(14 : ℝ) / 3) - 30 * 0 < 0 := by
    have h1 : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + (15 * α₁ + 58 * (d : ℝ))) / (900 * τ) +
        (0 : ℝ) / (30 * τ) - (-(14 : ℝ) / 3) - 30 * 0 =
        (-9 * α₁ + 58 * (d : ℝ) + 4200 * τ) / (900 * τ) := by
      field_simp [hτpos.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ :=
    loc_scale_product_bound (p := 15 * α₁ + 58 * (d : ℝ)) (q := -(14 : ℝ) / 3) hτpos hγ hC hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hs⟩ := h ε₀ hε₀ hle s
  have hNpos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτpos hγ hε₀ h0 (s + 1)
  have hmul := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hNpos (-15 * α₁))
  rw [one_mul] at hmul
  have hNsplit : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) =
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (15 * α₁ + 58 * (d : ℝ)) / 29) *
        (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-15 * α₁) := by
    rw [← Real.rpow_natCast _ 29, ← Real.rpow_mul hNpos.le,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  rw [mul_assoc C, hNsplit]
  convert hmul using 1; ring

/-- Power-law localization annulus decay bound (lines 2798–2808):
`C * (N_{s+1}^{29})^{-α₁ + d} * (N_{s+1}^5)^{α₁} * δ_{s+1}^{-14/3} *
  (N_{s+2}^{29})^{d + α₁ / 60} < 1` for all `s : ℕ`. -/
theorem loc_annulus_decay_bound {d : ℕ} {τ γ α₁ C : ℝ} (hτ : (d : ℝ) < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hC : 0 < C) :
    ∃ ε_bound > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε_bound → ∀ s : ℕ,
      C * ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (d : ℝ)) *
        ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ (s + 1)) ^ (-(14 : ℝ) / 3) *
        ((scaleN τ γ ε₀ (s + 2) : ℝ) ^ 29) ^ ((d : ℝ) + α₁ / 60) < 1 := by
  have hτpos : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) hτ
  have hexp : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + 29 * (d : ℝ)) / (900 * τ) +
      (29 * ((d : ℝ) + α₁ / 60)) / (30 * τ) - (-(14 : ℝ) / 3) - 30 * 0 < 0 := by
    have h1 : (0 : ℝ) / (27000 * τ) + (-24 * α₁ + 29 * (d : ℝ)) / (900 * τ) +
        (29 * ((d : ℝ) + α₁ / 60)) / (30 * τ) - (-(14 : ℝ) / 3) - 30 * 0 =
        (-19 * α₁ + 1798 * (d : ℝ) + 8400 * τ) / (1800 * τ) := by
      field_simp [hτpos.ne']; ring
    rw [h1]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  obtain ⟨ε_bound, hεb, h⟩ := exists_delta_scale_ineq_succ (C := C) hτpos hγ hC le_rfl hexp
  refine ⟨ε_bound, hεb, fun ε₀ hε₀ hle s ↦ ?_⟩
  have ⟨h0, hall⟩ := h ε₀ hε₀ hle
  have hs := hall s
  rw [Real.rpow_zero, mul_one, Real.rpow_zero, mul_one] at hs
  have hN1pos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 1) : ℝ) := by
    exact_mod_cast scaleN_pos hτpos hγ hε₀ h0 (s + 1)
  have hN2pos : (0 : ℝ) < (scaleN τ γ ε₀ (s + 2) : ℝ) := by
    exact_mod_cast scaleN_pos hτpos hγ hε₀ h0 (s + 2)
  have hrew1 : ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 29) ^ (-α₁ + (d : ℝ)) *
      ((scaleN τ γ ε₀ (s + 1) : ℝ) ^ 5) ^ α₁ =
      (scaleN τ γ ε₀ (s + 1) : ℝ) ^ (-24 * α₁ + 29 * (d : ℝ)) := by
    rw [← Real.rpow_natCast _ 29, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul hN1pos.le, ← Real.rpow_mul hN1pos.le, ← Real.rpow_add hN1pos]
    congr 1; push_cast; ring
  have hrew2 : ((scaleN τ γ ε₀ (s + 2) : ℝ) ^ 29) ^ ((d : ℝ) + α₁ / 60) =
      (scaleN τ γ ε₀ (s + 2) : ℝ) ^ (29 * ((d : ℝ) + α₁ / 60)) := by
    rw [← Real.rpow_natCast _ 29, ← Real.rpow_mul hN2pos.le]; norm_cast
  rw [mul_assoc C, hrew1, hrew2]
  convert hs using 1; ring

end Papers.arxiv_2408_01913
