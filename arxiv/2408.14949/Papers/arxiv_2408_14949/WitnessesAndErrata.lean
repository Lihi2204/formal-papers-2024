module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.ExplorationAndDemand
public import Papers.arxiv_2408_14949.FiniteStateRates
public import Papers.arxiv_2408_14949.HolderRates
public import Papers.arxiv_2408_14949.TaskAllocation

import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Intended-Domain Non-Vacuity Witnesses and Compiled-Source Discrepancy Disproofs

Provides constructive non-degeneracy witnesses showing that `holderDensitySet M α lam n`
contains at least two distinct smooth positive densities for **all** `1 < M`, `0 < α ≤ 1`,
`0 < lam`, and `n : ℕ` (establishing joint non-vacuity of Propositions 4, 5, and 6), together
with concrete finite-state and step-density witnesses and compiling counterexamples for every
compiled-source erratum in Martin W. Cripps, *"The Asymptotic Cost of Complexity"*
(`arXiv:2408.14949v1`).

## Main declarations

* `Papers.«arxiv-2408.14949».tiltedAmplitude`,
  `Papers.«arxiv-2408.14949».tiltedLinearDensity`,
  `Papers.«arxiv-2408.14949».tiltedLinearDensity_mem_holderDensitySet`,
  `Papers.«arxiv-2408.14949».tiltedLinearDensity_ne_uniform`,
  `Papers.«arxiv-2408.14949».holderDensitySet_minimaxRisk_pos`,
  `Papers.«arxiv-2408.14949».linearZeroOne_mem_holderDensitySet`: universal non-degeneracy and
  strictly positive minimax risk on `holderDensitySet M α lam n` for all valid parameters.
* `Papers.«arxiv-2408.14949».twoStateFiniteExample_witness`: genuine 2-state finite experiment
  witnessing Proposition 1 and positive finite-state minimax risk.
* `Papers.«arxiv-2408.14949».twoStepDensity`,
  `Papers.«arxiv-2408.14949».twoStepDensity_klDiv`: piecewise-constant bounded densities on
  `[0, 1]` and closed-form KL divergence evaluation.
* `Papers.«arxiv-2408.14949».erratum_prop1_diagonal_counterexample`,
  `Papers.«arxiv-2408.14949».erratum_prop1_proof_neg_exp_counterexample`: counterexamples to
  the diagonal `i = j` formulation and `exp (-λ t)` denominator in Proposition 1.
* `Papers.«arxiv-2408.14949».erratum_klDiv_asymmetry_witness`,
  `Papers.«arxiv-2408.14949».erratum_lemma1_linear_eps_counterexample`: counterexamples to KL
  symmetry in `B^K_ε` and the linear `log N_K(ε) + t * ε` bound in Lemma 1 (`\label{sb}`).
* `Papers.«arxiv-2408.14949».erratum_prop5_beta_ge_one_counterexample`: counterexample to
  Proposition 5 (`\label{lo}`) when `β ≥ 1`.
* `Papers.«arxiv-2408.14949».erratum_sec5_exploration_missing_d_inv`,
  `Papers.«arxiv-2408.14949».erratum_sec6_foc_exponent_counterexample`: counterexamples to the
  unnormalized Section 5.2 objective (line 732) and the Section 6 FOC exponent (line 792).

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 4.4 / Propositions 4–6 (`\label{tig}`, `\label{lo}`, `\label{fgg}`):
  `tiltedLinearDensity`, `tiltedLinearDensity_mem_holderDensitySet`,
  `holderDensitySet_minimaxRisk_pos`.
* Compiled-source discrepancy counterexamples: see `README.md#formalization-notes`.

## Formalization notes

Documents and proves compiling Lean counterexamples for the compiled statements in
`arXiv:2408.14949v1` lines 337, 403, 452, 692, 732, 792, 935–939, and 1434–1436.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 1. Universal Non-Vacuity Witnesses on `holderDensitySet` -/

section NonVacuityWitnesses

/-- Amplitude `ε = min (min (lam / 2) ((1 - M⁻¹) / 2)) ((M - 1) / 2)` ensuring that
`x ↦ 1 + ε * (x - 1 / 2)` lies in `[M⁻¹, M]` and satisfies the `lam`-Hölder/derivative bounds
for every `n : ℕ`. -/
@[expose] noncomputable def tiltedAmplitude (M lam : ℝ) : ℝ :=
  min (min (lam / 2) ((1 - M⁻¹) / 2)) ((M - 1) / 2)

/-- Definitional unfolding of `tiltedAmplitude`. -/
theorem tiltedAmplitude_def (M lam : ℝ) :
    tiltedAmplitude M lam = min (min (lam / 2) ((1 - M⁻¹) / 2)) ((M - 1) / 2) := rfl

/-- `tiltedAmplitude M lam` is strictly positive whenever `1 < M` and `0 < lam`. -/
theorem tiltedAmplitude_pos {M lam : ℝ} (hM : 1 < M) (hlam : 0 < lam) :
    0 < tiltedAmplitude M lam := by
  have hinv : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  rw [tiltedAmplitude_def]
  exact lt_min (lt_min (by linarith) (by linarith)) (by linarith)

/-- Constructive non-uniform affine density `x ↦ 1 + tiltedAmplitude M lam * (x - 1 / 2)` on
`[0, 1]`. -/
@[expose] noncomputable def tiltedLinearDensity {M lam : ℝ} (hM : 1 < M) (hlam : 0 < lam) :
    BoundedDensity 0 1 M where
  toFun := fun x ↦ 1 + tiltedAmplitude M lam * ((x : ℝ) - 1 / 2)
  measurable_toFun :=
    (continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const)))
      |>.measurable
  lower_bound := fun x ↦ by
    have hε_pos := tiltedAmplitude_pos hM hlam
    have hε_le : tiltedAmplitude M lam ≤ (1 - M⁻¹) / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    nlinarith
  upper_bound := fun x ↦ by
    have hε_pos := tiltedAmplitude_pos hM hlam
    have hε_le : tiltedAmplitude M lam ≤ (M - 1) / 2 := min_le_right _ _
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    nlinarith
  integral_eq_one := by
    rw [intervalLebesgue_def, integral_subtype_comap measurableSet_Icc
        (fun x : ℝ ↦ 1 + tiltedAmplitude M lam * (x - 1 / 2)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun x : ℝ ↦ tiltedAmplitude M lam * (x - 1 / 2))
        (continuous_const.intervalIntegrable 0 1)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 / 2 : ℝ))
        (continuous_id.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-- Evaluation of `tiltedLinearDensity` at `x ∈ [0, 1]`. -/
@[simp]
theorem tiltedLinearDensity_apply {M lam : ℝ} (hM : 1 < M) (hlam : 0 < lam)
    (x : Set.Icc (0 : ℝ) 1) :
    tiltedLinearDensity hM hlam x = 1 + tiltedAmplitude M lam * ((x : ℝ) - 1 / 2) := rfl

/-- For every `1 < M`, `0 < α ≤ 1`, `0 < lam`, and `n : ℕ`, `tiltedLinearDensity hM hlam` belongs
to `holderDensitySet M α lam n`. -/
theorem tiltedLinearDensity_mem_holderDensitySet {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α)
    (hα1 : α ≤ 1) (hlam : 0 < lam) (n : ℕ) :
    tiltedLinearDensity hM hlam ∈ holderDensitySet M α lam n := by
  let ε := tiltedAmplitude M lam
  have hε_pos : 0 < ε := tiltedAmplitude_pos hM hlam
  have hε_le_lam : ε ≤ lam := by
    have h1 : ε ≤ lam / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  let g : ℝ → ℝ := fun x ↦ 1 + ε * (x - 1 / 2)
  have hg_cd : ContDiff ℝ ⊤ g := by dsimp [g]; fun_prop
  have heq : Set.EqOn (densityExt (tiltedLinearDensity hM hlam)) g (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ by rw [densityExt_of_mem _ hx, tiltedLinearDensity_apply]
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hg_d1 : ∀ x : ℝ, HasDerivAt g ε x := fun x ↦ by
    dsimp [g]
    have hd : HasDerivAt (fun y : ℝ ↦ 1 + ε * (y - 1 / 2)) (0 + ε * (1 - 0)) x :=
      (hasDerivAt_const x (1 : ℝ)).add
        (((hasDerivAt_id' x).sub (hasDerivAt_const x (1 / 2 : ℝ))).const_mul ε)
    exact hd.congr_deriv (by ring)
  have hderiv1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin 1 (densityExt (tiltedLinearDensity hM hlam)) (Set.Icc 0 1) x = ε := by
    intro x hx
    rw [iteratedDerivWithin_congr heq hx, iteratedDerivWithin_one]
    exact (hg_d1 x).hasDerivWithinAt.derivWithin (hu.uniqueDiffWithinAt hx)
  have hg_d1_on : Set.EqOn (iteratedDerivWithin 1 g (Set.Icc 0 1)) (Function.const ℝ ε)
      (Set.Icc (0 : ℝ) 1) := fun z hz ↦ by
    rw [iteratedDerivWithin_one]
    exact (hg_d1 z).hasDerivWithinAt.derivWithin (hu.uniqueDiffWithinAt hz)
  have hderiv2 : Set.EqOn (iteratedDerivWithin 2 g (Set.Icc 0 1)) (Function.const ℝ 0)
      (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
    rw [iteratedDerivWithin_succ, derivWithin_congr hg_d1_on (hg_d1_on hy)]
    exact congrFun (derivWithin_const _ _) _
  have hderiv_ge2_g : ∀ m : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin (m + 2) g (Set.Icc 0 1) x = 0 := by
    intro m
    induction m with
    | zero => intro x hx; exact hderiv2 hx
    | succ m ih =>
      intro x hx
      have hih_on : Set.EqOn (iteratedDerivWithin (m + 2) g (Set.Icc 0 1)) (Function.const ℝ 0)
          (Set.Icc (0 : ℝ) 1) := ih
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDerivWithin_succ,
        derivWithin_congr hih_on (ih x hx)]
      exact congrFun (derivWithin_const _ _) _
  have hderiv_ge2 : ∀ k : ℕ, 2 ≤ k → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (densityExt (tiltedLinearDensity hM hlam)) (Set.Icc 0 1) x = 0 := by
    intro k hk x hx
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [iteratedDerivWithin_congr heq hx]
    exact hderiv_ge2_g m x hx
  refine ⟨fun _ hx ↦ densityExt_of_notMem _ hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [densityExt_of_mem _ hx]
    exact ⟨(tiltedLinearDensity hM hlam).lower_bound_coe ⟨x, hx⟩,
      (tiltedLinearDensity hM hlam).upper_bound_coe ⟨x, hx⟩⟩
  · rw [setIntegral_congr_fun measurableSet_Icc heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [g]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 : ℝ))
        (g := fun x : ℝ ↦ ε * (x - 1 / 2))
        (continuous_const.intervalIntegrable 0 1)
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable 0 1),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 / 2 : ℝ))
        (continuous_id.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · exact (hg_cd.contDiffOn.of_le le_top).congr heq
  · intro k hk1 _ x hx
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · rw [hderiv1 x hx, abs_of_nonneg hε_pos.le]; exact hε_le_lam
    · rw [hderiv_ge2 k hgt x hx, abs_zero]; exact hlam.le
  · intro x hx y hy
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [iteratedDerivWithin_zero, densityExt_of_mem _ hx, densityExt_of_mem _ hy,
        tiltedLinearDensity_apply]
      have hdiff : |(1 + ε * (x - 1 / 2)) - (1 + ε * (y - 1 / 2))| = ε * |x - y| := by
        rw [show (1 + ε * (x - 1 / 2)) - (1 + ε * (y - 1 / 2)) = ε * (x - y) by ring,
          abs_mul, abs_of_nonneg hε_pos.le]
      rw [hdiff]
      have hxy1 : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hpow : |x - y| ≤ |x - y| ^ α := by
        rcases (abs_nonneg (x - y)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hα.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hxy1 hα1
      calc ε * |x - y| ≤ lam * |x - y| := mul_le_mul_of_nonneg_right hε_le_lam (abs_nonneg _)
        _ ≤ lam * |x - y| ^ α := mul_le_mul_of_nonneg_left hpow hlam.le
    · have hpow_nn : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
      rcases eq_or_ne n 1 with rfl | hn1
      · rw [hderiv1 x hx, hderiv1 y hy, sub_self, abs_zero]
        exact mul_nonneg hlam.le hpow_nn
      · have hn2 : 2 ≤ n := by omega
        rw [hderiv_ge2 n hn2 x hx, hderiv_ge2 n hn2 y hy, sub_self, abs_zero]
        exact mul_nonneg hlam.le hpow_nn

/-- `tiltedLinearDensity hM hlam` is strictly distinct from `BoundedDensity.uniformZeroOne`. -/
theorem tiltedLinearDensity_ne_uniform {M lam : ℝ} (hM : 1 < M) (hlam : 0 < lam) :
    tiltedLinearDensity hM hlam ≠ BoundedDensity.uniformZeroOne hM.le := by
  intro heq
  have h1 := DFunLike.congr_fun heq ⟨1, right_mem_Icc.mpr zero_le_one⟩
  simp only [tiltedLinearDensity_apply, BoundedDensity.uniformZeroOne_apply] at h1
  have hε_pos := tiltedAmplitude_pos hM hlam
  linarith

/-- Joint non-vacuity for the full Hölder class (`Propositions 4, 5, 6`): for ALL `M > 1`,
`0 < α ≤ 1`, `lam > 0`, and `n : ℕ`, `holderDensitySet M α lam n` contains two continuous
distinct densities and satisfies `0 < minimaxRiskSet (holderDensitySet M α lam n) t` for all `t`. -/
theorem holderDensitySet_minimaxRisk_pos {M α lam : ℝ} (hM : 1 < M) (hα : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (n t : ℕ) :
    0 < hellingerSqDensity (BoundedDensity.uniformZeroOne hM.le)
        (tiltedLinearDensity hM hlam) ∧
      0 < minimaxRiskSet (holderDensitySet M α lam n) t := by
  have hcont_tilt : Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ tiltedLinearDensity hM hlam x) :=
    continuous_const.add (continuous_const.mul (continuous_subtype_val.sub continuous_const))
  have hpos : 0 < hellingerSqDensity (BoundedDensity.uniformZeroOne hM.le)
      (tiltedLinearDensity hM hlam) :=
    hellingerSqDensity_pos_of_ne_of_continuous zero_lt_one continuous_const hcont_tilt
      (tiltedLinearDensity_ne_uniform hM hlam).symm
  exact ⟨hpos, minimaxRiskSet_pos_of_two_distinct zero_lt_one
    (uniformZeroOne_mem_holderDensitySet hM.le hα hlam.le n)
    (tiltedLinearDensity_mem_holderDensitySet hM hα hα1 hlam n) hpos t⟩

/-- `BoundedDensity.linearZeroOne` belongs to `holderDensitySet M α 1 0` when `M ≥ 2` and
`0 < α ≤ 1`. -/
theorem linearZeroOne_mem_holderDensitySet {M α : ℝ} (hM : 2 ≤ M) (hα : 0 < α) (hα1 : α ≤ 1) :
    BoundedDensity.linearZeroOne hM ∈ holderDensitySet M α 1 0 := by
  let g : ℝ → ℝ := fun x ↦ 1 / 2 + x
  have hg_cd : ContDiff ℝ ⊤ g := by dsimp [g]; fun_prop
  have heq : Set.EqOn (densityExt (BoundedDensity.linearZeroOne hM)) g (Set.Icc (0 : ℝ) 1) :=
    fun x hx ↦ by rw [densityExt_of_mem _ hx, BoundedDensity.linearZeroOne_apply]
  refine ⟨fun _ hx ↦ densityExt_of_notMem _ hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [densityExt_of_mem _ hx]
    exact ⟨(BoundedDensity.linearZeroOne hM).lower_bound_coe ⟨x, hx⟩,
      (BoundedDensity.linearZeroOne hM).upper_bound_coe ⟨x, hx⟩⟩
  · rw [setIntegral_congr_fun measurableSet_Icc heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [g]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ (1 / 2 : ℝ)) (g := fun x : ℝ ↦ x)
        (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    norm_num
  · exact (hg_cd.contDiffOn.of_le le_top).congr heq
  · intro k hk1 hk0; omega
  · intro x hx y hy
    simp only [iteratedDerivWithin_zero, densityExt_of_mem _ hx, densityExt_of_mem _ hy,
      BoundedDensity.linearZeroOne_apply, add_sub_add_left_eq_sub, one_mul]
    have hxy1 : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rcases (abs_nonneg (x - y)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hα.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hxy1 hα1

/-- Genuine 2-state finite experiment on `[0, 1]` satisfying every hypothesis of
`proposition_1_param` and `proposition_1_set` (`BoundedDensity.uniformZeroOne`,
`BoundedDensity.linearZeroOne`), yielding `λ* < 0` and strictly positive finite-state minimax
risk. -/
theorem twoStateFiniteExample_witness (t : ℕ) :
    let p : Fin 2 → BoundedDensity 0 1 2 :=
      ![BoundedDensity.uniformZeroOne (by norm_num), BoundedDensity.linearZeroOne (by norm_num)]
    (∀ i j : Fin 2, i ≠ j → 0 < hellingerSqDensity (p i) (p j)) ∧
      maxChernoffExponent (n := 2) le_rfl p < 0 ∧
      0 < minimaxRiskParam p t ∧
      0 < minimaxRiskSet (Set.range p) t := by
  intro p
  obtain ⟨_, hpos⟩ := BoundedDensity.linearZeroOne_ne_and_hellingerSq_pos (M := 2) le_rfl
  have hp0 : p 0 = BoundedDensity.uniformZeroOne (by norm_num) := rfl
  have hp1 : p 1 = BoundedDensity.linearZeroOne (by norm_num) := rfl
  have hsep : ∀ i j : Fin 2, i ≠ j → 0 < hellingerSqDensity (p i) (p j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 0 < hellingerSqDensity (p 0) (p 1)
      rw [hp0, hp1]
      exact hpos
    · change 0 < hellingerSqDensity (p 1) (p 0)
      rw [hp1, hp0, hellingerSqDensity_comm]
      exact hpos
    · exact absurd rfl hij
  have hprop := proposition_1_param zero_lt_one (n := 2) le_rfl p hsep
  refine ⟨hsep, hprop.1, ?_, ?_⟩
  · exact minimaxRiskParam_pos_of_two_distinct (measurable_of_countable p) zero_lt_one
      (θ₁ := 0) (θ₂ := 1) (hsep 0 1 (by decide)) t
  · exact minimaxRiskSet_pos_of_two_distinct zero_lt_one (P := Set.range p)
      (p₁ := p 0) (p₂ := p 1) ⟨0, rfl⟩ ⟨1, rfl⟩ (hsep 0 1 (by decide)) t

end NonVacuityWitnesses

/-! ### 2. Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Piecewise-constant two-step bounded density on `[0, 1]` taking value `v₁` on `[0, 1 / 2]` and
`v₂` on `(1 / 2, 1]` with `v₁, v₂ ∈ [4⁻¹, 4]` and `v₁ + v₂ = 2`. -/
@[expose] noncomputable def twoStepDensity (v₁ v₂ : ℝ) (h1 : (4 : ℝ)⁻¹ ≤ v₁) (h2 : v₁ ≤ 4)
    (h3 : (4 : ℝ)⁻¹ ≤ v₂) (h4 : v₂ ≤ 4) (hsum : v₁ + v₂ = 2) : BoundedDensity 0 1 4 where
  toFun := fun x ↦ if (x : ℝ) ≤ 1 / 2 then v₁ else v₂
  measurable_toFun :=
    Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  lower_bound := fun x ↦ by split_ifs <;> assumption
  upper_bound := fun x ↦ by split_ifs <;> assumption
  integral_eq_one := by
    rw [intervalLebesgue_def,
      integral_subtype_comap measurableSet_Icc (fun x : ℝ ↦ if x ≤ 1 / 2 then v₁ else v₂),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsplit : (∫ x in (0 : ℝ)..1, if x ≤ 1 / 2 then v₁ else v₂) =
        (∫ x in (0 : ℝ)..(1 / 2), if x ≤ 1 / 2 then v₁ else v₂) +
          ∫ x in (1 / 2 : ℝ)..1, if x ≤ 1 / 2 then v₁ else v₂ := by
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · refine ((continuous_const (y := v₁)).intervalIntegrable 0 (1 / 2)).congr fun x hx ↦ ?_
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
        exact (ite_eq_left hx.2).symm
      · refine ((continuous_const (y := v₂)).intervalIntegrable (1 / 2) 1).congr fun x hx ↦ ?_
        rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        exact (ite_eq_right (not_le.mpr hx.1)).symm
    have hL : (∫ x in (0 : ℝ)..(1 / 2), if x ≤ 1 / 2 then v₁ else v₂) =
        ∫ _ in (0 : ℝ)..(1 / 2), v₁ := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      exact ite_eq_left hx.2
    have hR : (∫ x in (1 / 2 : ℝ)..1, if x ≤ 1 / 2 then v₁ else v₂) =
        ∫ _ in (1 / 2 : ℝ)..1, v₂ := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      exact ite_eq_right (not_le.mpr hx.1)
    rw [hsplit, hL, hR, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    linarith

/-- Pointwise evaluation of `twoStepDensity`. -/
@[simp]
theorem twoStepDensity_apply (v₁ v₂ : ℝ) (h1 : (4 : ℝ)⁻¹ ≤ v₁) (h2 : v₁ ≤ 4)
    (h3 : (4 : ℝ)⁻¹ ≤ v₂) (h4 : v₂ ≤ 4) (hsum : v₁ + v₂ = 2) (x : Set.Icc (0 : ℝ) 1) :
    twoStepDensity v₁ v₂ h1 h2 h3 h4 hsum x = if (x : ℝ) ≤ 1 / 2 then v₁ else v₂ := rfl

/-- Closed-form Kullback–Leibler divergence between two `twoStepDensity` witnesses on `[0, 1]`. -/
theorem twoStepDensity_klDiv {v₁ v₂ w₁ w₂ : ℝ}
    (hv₁ : (4 : ℝ)⁻¹ ≤ v₁) (hv₁' : v₁ ≤ 4) (hv₂ : (4 : ℝ)⁻¹ ≤ v₂) (hv₂' : v₂ ≤ 4)
    (hvsum : v₁ + v₂ = 2)
    (hw₁ : (4 : ℝ)⁻¹ ≤ w₁) (hw₁' : w₁ ≤ 4) (hw₂ : (4 : ℝ)⁻¹ ≤ w₂) (hw₂' : w₂ ≤ 4)
    (hwsum : w₁ + w₂ = 2) :
    klDivDensity (twoStepDensity v₁ v₂ hv₁ hv₁' hv₂ hv₂' hvsum)
      (twoStepDensity w₁ w₂ hw₁ hw₁' hw₂ hw₂' hwsum) =
      (1 / 2 : ℝ) * (v₁ * Real.log (v₁ / w₁) + v₂ * Real.log (v₂ / w₂)) := by
  let p := twoStepDensity v₁ v₂ hv₁ hv₁' hv₂ hv₂' hvsum
  let q := twoStepDensity w₁ w₂ hw₁ hw₁' hw₂ hw₂' hwsum
  change klDivDensity p q = _
  rw [klDivDensity_eq_integral_log zero_lt_one, intervalLebesgue_def]
  have hcoe : (fun x : Set.Icc (0 : ℝ) 1 ↦ p x * Real.log (p x / q x)) =
      fun x : Set.Icc (0 : ℝ) 1 ↦
        (if (x : ℝ) ≤ 1 / 2 then v₁ else v₂) *
          Real.log ((if (x : ℝ) ≤ 1 / 2 then v₁ else v₂) /
            (if (x : ℝ) ≤ 1 / 2 then w₁ else w₂)) := rfl
  rw [hcoe, integral_subtype_comap measurableSet_Icc
      (fun x : ℝ ↦ (if x ≤ 1 / 2 then v₁ else v₂) *
        Real.log ((if x ≤ 1 / 2 then v₁ else v₂) / (if x ≤ 1 / 2 then w₁ else w₂))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let φ : ℝ → ℝ := fun x ↦ (if x ≤ 1 / 2 then v₁ else v₂) *
    Real.log ((if x ≤ 1 / 2 then v₁ else v₂) / (if x ≤ 1 / 2 then w₁ else w₂))
  have hsplit : (∫ x in (0 : ℝ)..1, φ x) =
      (∫ x in (0 : ℝ)..(1 / 2), φ x) + ∫ x in (1 / 2 : ℝ)..1, φ x := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · refine ((continuous_const (y := v₁ * Real.log (v₁ / w₁))).intervalIntegrable 0 (1 / 2)).congr
        fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      dsimp [φ]; rw [ite_eq_left hx.2, ite_eq_left hx.2]
    · refine ((continuous_const (y := v₂ * Real.log (v₂ / w₂))).intervalIntegrable (1 / 2) 1).congr
        fun x hx ↦ ?_
      rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
      dsimp [φ]; rw [ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.1)]
  have hL : (∫ x in (0 : ℝ)..(1 / 2), φ x) =
      ∫ _ in (0 : ℝ)..(1 / 2), v₁ * Real.log (v₁ / w₁) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    dsimp [φ]; rw [ite_eq_left hx.2, ite_eq_left hx.2]
  have hR : (∫ x in (1 / 2 : ℝ)..1, φ x) =
      ∫ _ in (1 / 2 : ℝ)..1, v₂ * Real.log (v₂ / w₂) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
    dsimp [φ]; rw [ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.1)]
  change (∫ x in (0 : ℝ)..1, φ x) = _
  rw [hsplit, hL, hR, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Counterexample to Section 3, Proposition 1 (`\label{msfii}`, line 337 of `arXiv:2408.14949v1`)
when $\lambda^* = \max_{i,j} \lambda_{ij}$ includes diagonal terms $i = j$: on the genuine
2-state experiment `p = ![uniformZeroOne, linearZeroOne]` (`n = 2 ≥ 2`, pairwise statistically
distinct), diagonal terms force `lamStarAll = 0`, making `Set.Ioo lamStarAll 0 = ∅`, while
`minimaxRiskParam p` and `minimaxRiskSet (Set.range p)` decay exponentially at rate `λ* < 0`, so
no sublinear `o(t)` (`o(t) / t → 0`) can satisfy `exp (lamStarAll * t + o t) ≤ C_t`. -/
theorem erratum_prop1_diagonal_counterexample :
    let p : Fin 2 → BoundedDensity 0 1 2 :=
      ![BoundedDensity.uniformZeroOne (by norm_num), BoundedDensity.linearZeroOne (by norm_num)]
    let lamStarAll := (Finset.univ : Finset (Fin 2 × Fin 2)).sup' ⟨(0, 0), Finset.mem_univ _⟩
      (fun ij ↦ chernoffExponent (p ij.1) (p ij.2))
    (∀ i j : Fin 2, i ≠ j → 0 < hellingerSqDensity (p i) (p j)) ∧
      lamStarAll = 0 ∧
      Set.Ioo lamStarAll 0 = ∅ ∧
      (¬ ∃ o : ℕ → ℝ, Filter.Tendsto (fun t : ℕ ↦ o t / (t : ℝ)) Filter.atTop (nhds 0) ∧
        ∀ t : ℕ, Real.exp (lamStarAll * (t : ℝ) + o t) ≤ minimaxRiskParam p t) ∧
      (¬ ∃ o : ℕ → ℝ, Filter.Tendsto (fun t : ℕ ↦ o t / (t : ℝ)) Filter.atTop (nhds 0) ∧
        ∀ t : ℕ, Real.exp (lamStarAll * (t : ℝ) + o t) ≤ minimaxRiskSet (Set.range p) t) := by
  intro p lamStarAll
  obtain ⟨_, hpos⟩ := BoundedDensity.linearZeroOne_ne_and_hellingerSq_pos (M := 2) le_rfl
  have hp0 : p 0 = BoundedDensity.uniformZeroOne (by norm_num) := rfl
  have hp1 : p 1 = BoundedDensity.linearZeroOne (by norm_num) := rfl
  have hsep : ∀ i j : Fin 2, i ≠ j → 0 < hellingerSqDensity (p i) (p j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change 0 < hellingerSqDensity (p 0) (p 1); rw [hp0, hp1]; exact hpos
    · change 0 < hellingerSqDensity (p 1) (p 0); rw [hp1, hp0, hellingerSqDensity_comm]; exact hpos
    · exact absurd rfl hij
  have hch_le0 : ∀ q r : BoundedDensity 0 1 2, chernoffExponent q r ≤ 0 := fun q r ↦ by
    have hinfo_pos : 0 < chernoffInfo q r := by
      have h1 : 0 < (2 : ℝ)⁻¹ * (intervalLebesgue 0 1).real Set.univ := by
        rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num
      refine h1.trans_le ?_
      rw [chernoffInfo_def]
      refine le_csInf ⟨hellingerIntegralDensity q r 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
      rintro _ ⟨κ, hκ, rfl⟩
      rw [hellingerIntegralDensity_def]
      have hconst : (2 : ℝ)⁻¹ * (intervalLebesgue 0 1).real Set.univ =
          ∫ _ : Set.Icc (0 : ℝ) 1, (2 : ℝ)⁻¹ ∂(intervalLebesgue 0 1) := by
        rw [integral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine integral_mono (integrable_const _) ?_ fun x ↦ ?_
      · refine (integrable_const (2 : ℝ)).mono'
          (((q.measurable_toFun.pow_const κ).mul
            (r.measurable_toFun.pow_const (1 - κ)))).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        have hnn : 0 ≤ q y ^ κ * r y ^ (1 - κ) :=
          mul_nonneg (Real.rpow_nonneg (q.nonneg zero_lt_one y) _)
            (Real.rpow_nonneg (r.nonneg zero_lt_one y) _)
        rw [Real.norm_of_nonneg hnn]
        calc q y ^ κ * r y ^ (1 - κ)
            ≤ (2 : ℝ) ^ κ * (2 : ℝ) ^ (1 - κ) :=
              mul_le_mul (Real.rpow_le_rpow (q.nonneg zero_lt_one y) (q.upper_bound_coe y) hκ.1)
                (Real.rpow_le_rpow (r.nonneg zero_lt_one y) (r.upper_bound_coe y)
                  (sub_nonneg.mpr hκ.2))
                (Real.rpow_nonneg (r.nonneg zero_lt_one y) _) (by positivity)
          _ = (2 : ℝ) ^ (κ + (1 - κ)) := (Real.rpow_add two_pos κ (1 - κ)).symm
          _ = 2 := by rw [add_sub_cancel, Real.rpow_one]
      · calc (2 : ℝ)⁻¹ = ((2 : ℝ)⁻¹) ^ (κ + (1 - κ)) := by rw [add_sub_cancel, Real.rpow_one]
          _ = ((2 : ℝ)⁻¹) ^ κ * ((2 : ℝ)⁻¹) ^ (1 - κ) := Real.rpow_add (by norm_num) κ (1 - κ)
          _ ≤ q x ^ κ * r x ^ (1 - κ) :=
            mul_le_mul (Real.rpow_le_rpow (by norm_num) (q.lower_bound_coe x) hκ.1)
              (Real.rpow_le_rpow (by norm_num) (r.lower_bound_coe x) (sub_nonneg.mpr hκ.2))
              (by positivity) (Real.rpow_nonneg (q.nonneg zero_lt_one x) _)
    have hinfo_le1 : chernoffInfo q r ≤ 1 := by
      rw [chernoffInfo_def]
      have h0 : hellingerIntegralDensity q r 0 = 1 := by
        rw [hellingerIntegralDensity_def]
        have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ q x ^ (0 : ℝ) * r x ^ (1 - (0 : ℝ))) =
            fun x ↦ r x := by ext x; simp [Real.rpow_zero, Real.rpow_one]
        rw [heq, r.integral_eq_one_coe]
      have hbdd_i : BddBelow ((hellingerIntegralDensity q r) '' Set.Icc 0 1) :=
        ⟨0, fun _ ⟨κ, _, h⟩ ↦ h ▸ integral_nonneg fun x ↦
          mul_nonneg (Real.rpow_nonneg (q.nonneg zero_lt_one x) _)
            (Real.rpow_nonneg (r.nonneg zero_lt_one x) _)⟩
      exact (csInf_le hbdd_i ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩).trans_eq h0
    rw [chernoffExponent_def]
    exact Real.log_nonpos hinfo_pos.le hinfo_le1
  have hch00 : chernoffExponent (p 0) (p 0) = 0 := by
    rw [hp0]
    have hint_eq : ∀ κ : ℝ,
        hellingerIntegralDensity (BoundedDensity.uniformZeroOne (M := 2) (by norm_num))
          (BoundedDensity.uniformZeroOne (M := 2) (by norm_num)) κ = 1 := fun κ ↦ by
      rw [hellingerIntegralDensity_def]
      simp only [BoundedDensity.uniformZeroOne_apply, Real.one_rpow, integral_const,
        smul_eq_mul, mul_one, intervalLebesgue_real_univ_of_le zero_le_one, sub_zero]
    have hinfo : chernoffInfo (BoundedDensity.uniformZeroOne (M := 2) (by norm_num))
        (BoundedDensity.uniformZeroOne (M := 2) (by norm_num)) = 1 := by
      rw [chernoffInfo_def]
      have him : (hellingerIntegralDensity (BoundedDensity.uniformZeroOne (M := 2) (by norm_num))
          (BoundedDensity.uniformZeroOne (M := 2) (by norm_num))) '' Set.Icc (0 : ℝ) 1 = {1} := by
        ext y; simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨κ, _, h⟩ ↦ h ▸ hint_eq κ,
          fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, (hint_eq 0).trans hy.symm⟩⟩
      rw [him, csInf_singleton]
    rw [chernoffExponent_def, hinfo, Real.log_one]
  have hlam0 : lamStarAll = 0 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.sup'_le_iff _ _).mpr fun ij _ ↦ hch_le0 (p ij.1) (p ij.2)
    · have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin 2 × Fin 2)))
        (f := fun ij : Fin 2 × Fin 2 ↦ chernoffExponent (p ij.1) (p ij.2))
        (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))
      simpa only [hch00] using hle
  have hIoo : Set.Ioo lamStarAll 0 = ∅ := by simp [hlam0]
  have hrefute : ∀ C : ℕ → ℝ,
      (∃ lam < 0, HasLearningEfficiency C (fun t : ℕ ↦ Real.exp (lam * (t : ℝ)))) →
      ¬ ∃ o : ℕ → ℝ, Filter.Tendsto (fun t : ℕ ↦ o t / (t : ℝ)) Filter.atTop (nhds 0) ∧
        ∀ t : ℕ, Real.exp (lamStarAll * (t : ℝ) + o t) ≤ C t := by
    rintro C ⟨lam, hlam_neg, heff⟩ ⟨o, ho_tend, ho_le⟩
    obtain ⟨_, _, B, hB_nn, hB_ev⟩ := (hasLearningEfficiency_iff_eventually_le _ _).mp heff
    have hB1_pos : 0 < B + 1 := by linarith
    have ho_ev : ∀ᶠ t : ℕ in Filter.atTop, lam / 2 < o t / (t : ℝ) :=
      ho_tend.eventually (eventually_gt_nhds (by linarith : lam / 2 < 0))
    have hconst_ev : ∀ᶠ t : ℕ in Filter.atTop,
        Real.log (B + 1) / (t : ℝ) < -lam / 2 :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (eventually_lt_nhds (by linarith : 0 < -lam / 2))
    obtain ⟨t, ht1, htB, hto, htc⟩ :=
      ((Filter.eventually_ge_atTop 1).and (hB_ev.and (ho_ev.and hconst_ev))).exists
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hCt_le : C t ≤ (B + 1) * Real.exp (lam * (t : ℝ)) := by
      have h1 : C t ≤ B * Real.exp (lam * (t : ℝ)) := (div_le_iff₀ (Real.exp_pos _)).mp htB
      linarith [Real.exp_pos (lam * (t : ℝ))]
    have hCt_ge : Real.exp (o t) ≤ C t := by simpa [hlam0] using ho_le t
    have hlog := Real.log_le_log (Real.exp_pos _) (hCt_ge.trans hCt_le)
    rw [Real.log_exp, Real.log_mul hB1_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog ht_pos.le
    rw [add_div, mul_div_cancel_right₀ _ ht_pos.ne'] at hdiv
    linarith
  have hp1_param := proposition_1_param zero_lt_one (n := 2) le_rfl p hsep
  have hp1_set := proposition_1_set zero_lt_one (n := 2) le_rfl p hsep
  set lamStar := maxChernoffExponent (n := 2) le_rfl p
  have hlam_mid : lamStar / 2 ∈ Set.Ioo lamStar 0 :=
    ⟨by linarith [hp1_param.1], by linarith [hp1_param.1]⟩
  exact ⟨hsep, hlam0, hIoo,
    hrefute _ ⟨lamStar / 2, hlam_mid.2, hp1_param.2.1 _ hlam_mid⟩,
    hrefute _ ⟨lamStar / 2, hlam_mid.2, hp1_set.2.1 _ hlam_mid⟩⟩

/-- Counterexample to Appendix A.1 (lines 935–939 of `arXiv:2408.14949v1`): for `λ ∈ (λ*, 0)`,
`r_t := Real.exp (-λ * t)` diverges to `∞` as `t → ∞`, violating Definition 1 (`r_t → 0`), and
`C_t / exp (-λ * t)` does not satisfy the positive lower bound `exp (t * (λ* - λ))` on
`twoStateFiniteExample_witness`. -/
theorem erratum_prop1_proof_neg_exp_counterexample {lam : ℝ} (hlam : lam < 0) :
    ¬ Filter.Tendsto (fun t : ℕ ↦ Real.exp (-lam * t)) Filter.atTop (nhds 0) ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ t : ℕ in Filter.atTop,
        C * (Real.exp (-lam * t))⁻¹ < Real.exp ((lam / 2 - lam) * t) := by
  have hneg : 0 < -lam := neg_pos.mpr hlam
  constructor
  · intro htend
    have ht_atTop : Filter.Tendsto (fun t : ℕ ↦ Real.exp (-lam * t)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.const_mul_atTop hneg tendsto_natCast_atTop_atTop)
    have hge2 : ∀ᶠ t : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.exp (-lam * t) :=
      ht_atTop.eventually_ge_atTop 2
    have hlt1 : ∀ᶠ t : ℕ in Filter.atTop, Real.exp (-lam * t) < 1 :=
      htend.eventually (eventually_lt_nhds zero_lt_one)
    obtain ⟨t, ht1, ht2⟩ := (hge2.and hlt1).exists
    linarith
  · intro C _
    have hlim : Filter.Tendsto (fun t : ℕ ↦ C * Real.exp ((3 * lam / 2) * t))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℕ ↦ Real.exp ((3 * lam / 2) * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
      simpa using h0.const_mul C
    refine (hlim.eventually (eventually_lt_nhds one_pos)).mono fun t ht ↦ ?_
    have hexp_inv : (Real.exp (-lam * t))⁻¹ = Real.exp (lam * t) := by
      rw [← Real.exp_neg]; ring_nf
    have hratio : C * Real.exp (lam * t) < Real.exp ((lam / 2 - lam) * t) ↔
        C * Real.exp ((3 * lam / 2) * t) < 1 := by
      have hmul : C * Real.exp (lam * t) =
          (C * Real.exp ((3 * lam / 2) * t)) * Real.exp ((lam / 2 - lam) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hmul]
      exact mul_lt_iff_lt_one_left (Real.exp_pos _)
    change C * (Real.exp (-lam * t))⁻¹ < Real.exp ((lam / 2 - lam) * t)
    rw [hexp_inv]
    exact hratio.mpr ht

/-- Counterexample to KL symmetry in Section 4.1 (`B^K_ε(p_θ)`, line 403 of `arXiv:2408.14949v1`):
on genuine bounded densities on `[0, 1]` (`twoStepDensity` with values `(1/2, 3/2)` and
`(1, 1)`), `klDivDensity p q ≠ klDivDensity q p` and `klDistDensity p q ≠ klDistDensity q p`. -/
theorem erratum_klDiv_asymmetry_witness :
    let p := twoStepDensity (1 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let q := twoStepDensity 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    klDivDensity p q ≠ klDivDensity q p ∧ klDistDensity p q ≠ klDistDensity q p := by
  intro p q
  have hpq : klDivDensity p q = (1 / 2 : ℝ) * ((1 / 2) * Real.log (1 / 2) +
      (3 / 2) * Real.log (3 / 2)) := by
    have h1 := twoStepDensity_klDiv (v₁ := 1 / 2) (v₂ := 3 / 2) (w₁ := 1) (w₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) / 1 = 1 / 2 by norm_num, show (3 / 2 : ℝ) / 1 = 3 / 2 by norm_num] at h1
    exact h1
  have hqp : klDivDensity q p = (1 / 2 : ℝ) * (Real.log 2 + Real.log (2 / 3)) := by
    have h1 := twoStepDensity_klDiv (v₁ := 1) (v₂ := 1) (w₁ := 1 / 2) (w₂ := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num,
      one_mul, one_mul] at h1
    exact h1
  have hdiff : klDivDensity p q - klDivDensity q p =
      (1 / 4 : ℝ) * (5 * Real.log 3 - 8 * Real.log 2) := by
    rw [hpq, hqp]
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [hlog2, hlog32, hlog23]; ring
  have h58 : 5 * Real.log 3 - 8 * Real.log 2 < 0 := by
    have hlt : Real.log (3 ^ 5 : ℝ) < Real.log (2 ^ 8 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hne_div : klDivDensity p q ≠ klDivDensity q p := by
    intro h
    rw [h, sub_self] at hdiff
    linarith
  refine ⟨hne_div, fun h ↦ hne_div ?_⟩
  rw [← klDistDensity_sq p q, ← klDistDensity_sq q p, h]

/-- Counterexample to the printed linear bound $\log N_K(\varepsilon) + t \varepsilon$ in
Lemma 1 (`\label{sb}`, line 452 of `arXiv:2408.14949v1`): taking the genuine bounded density pair
$p = (1/4, 7/4)$ and $q = (7/4, 1/4)$ on $[0, 1]$, $d_K(p, q) > 1$, so for $\varepsilon = d_K(p, q)$
and $P = \{p, q\}$ we have $N_K(\varepsilon) = 1$, $\log N_K(\varepsilon) = 0$, and
$K(p^t \Vert q^t) = t \varepsilon^2 > \log N_K(\varepsilon) + t \varepsilon$ for all $t \ge 1$. -/
theorem erratum_lemma1_linear_eps_counterexample (t : ℕ) (ht : 1 ≤ t) :
    let p := twoStepDensity (1 / 4) (7 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let q := twoStepDensity (7 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    let P : Set (BoundedDensity 0 1 4) := {p, q}
    let ε := klDistDensity p q
    klCoveringNumber ε P = 1 ∧
      ∀ G : Finset (BoundedDensity 0 1 4), G = {q} →
        Real.log ((klCoveringNumber ε P).toNat : ℝ) + (t : ℝ) * ε <
          (InformationTheory.klDiv (p.iidMeasure t)
            (InformationTheory.uniformMixture G (fun r ↦ r.iidMeasure t))).toReal := by
  intro p q P ε
  have hpq_div : klDivDensity p q = (3 / 4 : ℝ) * Real.log 7 := by
    have h1 := twoStepDensity_klDiv (v₁ := 1 / 4) (v₂ := 7 / 4) (w₁ := 7 / 4) (w₂ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hdiv1 : (1 / 4 : ℝ) / (7 / 4) = 7⁻¹ := by norm_num
    have hdiv2 : (7 / 4 : ℝ) / (1 / 4) = 7 := by norm_num
    rw [h1, hdiv1, hdiv2, Real.log_inv]
    ring
  have hpq_gt1 : 1 < klDivDensity p q := by
    have h343 : (1 : ℝ) < (3 / 4 : ℝ) * Real.log 7 := by
      have hexp4 : Real.exp (4 / 3 : ℝ) < 7 := by
        have hexp1 : Real.exp (1 : ℝ) < 3 := Real.exp_one_lt_three
        have hlt_pow : Real.exp (4 : ℝ) < 3 ^ 4 := by
          have heq4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          rw [heq4]
          exact pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
        have hlt343 : Real.exp (4 : ℝ) < 7 ^ 3 := by
          linarith [show (3 : ℝ) ^ 4 < 7 ^ 3 by norm_num]
        have hpow_rpow : (Real.exp (4 / 3 : ℝ)) ^ 3 = Real.exp 4 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        by_contra hle; push Not at hle
        have hcub := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hle 3
        rw [hpow_rpow] at hcub; linarith
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp4
      rw [Real.log_exp] at hlog
      linarith
    rwa [hpq_div]
  have hε_gt1 : 1 < ε := by
    dsimp [ε]
    rw [klDistDensity_def]
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hpq_gt1
  have hcov1 : klCoveringNumber ε P = 1 := by
    have hle1 : klCoveringNumber ε P ≤ 1 := by
      rw [klCoveringNumber_def]
      refine (iInf_le_of_le ({q} : Set (BoundedDensity 0 1 4))
        (iInf_le_of_le (fun r hr ↦ by rcases hr with rfl; exact Or.inr rfl)
          (iInf_le _ fun r hr ↦ ?_))).trans_eq (by simp)
      rcases hr with rfl | rfl
      · exact ⟨q, rfl, le_rfl⟩
      · refine ⟨q, rfl, ?_⟩
        rw [klDistDensity_self]
        exact (zero_lt_one.trans hε_gt1).le
    have hge1 : 1 ≤ klCoveringNumber ε P := by
      rw [klCoveringNumber_def]
      refine le_iInf fun C ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
      obtain ⟨c, hcC, _⟩ := hcov p (Or.inl rfl)
      exact Set.one_le_encard_iff_nonempty.mpr ⟨c, hcC⟩
    exact le_antisymm hle1 hge1
  refine ⟨hcov1, fun G hG ↦ ?_⟩
  subst hG
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hkl_eq : (InformationTheory.klDiv (p.iidMeasure t)
      (InformationTheory.uniformMixture ({q} : Finset (BoundedDensity 0 1 4))
        (fun r ↦ r.iidMeasure t))).toReal = (t : ℝ) * ε ^ 2 := by
    rw [InformationTheory.uniformMixture_singleton]
    have hpi : InformationTheory.klDiv (p.iidMeasure t) (q.iidMeasure t) =
        InformationTheory.klDiv (Measure.pi fun _ : Fin t ↦ p.toMeasure)
          (Measure.pi fun _ : Fin t ↦ q.toMeasure) := by
      rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def]
    rw [hpi, InformationTheory.toReal_klDiv_pi_fin_const p.toMeasure q.toMeasure t,
      ← klDivDensity_def, ← klDistDensity_sq]
  rw [hcov1, ENat.toNat_one, Nat.cast_one, Real.log_one, zero_add, hkl_eq]
  have hε_lt_sq : ε < ε ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hε_lt_sq ht_pos

/-- Counterexample to Proposition 5 (`\label{lo}`, line 692 of `arXiv:2408.14949v1`) when the upper
bound $\beta < 1$ is omitted: at $\beta = 2$ (which satisfies $\beta \ge \frac{1}{3}$),
Cauchy–Schwarz yields `cesPayoff 2 e f ≤ 1` for all bounded densities, so
`1 - minimaxCesPayoff 2 P t ≥ 0`, contradicting the stated upper bound
`(C / (1 - 2)) * t^(-2r / (1 + 2r)) < 0`. -/
theorem erratum_prop5_beta_ge_one_counterexample {M α lam : ℝ} (hM : 1 ≤ M) (hα : 0 < α)
    (hlam : 0 ≤ lam) (n t : ℕ) (ht : 1 ≤ t) :
    (∀ e f : BoundedDensity 0 1 M, cesPayoff 2 e f ≤ 1) ∧
      0 ≤ 1 - minimaxCesPayoff 2 (holderDensitySet M α lam n) t ∧
      ∀ C : ℝ, 0 < C →
        (C / (1 - 2)) * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) <
          1 - minimaxCesPayoff 2 (holderDensitySet M α lam n) t := by
  let ν₀ := intervalLebesgue 0 1
  have hcs_one : ∀ e f : BoundedDensity 0 1 M, cesPayoff 2 e f ≤ 1 := fun e f ↦ by
    have he_pos : ∀ x, 0 < e x := e.pos zero_lt_one
    have hint_ef : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ))
        ν₀ := by
      have hM_pos : 0 < M := e.pos_M zero_lt_one
      refine (integrable_const (M ^ 3)).mono'
        (((e.measurable_toFun.pow_const _).mul
          (f.measurable_toFun.pow_const _))).aestronglyMeasurable ?_
      filter_upwards with x
      have hexp : e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ) = (e x)⁻¹ * f x ^ 2 := by
        rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
      have hnn : 0 ≤ e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ) := by
        rw [hexp]; exact mul_nonneg (inv_nonneg.mpr (he_pos x).le) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn, hexp]
      have hinv : (e x)⁻¹ ≤ M := by
        rw [inv_le_comm₀ (he_pos x) hM_pos]; exact e.lower_bound_coe x
      have hfsq : f x ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (f.nonneg zero_lt_one x) (f.upper_bound_coe x) 2
      calc (e x)⁻¹ * f x ^ 2 ≤ M * M ^ 2 := mul_le_mul hinv hfsq (sq_nonneg _) hM_pos.le
        _ = M ^ 3 := by ring
    have hint_ge1 : 1 ≤ ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ) ∂ν₀ := by
      have hnonneg : 0 ≤ ∫ x : Set.Icc (0 : ℝ) 1,
          (Real.sqrt (e x) - f x / Real.sqrt (e x)) ^ 2 ∂ν₀ := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp_sq : (fun x : Set.Icc (0 : ℝ) 1 ↦
            (Real.sqrt (e x) - f x / Real.sqrt (e x)) ^ 2) =
          fun x ↦ (e x - 2 * f x) + e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ) := by
        ext x
        have hsq_pos : 0 < Real.sqrt (e x) := Real.sqrt_pos.mpr (he_pos x)
        have h12 : e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ) = f x ^ 2 / e x := by
          rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two, div_eq_inv_mul]
        rw [sub_sq, Real.sq_sqrt (e.nonneg zero_lt_one x), div_pow,
          Real.sq_sqrt (e.nonneg zero_lt_one x), h12]
        field_simp [hsq_pos.ne']
      rw [hexp_sq,
        integral_add (f := fun x : Set.Icc (0 : ℝ) 1 ↦ e x - 2 * f x)
          (g := fun x : Set.Icc (0 : ℝ) 1 ↦ e x ^ (1 - (2 : ℝ)) * f x ^ (2 : ℝ))
          (e.integrable.sub (f.integrable.const_mul 2)) hint_ef,
        integral_sub (f := fun x : Set.Icc (0 : ℝ) 1 ↦ e x)
          (g := fun x : Set.Icc (0 : ℝ) 1 ↦ 2 * f x)
          e.integrable (f.integrable.const_mul 2),
        integral_const_mul, e.integral_eq_one_coe, f.integral_eq_one_coe] at hnonneg
      linarith
    rw [cesPayoff_def, show (1 : ℝ) / (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hint_ge1
  have hP_ne : (holderDensitySet M α lam n).Nonempty :=
    holderDensitySet_nonempty hM hα hlam n
  have hminimax_le1 : minimaxCesPayoff 2 (holderDensitySet M α lam n) t ≤ 1 := by
    rw [minimaxCesPayoff_def]
    refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨e_t, he_meas, _, rfl⟩
    obtain ⟨f₀, hf₀⟩ := hP_ne
    have hbdd : BddBelow ((fun f ↦ expectedCesPayoff 2 f t e_t) '' holderDensitySet M α lam n) :=
      ⟨0, by rintro _ ⟨f, _, rfl⟩; exact integral_nonneg fun xs ↦ cesPayoff_nonneg (e_t xs) f 2⟩
    refine (csInf_le hbdd ⟨f₀, hf₀, rfl⟩).trans ?_
    have himg_meas : Measurable (fun xs ↦ cesPayoff 2 (e_t xs) f₀) := by
      have hcont : Continuous (fun e : BoundedDensity 0 1 M ↦ cesPayoff 2 e f₀) := by
        have hM_pos : 0 < M := f₀.pos_M zero_lt_one
        have hint_cont : Continuous (fun e : BoundedDensity 0 1 M ↦
            ∫ x : Set.Icc (0 : ℝ) 1, e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) ∂ν₀) := by
          refine continuous_iff_continuousAt.mpr fun e₀ ↦
            Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
          let a₀ := Real.sqrt M⁻¹; let b₀ := Real.sqrt M
          have ha₀ : 0 < a₀ := Real.sqrt_pos.mpr (inv_pos.mpr hM_pos)
          let K : ℝ := 2 * (a₀ ^ (-3 : ℝ)) * M ^ 2
          refine ⟨ε / (K + 1), div_pos hε (by positivity), fun e he ↦ ?_⟩
          have h12 : ∀ q : BoundedDensity 0 1 M, ∀ x : Set.Icc (0 : ℝ) 1,
              q x ^ (1 - (2 : ℝ)) = (Real.sqrt (q x)) ^ (-2 : ℝ) := fun q x ↦ by
            rw [show (1 : ℝ) - 2 = -1 by norm_num, show (-2 : ℝ) = (-1 : ℝ) * 2 by norm_num,
              mul_comm, Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two,
              Real.sq_sqrt (q.nonneg zero_lt_one x)]
          have hlip_pt : ∀ x : Set.Icc (0 : ℝ) 1,
              |e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) - e₀ x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ)| ≤
                K * |Real.sqrt (e x) - Real.sqrt (e₀ x)| := fun x ↦ by
            have hse : a₀ ≤ Real.sqrt (e x) := Real.sqrt_le_sqrt (e.lower_bound_coe x)
            have hse0 : a₀ ≤ Real.sqrt (e₀ x) := Real.sqrt_le_sqrt (e₀.lower_bound_coe x)
            have hdiff_s : |(Real.sqrt (e x)) ^ (-2 : ℝ) - (Real.sqrt (e₀ x)) ^ (-2 : ℝ)| ≤
                2 * a₀ ^ (-3 : ℝ) * |Real.sqrt (e x) - Real.sqrt (e₀ x)| := by
              let s₁ := min (Real.sqrt (e x)) (Real.sqrt (e₀ x))
              let s₂ := max (Real.sqrt (e x)) (Real.sqrt (e₀ x))
              have hs₁_ge : a₀ ≤ s₁ := le_min hse hse0
              have hs₁_pos : 0 < s₁ := ha₀.trans_le hs₁_ge
              have hderiv : ∀ s ∈ Set.Icc s₁ s₂,
                  HasDerivWithinAt (fun u : ℝ ↦ u ^ (-2 : ℝ)) ((-2 : ℝ) * s ^ (-3 : ℝ))
                    (Set.Icc s₁ s₂) s := fun s hs ↦ by
                have hd := Real.hasDerivAt_rpow_const (p := (-2 : ℝ))
                  (Or.inl (hs₁_pos.trans_le hs.1).ne')
                simpa [show (-2 : ℝ) - 1 = -3 by norm_num] using hd.hasDerivWithinAt
              have hbd : ∀ s ∈ Set.Icc s₁ s₂,
                  ‖(-2 : ℝ) * s ^ (-3 : ℝ)‖ ≤ 2 * a₀ ^ (-3 : ℝ) := fun s hs ↦ by
                have hs_pos : 0 < s := hs₁_pos.trans_le hs.1
                rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num),
                  abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
                exact mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos ha₀ (hs₁_ge.trans hs.1) (by norm_num))
                  zero_le_two
              have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
                (convex_Icc s₁ s₂) (left_mem_Icc.mpr min_le_max) (right_mem_Icc.mpr min_le_max)
              rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
              rcases le_total (Real.sqrt (e x)) (Real.sqrt (e₀ x)) with hle | hle
              · simpa only [s₁, s₂, min_eq_left hle, max_eq_right hle, abs_sub_comm] using hmvt
              · simpa only [s₁, s₂, min_eq_right hle, max_eq_left hle] using hmvt
            rw [h12 e x, h12 e₀ x, ← sub_mul, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (f₀.nonneg zero_lt_one x) _)]
            have hf2 : f₀ x ^ (2 : ℝ) ≤ M ^ 2 := by
              rw [Real.rpow_two]
              exact pow_le_pow_left₀ (f₀.nonneg zero_lt_one x) (f₀.upper_bound_coe x) 2
            calc |(Real.sqrt (e x)) ^ (-2 : ℝ) - (Real.sqrt (e₀ x)) ^ (-2 : ℝ)| * f₀ x ^ (2 : ℝ)
                ≤ (2 * a₀ ^ (-3 : ℝ) * |Real.sqrt (e x) - Real.sqrt (e₀ x)|) * M ^ 2 :=
                  mul_le_mul hdiff_s hf2 (Real.rpow_nonneg (f₀.nonneg zero_lt_one x) _)
                    (by positivity)
              _ = K * |Real.sqrt (e x) - Real.sqrt (e₀ x)| := by dsimp [K]; ring
          have hint_q : ∀ q : BoundedDensity 0 1 M,
              Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦ q x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ)) ν₀ :=
            fun q ↦ (integrable_const (M ^ 3)).mono'
              (((q.measurable_toFun.pow_const _).mul
                (f₀.measurable_toFun.pow_const _))).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                have hexp : q x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) = (q x)⁻¹ * f₀ x ^ 2 := by
                  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
                have hnn : 0 ≤ q x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) := by
                  rw [hexp]
                  exact mul_nonneg (inv_nonneg.mpr (q.nonneg zero_lt_one x)) (sq_nonneg _)
                rw [Real.norm_of_nonneg hnn, hexp]
                have hinv : (q x)⁻¹ ≤ M := by
                  rw [inv_le_comm₀ (q.pos zero_lt_one x) hM_pos]; exact q.lower_bound_coe x
                have hfsq : f₀ x ^ 2 ≤ M ^ 2 :=
                  pow_le_pow_left₀ (f₀.nonneg zero_lt_one x) (f₀.upper_bound_coe x) 2
                calc (q x)⁻¹ * f₀ x ^ 2 ≤ M * M ^ 2 := mul_le_mul hinv hfsq (sq_nonneg _) hM_pos.le
                  _ = M ^ 3 := by ring)
          have hmeas_d : Measurable (fun x : Set.Icc (0 : ℝ) 1 ↦
              |Real.sqrt (e x) - Real.sqrt (e₀ x)|) :=
            continuous_abs.measurable.comp (e.measurable_toFun.sqrt.sub e₀.measurable_toFun.sqrt)
          have hint_d : Integrable (fun x : Set.Icc (0 : ℝ) 1 ↦
              |Real.sqrt (e x) - Real.sqrt (e₀ x)|) ν₀ :=
            (integrable_const (2 * b₀)).mono' hmeas_d.aestronglyMeasurable (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              linarith [abs_sub (Real.sqrt (e x)) (Real.sqrt (e₀ x)),
                abs_of_nonneg (Real.sqrt_nonneg (e x)), abs_of_nonneg (Real.sqrt_nonneg (e₀ x)),
                Real.sqrt_le_sqrt (e.upper_bound_coe x),
                Real.sqrt_le_sqrt (e₀.upper_bound_coe x)])
          have hint_abs : ∫ x : Set.Icc (0 : ℝ) 1, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀ ≤
              dist e e₀ := by
            have hcs_l1 : (∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀) ^ 2 ≤
                ∫ x, (Real.sqrt (e x) - Real.sqrt (e₀ x)) ^ 2 ∂ν₀ := by
              have hint_d2 : Integrable (fun x ↦ |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2) ν₀ :=
                (integrable_const ((2 * b₀) ^ 2)).mono'
                  (hmeas_d.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
                    rw [Real.norm_of_nonneg (sq_nonneg _)]
                    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
                    linarith [abs_sub (Real.sqrt (e x)) (Real.sqrt (e₀ x)),
                      abs_of_nonneg (Real.sqrt_nonneg (e x)),
                      abs_of_nonneg (Real.sqrt_nonneg (e₀ x)),
                      Real.sqrt_le_sqrt (e.upper_bound_coe x),
                      Real.sqrt_le_sqrt (e₀.upper_bound_coe x)])
              set m := ∫ y, |Real.sqrt (e y) - Real.sqrt (e₀ y)| ∂ν₀
              have hnn : 0 ≤ ∫ x, (|Real.sqrt (e x) - Real.sqrt (e₀ x)| - m) ^ 2 ∂ν₀ :=
                integral_nonneg fun _ ↦ sq_nonneg _
              have hexp : (fun x : Set.Icc (0 : ℝ) 1 ↦
                    (|Real.sqrt (e x) - Real.sqrt (e₀ x)| - m) ^ 2) =
                  fun x ↦ (|Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2 -
                    2 * m * |Real.sqrt (e x) - Real.sqrt (e₀ x)|) + m ^ 2 := by ext x; ring
              rw [hexp,
                integral_add (f := fun x : Set.Icc (0 : ℝ) 1 ↦
                    |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2 -
                      2 * m * |Real.sqrt (e x) - Real.sqrt (e₀ x)|)
                  (g := fun _ : Set.Icc (0 : ℝ) 1 ↦ m ^ 2)
                  (hint_d2.sub (hint_d.const_mul (2 * m))) (integrable_const (m ^ 2)),
                integral_sub (f := fun x : Set.Icc (0 : ℝ) 1 ↦
                    |Real.sqrt (e x) - Real.sqrt (e₀ x)| ^ 2)
                  (g := fun x : Set.Icc (0 : ℝ) 1 ↦ 2 * m * |Real.sqrt (e x) - Real.sqrt (e₀ x)|)
                  hint_d2 (hint_d.const_mul (2 * m)),
                integral_const_mul, integral_const, smul_eq_mul] at hnn
              have huniv1 : ν₀.real Set.univ = 1 := by
                dsimp [ν₀]; rw [intervalLebesgue_real_univ_of_le zero_le_one]; norm_num
              rw [huniv1, one_mul] at hnn
              simp_rw [sq_abs] at hnn
              nlinarith
            calc ∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀
                ≤ Real.sqrt ((∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀) ^ 2) :=
                  Real.le_sqrt_of_sq_le le_rfl
              _ ≤ Real.sqrt (∫ x, (Real.sqrt (e x) - Real.sqrt (e₀ x)) ^ 2 ∂ν₀) :=
                  Real.sqrt_le_sqrt hcs_l1
              _ = dist e e₀ := rfl
          rw [Real.dist_eq]
          calc |∫ x, e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) ∂ν₀ -
                ∫ x, e₀ x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) ∂ν₀|
              = |∫ x, (e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) -
                  e₀ x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ)) ∂ν₀| := by
                rw [← integral_sub (hint_q e) (hint_q e₀)]
            _ ≤ ∫ x, |e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) -
                  e₀ x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ)| ∂ν₀ := abs_integral_le_integral_abs
            _ ≤ ∫ x, K * |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀ :=
                integral_mono ((hint_q e).sub (hint_q e₀)).abs (hint_d.const_mul K) hlip_pt
            _ = K * ∫ x, |Real.sqrt (e x) - Real.sqrt (e₀ x)| ∂ν₀ := integral_const_mul _ _
            _ ≤ K * dist e e₀ := mul_le_mul_of_nonneg_left hint_abs (by positivity)
            _ ≤ (K + 1) * dist e e₀ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left he (by positivity)
            _ = ε := mul_div_cancel₀ ε (by positivity)
        have hfun_eq : (fun e : BoundedDensity 0 1 M ↦ cesPayoff 2 e f₀) =
            fun e ↦ (∫ x : Set.Icc (0 : ℝ) 1,
              e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) ∂ν₀)⁻¹ := by
          ext e
          rw [cesPayoff_def, show (1 : ℝ) / (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
        rw [hfun_eq]
        refine hint_cont.inv₀ fun e ↦ ?_
        have hM_pos : 0 < M := e.pos_M zero_lt_one
        have hint_pos : 0 < ∫ x : Set.Icc (0 : ℝ) 1,
            e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) ∂ν₀ := by
          have hinv_int : 0 < ∫ _ : Set.Icc (0 : ℝ) 1, (M⁻¹ * (M⁻¹) ^ 2) ∂ν₀ := by
            rw [integral_const, smul_eq_mul, intervalLebesgue_real_univ_of_le zero_le_one]
            positivity
          refine hinv_int.trans_le (integral_mono (integrable_const _) ?_ fun x ↦ ?_)
          · have hm : Measurable (fun y : Set.Icc (0 : ℝ) 1 ↦
                e y ^ (1 - (2 : ℝ)) * f₀ y ^ (2 : ℝ)) :=
              (e.measurable_toFun.pow_const _).mul (f₀.measurable_toFun.pow_const _)
            refine (integrable_const (M ^ 3)).mono' hm.aestronglyMeasurable
              (ae_of_all _ fun y ↦ ?_)
            have hexp : e y ^ (1 - (2 : ℝ)) * f₀ y ^ (2 : ℝ) = (e y)⁻¹ * f₀ y ^ 2 := by
              rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
            have hnn : 0 ≤ e y ^ (1 - (2 : ℝ)) * f₀ y ^ (2 : ℝ) := by
              rw [hexp]
              exact mul_nonneg (inv_nonneg.mpr (e.nonneg zero_lt_one y)) (sq_nonneg _)
            rw [Real.norm_of_nonneg hnn, hexp]
            have hinv : (e y)⁻¹ ≤ M := by
              rw [inv_le_comm₀ (e.pos zero_lt_one y) hM_pos]; exact e.lower_bound_coe y
            have hfsq : f₀ y ^ 2 ≤ M ^ 2 :=
              pow_le_pow_left₀ (f₀.nonneg zero_lt_one y) (f₀.upper_bound_coe y) 2
            calc (e y)⁻¹ * f₀ y ^ 2 ≤ M * M ^ 2 := mul_le_mul hinv hfsq (sq_nonneg _) hM_pos.le
              _ = M ^ 3 := by ring
          · have hexp : e x ^ (1 - (2 : ℝ)) * f₀ x ^ (2 : ℝ) = (e x)⁻¹ * f₀ x ^ 2 := by
              rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two]
            rw [hexp]
            have hinv : M⁻¹ ≤ (e x)⁻¹ :=
              inv_anti₀ (e.pos zero_lt_one x) (e.upper_bound_coe x)
            have hsq : (M⁻¹) ^ 2 ≤ f₀ x ^ 2 :=
              pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le) (f₀.lower_bound_coe x) 2
            exact mul_le_mul hinv hsq (sq_nonneg _) (inv_nonneg.mpr (e.nonneg zero_lt_one x))
        exact hint_pos.ne'
      exact hcont.measurable.comp he_meas
    have hint_le : Integrable (fun xs ↦ cesPayoff 2 (e_t xs) f₀) (f₀.iidMeasure t) :=
      (integrable_const (1 : ℝ)).mono' himg_meas.aestronglyMeasurable
        (ae_of_all _ fun xs ↦ by
          rw [Real.norm_of_nonneg (cesPayoff_nonneg (e_t xs) f₀ 2)]
          exact hcs_one (e_t xs) f₀)
    calc expectedCesPayoff 2 f₀ t e_t
        ≤ ∫ _ : Fin t → Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂(f₀.iidMeasure t) :=
          integral_mono hint_le (integrable_const (1 : ℝ)) fun xs ↦ hcs_one (e_t xs) f₀
      _ = 1 := by simp
  refine ⟨hcs_one, sub_nonneg.mpr hminimax_le1, fun C hC ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlhs_neg : (C / (1 - 2)) * (t : ℝ) ^ (-(2 * ((n : ℝ) + α) / (1 + 2 * ((n : ℝ) + α)))) <
      0 :=
    mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hC (by norm_num)) (Real.rpow_pos_of_pos ht_pos _)
  linarith [sub_nonneg.mpr hminimax_le1]

/-- Counterexample to the unnormalized exploration objective display in Section 5.2 (line 732 of
`arXiv:2408.14949v1`): for the uniform density `p = uniformZeroOne` and budget `d = 1 / 2`,
the unnormalized integral `∫_D p dν = 1 / 2` differs from `optimalExplorationPayoff (1 / 2) p = 1`
(which normalizes by `d⁻¹` as in lines 228, 727, and 738–761). -/
theorem erratum_sec5_exploration_missing_d_inv :
    let p := BoundedDensity.uniformZeroOne (M := 2) (by norm_num)
    let D : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) ≤ 1 / 2}
    MeasurableSet D ∧
      (intervalLebesgue 0 1).real D = 1 / 2 ∧
      (∫ x in D, p x ∂(intervalLebesgue 0 1)) = 1 / 2 ∧
      explorationPayoff (1 / 2) p D = 1 ∧
      optimalExplorationPayoff (1 / 2) p = 1 := by
  intro p D
  have hD_meas : MeasurableSet D := measurableSet_le measurable_subtype_coe measurable_const
  have hD_vol : (intervalLebesgue 0 1).real D = 1 / 2 := by
    rw [measureReal_def, intervalLebesgue_def,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    have himg : Subtype.val '' D = Set.Icc (0 : ℝ) (1 / 2) := by
      ext x; simp only [mem_image, mem_ofPred_eq, D, mem_Icc, Subtype.exists]
      exact ⟨fun ⟨y, hy, hyD, hyx⟩ ↦ hyx ▸ ⟨hy.1, hyD⟩,
        fun hx ↦ ⟨x, ⟨hx.1, hx.2.trans (by norm_num)⟩, hx.2, rfl⟩⟩
    rw [himg, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hint_eq : ∫ x in D, p x ∂(intervalLebesgue 0 1) = 1 / 2 := by
    have hconst : (fun x : Set.Icc (0 : ℝ) 1 ↦ p x) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ rfl
    rw [hconst, setIntegral_const, smul_eq_mul, hD_vol, mul_one]
  have hpay_eq : explorationPayoff (1 / 2) p D = 1 := by
    rw [explorationPayoff_def, hint_eq]; norm_num
  have hopt_eq : optimalExplorationPayoff (1 / 2) p = 1 := by
    rw [optimalExplorationPayoff_def]
    refine le_antisymm (Real.sSup_le ?_ zero_le_one)
      (le_csSup ⟨1, ?_⟩ ⟨D, hD_meas, hD_vol, hpay_eq.symm⟩)
    · rintro _ ⟨D', _, hD'v, rfl⟩
      rw [explorationPayoff_def]
      have h1 : (fun x : Set.Icc (0 : ℝ) 1 ↦ p x) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ rfl
      rw [h1, setIntegral_const, smul_eq_mul, hD'v, mul_one]; norm_num
    · rintro _ ⟨D', _, hD'v, rfl⟩
      rw [explorationPayoff_def]
      have h1 : (fun x : Set.Icc (0 : ℝ) 1 ↦ p x) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ rfl
      rw [h1, setIntegral_const, smul_eq_mul, hD'v, mul_one]; norm_num
  exact ⟨hD_meas, hD_vol, hint_eq, hpay_eq, hopt_eq⟩

/-- Counterexample to the printed Section 6 information-demand FOC exponent (line 792 of
`arXiv:2408.14949v1`), which writes `((2 r K / (1 + 2 r)) π⁻¹)^((1/2)(1 + 2r)/(1 + 3r))`
instead of `((2 r K / (1 + 2 r)) π⁻¹)^((1 + 2r)/(1 + 4r))`: at `K = 1`, `r = 1`, `π = 1 / 100`,
the printed choice `t_cripps` gives strictly lower value and nonzero derivative, whereas
`optimalInfoDemand` has zero derivative and is globally optimal. -/
theorem erratum_sec6_foc_exponent_counterexample :
    let K : ℝ := 1
    let r : ℝ := 1
    let pi : ℝ := 1 / 100
    let t_cripps :=
      ((2 * r * K / (1 + 2 * r)) * pi⁻¹) ^ ((1 / 2 : ℝ) * ((1 + 2 * r) / (1 + 3 * r)))
    let t_star := optimalInfoDemand K r pi
    0 < t_cripps ∧
      0 < t_star ∧
      t_cripps ≠ t_star ∧
      HasDerivAt (infoDemandValue K r pi) 0 t_star ∧
      ¬ HasDerivAt (infoDemandValue K r pi) 0 t_cripps ∧
      infoDemandValue K r pi t_cripps < infoDemandValue K r pi t_star := by
  intro K r pi t_cripps t_star
  have hbase : (2 * r * K / (1 + 2 * r)) * pi⁻¹ = 200 / 3 := by dsimp [K, r, pi]; norm_num
  have ht_cripps_eq : t_cripps = (200 / 3 : ℝ) ^ (3 / 8 : ℝ) := by
    dsimp [t_cripps]; rw [hbase]; norm_num
  have ht_star_eq : t_star = (200 / 3 : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp [t_star]; rw [optimalInfoDemand_def, hbase]; norm_num
  have ht_cripps_pos : 0 < t_cripps := by rw [ht_cripps_eq]; positivity
  have ht_star_pos : 0 < t_star := by rw [ht_star_eq]; positivity
  have hne : t_cripps ≠ t_star := by
    rw [ht_cripps_eq, ht_star_eq]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 200 / 3) (by norm_num)).ne
  have hderiv_val : ∀ t > 0,
      HasDerivAt (infoDemandValue K r pi)
        (2 * r * K / (1 + 2 * r) * t ^ (-(2 * r / (1 + 2 * r)) - 1) - pi) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - K * x ^ (-(2 * r / (1 + 2 * r))) - pi * x)
        (0 - K * (-(2 * r / (1 + 2 * r)) * t ^ (-(2 * r / (1 + 2 * r)) - 1)) - pi * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub
        ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul K)).sub
        ((hasDerivAt_id' t).const_mul pi)
    refine h1.congr_deriv ?_; ring
  have hd_star : HasDerivAt (infoDemandValue K r pi) 0 t_star := by
    have h1 := hderiv_val t_star ht_star_pos
    have hzero : 2 * r * K / (1 + 2 * r) * t_star ^ (-(2 * r / (1 + 2 * r)) - 1) - pi = 0 := by
      rw [ht_star_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200 / 3)]
      dsimp [K, r, pi]
      rw [show (3 / 5 : ℝ) * (-(2 * 1 / (1 + 2 * 1)) - 1) = -1 by norm_num, Real.rpow_neg_one]
      norm_num
    rwa [hzero] at h1
  have hd_cripps : ¬ HasDerivAt (infoDemandValue K r pi) 0 t_cripps := by
    intro h0
    have hne0 : 2 * r * K / (1 + 2 * r) * t_cripps ^ (-(2 * r / (1 + 2 * r)) - 1) - pi ≠ 0 := by
      intro heq
      have hpow_eq : t_cripps ^ (-(2 * r / (1 + 2 * r)) - 1) =
          t_star ^ (-(2 * r / (1 + 2 * r)) - 1) := by
        have h1 : 2 * r * K / (1 + 2 * r) * t_cripps ^ (-(2 * r / (1 + 2 * r)) - 1) = pi := by
          linarith
        have h2 : 2 * r * K / (1 + 2 * r) * t_star ^ (-(2 * r / (1 + 2 * r)) - 1) = pi := by
          rw [ht_star_eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 200 / 3)]
          dsimp [K, r, pi]
          rw [show (3 / 5 : ℝ) * (-(2 * 1 / (1 + 2 * 1)) - 1) = -1 by norm_num, Real.rpow_neg_one]
          norm_num
        have hc : (2 * r * K / (1 + 2 * r)) ≠ 0 := by dsimp [K, r]; norm_num
        exact mul_left_cancel₀ hc (h1.trans h2.symm)
      have hinj : t_cripps = t_star := by
        have hexp_eq : -(2 * r / (1 + 2 * r)) - 1 = (-5 / 3 : ℝ) := by dsimp [r]; norm_num
        rw [hexp_eq] at hpow_eq
        have hback := congrArg (fun u : ℝ ↦ u ^ (-3 / 5 : ℝ)) hpow_eq
        rw [← Real.rpow_mul ht_cripps_pos.le, ← Real.rpow_mul ht_star_pos.le,
          show (-5 / 3 : ℝ) * (-3 / 5 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at hback
        exact hback
      exact hne hinj
    exact hne0 ((hderiv_val t_cripps ht_cripps_pos).unique h0)
  have hval_lt : infoDemandValue K r pi t_cripps < infoDemandValue K r pi t_star := by
    have hle := infoDemandValue_le_optimal (K := K) (r := r) (pi := pi) (t := t_cripps)
      (by norm_num [K]) (by norm_num [r]) (by norm_num [pi]) ht_cripps_pos
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmax : IsMaxOn (infoDemandValue K r pi) (Set.Ioi 0) t_cripps := fun x hx ↦
      heq ▸ infoDemandValue_le_optimal (K := K) (r := r) (pi := pi) (t := x)
        (by norm_num [K]) (by norm_num [r]) (by norm_num [pi]) hx
    have hf0 := hmax.isLocalMax (isOpen_Ioi.mem_nhds ht_cripps_pos) |>.hasDerivAt_eq_zero
      (hderiv_val t_cripps ht_cripps_pos)
    exact hd_cripps (by simpa [hf0] using hderiv_val t_cripps ht_cripps_pos)
  exact ⟨ht_cripps_pos, ht_star_pos, hne, hd_star, hd_cripps, hval_lt⟩

end ErrataCounterexamples

end Papers.arxiv_2408_14949
