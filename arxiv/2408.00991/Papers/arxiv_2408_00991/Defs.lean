module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Probability.Coupling.DoeblinMinorization
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Mean-Field Control Core Definitions and Distance API

Shared definitions and elementary properties for finite-space mean-field control from Sections
1.2--1.5 and Section 4.1 of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function
Approximations in Mean-Field Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Normalized TV / $W_1$ distance (`\label{norm}`)**: `pmfTvDist`, `pmfTvDist_nonneg`,
  `pmfTvDist_self`, `pmfTvDist_comm`, `pmfTvDist_le_one`, `pmfTvDist_triangle`,
  `pmfTvDist_eq_zero_iff`, `pmfTvDist_eq_one_sub_sum_min`, `pmfTvDist_fin_two`,
  `two_mul_pmfTvDist_eq_tvDist`, `pmfTvDist_le_measureReal_ne_of_isCoupling`,
  `pmfTvDist_eq_dobrushinCoupling`, `abs_expectation_sub_le_span_mul_pmfTvDist`,
  `abs_expectation_sub_le_sup_mul_pmfTvDist_of_nonneg`,
  `abs_expectation_sub_le_two_mul_sup_mul_pmfTvDist`, `pmfTvDist_bind_left_le`,
  `pmfTvDist_bind_right_le`.
- **Discrete distributions & empirical measures**: `uniformFinPMF`, `uniformFin2`, `bernoulliPMF`,
  `empiricalPMF`, `empiricalPMF_toMeasure`, `empiricalPMF_eq_iff_exists_perm`.
- **Infinite-population model & regularity (`\label{dob}`, `\label{inf_kernel}`, `\label{inf_cost}`,
  `\label{main_assmp}`)**: `policyStepKernel`, `meanFieldStep`, `meanFieldCost`,
  `mfcDobrushinCoeff`, `IsLipschitzKernel`, `IsLipschitzCost`, `IsBoundedCost`, `mfTraj`,
  `mfTrajOpen`, `openLoopPolicySeq`, `infPolicyCost`, `infOpenCost`, `infOptCost`,
  `infOptStationaryCost`, `abs_meanFieldCost_le`, `summable_infOpenCost`, `summable_infPolicyCost`,
  `abs_infOpenCost_le`, `abs_infPolicyCost_le`, `infOptCost_le_infOpenCost`,
  `infOptStationaryCost_le_infPolicyCost`, `infOptCost_le_infOptStationaryCost`.
- **Finite-horizon MDP histories (`\label{info}`)**: `FinHist`, `finHistSuccEquiv`,
  `instFintypeFinHist`, `finHistCurrent`, `finHistLaw`, `finHistCost`.

## Source correspondence

Corresponds to `decentralized_mean_field_JMLR_final.tex`:
- Section 1.2--1.3 (`\label{norm}`, `\label{dob}`): `empiricalPMF`, `pmfTvDist`,
  `two_mul_pmfTvDist_eq_tvDist`, `pmfTvDist_le_measureReal_ne_of_isCoupling`,
  `pmfTvDist_eq_dobrushinCoupling`, `mfcDobrushinCoeff`.
- Section 1.4 (`\label{info}`): `FinHist`, `finHistCurrent`, `finHistLaw`, `finHistCost`.
- Section 1.5 (`\label{inf_kernel}`, `\label{inf_cost}`, `\label{main_assmp}`):
  `policyStepKernel`, `meanFieldStep`, `meanFieldCost`, `IsLipschitzKernel`, `IsLipschitzCost`,
  `IsBoundedCost`, `mfTraj`, `mfTrajOpen`, `infPolicyCost`, `infOpenCost`, `infOptCost`,
  `infOptStationaryCost`.
- Section 4.1 (`\label{open_loop}`): `openLoopPolicySeq`.

## Formalization notes

None in this core-definitions module; see companion result modules and
`README.md#formalization-notes` for sharpness
counterexamples.
-/

public section

namespace Papers.arxiv_2408_00991

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

section FiniteTvDistance

/-- Dobrushin's maximal coupling plan couples `μ.toMeasure` and `ν.toMeasure`. -/
theorem isCoupling_dobrushinCoupling_pmf {X : Type*} [MeasurableSpace X] (μ ν : PMF X) :
    TauCeti.IsCoupling (dobrushinCoupling μ.toMeasure ν.toMeasure) μ.toMeasure ν.toMeasure :=
  isCoupling_dobrushinCoupling (by simp)

variable {X : Type*} [Fintype X]

/-- Normalized discrete total variation (and discrete $W_1$) distance between two `PMF`s on a
finite space `X`: `‖μ - ν‖_{TV} = (1 / 2) ∑ x, |(μ x).toReal - (ν x).toReal|`. -/
noncomputable def pmfTvDist (μ ν : PMF X) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : X, |(μ x).toReal - (ν x).toReal|

/-- Unfolding formula for `pmfTvDist`. -/
lemma pmfTvDist_def (μ ν : PMF X) :
    pmfTvDist μ ν = (1 / 2 : ℝ) * ∑ x : X, |(μ x).toReal - (ν x).toReal| := (rfl)

@[simp] lemma pmfTvDist_nonneg (μ ν : PMF X) : 0 ≤ pmfTvDist μ ν :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp] lemma pmfTvDist_self (μ : PMF X) : pmfTvDist μ μ = 0 := by simp [pmfTvDist_def]

/-- Symmetry of `pmfTvDist`. -/
lemma pmfTvDist_comm (μ ν : PMF X) : pmfTvDist μ ν = pmfTvDist ν μ := by
  simp_rw [pmfTvDist_def, abs_sub_comm]

@[simp] lemma pmfTvDist_le_one (μ ν : PMF X) : pmfTvDist μ ν ≤ 1 := by
  have hsum : ∑ x : X, |(μ x).toReal - (ν x).toReal| ≤ 2 :=
    (Finset.sum_le_sum fun x _ ↦ (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])).trans_eq
      (by rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num)
  rw [pmfTvDist_def]; linarith

/-- Triangle inequality for `pmfTvDist`. -/
lemma pmfTvDist_triangle (μ ν ρ : PMF X) :
    pmfTvDist μ ρ ≤ pmfTvDist μ ν + pmfTvDist ν ρ := by
  rw [pmfTvDist_def, pmfTvDist_def, pmfTvDist_def, ← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ abs_sub_le (μ x).toReal (ν x).toReal (ρ x).toReal) (by norm_num)

@[simp] lemma pmfTvDist_eq_zero_iff (μ ν : PMF X) : pmfTvDist μ ν = 0 ↔ μ = ν := by
  rw [pmfTvDist_def, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by simp [h])⟩
  rcases h with hhalf | hsum
  · norm_num at hhalf
  · ext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum x
      (Finset.mem_univ x)
    exact (ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top x) (ν.apply_ne_top x)).mp
      (sub_eq_zero.mp (abs_eq_zero.mp hx))

/-- Overlap formula: `pmfTvDist μ ν = 1 - ∑ x, min (μ x).toReal (ν x).toReal`. -/
lemma pmfTvDist_eq_one_sub_sum_min (μ ν : PMF X) :
    pmfTvDist μ ν = 1 - ∑ x : X, min (μ x).toReal (ν x).toReal := by
  have hpt (x : X) : |(μ x).toReal - (ν x).toReal| =
      (μ x).toReal + (ν x).toReal - 2 * min (μ x).toReal (ν x).toReal := by
    rcases le_total (μ x).toReal (ν x).toReal with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), min_eq_left hle]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_right hle]; ring
  rw [pmfTvDist_def]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, PMF.sum_toReal_eq_one,
    ← Finset.mul_sum]; ring

/-- Binary specialization of `pmfTvDist` on `Fin 2`. -/
lemma pmfTvDist_fin_two (μ ν : PMF (Fin 2)) : pmfTvDist μ ν = |(μ 0).toReal - (ν 0).toReal| := by
  have hμ := PMF.sum_toReal_eq_one μ; rw [Fin.sum_univ_two] at hμ
  have hν := PMF.sum_toReal_eq_one ν; rw [Fin.sum_univ_two] at hν
  have h1 : (μ 1).toReal - (ν 1).toReal = -((μ 0).toReal - (ν 0).toReal) := by linarith
  rw [pmfTvDist_def, Fin.sum_univ_two, h1, abs_neg]; ring

/-- Twice `pmfTvDist` equals `MeasureTheory.tvDist` on the associated measures. -/
theorem two_mul_pmfTvDist_eq_tvDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : PMF X) : 2 * pmfTvDist μ ν = MeasureTheory.tvDist μ.toMeasure ν.toMeasure := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, pmfTvDist_def]
  have hsing (R : PMF X) (x : X) : R.toMeasure.real {x} = (R x).toReal := by
    rw [MeasureTheory.measureReal_def, R.toMeasure_apply_singleton x (measurableSet_singleton x)]
  simp_rw [hsing]; ring

/-- Every coupling `Q` of `μ.toMeasure` and `ν.toMeasure` bounds `pmfTvDist μ ν` from above by
`Q.real {p | p.1 ≠ p.2}`. -/
theorem pmfTvDist_le_measureReal_ne_of_isCoupling [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : PMF X} {Q : Measure (X × X)} (hQ : TauCeti.IsCoupling Q μ.toMeasure ν.toMeasure) :
    pmfTvDist μ ν ≤ Q.real {p | p.1 ≠ p.2} := by
  have htv := tvDist_le_two_mul_measureReal_compl_diagonal hQ
  rw [← two_mul_pmfTvDist_eq_tvDist] at htv
  change 2 * pmfTvDist μ ν ≤ 2 * Q.real {p | p.1 ≠ p.2} at htv; linarith

/-- Dobrushin's maximal coupling attains `pmfTvDist μ ν = Q.real {p | p.1 ≠ p.2}`, connecting
discrete $W_1$, `pmfTvDist`, and `(1/2) ‖μ - ν‖_1`. -/
theorem pmfTvDist_eq_dobrushinCoupling [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : PMF X) :
    pmfTvDist μ ν = (dobrushinCoupling μ.toMeasure ν.toMeasure).real {p | p.1 ≠ p.2} := by
  have heq := two_mul_dobrushinCoupling_real_compl_diagonal
    (μ := μ.toMeasure) (ν := ν.toMeasure) (by simp)
  rw [← two_mul_pmfTvDist_eq_tvDist] at heq
  change 2 * (dobrushinCoupling μ.toMeasure ν.toMeasure).real {p | p.1 ≠ p.2} =
    2 * pmfTvDist μ ν at heq; linarith

/-- Expectation difference bounded by the range span times `pmfTvDist`. -/
theorem abs_expectation_sub_le_span_mul_pmfTvDist (μ ν : PMF X) {g : X → ℝ}
    {M_min M_max : ℝ} (hg : ∀ x, M_min ≤ g x ∧ g x ≤ M_max) :
    |∑ x : X, (μ x).toReal * g x - ∑ x : X, (ν x).toReal * g x| ≤
      (M_max - M_min) * pmfTvDist μ ν := by
  let c : ℝ := (M_max + M_min) / 2
  have hzero : ∑ x : X, ((μ x).toReal - (ν x).toReal) * c = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one,
      PMF.sum_toReal_eq_one, sub_self, zero_mul]
  have hshift : ∑ x : X, (μ x).toReal * g x - ∑ x : X, (ν x).toReal * g x =
      ∑ x : X, ((μ x).toReal - (ν x).toReal) * (g x - c) := by
    rw [← Finset.sum_sub_distrib, ← sub_zero (∑ x : X, _), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hbd (x : X) : |g x - c| ≤ (M_max - M_min) / 2 :=
    abs_le.mpr ⟨by dsimp only [c]; linarith [(hg x).1], by dsimp only [c]; linarith [(hg x).2]⟩
  calc |∑ x : X, (μ x).toReal * g x - ∑ x : X, (ν x).toReal * g x|
      = |∑ x : X, ((μ x).toReal - (ν x).toReal) * (g x - c)| := by rw [hshift]
    _ ≤ ∑ x : X, |(μ x).toReal - (ν x).toReal| * ((M_max - M_min) / 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _))
    _ = (M_max - M_min) * pmfTvDist μ ν := by rw [← Finset.sum_mul, pmfTvDist_def]; ring

/-- Expectation difference bounded by `M * pmfTvDist` for nonnegative observables `0 ≤ g ≤ M`. -/
theorem abs_expectation_sub_le_sup_mul_pmfTvDist_of_nonneg (μ ν : PMF X) {g : X → ℝ}
    {M : ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ M) :
    |∑ x : X, (μ x).toReal * g x - ∑ x : X, (ν x).toReal * g x| ≤ M * pmfTvDist μ ν := by
  simpa using abs_expectation_sub_le_span_mul_pmfTvDist μ ν (M_min := 0) (M_max := M) hg

/-- Expectation difference bounded by `2 * M * pmfTvDist` for general bounded observables
`|g| ≤ M`. -/
theorem abs_expectation_sub_le_two_mul_sup_mul_pmfTvDist (μ ν : PMF X) {g : X → ℝ}
    {M : ℝ} (hg : ∀ x, |g x| ≤ M) :
    |∑ x : X, (μ x).toReal * g x - ∑ x : X, (ν x).toReal * g x| ≤ 2 * M * pmfTvDist μ ν := by
  simpa [sub_neg_eq_add, two_mul] using
    abs_expectation_sub_le_span_mul_pmfTvDist μ ν (M_min := -M) (M_max := M)
      fun x ↦ abs_le.mp (hg x)

/-- TV bound for binding a common distribution `μ` against two kernels `K₁, K₂`. -/
theorem pmfTvDist_bind_left_le {Y : Type*} [Fintype Y] (μ : PMF X) (K₁ K₂ : X → PMF Y) :
    pmfTvDist (μ.bind K₁) (μ.bind K₂) ≤ ∑ x : X, (μ x).toReal * pmfTvDist (K₁ x) (K₂ x) := by
  have hK (K : X → PMF Y) (y : Y) :
      (μ.bind K y).toReal = ∑ x : X, (μ x).toReal * (K x y).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top
      (μ.apply_ne_top x) ((K x).apply_ne_top y))]; simp_rw [ENNReal.toReal_mul]
  have hpt (y : Y) : (μ.bind K₁ y).toReal - (μ.bind K₂ y).toReal =
      ∑ x : X, (μ x).toReal * ((K₁ x y).toReal - (K₂ x y).toReal) := by
    rw [hK K₁ y, hK K₂ y, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  calc pmfTvDist (μ.bind K₁) (μ.bind K₂)
      = (1 / 2 : ℝ) *
          ∑ y : Y, |∑ x : X, (μ x).toReal * ((K₁ x y).toReal - (K₂ x y).toReal)| := by
          rw [pmfTvDist_def]; simp_rw [hpt]
    _ ≤ (1 / 2 : ℝ) * ∑ y : Y, ∑ x : X, (μ x).toReal * |(K₁ x y).toReal - (K₂ x y).toReal| := by
          gcongr with y
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = ∑ x : X, (μ x).toReal * pmfTvDist (K₁ x) (K₂ x) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, pmfTvDist_def]; ring

/-- Dobrushin-style TV contraction for binding two distributions `μ, μ'` against a fixed kernel
`K` whose pairwise row distances are bounded by `δ`. -/
theorem pmfTvDist_bind_right_le {Y : Type*} [Fintype Y] (μ μ' : PMF X) (K : X → PMF Y)
    {δ : ℝ} (hδ : ∀ x x' : X, pmfTvDist (K x) (K x') ≤ δ) :
    pmfTvDist (μ.bind K) (μ'.bind K) ≤ δ * pmfTvDist μ μ' := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Y := ⊤; let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have hne : Nonempty (X × X) := ⟨(Classical.choice (PMF.support_nonempty μ).nonempty,
    Classical.choice (PMF.support_nonempty μ').nonempty)⟩
  let κ : ProbabilityTheory.Kernel X Y := ProbabilityTheory.Kernel.ofPMF K
  have hdob : ProbabilityTheory.dobrushinCoeff κ ≤ δ := by
    have h2 : 2 * ProbabilityTheory.dobrushinCoeff κ ≤ 2 * δ := by
      rw [ProbabilityTheory.two_mul_dobrushinCoeff]
      refine ciSup_le fun p ↦ ?_
      rw [ProbabilityTheory.Kernel.ofPMF_apply, ProbabilityTheory.Kernel.ofPMF_apply,
        ← two_mul_pmfTvDist_eq_tvDist]
      linarith [hδ p.1 p.2]
    linarith
  have hcon := ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff κ
    (μ := μ.toMeasure) (μ' := μ'.toMeasure) (by simp)
  rw [← PMF.toMeasure_bind, ← PMF.toMeasure_bind, ← two_mul_pmfTvDist_eq_tvDist,
    ← two_mul_pmfTvDist_eq_tvDist] at hcon
  have hmul := mul_le_mul_of_nonneg_right hdob (mul_nonneg zero_le_two (pmfTvDist_nonneg μ μ'))
  linarith

end FiniteTvDistance

section BasicDistributions

/-- Uniform probability mass function on `Fin N` for `[NeZero N]`. -/
noncomputable def uniformFinPMF (N : ℕ) [NeZero N] : PMF (Fin N) :=
  PMF.ofFintype (fun _ : Fin N ↦ (N : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N))

@[simp] lemma uniformFinPMF_apply {N : ℕ} [NeZero N] (i : Fin N) :
    uniformFinPMF N i = (N : ℝ≥0∞)⁻¹ := (rfl)

/-- Uniform probability mass function on `Fin 2`. -/
noncomputable def uniformFin2 : PMF (Fin 2) := uniformFinPMF 2

@[simp] lemma uniformFin2_apply (i : Fin 2) : uniformFin2 i = (2 : ℝ≥0∞)⁻¹ := (rfl)

lemma toReal_uniformFin2_apply (i : Fin 2) : (uniformFin2 i).toReal = 1 / 2 := by
  simp

/-- Bernoulli `PMF` on `Fin 2` putting mass `clamp a 0 1` on `0` and `1 - clamp a 0 1` on `1`. -/
noncomputable def bernoulliPMF (a : ℝ) : PMF (Fin 2) :=
  let q : ℝ≥0∞ := min (ENNReal.ofReal a) 1
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then q else 1 - q) (by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    exact add_tsub_cancel_of_le (min_le_right _ _))

@[simp] lemma toReal_bernoulliPMF_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (bernoulliPMF a 0).toReal = a := by
  simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte]
  rw [min_eq_left (ENNReal.ofReal_le_one.mpr ha1), ENNReal.toReal_ofReal ha0]

@[simp] lemma toReal_bernoulliPMF_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (bernoulliPMF a 1).toReal = 1 - a := by
  simp only [bernoulliPMF, PMF.ofFintype_apply]; split_ifs with h
  · exact absurd h (by decide)
  · rw [min_eq_left (ENNReal.ofReal_le_one.mpr ha1),
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr ha1) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal ha0]

end BasicDistributions

section EmpiricalMeasures

/-- Empirical probability mass function `μ_x = (1 / N) ∑ i, δ_{x i}` for `x : Fin N → X`. -/
noncomputable def empiricalPMF {X : Type*} {N : ℕ} [NeZero N] (x : Fin N → X) : PMF X :=
  (uniformFinPMF N).map x

/-- Unfolding formula for `empiricalPMF`. -/
lemma empiricalPMF_def {X : Type*} {N : ℕ} [NeZero N] (x : Fin N → X) :
    empiricalPMF x = (uniformFinPMF N).map x := (rfl)

/-- Pointwise evaluation of `empiricalPMF` as normalized multiplicity in `ℝ≥0∞`. -/
lemma empiricalPMF_apply {X : Type*} {N : ℕ} [NeZero N] [DecidableEq X] (x : Fin N → X) (a : X) :
    empiricalPMF x a = (N : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun i ↦ x i = a).card := by
  rw [empiricalPMF_def, PMF.map_apply, tsum_fintype]
  simp_rw [uniformFinPMF_apply, @eq_comm _ a]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Real-valued pointwise evaluation of `empiricalPMF`. -/
lemma toReal_empiricalPMF_apply {X : Type*} {N : ℕ} [NeZero N] [DecidableEq X]
    (x : Fin N → X) (a : X) :
    (empiricalPMF x a).toReal = (N : ℝ)⁻¹ * (Finset.univ.filter fun i ↦ x i = a).card := by
  rw [empiricalPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- The measure associated to `empiricalPMF x` equals `TauCeti`'s `empiricalMeasureOfFintype x`. -/
theorem empiricalPMF_toMeasure {X : Type*} [MeasurableSpace X] {N : ℕ} [NeZero N]
    (x : Fin N → X) :
    (empiricalPMF x).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := by
  ext s hs
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs, empiricalPMF_def,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hs, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hxi : x i ∈ s <;> simp [hxi]

@[simp] lemma empiricalPMF_map {X Y : Type*} {N : ℕ} [NeZero N] (x : Fin N → X) (f : X → Y) :
    (empiricalPMF x).map f = empiricalPMF (f ∘ x) := by
  rw [empiricalPMF_def, PMF.map_comp, empiricalPMF_def]

@[simp] lemma empiricalPMF_comp_equiv {X : Type*} {N : ℕ} [NeZero N] (e : Fin N ≃ Fin N)
    (x : Fin N → X) : empiricalPMF (x ∘ e) = empiricalPMF x := by
  classical
  ext a; rw [empiricalPMF_apply, empiricalPMF_apply]; congr 2
  exact Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ hij ↦ e.injective hij) (fun j hj ↦ ⟨e.symm j, by simpa using hj, by simp⟩)

/-- Two `N`-tuples have the same `empiricalPMF` iff they differ by a permutation of `Fin N`. -/
theorem empiricalPMF_eq_iff_exists_perm {X : Type*} {N : ℕ} [NeZero N] (x y : Fin N → X) :
    empiricalPMF x = empiricalPMF y ↔ ∃ σ : Equiv.Perm (Fin N), x ∘ σ = y := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ⟩ ↦ by rw [← hσ, empiricalPMF_comp_equiv]⟩
  have hcard (a : X) :
      Fintype.card {i : Fin N // x i = a} = Fintype.card {i : Fin N // y i = a} := by
    have ha := congrArg (fun μ : PMF X ↦ μ a) h
    rw [empiricalPMF_apply, empiricalPMF_apply] at ha
    have hmul := (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N))
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N)))).mp ha
    have hnat : (Finset.univ.filter fun i ↦ x i = a).card =
        (Finset.univ.filter fun i ↦ y i = a).card := by exact_mod_cast hmul
    simpa only [Fintype.card_subtype] using hnat
  let fib (a : X) : {i : Fin N // y i = a} ≃ {i : Fin N // x i = a} :=
    (Fintype.equivOfCardEq (hcard a)).symm
  refine ⟨((Equiv.sigmaFiberEquiv y).symm.trans (Equiv.sigmaCongrRight fib)).trans
    (Equiv.sigmaFiberEquiv x), funext fun i ↦ (fib (y i) ⟨i, rfl⟩).2⟩

end EmpiricalMeasures

section InfinitePopulationModel

variable {X U : Type*}

/-- Single-step state transition kernel `∫ T(· | x, u, μ) γ(du | x)` at distribution `μ`. -/
noncomputable def policyStepKernel (T : X → U → PMF X → PMF X) (μ : PMF X)
    (γ : X → PMF U) (x : X) : PMF X := (γ x).bind (fun u ↦ T x u μ)

/-- Unfolding formula for `policyStepKernel`. -/
lemma policyStepKernel_def (T : X → U → PMF X → PMF X) (μ : PMF X) (γ : X → PMF U) (x : X) :
    policyStepKernel T μ γ x = (γ x).bind (fun u ↦ T x u μ) := (rfl)

/-- Real-valued pointwise evaluation of `policyStepKernel`. -/
lemma toReal_policyStepKernel_apply [Fintype U] (T : X → U → PMF X → PMF X) (μ : PMF X)
    (γ : X → PMF U) (x y : X) :
    (policyStepKernel T μ γ x y).toReal = ∑ u : U, (γ x u).toReal * (T x u μ y).toReal := by
  rw [policyStepKernel_def, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun u _ ↦ ENNReal.mul_ne_top ((γ x).apply_ne_top u) ((T x u μ).apply_ne_top y))]
  simp_rw [ENNReal.toReal_mul]

/-- Deterministic mean-field update `F(μ, γ) = ∫ T(· | x, u, μ) γ(du | x) μ(dx)`. -/
noncomputable def meanFieldStep (T : X → U → PMF X → PMF X) (μ : PMF X)
    (γ : X → PMF U) : PMF X := μ.bind (policyStepKernel T μ γ)

/-- Unfolding formula for `meanFieldStep`. -/
lemma meanFieldStep_def (T : X → U → PMF X → PMF X) (μ : PMF X) (γ : X → PMF U) :
    meanFieldStep T μ γ = μ.bind (policyStepKernel T μ γ) := (rfl)

/-- Expected stage-wise cost `k(μ, γ) = ∑ x, μ(x) ∑ u, γ(u | x) c(x, u, μ)`. -/
noncomputable def meanFieldCost [Fintype X] [Fintype U] (c : X → U → PMF X → ℝ)
    (μ : PMF X) (γ : X → PMF U) : ℝ :=
  ∑ x : X, (μ x).toReal * ∑ u : U, (γ x u).toReal * c x u μ

/-- Unfolding formula for `meanFieldCost`. -/
lemma meanFieldCost_def [Fintype X] [Fintype U] (c : X → U → PMF X → ℝ)
    (μ : PMF X) (γ : X → PMF U) :
    meanFieldCost c μ γ = ∑ x : X, (μ x).toReal * ∑ u : U, (γ x u).toReal * c x u μ := (rfl)

/-- Dobrushin coefficient `δ_T` of a mean-field transition kernel `T`:
`sup_{μ, γ, x, x'} ‖policyStepKernel T μ γ x - policyStepKernel T μ γ x'‖_{TV}`. -/
noncomputable def mfcDobrushinCoeff [Fintype X] (T : X → U → PMF X → PMF X) : ℝ :=
  sSup {d | ∃ (μ : PMF X) (γ : X → PMF U) (x x' : X),
    d = pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x')}

/-- Unfolding formula for `mfcDobrushinCoeff`. -/
lemma mfcDobrushinCoeff_def [Fintype X] (T : X → U → PMF X → PMF X) :
    mfcDobrushinCoeff T = sSup {d | ∃ (μ : PMF X) (γ : X → PMF U) (x x' : X),
      d = pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x')} := (rfl)

private lemma mfcDobrushinCoeff_bddAbove [Fintype X] (T : X → U → PMF X → PMF X) :
    BddAbove {d | ∃ (μ : PMF X) (γ : X → PMF U) (x x' : X),
      d = pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x')} :=
  ⟨1, by rintro _ ⟨_, _, _, _, rfl⟩; exact pmfTvDist_le_one _ _⟩

@[simp] lemma mfcDobrushinCoeff_nonneg [Fintype X] (T : X → U → PMF X → PMF X) :
    0 ≤ mfcDobrushinCoeff T := by
  by_cases hne : {d | ∃ (μ : PMF X) (γ : X → PMF U) (x x' : X),
      d = pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x')}.Nonempty
  · obtain ⟨_, μ, γ, x, x', rfl⟩ := hne
    exact (pmfTvDist_nonneg _ _).trans (le_csSup (mfcDobrushinCoeff_bddAbove T) ⟨μ, γ, x, x', rfl⟩)
  · rw [mfcDobrushinCoeff_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

@[simp] lemma mfcDobrushinCoeff_le_one [Fintype X] (T : X → U → PMF X → PMF X) :
    mfcDobrushinCoeff T ≤ 1 := by
  by_cases hne : {d | ∃ (μ : PMF X) (γ : X → PMF U) (x x' : X),
      d = pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x')}.Nonempty
  · exact csSup_le hne (by rintro _ ⟨_, _, _, _, rfl⟩; exact pmfTvDist_le_one _ _)
  · rw [mfcDobrushinCoeff_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

/-- Pairwise row TV distance of `policyStepKernel T μ γ` is bounded by `mfcDobrushinCoeff T`. -/
lemma pmfTvDist_policyStepKernel_le [Fintype X] (T : X → U → PMF X → PMF X)
    (μ : PMF X) (γ : X → PMF U) (x x' : X) :
    pmfTvDist (policyStepKernel T μ γ x) (policyStepKernel T μ γ x') ≤ mfcDobrushinCoeff T :=
  le_csSup (mfcDobrushinCoeff_bddAbove T) ⟨μ, γ, x, x', rfl⟩

/-- Lipschitz continuity of the mean-field transition kernel in the measure argument. -/
def IsLipschitzKernel [Fintype X] (T : X → U → PMF X → PMF X) (K_f : ℝ) : Prop :=
  ∀ x u μ μ', pmfTvDist (T x u μ) (T x u μ') ≤ K_f * pmfTvDist μ μ'

/-- Unfolding formula for `IsLipschitzKernel`. -/
lemma isLipschitzKernel_def [Fintype X] (T : X → U → PMF X → PMF X) (K_f : ℝ) :
    IsLipschitzKernel T K_f =
      ∀ x u μ μ', pmfTvDist (T x u μ) (T x u μ') ≤ K_f * pmfTvDist μ μ' := (rfl)

@[simp, grind =] lemma isLipschitzKernel_iff [Fintype X] (T : X → U → PMF X → PMF X) (K_f : ℝ) :
    IsLipschitzKernel T K_f ↔
      ∀ x u μ μ', pmfTvDist (T x u μ) (T x u μ') ≤ K_f * pmfTvDist μ μ' := Iff.rfl

/-- Lipschitz continuity of the stage-wise cost in the measure argument. -/
def IsLipschitzCost [Fintype X] (c : X → U → PMF X → ℝ) (K_c : ℝ) : Prop :=
  ∀ x u μ μ', |c x u μ - c x u μ'| ≤ K_c * pmfTvDist μ μ'

/-- Unfolding formula for `IsLipschitzCost`. -/
lemma isLipschitzCost_def [Fintype X] (c : X → U → PMF X → ℝ) (K_c : ℝ) :
    IsLipschitzCost c K_c = ∀ x u μ μ', |c x u μ - c x u μ'| ≤ K_c * pmfTvDist μ μ' := (rfl)

@[simp, grind =] lemma isLipschitzCost_iff [Fintype X] (c : X → U → PMF X → ℝ) (K_c : ℝ) :
    IsLipschitzCost c K_c ↔ ∀ x u μ μ', |c x u μ - c x u μ'| ≤ K_c * pmfTvDist μ μ' := Iff.rfl

/-- Uniform boundedness `|c(x, u, μ)| ≤ M_c` of the stage-wise cost. -/
def IsBoundedCost (c : X → U → PMF X → ℝ) (M_c : ℝ) : Prop := ∀ x u μ, |c x u μ| ≤ M_c

/-- Unfolding formula for `IsBoundedCost`. -/
lemma isBoundedCost_def (c : X → U → PMF X → ℝ) (M_c : ℝ) :
    IsBoundedCost c M_c = ∀ x u μ, |c x u μ| ≤ M_c := (rfl)

@[simp, grind =] lemma isBoundedCost_iff (c : X → U → PMF X → ℝ) (M_c : ℝ) :
    IsBoundedCost c M_c ↔ ∀ x u μ, |c x u μ| ≤ M_c := Iff.rfl

end InfinitePopulationModel

section InfinitePopulationValues

variable {X U : Type*}

/-- Closed-loop deterministic mean-field trajectory generated by a stationary policy `g`. -/
noncomputable def mfTraj (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U)
    (μ₀ : PMF X) : ℕ → PMF X
  | 0 => μ₀
  | t + 1 => meanFieldStep T (mfTraj T g μ₀ t) (g (mfTraj T g μ₀ t))

@[simp] lemma mfTraj_zero (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U) (μ₀ : PMF X) :
    mfTraj T g μ₀ 0 = μ₀ := (rfl)

@[simp] lemma mfTraj_succ (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U) (μ₀ : PMF X)
    (t : ℕ) :
    mfTraj T g μ₀ (t + 1) = meanFieldStep T (mfTraj T g μ₀ t) (g (mfTraj T g μ₀ t)) := (rfl)

/-- Open-loop deterministic mean-field trajectory generated by an action-policy sequence `γSeq`. -/
noncomputable def mfTrajOpen (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U)
    (μ₀ : PMF X) : ℕ → PMF X
  | 0 => μ₀
  | t + 1 => meanFieldStep T (mfTrajOpen T γSeq μ₀ t) (γSeq t)

@[simp] lemma mfTrajOpen_zero (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U) (μ₀ : PMF X) :
    mfTrajOpen T γSeq μ₀ 0 = μ₀ := (rfl)

@[simp] lemma mfTrajOpen_succ (T : X → U → PMF X → PMF X) (γSeq : ℕ → X → PMF U) (μ₀ : PMF X)
    (t : ℕ) :
    mfTrajOpen T γSeq μ₀ (t + 1) = meanFieldStep T (mfTrajOpen T γSeq μ₀ t) (γSeq t) := (rfl)

/-- Every closed-loop trajectory `mfTraj T g μ₀` equals the open-loop trajectory for
`t ↦ g (mfTraj T g μ₀ t)`. -/
lemma mfTraj_eq_mfTrajOpen (T : X → U → PMF X → PMF X) (g : PMF X → X → PMF U)
    (μ₀ : PMF X) (t : ℕ) :
    mfTraj T g μ₀ t = mfTrajOpen T (fun k ↦ g (mfTraj T g μ₀ k)) μ₀ t := by
  induction t with | zero => rfl | succ t ih => rw [mfTraj_succ, mfTrajOpen_succ, ih]

/-- Open-loop action-policy sequence `γHatSeq t := gHat (mfTraj THat gHat μ₀ t)` generated by
evaluating `gHat` along the estimated mean-field trajectory under `THat`. -/
noncomputable def openLoopPolicySeq (THat : X → U → PMF X → PMF X)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X) (t : ℕ) : X → PMF U :=
  gHat (mfTraj THat gHat μ₀ t)

/-- Unfolding formula for `openLoopPolicySeq`. -/
lemma openLoopPolicySeq_def (THat : X → U → PMF X → PMF X)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X) (t : ℕ) :
    openLoopPolicySeq THat gHat μ₀ t = gHat (mfTraj THat gHat μ₀ t) := (rfl)

@[simp] lemma openLoopPolicySeq_apply (THat : X → U → PMF X → PMF X)
    (gHat : PMF X → X → PMF U) (μ₀ : PMF X) (t : ℕ) :
    openLoopPolicySeq THat gHat μ₀ t = gHat (mfTraj THat gHat μ₀ t) := (rfl)

/-- Infinite-horizon `β`-discounted mean-field cost of a stationary policy `g`. -/
noncomputable def infPolicyCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X)
    (g : PMF X → X → PMF U) : ℝ :=
  ∑' t : ℕ, β ^ t * meanFieldCost c (mfTraj T g μ₀ t) (g (mfTraj T g μ₀ t))

/-- Unfolding formula for `infPolicyCost`. -/
lemma infPolicyCost_def [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X)
    (g : PMF X → X → PMF U) :
    infPolicyCost T c β μ₀ g =
      ∑' t : ℕ, β ^ t * meanFieldCost c (mfTraj T g μ₀ t) (g (mfTraj T g μ₀ t)) := (rfl)

/-- Infinite-horizon `β`-discounted mean-field cost of an open-loop policy sequence `γSeq`. -/
noncomputable def infOpenCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X)
    (γSeq : ℕ → X → PMF U) : ℝ :=
  ∑' t : ℕ, β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t)

/-- Unfolding formula for `infOpenCost`. -/
lemma infOpenCost_def [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X)
    (γSeq : ℕ → X → PMF U) :
    infOpenCost T c β μ₀ γSeq =
      ∑' t : ℕ, β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t) := (rfl)

/-- Equivalence between `infPolicyCost` and `infOpenCost` along the realized policy sequence. -/
lemma infPolicyCost_eq_infOpenCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X)
    (g : PMF X → X → PMF U) :
    infPolicyCost T c β μ₀ g = infOpenCost T c β μ₀ (fun t ↦ g (mfTraj T g μ₀ t)) := by
  rw [infPolicyCost_def, infOpenCost_def]; exact tsum_congr fun t ↦ by rw [mfTraj_eq_mfTrajOpen]

/-- Uniform bound on `|meanFieldCost c μ γ|` under `IsBoundedCost c M_c`. -/
lemma abs_meanFieldCost_le [Fintype X] [Fintype U] {c : X → U → PMF X → ℝ} {M_c : ℝ}
    (hc : IsBoundedCost c M_c) (μ : PMF X) (γ : X → PMF U) : |meanFieldCost c μ γ| ≤ M_c := by
  have hin (x : X) : |∑ u : U, (γ x u).toReal * c x u μ| ≤ M_c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u : U, |(γ x u).toReal * c x u μ|
        ≤ ∑ u : U, (γ x u).toReal * M_c := Finset.sum_le_sum fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hc x u μ) ENNReal.toReal_nonneg
      _ = M_c := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [meanFieldCost_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : X, |(μ x).toReal * ∑ u : U, (γ x u).toReal * c x u μ|
      ≤ ∑ x : X, (μ x).toReal * M_c := Finset.sum_le_sum fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hin x) ENNReal.toReal_nonneg
    _ = M_c := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Summability of the discounted open-loop stage-cost series for `0 ≤ β < 1` and bounded `c`. -/
theorem summable_infOpenCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ₀ : PMF X) (γSeq : ℕ → X → PMF U) :
    Summable (fun t : ℕ ↦ β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t)) :=
  ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M_c).of_norm_bounded fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
    exact mul_le_mul_of_nonneg_left (abs_meanFieldCost_le hc _ _) (pow_nonneg hβ0 t)

/-- Summability of the discounted closed-loop stage-cost series for `0 ≤ β < 1` and bounded `c`.
-/
theorem summable_infPolicyCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ₀ : PMF X) (g : PMF X → X → PMF U) :
    Summable (fun t : ℕ ↦ β ^ t * meanFieldCost c (mfTraj T g μ₀ t) (g (mfTraj T g μ₀ t))) :=
  (summable_infOpenCost T hc hβ0 hβ1 μ₀ (fun t ↦ g (mfTraj T g μ₀ t))).congr
    fun t ↦ by rw [← mfTraj_eq_mfTrajOpen]

/-- Uniform bound `|infOpenCost| ≤ M_c / (1 - β)` for `0 ≤ β < 1` and `|c| ≤ M_c`. -/
theorem abs_infOpenCost_le [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ₀ : PMF X) (γSeq : ℕ → X → PMF U) : |infOpenCost T c β μ₀ γSeq| ≤ M_c / (1 - β) := by
  have hs := summable_infOpenCost T hc hβ0 hβ1 μ₀ γSeq
  rw [infOpenCost_def]
  calc |∑' t : ℕ, β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t)|
      ≤ ∑' t : ℕ, |β ^ t * meanFieldCost c (mfTrajOpen T γSeq μ₀ t) (γSeq t)| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' t : ℕ, β ^ t * M_c := hs.abs.tsum_le_tsum (fun t ↦ by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hβ0 t)]
          exact mul_le_mul_of_nonneg_left (abs_meanFieldCost_le hc _ _) (pow_nonneg hβ0 t))
          ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M_c)
    _ = M_c / (1 - β) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1, div_eq_inv_mul, mul_comm]

/-- Uniform bound `|infPolicyCost| ≤ M_c / (1 - β)` for `0 ≤ β < 1` and `|c| ≤ M_c`. -/
theorem abs_infPolicyCost_le [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ₀ : PMF X) (g : PMF X → X → PMF U) : |infPolicyCost T c β μ₀ g| ≤ M_c / (1 - β) := by
  rw [infPolicyCost_eq_infOpenCost]; exact abs_infOpenCost_le T hc hβ0 hβ1 μ₀ _

/-- Optimal infinite-population discounted value `K_β^*(μ₀) = inf_{γSeq} infOpenCost ...`. -/
noncomputable def infOptCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X) : ℝ :=
  sInf {v | ∃ γSeq : ℕ → X → PMF U, v = infOpenCost T c β μ₀ γSeq}

/-- Unfolding formula for `infOptCost`. -/
lemma infOptCost_def [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X) :
    infOptCost T c β μ₀ = sInf {v | ∃ γSeq : ℕ → X → PMF U, v = infOpenCost T c β μ₀ γSeq} := (rfl)

/-- Optimal infinite-population discounted value over stationary policies `g : PMF X → X → PMF U`.
-/
noncomputable def infOptStationaryCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X) : ℝ :=
  sInf {v | ∃ g : PMF X → X → PMF U, v = infPolicyCost T c β μ₀ g}

/-- Unfolding formula for `infOptStationaryCost`. -/
lemma infOptStationaryCost_def [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) (c : X → U → PMF X → ℝ) (β : ℝ) (μ₀ : PMF X) :
    infOptStationaryCost T c β μ₀ =
      sInf {v | ∃ g : PMF X → X → PMF U, v = infPolicyCost T c β μ₀ g} := (rfl)

/-- Every open-loop policy cost bounds `infOptCost` from above when `0 ≤ β < 1` and `|c| ≤ M_c`.
-/
theorem infOptCost_le_infOpenCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ₀ : PMF X) (γSeq : ℕ → X → PMF U) : infOptCost T c β μ₀ ≤ infOpenCost T c β μ₀ γSeq :=
  csInf_le ⟨-(M_c / (1 - β)), by rintro _ ⟨γ', rfl⟩; exact
    (abs_le.mp (abs_infOpenCost_le T hc hβ0 hβ1 μ₀ γ')).1⟩ ⟨γSeq, rfl⟩

/-- Every stationary policy cost bounds `infOptStationaryCost` from above when `0 ≤ β < 1` and
`|c| ≤ M_c`. -/
theorem infOptStationaryCost_le_infPolicyCost [Fintype X] [Fintype U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (μ₀ : PMF X) (g : PMF X → X → PMF U) :
    infOptStationaryCost T c β μ₀ ≤ infPolicyCost T c β μ₀ g :=
  csInf_le ⟨-(M_c / (1 - β)), by rintro _ ⟨g', rfl⟩; exact
    (abs_le.mp (abs_infPolicyCost_le T hc hβ0 hβ1 μ₀ g')).1⟩ ⟨g, rfl⟩

/-- The open-loop optimal value is at most the stationary optimal value when `U` is nonempty,
`0 ≤ β < 1`, and `|c| ≤ M_c`. -/
theorem infOptCost_le_infOptStationaryCost [Fintype X] [Fintype U] [Nonempty U]
    (T : X → U → PMF X → PMF X) {c : X → U → PMF X → ℝ} {M_c β : ℝ}
    (hc : IsBoundedCost c M_c) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (μ₀ : PMF X) :
    infOptCost T c β μ₀ ≤ infOptStationaryCost T c β μ₀ := by
  refine le_csInf ⟨_, fun _ _ ↦ PMF.pure (Classical.arbitrary U), rfl⟩ ?_
  rintro _ ⟨g, rfl⟩
  rw [infPolicyCost_eq_infOpenCost]; exact infOptCost_le_infOpenCost T hc hβ0 hβ1 μ₀ _

end InfinitePopulationValues

section FiniteHistoryMDP

universe u v

/-- Finite-horizon state-action history of length `t` (`{s₀, ..., sₜ, a₀, ..., a_{t-1}}`). -/
inductive FinHist (S : Type u) (A : Type v) : ℕ → Type (max u v)
  | init : S → FinHist S A 0
  | snoc {t : ℕ} : FinHist S A t → A → S → FinHist S A (t + 1)

/-- Equivalence decomposing `FinHist S A (t + 1)` into prefix history, action, and next state. -/
def finHistSuccEquiv (S : Type u) (A : Type v) (t : ℕ) :
    FinHist S A (t + 1) ≃ FinHist S A t × A × S where
  toFun := fun | .snoc h a s => (h, a, s)
  invFun := fun p => .snoc p.1 p.2.1 p.2.2
  left_inv := fun | .snoc _ _ _ => rfl
  right_inv := fun _ => rfl

@[simp] lemma finHistSuccEquiv_apply {S : Type u} {A : Type v} {t : ℕ}
    (h : FinHist S A t) (a : A) (s : S) :
    finHistSuccEquiv S A t (.snoc h a s) = (h, a, s) := (rfl)

@[simp] lemma finHistSuccEquiv_symm_apply {S : Type u} {A : Type v} {t : ℕ}
    (p : FinHist S A t × A × S) :
    (finHistSuccEquiv S A t).symm p = .snoc p.1 p.2.1 p.2.2 := (rfl)

/-- Canonical `Fintype` instance on `FinHist S A t` when `S` and `A` are finite. -/
noncomputable instance instFintypeFinHist (S : Type u) (A : Type v) [Fintype S] [Fintype A] :
    ∀ t : ℕ, Fintype (FinHist S A t)
  | 0 => Fintype.ofEquiv S
      { toFun := .init, invFun := fun | .init s => s,
        left_inv := fun _ => rfl, right_inv := fun | .init _ => rfl }
  | t + 1 =>
    let _ := instFintypeFinHist S A t
    Fintype.ofEquiv (FinHist S A t × A × S)
      { toFun := fun p => .snoc p.1 p.2.1 p.2.2,
        invFun := fun | .snoc h a s => (h, a, s),
        left_inv := fun _ => rfl, right_inv := fun | .snoc _ _ _ => rfl }

/-- Current state `s_t` at the end of a finite-horizon history `h : FinHist S A t`. -/
def finHistCurrent {S : Type u} {A : Type v} : ∀ {t : ℕ}, FinHist S A t → S
  | 0, .init s => s
  | _ + 1, .snoc _ _ s => s

@[simp] lemma finHistCurrent_init {S : Type u} {A : Type v} (s : S) :
    finHistCurrent (A := A) (.init s) = s := (rfl)

@[simp] lemma finHistCurrent_snoc {S : Type u} {A : Type v} {t : ℕ}
    (h : FinHist S A t) (a : A) (s : S) :
    finHistCurrent (.snoc h a s) = s := (rfl)

/-- Distribution of finite-horizon histories at step `t` under a history-dependent randomized
policy `π` and transition kernel `P` starting from `s₀`. -/
noncomputable def finHistLaw {S : Type u} {A : Type v} (P : S → A → PMF S)
    (π : (t : ℕ) → FinHist S A t → PMF A) (s₀ : S) :
    (t : ℕ) → PMF (FinHist S A t)
  | 0 => PMF.pure (.init s₀)
  | t + 1 => (finHistLaw P π s₀ t).bind fun h ↦
      (π t h).bind fun a ↦ (P (finHistCurrent h) a).map fun s' ↦ .snoc h a s'

@[simp] lemma finHistLaw_zero {S : Type u} {A : Type v} (P : S → A → PMF S)
    (π : (t : ℕ) → FinHist S A t → PMF A) (s₀ : S) :
    finHistLaw P π s₀ 0 = PMF.pure (.init s₀) := (rfl)

/-- One-step recursion for `finHistLaw`. -/
lemma finHistLaw_succ {S : Type u} {A : Type v} (P : S → A → PMF S)
    (π : (t : ℕ) → FinHist S A t → PMF A) (s₀ : S) (t : ℕ) :
    finHistLaw P π s₀ (t + 1) = (finHistLaw P π s₀ t).bind fun h ↦
      (π t h).bind fun a ↦ (P (finHistCurrent h) a).map fun s' ↦ .snoc h a s' := (rfl)

/-- Discounted expected cost of a history-dependent randomized policy `π` in an MDP
`(S, A, P, c, β)` starting from `s₀`. -/
noncomputable def finHistCost {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (s₀ : S)
    (π : (t : ℕ) → FinHist S A t → PMF A) : ℝ :=
  ∑' t : ℕ, β ^ t * ∑ h : FinHist S A t,
    (finHistLaw P π s₀ t h).toReal * ∑ a : A, (π t h a).toReal * c (finHistCurrent h) a

/-- Unfolding formula for `finHistCost`. -/
lemma finHistCost_def {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (P : S → A → PMF S) (c : S → A → ℝ) (β : ℝ) (s₀ : S)
    (π : (t : ℕ) → FinHist S A t → PMF A) :
    finHistCost P c β s₀ π = ∑' t : ℕ, β ^ t * ∑ h : FinHist S A t,
      (finHistLaw P π s₀ t h).toReal * ∑ a : A, (π t h a).toReal * c (finHistCurrent h) a := (rfl)

end FiniteHistoryMDP

end Papers.arxiv_2408_00991

end
