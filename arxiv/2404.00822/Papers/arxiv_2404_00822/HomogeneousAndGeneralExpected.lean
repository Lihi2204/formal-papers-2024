module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00822.GeneralSingleHit
public import TauCeti.Probability.Distributions.Binomial.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Homogeneous Model and General Expected Infection Probability

This module formalizes Section 3 (Model A: homogeneous dose and infectivity) and the general
expected infection probability and small-infectivity cumulant monotonicity theorem of Section 4.1
of Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under standard Lean
axioms. (The median infectious dose and dose-response slope corollary of Section 4.1 are developed
in `Papers.«arxiv-2404.00822».CumulantMedianSlope`.)

## Main declarations

* `Papers.«arxiv-2404.00822».homogeneousInfectionProb`,
  `Papers.«arxiv-2404.00822».homogeneousInfectionProbReal`: Model A homogeneous infection
  probability `1 - (1 - x) ^ n` and its real-exponent extension `1 - (1 - x) ^ μ`, together with
  evaluation lemmas, `[0, 1]` bounds, monotonicity in infectivity and dose, and reductions from
  the multi-host Poisson-binomial model to the binomial distribution.
* `Papers.«arxiv-2404.00822».expectedInfectionProb`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_le_homogeneous`: expected infection probability
  across between-host infectivity and dose distributions, `[0, 1]` bounds, and the unconditional
  two-step Jensen comparison against homogeneous dose and homogeneous infectivity.
* `Papers.«arxiv-2404.00822».smallInfectivityApprox`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_sub_smallInfectivityApprox_isBigO`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_sub_smallInfectivityApprox_isLittleO`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_lt_of_varInfectivity_lt_eventually`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_le_of_varInfectivity_lt_eventually`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_lt_of_varDose_lt_eventually`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_le_of_varDose_lt_eventually`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_witness_heterogeneous`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_witness_continuous_beta`: small-infectivity
  second-order cumulant approximation, `O(ε ^ 3)` error bound under finite 3rd dose moment,
  `o(ε ^ 2)` error bound under finite 2nd dose moment via dominated convergence, eventual strict
  and weak variance antitonicity under finite 2nd dose moment, and discrete and continuous Beta
  intended-domain witnesses.

## Source correspondence

* Section 3 (`\label{sec:modelA}`, Eq. `eq:P_ModelA`) and Section 4.1
  (`\label{subsec:GeneralExpectedPinf}`, Eqs. `eq:Phat` and `eq:hatPApprox` and Theorem
  `th:GeneralExpectedPinf`) of `arXiv:2404.00822v1`.

## Formalization notes

* In `arXiv:2404.00822v1` (Section 3, `sec:modelA`, line 379), the infection count distribution for
  a population of `H` hosts each ingesting `n` microbes of identical infectivity `x` is printed as
  `I ~ Bin(n, P^{(A)})` rather than `I ~ Bin(H, P^{(A)})`
  (`populationInfectionMeasure_const_eq_binomialMeasure`, with explicit witness
  `populationInfectionMeasure_const_ne_binomial_dose` at `H = 1, n = 2, x = 1 / 2`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology unitInterval Asymptotics

namespace Papers.arxiv_2404_00822

/-! ### Section 3: Model A (Homogeneous dose and infectivity) -/

/-- Homogeneous single-hit infection probability `P^(A)(x, n) = 1 - (1 - x) ^ n` for microbial
infectivity `x` and discrete dose `n`. -/
def homogeneousInfectionProb (x : ℝ) (n : ℕ) : ℝ :=
  1 - (1 - x) ^ n

/-- Unfolding lemma for `homogeneousInfectionProb`. -/
theorem homogeneousInfectionProb_def (x : ℝ) (n : ℕ) :
    homogeneousInfectionProb x n = 1 - (1 - x) ^ n :=
  rfl

/-- Real-exponent homogeneous infection probability `1 - (1 - x) ^ μ` for microbial infectivity
`x` and real-valued dose parameter `μ`. -/
def homogeneousInfectionProbReal (x μ : ℝ) : ℝ :=
  1 - (1 - x) ^ μ

/-- Unfolding lemma for `homogeneousInfectionProbReal`. -/
theorem homogeneousInfectionProbReal_def (x μ : ℝ) :
    homogeneousInfectionProbReal x μ = 1 - (1 - x) ^ μ :=
  rfl

/-- A zero-microbe homogeneous dose gives infection probability `0`. -/
@[simp, grind =]
theorem homogeneousInfectionProb_zero_right (x : ℝ) :
    homogeneousInfectionProb x 0 = 0 := by
  simp [homogeneousInfectionProb]

/-- Zero infectivity gives infection probability `0` for any dose. -/
@[simp, grind =]
theorem homogeneousInfectionProb_zero_left (n : ℕ) :
    homogeneousInfectionProb 0 n = 0 := by
  simp [homogeneousInfectionProb]

/-- Unit infectivity gives infection probability `1` for any positive dose. -/
@[simp]
theorem homogeneousInfectionProb_one_left {n : ℕ} (hn : 0 < n) :
    homogeneousInfectionProb 1 n = 1 := by
  simp [homogeneousInfectionProb, hn.ne']

/-- A single microbe with infectivity `x` gives infection probability `x`. -/
@[simp]
theorem homogeneousInfectionProb_one_right (x : ℝ) :
    homogeneousInfectionProb x 1 = x := by
  simp [homogeneousInfectionProb]

/-- Casting a natural-number dose to `ℝ` identifies `homogeneousInfectionProbReal` with
`homogeneousInfectionProb`. -/
@[simp]
theorem homogeneousInfectionProbReal_natCast (x : ℝ) (n : ℕ) :
    homogeneousInfectionProbReal x (n : ℝ) = homogeneousInfectionProb x n := by
  simp [homogeneousInfectionProbReal, homogeneousInfectionProb, Real.rpow_natCast]

/-- A zero real-valued dose gives infection probability `0`. -/
@[simp, grind =]
theorem homogeneousInfectionProbReal_zero_right (x : ℝ) :
    homogeneousInfectionProbReal x 0 = 0 := by
  simp [homogeneousInfectionProbReal]

/-- Zero infectivity gives infection probability `0` for any real-valued dose. -/
@[simp, grind =]
theorem homogeneousInfectionProbReal_zero_left (μ : ℝ) :
    homogeneousInfectionProbReal 0 μ = 0 := by
  simp [homogeneousInfectionProbReal]

/-- Unit real-valued dose gives infection probability `x`. -/
@[simp]
theorem homogeneousInfectionProbReal_one_right (x : ℝ) :
    homogeneousInfectionProbReal x 1 = x := by
  simp [homogeneousInfectionProbReal]

/-- For `x ∈ [0, 1]`, the homogeneous infection probability is nonnegative. -/
theorem homogeneousInfectionProb_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ homogeneousInfectionProb x n := by
  rw [homogeneousInfectionProb_def, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)

/-- For `x ≤ 1`, the homogeneous infection probability is at most `1`. -/
theorem homogeneousInfectionProb_le_one {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    homogeneousInfectionProb x n ≤ 1 := by
  rw [homogeneousInfectionProb_def, sub_le_self_iff]
  exact pow_nonneg (sub_nonneg.mpr hx) n

/-- For `x ∈ [0, 1]`, the homogeneous infection probability lies in `[0, 1]`. -/
theorem homogeneousInfectionProb_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    homogeneousInfectionProb x n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨homogeneousInfectionProb_nonneg hx n, homogeneousInfectionProb_le_one hx.2 n⟩

/-- For `x ∈ [0, 1]` and `0 ≤ μ`, `homogeneousInfectionProbReal x μ` is nonnegative. -/
theorem homogeneousInfectionProbReal_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    0 ≤ homogeneousInfectionProbReal x μ := by
  rw [homogeneousInfectionProbReal_def, sub_nonneg]
  exact Real.rpow_le_one (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1) hμ

/-- For `x ≤ 1`, `homogeneousInfectionProbReal x μ` is at most `1`. -/
theorem homogeneousInfectionProbReal_le_one {x : ℝ} (hx : x ≤ 1) (μ : ℝ) :
    homogeneousInfectionProbReal x μ ≤ 1 := by
  rw [homogeneousInfectionProbReal_def, sub_le_self_iff]
  exact Real.rpow_nonneg (sub_nonneg.mpr hx) μ

/-- For `x ∈ [0, 1]` and `0 ≤ μ`, `homogeneousInfectionProbReal x μ` lies in `[0, 1]`. -/
theorem homogeneousInfectionProbReal_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    homogeneousInfectionProbReal x μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨homogeneousInfectionProbReal_nonneg hx hμ, homogeneousInfectionProbReal_le_one hx.2 μ⟩

/-- Evaluating `withinHostInfectionProb` on a constant infectivity vector reduces to
`homogeneousInfectionProb`. -/
theorem withinHostInfectionProb_eq_homogeneous (x : ℝ) (n : ℕ) :
    withinHostInfectionProb (fun _ : Fin n ↦ x) = homogeneousInfectionProb x n := by
  rw [withinHostInfectionProb_const, homogeneousInfectionProb_def]

/-- When all `H` hosts ingest `n` microbes of identical infectivity `x`, the multi-host infection
count distribution reduces to `Bin(H, P^(A)(x, n))`. -/
theorem populationInfectionMeasure_const_eq_binomialMeasure (H n : ℕ) (x : unitInterval) :
    populationInfectionMeasure (fun _ : Fin H ↦ n) (fun _ _ ↦ x) =
      ProbabilityTheory.binomial H
        ⟨homogeneousInfectionProb (x : ℝ) n, homogeneousInfectionProb_mem_Icc x.2 n⟩ := by
  have hp : withinHostInfectionProbUnit (fun _ : Fin n ↦ x) =
      ⟨homogeneousInfectionProb (x : ℝ) n, homogeneousInfectionProb_mem_Icc x.2 n⟩ := by
    ext
    rw [coe_withinHostInfectionProbUnit, withinHostInfectionProb_eq_homogeneous]
  simp only [populationInfectionMeasure_def, hp, TauCeti.Probability.poissonBinomialMeasure_const,
    Fintype.card_fin]

/-- Counterexample to using the per-host microbial dose `n` in place of the host count `H` as the
binomial trial-count parameter (`Bin(n, P^{(A)})`): when `H = 1` host ingests `n = 2` microbes of
identical infectivity `x = 1 / 2`, the multi-host infection count distribution equals
`Bin(1, 3 / 4)` (`mean = 3 / 4`) and differs from `Bin(2, 3 / 4)` (`mean = 3 / 2`,
`pgf 0 = 1 / 16 ≠ 1 / 4`). -/
theorem populationInfectionMeasure_const_ne_binomial_dose :
    let H : ℕ := 1
    let n : ℕ := 2
    let x : unitInterval := ⟨1 / 2, by norm_num⟩
    let pA : unitInterval :=
      ⟨homogeneousInfectionProb (x : ℝ) n, homogeneousInfectionProb_mem_Icc x.2 n⟩
    populationInfectionMeasure (fun _ : Fin H ↦ n) (fun _ _ ↦ x) =
        ProbabilityTheory.binomial H pA ∧
      populationInfectionMeasure (fun _ : Fin H ↦ n) (fun _ _ ↦ x) ≠
        ProbabilityTheory.binomial n pA := by
  intro H n x pA
  have hpA : (pA : ℝ) = 3 / 4 := by
    simp only [pA, homogeneousInfectionProb_def, x]
    norm_num
  have heq : populationInfectionMeasure (fun _ : Fin H ↦ n) (fun _ _ ↦ x) =
      ProbabilityTheory.binomial H pA :=
    populationInfectionMeasure_const_eq_binomialMeasure H n x
  refine ⟨heq, ?_⟩
  rw [heq]
  intro hbad
  have hpgf := congrArg (fun μ ↦ TauCeti.Probability.pgf id μ 0) hbad
  rw [TauCeti.Probability.pgf_binomial, TauCeti.Probability.pgf_binomial, hpA] at hpgf
  norm_num [H, n] at hpgf

/-- For any dose `n`, `homogeneousInfectionProb x n` is monotone in infectivity `x` on `[0, 1]`. -/
theorem homogeneousInfectionProb_mono_infectivity (n : ℕ) :
    MonotoneOn (fun x ↦ homogeneousInfectionProb x n) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [homogeneousInfectionProb_def]
  exact sub_le_sub_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) n) 1

/-- For any positive dose `n ≥ 1`, `homogeneousInfectionProb x n` is strictly increasing in
infectivity `x` on `[0, 1]`. -/
theorem homogeneousInfectionProb_strictMonoOn_infectivity {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (fun x ↦ homogeneousInfectionProb x n) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  simp only [homogeneousInfectionProb_def]
  exact sub_lt_sub_left
    (pow_lt_pow_left₀ (sub_lt_sub_left hxy 1) (sub_nonneg.mpr hy.2) hn.ne') 1

/-- For `x ∈ [0, 1]`, `homogeneousInfectionProb x n` is monotone in the dose `n`. -/
theorem homogeneousInfectionProb_mono_dose {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (fun n : ℕ ↦ homogeneousInfectionProb x n) := by
  intro m n hmn
  simp only [homogeneousInfectionProb_def]
  exact sub_le_sub_left
    (pow_le_pow_of_le_one (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1) hmn) 1

/-- For `x ∈ (0, 1)`, `homogeneousInfectionProb x n` is strictly increasing in the dose `n`. -/
theorem homogeneousInfectionProb_strictMono_dose {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (fun n : ℕ ↦ homogeneousInfectionProb x n) := by
  intro m n hmn
  simp only [homogeneousInfectionProb_def]
  exact sub_lt_sub_left
    (pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr hx.2) (sub_lt_self 1 hx.1) hmn) 1

/-! ### Section 4.1: General expected probability of infection -/

/-- Expected probability of infection `P̂ = 1 - E_x[E_n[(1 - x) ^ n]]` across between-host
infectivity distribution `μX` and dose distribution `μN`. -/
def expectedInfectionProb (μX : Measure ℝ) (μN : Measure ℕ) : ℝ :=
  1 - ∫ x, ∫ n : ℕ, (1 - x) ^ n ∂μN ∂μX

/-- Unfolding lemma for `expectedInfectionProb`. -/
theorem expectedInfectionProb_def (μX : Measure ℝ) (μN : Measure ℕ) :
    expectedInfectionProb μX μN = 1 - ∫ x, ∫ n : ℕ, (1 - x) ^ n ∂μN ∂μX :=
  rfl

private theorem stronglyMeasurable_inner_survival (μN : Measure ℕ) [SFinite μN] :
    StronglyMeasurable (fun x : ℝ ↦ ∫ n : ℕ, (1 - x) ^ n ∂μN) := by
  have hcont : Continuous (Function.uncurry fun (x : ℝ) (n : ℕ) ↦ (1 - x) ^ n) :=
    continuous_prod_of_discrete_right.mpr fun n ↦ (continuous_const.sub continuous_id).pow n
  exact hcont.measurable.stronglyMeasurable.integral_prod_right

private theorem integrable_inner_survival_nat {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    Integrable (fun n : ℕ ↦ (1 - x) ^ n) μN := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
  filter_upwards with n
  rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) n)]
  exact pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)

private theorem integrable_outer_survival (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    Integrable (fun x : ℝ ↦ ∫ n : ℕ, (1 - x) ^ n ∂μN) μX := by
  refine Integrable.of_bound (stronglyMeasurable_inner_survival μN).aestronglyMeasurable 1 ?_
  filter_upwards [hX] with x hx
  have hnonneg : 0 ≤ ∫ n : ℕ, (1 - x) ^ n ∂μN :=
    integral_nonneg fun n ↦ pow_nonneg (sub_nonneg.mpr hx.2) n
  have hle : ∫ n : ℕ, (1 - x) ^ n ∂μN ≤ 1 := by
    calc
      ∫ n : ℕ, (1 - x) ^ n ∂μN ≤ ∫ _ : ℕ, (1 : ℝ) ∂μN :=
        integral_mono (integrable_inner_survival_nat hx μN) (integrable_const 1)
          fun n ↦ pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
      _ = 1 := by simp
  rw [Real.norm_of_nonneg hnonneg]
  exact hle

/-- For probability measures `μX` (supported a.e. on `[0, 1]`) and `μN`, `expectedInfectionProb`
is nonnegative. -/
theorem expectedInfectionProb_nonneg (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    0 ≤ expectedInfectionProb μX μN := by
  rw [expectedInfectionProb_def, sub_nonneg]
  calc
    ∫ x, ∫ n : ℕ, (1 - x) ^ n ∂μN ∂μX ≤ ∫ _ : ℝ, (1 : ℝ) ∂μX := by
      refine integral_mono_ae (integrable_outer_survival μX hX μN) (integrable_const 1) ?_
      filter_upwards [hX] with x hx
      calc
        ∫ n : ℕ, (1 - x) ^ n ∂μN ≤ ∫ _ : ℕ, (1 : ℝ) ∂μN :=
          integral_mono (integrable_inner_survival_nat hx μN) (integrable_const 1)
            fun n ↦ pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
        _ = 1 := by simp
    _ = 1 := by simp

/-- Whenever `x ≤ 1` `μX`-a.e., `expectedInfectionProb` is at most `1`. -/
theorem expectedInfectionProb_le_one (μX : Measure ℝ) (hX : ∀ᵐ x ∂μX, x ≤ 1)
    (μN : Measure ℕ) :
    expectedInfectionProb μX μN ≤ 1 := by
  rw [expectedInfectionProb_def, sub_le_self_iff]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hX] with x hx
  exact integral_nonneg fun n ↦ pow_nonneg (sub_nonneg.mpr hx) n

/-- For probability measures `μX` (supported a.e. on `[0, 1]`) and `μN`, `expectedInfectionProb`
lies in `[0, 1]`. -/
theorem expectedInfectionProb_mem_Icc (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expectedInfectionProb_nonneg μX hX μN,
    expectedInfectionProb_le_one μX (hX.mono fun _ hx ↦ hx.2) μN⟩

private theorem ae_ne_zero_of_singleton_zero {μN : Measure ℕ} (hN0 : μN {0} = 0) :
    ∀ᵐ n : ℕ ∂μN, n ≠ 0 := by
  rw [ae_iff]
  have hsub : {n : ℕ | ¬ n ≠ 0} ⊆ ({0} : Set ℕ) := by
    intro n hn
    simp only [Set.mem_ofPred_eq, not_not] at hn
    simp [hn]
  exact measure_mono_null hsub hN0

private theorem one_le_integral_natCast (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (hN0 : μN {0} = 0) (hNint : Integrable (fun n : ℕ ↦ (n : ℝ)) μN) :
    1 ≤ ∫ n : ℕ, (n : ℝ) ∂μN := by
  have hae : ∀ᵐ n : ℕ ∂μN, (1 : ℝ) ≤ (n : ℝ) :=
    (ae_ne_zero_of_singleton_zero hN0).mono fun n hn ↦
      by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
  calc
    (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μN := by simp
    _ ≤ ∫ n : ℕ, (n : ℝ) ∂μN := integral_mono_ae (integrable_const 1) hNint hae

private theorem one_sub_rpow_mean_le_integral {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] (hN0 : μN {0} = 0)
    (hNint : Integrable (fun n : ℕ ↦ (n : ℝ)) μN) :
    (1 - x) ^ (∫ n : ℕ, (n : ℝ) ∂μN) ≤ ∫ n : ℕ, (1 - x) ^ n ∂μN := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hμn : 1 ≤ ∫ n : ℕ, (n : ℝ) ∂μN := one_le_integral_natCast μN hN0 hNint
    have hμn0 : ∫ n : ℕ, (n : ℝ) ∂μN ≠ 0 := by linarith
    have hzero : (fun n : ℕ ↦ (0 : ℝ) ^ n) =ᵐ[μN] fun _ ↦ 0 :=
      (ae_ne_zero_of_singleton_zero hN0).mono fun n hn ↦ by simp [zero_pow hn]
    rw [sub_self, Real.zero_rpow hμn0, integral_congr_ae hzero, integral_zero]
  · have hpos : 0 < 1 - x := sub_pos.mpr hx1
    let g : ℝ → ℝ := fun t ↦ (1 - x) ^ t
    have hconv : ConvexOn ℝ (Set.Ici 0) g :=
      (convexOn_rpow_left hpos).subset (Set.subset_univ _) (convex_Ici 0)
    have hcont : Continuous g := by
      have hfun : g = fun t : ℝ ↦ Real.exp (Real.log (1 - x) * t) := by
        ext t
        dsimp only [g]
        rw [Real.rpow_def_of_pos hpos]
      rw [hfun]
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hgint : Integrable (fun n : ℕ ↦ g (n : ℝ)) μN := by
      have heq : (fun n : ℕ ↦ g (n : ℝ)) = fun n : ℕ ↦ (1 - x) ^ n := by
        ext n
        exact Real.rpow_natCast (1 - x) n
      rw [heq]
      exact integrable_inner_survival_nat hx μN
    have hj := hconv.map_integral_le hcont.continuousOn isClosed_Ici
      (ae_of_all μN fun n ↦ Nat.cast_nonneg n) hNint hgint
    simpa [g, Real.rpow_natCast] using hj

/-- Unconditional two-step Jensen inequality comparing `expectedInfectionProb` with the
dose-averaged infection probability and the homogeneous Model A infection probability at the mean
infectivity and mean dose. -/
theorem expectedInfectionProb_le_homogeneous
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] (hN0 : μN {0} = 0)
    (hNint : Integrable (fun n : ℕ ↦ (n : ℝ)) μN) :
    expectedInfectionProb μX μN ≤ 1 - ∫ x, (1 - x) ^ (∫ n : ℕ, (n : ℝ) ∂μN) ∂μX ∧
    1 - ∫ x, (1 - x) ^ (∫ n : ℕ, (n : ℝ) ∂μN) ∂μX ≤
      homogeneousInfectionProbReal (∫ x, x ∂μX) (∫ n : ℕ, (n : ℝ) ∂μN) := by
  set μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  have hμn : 1 ≤ μn := one_le_integral_natCast μN hN0 hNint
  have hμn0 : 0 ≤ μn := by linarith
  have hcont_g : Continuous (fun x : ℝ ↦ (1 - x) ^ μn) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hμn0
  have hint_g : Integrable (fun x : ℝ ↦ (1 - x) ^ μn) μX := by
    refine Integrable.of_bound hcont_g.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) μn)]
    exact Real.rpow_le_one (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1) hμn0
  have hstep1 : expectedInfectionProb μX μN ≤ 1 - ∫ x, (1 - x) ^ μn ∂μX := by
    rw [expectedInfectionProb_def]
    refine sub_le_sub_left ?_ 1
    refine integral_mono_ae hint_g (integrable_outer_survival μX hX μN) ?_
    filter_upwards [hX] with x hx
    exact one_sub_rpow_mean_le_integral hx μN hN0 hNint
  have hint_id : Integrable (id : ℝ → ℝ) μX := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ ↦ (1 - x) ^ μn) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1x : 1 - x ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2
    have h1y : 1 - y ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      linear_combination -hab
    dsimp only
    rw [hlin]
    exact (convexOn_rpow hμn).2 h1x h1y ha hb hab
  have hstep2 : 1 - ∫ x, (1 - x) ^ μn ∂μX ≤
      homogeneousInfectionProbReal (∫ x, x ∂μX) μn := by
    rw [homogeneousInfectionProbReal_def]
    refine sub_le_sub_left ?_ 1
    exact hconv.map_integral_le hcont_g.continuousOn isClosed_Icc hX hint_id hint_g
  exact ⟨hstep1, hstep2⟩

/-- Second-order small-infectivity cumulant/Taylor approximation `f_1(μ_x, v_x, μ_n, v_n)` for
the expected probability of infection. -/
def smallInfectivityApprox (μx vx μn vn : ℝ) : ℝ :=
  1 - Real.exp (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn))

/-- Unfolding lemma for `smallInfectivityApprox`. -/
theorem smallInfectivityApprox_def (μx vx μn vn : ℝ) :
    smallInfectivityApprox μx vx μn vn =
      1 - Real.exp (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)) :=
  rfl

/-! ### Theorem 2 (`th:GeneralExpectedPinf`): Monotonicity and small-infectivity expansion -/

/-- For positive mean infectivity `0 < μx` and nonnegative infectivity variance `0 ≤ vx`,
`smallInfectivityApprox` is strictly decreasing in the dose variance `vn`. -/
theorem smallInfectivityApprox_strictAnti_varDose {μx vx : ℝ} (hμx : 0 < μx) (hvx : 0 ≤ vx)
    (μn : ℝ) :
    StrictAnti (fun vn ↦ smallInfectivityApprox μx vx μn vn) := by
  intro vn₁ vn₂ hvn
  simp only [smallInfectivityApprox_def]
  refine sub_lt_sub_left (Real.exp_strictMono ?_) 1
  have hcoeff : 0 < (μx ^ 2 + vx) / 2 := by positivity
  have hdiff :
      (-μx * μn + μx ^ 2 / 2 * (vn₂ - μn) + vx / 2 * (μn ^ 2 - μn + vn₂)) -
        (-μx * μn + μx ^ 2 / 2 * (vn₁ - μn) + vx / 2 * (μn ^ 2 - μn + vn₁)) =
        (μx ^ 2 + vx) / 2 * (vn₂ - vn₁) := by
    ring
  linarith [mul_pos hcoeff (sub_pos.mpr hvn)]

/-- Whenever `1 ≤ μn` and `0 ≤ vn`, `smallInfectivityApprox` is antitone in the infectivity
variance `vx`. -/
theorem smallInfectivityApprox_anti_varInfectivity (μx : ℝ) {μn vn : ℝ}
    (hμn : 1 ≤ μn) (hvn : 0 ≤ vn) :
    Antitone (fun vx ↦ smallInfectivityApprox μx vx μn vn) := by
  intro vx₁ vx₂ hvx
  simp only [smallInfectivityApprox_def]
  refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
  have hnonneg : 0 ≤ (μn ^ 2 - μn + vn) / 2 := by
    have hsq : 0 ≤ μn ^ 2 - μn := by nlinarith
    linarith
  have hdiff :
      (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx₂ / 2 * (μn ^ 2 - μn + vn)) -
        (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx₁ / 2 * (μn ^ 2 - μn + vn)) =
        (μn ^ 2 - μn + vn) / 2 * (vx₂ - vx₁) := by
    ring
  linarith [mul_nonneg hnonneg (sub_nonneg.mpr hvx)]

/-- Whenever `0 < μn ^ 2 - μn + vn`, `smallInfectivityApprox` is strictly decreasing in the
infectivity variance `vx`. -/
theorem smallInfectivityApprox_strictAnti_varInfectivity (μx : ℝ) {μn vn : ℝ}
    (hpos : 0 < μn ^ 2 - μn + vn) :
    StrictAnti (fun vx ↦ smallInfectivityApprox μx vx μn vn) := by
  intro vx₁ vx₂ hvx
  simp only [smallInfectivityApprox_def]
  refine sub_lt_sub_left (Real.exp_strictMono ?_) 1
  have hcoeff : 0 < (μn ^ 2 - μn + vn) / 2 := by linarith
  have hdiff :
      (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx₂ / 2 * (μn ^ 2 - μn + vn)) -
        (-μx * μn + μx ^ 2 / 2 * (vn - μn) + vx₁ / 2 * (μn ^ 2 - μn + vn)) =
        (μn ^ 2 - μn + vn) / 2 * (vx₂ - vx₁) := by
    ring
  linarith [mul_pos hcoeff (sub_pos.mpr hvx)]

private theorem abs_one_sub_pow_sub_quad_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    |(1 - t) ^ n - (1 - (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2)| ≤
      (n : ℝ) ^ 3 / 6 * t ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec :
        (1 - t) ^ (n + 1) -
            (1 - ((n + 1 : ℕ) : ℝ) * t +
              ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * t ^ 2) =
          (1 - t) * ((1 - t) ^ n - (1 - (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2)) -
            (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 3 := by
      push_cast
      ring
    have hn_sub : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      cases n with
      | zero => simp
      | succ k =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have heq : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 =
            ((k : ℝ) + 1) * (k : ℝ) / 2 := by
          push_cast
          ring
        rw [heq]
        positivity
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    have htri :
        |(1 - t) ^ (n + 1) -
            (1 - ((n + 1 : ℕ) : ℝ) * t +
              ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * t ^ 2)| ≤
          (1 - t) * |(1 - t) ^ n - (1 - (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2)| +
            (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 3 := by
      rw [hrec, sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_neg, abs_of_nonneg h1t, abs_of_nonneg (mul_nonneg hn_sub ht3)]
    have hstep1 :
        (1 - t) * |(1 - t) ^ n - (1 - (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2)| ≤
          1 * ((n : ℝ) ^ 3 / 6 * t ^ 3) := by
      refine mul_le_mul (sub_le_self 1 ht0) ih (abs_nonneg _) zero_le_one
    have hpoly :
        (n : ℝ) ^ 3 / 6 + (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 3 / 6 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    calc
      |(1 - t) ^ (n + 1) -
          (1 - ((n + 1 : ℕ) : ℝ) * t +
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * t ^ 2)|
        ≤ 1 * ((n : ℝ) ^ 3 / 6 * t ^ 3) + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 3 := by
            linarith
      _ = ((n : ℝ) ^ 3 / 6 + (n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 3 := by ring
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ 3 / 6) * t ^ 3 :=
            mul_le_mul_of_nonneg_right hpoly ht3
      _ = ((n + 1 : ℕ) : ℝ) ^ 3 / 6 * t ^ 3 := rfl

private theorem integrable_natCast_of_cube {μN : Measure ℕ}
    (hN0 : μN {0} = 0) (hN3 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 3) μN) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) μN := by
  refine Integrable.mono' hN3 Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_of_singleton_zero hN0] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  nlinarith

private theorem integrable_natCast_sq_of_cube {μN : Measure ℕ}
    (hN0 : μN {0} = 0) (hN3 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 3) μN) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN := by
  refine Integrable.mono' hN3 Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_of_singleton_zero hN0] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  nlinarith

private theorem integrable_id_of_Icc {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (id : ℝ → ℝ) μX := by
  refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
  filter_upwards [hX] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], hx.2⟩

private theorem integrable_sq_of_Icc {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ x ^ 2) μX := by
  refine Integrable.of_bound (continuous_id.pow 2).aestronglyMeasurable 1 ?_
  filter_upwards [hX] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg x)]
  nlinarith [hx.1, hx.2]

private theorem integral_map_mul_survival {μX : Measure ℝ} (μN : Measure ℕ) [SFinite μN]
    (ε : ℝ) :
    ∫ y, ∫ n : ℕ, (1 - y) ^ n ∂μN ∂(μX.map (fun x ↦ ε * x)) =
      ∫ x, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ∂μX := by
  let g : ℝ → ℝ := fun y ↦ ∫ n : ℕ, (1 - y) ^ n ∂μN
  have hg : AEStronglyMeasurable g (μX.map (fun x ↦ ε * x)) :=
    (stronglyMeasurable_inner_survival μN).aestronglyMeasurable
  have hmul : AEMeasurable (fun x : ℝ ↦ ε * x) μX :=
    (continuous_const.mul continuous_id).measurable.aemeasurable
  exact integral_map hmul hg

private theorem integral_poly_expansion_eq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {μN : Measure ℕ} [IsProbabilityMeasure μN]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) μN)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN) (ε : ℝ) :
    ∫ x, ∫ n : ℕ,
        (1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2) ∂μN ∂μX =
      1 - ε * (∫ x, x ∂μX) * (∫ n : ℕ, (n : ℝ) ∂μN) +
        ε ^ 2 / 2 * (variance (Nat.cast : ℕ → ℝ) μN + (∫ n : ℕ, (n : ℝ) ∂μN) ^ 2 -
          ∫ n : ℕ, (n : ℝ) ∂μN) * (variance id μX + (∫ x, x ∂μX) ^ 2) := by
  set μx : ℝ := ∫ x, x ∂μX
  set vx : ℝ := variance id μX
  set μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  set vn : ℝ := variance (Nat.cast : ℕ → ℝ) μN
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := integrable_id_of_Icc hX
  have hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX := integrable_sq_of_Icc hX
  have hXmem : MemLp (id : ℝ → ℝ) 2 μX :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hX2
  have hNmem : MemLp (Nat.cast : ℕ → ℝ) 2 μN :=
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hN2
  have hXsq_int : ∫ x : ℝ, x ^ 2 ∂μX = vx + μx ^ 2 := by
    have hv := variance_eq_sub hXmem
    simp only [id_eq, Pi.pow_apply] at hv
    linarith
  have hNsq_int : ∫ n : ℕ, (n : ℝ) ^ 2 ∂μN = vn + μn ^ 2 := by
    have hv := variance_eq_sub hNmem
    simp only [Pi.pow_apply] at hv
    linarith
  have hinner : ∀ x : ℝ,
      ∫ n : ℕ,
          (1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2) ∂μN =
        1 - (ε * μn) * x + (ε ^ 2 / 2 * (vn + μn ^ 2 - μn)) * x ^ 2 := by
    intro x
    have hrew :
        (fun n : ℕ ↦ 1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2) =
          fun n : ℕ ↦ (1 : ℝ) - (ε * x) * (n : ℝ) +
            ((ε * x) ^ 2 / 2) * ((n : ℝ) ^ 2 - (n : ℝ)) := by
      ext n
      ring
    rw [hrew]
    have hi1 : Integrable (fun n : ℕ ↦ (1 : ℝ) - (ε * x) * (n : ℝ)) μN :=
      (integrable_const 1).sub (hN1.const_mul (ε * x))
    have hi2 : Integrable (fun n : ℕ ↦ ((ε * x) ^ 2 / 2) * ((n : ℝ) ^ 2 - (n : ℝ))) μN :=
      (hN2.sub hN1).const_mul ((ε * x) ^ 2 / 2)
    rw [integral_add hi1 hi2, integral_sub (integrable_const 1) (hN1.const_mul (ε * x)),
      integral_const, integral_const_mul, integral_const_mul,
      integral_sub hN2 hN1]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
    rw [hNsq_int]
    change 1 - ε * x * μn + (ε * x) ^ 2 / 2 * (vn + μn ^ 2 - μn) =
      1 - ε * μn * x + ε ^ 2 / 2 * (vn + μn ^ 2 - μn) * x ^ 2
    ring
  simp_rw [hinner]
  have ho1 : Integrable (fun x : ℝ ↦ (1 : ℝ) - (ε * μn) * x) μX :=
    (integrable_const 1).sub (hX1.const_mul (ε * μn))
  have ho2 : Integrable (fun x : ℝ ↦ (ε ^ 2 / 2 * (vn + μn ^ 2 - μn)) * x ^ 2) μX :=
    hX2.const_mul (ε ^ 2 / 2 * (vn + μn ^ 2 - μn))
  rw [integral_add ho1 ho2, integral_sub (integrable_const 1) (hX1.const_mul (ε * μn)),
    integral_const, integral_const_mul, integral_const_mul]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  rw [hXsq_int]
  change 1 - ε * μn * μx + ε ^ 2 / 2 * (vn + μn ^ 2 - μn) * (vx + μx ^ 2) =
    1 - ε * μx * μn + ε ^ 2 / 2 * (vn + μn ^ 2 - μn) * (vx + μx ^ 2)
  ring

private theorem one_sub_pow_sub_linear_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    0 ≤ (1 - t) ^ n - (1 - (n : ℝ) * t) ∧
      (1 - t) ^ n - (1 - (n : ℝ) * t) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec :
        (1 - t) ^ (n + 1) - (1 - ((n + 1 : ℕ) : ℝ) * t) =
          (1 - t) * ((1 - t) ^ n - (1 - (n : ℝ) * t)) + (n : ℝ) * t ^ 2 := by
      push_cast
      ring
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    refine ⟨?_, ?_⟩
    · rw [hrec]
      exact add_nonneg (mul_nonneg h1t ih.1) (mul_nonneg hn0 ht2)
    · have hmul :
          (1 - t) * ((1 - t) ^ n - (1 - (n : ℝ) * t)) ≤
            1 * ((n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2) :=
        mul_le_mul (sub_le_self 1 ht0) ih.2 ih.1 zero_le_one
      have hid :
          1 * ((n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2) + (n : ℝ) * t ^ 2 =
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * t ^ 2 := by
        push_cast
        ring
      rw [hrec]
      linarith

private theorem abs_one_sub_pow_sub_quad_le_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    |(1 - t) ^ n - (1 - (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2)| ≤
      (n : ℝ) ^ 2 / 2 * t ^ 2 := by
  obtain ⟨hlo, hhi⟩ := one_sub_pow_sub_linear_bounds ht0 ht1 n
  have hn_le : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hquad_le : (n : ℝ) * ((n : ℝ) - 1) / 2 * t ^ 2 ≤ (n : ℝ) ^ 2 / 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_right hn_le (sq_nonneg t)
  rw [abs_le]
  constructor <;> linarith

private theorem integrable_natCast_of_sq {μN : Measure ℕ}
    (hN0 : μN {0} = 0) (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) μN := by
  refine Integrable.mono' hN2 Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_of_singleton_zero hN0] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
  nlinarith

private theorem abs_integral_survival_sub_poly_le_of_bound {μX : Measure ℝ}
    [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {μN : Measure ℕ} [IsProbabilityMeasure μN]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) μN)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {M : ℕ → ℝ} (hM_int : Integrable M μN)
    (hM_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      |(1 - ε * x) ^ n -
        (1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2)| ≤ M n) :
    |∫ x, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ∂μX -
        (1 - ε * (∫ x, x ∂μX) * (∫ n : ℕ, (n : ℝ) ∂μN) +
          ε ^ 2 / 2 * (variance (Nat.cast : ℕ → ℝ) μN + (∫ n : ℕ, (n : ℝ) ∂μN) ^ 2 -
            ∫ n : ℕ, (n : ℝ) ∂μN) * (variance id μX + (∫ x, x ∂μX) ^ 2))| ≤
      ∫ n : ℕ, M n ∂μN := by
  rw [← integral_poly_expansion_eq hX hN1 hN2 ε]
  let p : ℝ → ℕ → ℝ := fun x n ↦
    1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2
  have hp_int_n : ∀ x : ℝ, Integrable (p x) μN := by
    intro x
    have hrew : p x = fun n : ℕ ↦ (1 : ℝ) - (ε * x) * (n : ℝ) +
        ((ε * x) ^ 2 / 2) * ((n : ℝ) ^ 2 - (n : ℝ)) := by
      ext n
      simp only [p]
      ring
    rw [hrew]
    exact ((integrable_const 1).sub (hN1.const_mul (ε * x))).add
      ((hN2.sub hN1).const_mul ((ε * x) ^ 2 / 2))
  have hX_map : ∀ᵐ x ∂μX, ε * x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hX] with x hx
    exact ⟨mul_nonneg hε0 hx.1, by nlinarith [hx.1, hx.2]⟩
  have hf_int_n : ∀ᵐ x ∂μX, Integrable (fun n : ℕ ↦ (1 - ε * x) ^ n) μN :=
    hX_map.mono fun x hx ↦ integrable_inner_survival_nat hx μN
  have hp_meas : StronglyMeasurable (fun x : ℝ ↦ ∫ n : ℕ, p x n ∂μN) := by
    have hcont : Continuous (Function.uncurry p) := by
      refine continuous_prod_of_discrete_right.mpr fun n ↦ ?_
      simp only [p]
      fun_prop
    exact hcont.measurable.stronglyMeasurable.integral_prod_right
  have hp_int_x : Integrable (fun x : ℝ ↦ ∫ n : ℕ, p x n ∂μN) μX := by
    have hbound : ∀ x : ℝ, |∫ n : ℕ, p x n ∂μN| ≤
        (1 + |ε| * ∫ n : ℕ, (n : ℝ) ∂μN + ε ^ 2 / 2 * ∫ n : ℕ, (n : ℝ) ^ 2 ∂μN) *
          (1 + |x| + x ^ 2) := by
      intro x
      refine (abs_integral_le_integral_abs).trans ?_
      have hpt : ∀ n : ℕ, |p x n| ≤
          (1 + |ε| * (n : ℝ) + ε ^ 2 / 2 * (n : ℝ) ^ 2) * (1 + |x| + x ^ 2) := by
        intro n
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hsub : |(n : ℝ) * ((n : ℝ) - 1)| ≤ (n : ℝ) ^ 2 := by
          cases n with
          | zero => simp
          | succ k =>
            have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have heq : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) =
                ((k : ℝ) + 1) * (k : ℝ) := by push_cast; ring
            rw [heq, abs_of_nonneg (by positivity)]
            nlinarith
        have h1 : |1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2| ≤
            1 + |ε| * (n : ℝ) * |x| + (n : ℝ) ^ 2 / 2 * (ε ^ 2 * x ^ 2) := by
          refine (abs_add_le _ _).trans ?_
          have hsub1 : |1 - (n : ℝ) * (ε * x)| ≤ 1 + |ε| * (n : ℝ) * |x| := by
            refine (abs_sub_le 1 0 ((n : ℝ) * (ε * x))).trans ?_
            rw [sub_zero, zero_sub, abs_neg, abs_one, abs_mul, abs_mul, abs_of_nonneg hn0]
            linarith
          refine add_le_add hsub1 ?_
          rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow,
            abs_of_nonneg (mul_nonneg (sq_nonneg ε) (sq_nonneg x))]
          gcongr
        refine h1.trans ?_
        have hεx1 : |ε| * (n : ℝ) * |x| ≤ |ε| * (n : ℝ) * (1 + |x| + x ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [sq_nonneg x]) (mul_nonneg (abs_nonneg ε) hn0)
        have hεx2 : (n : ℝ) ^ 2 / 2 * (ε ^ 2 * x ^ 2) ≤
            ε ^ 2 / 2 * (n : ℝ) ^ 2 * (1 + |x| + x ^ 2) := by
          rw [show (n : ℝ) ^ 2 / 2 * (ε ^ 2 * x ^ 2) = ε ^ 2 / 2 * (n : ℝ) ^ 2 * x ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x])
            (mul_nonneg (by positivity) (sq_nonneg (n : ℝ)))
        linarith [abs_nonneg x, sq_nonneg x]
      have hint1 : Integrable (fun n : ℕ ↦ (1 : ℝ) + |ε| * (n : ℝ)) μN :=
        (integrable_const 1).add (hN1.const_mul |ε|)
      have hint2 : Integrable (fun n : ℕ ↦ ε ^ 2 / 2 * (n : ℝ) ^ 2) μN :=
        hN2.const_mul (ε ^ 2 / 2)
      have hint_dom : Integrable (fun n : ℕ ↦
          (1 + |ε| * (n : ℝ) + ε ^ 2 / 2 * (n : ℝ) ^ 2) * (1 + |x| + x ^ 2)) μN :=
        (hint1.add hint2).mul_const _
      refine (integral_mono (hp_int_n x).abs hint_dom hpt).trans_eq ?_
      rw [integral_mul_const, integral_add hint1 hint2,
        integral_add (integrable_const 1) (hN1.const_mul |ε|),
        integral_const, integral_const_mul, integral_const_mul]
      simp [measureReal_def, measure_univ]
    have hint_x_dom : Integrable (fun x : ℝ ↦
        (1 + |ε| * ∫ n : ℕ, (n : ℝ) ∂μN + ε ^ 2 / 2 * ∫ n : ℕ, (n : ℝ) ^ 2 ∂μN) *
          (1 + |x| + x ^ 2)) μX :=
      (((integrable_const 1).add (integrable_id_of_Icc hX).abs).add
        (integrable_sq_of_Icc hX)).const_mul _
    refine Integrable.mono' hint_x_dom hp_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hbound x
  have hf_int_x : Integrable (fun x : ℝ ↦ ∫ n : ℕ, (1 - ε * x) ^ n ∂μN) μX := by
    have hsm : StronglyMeasurable (fun x : ℝ ↦ ∫ n : ℕ, (1 - ε * x) ^ n ∂μN) :=
      (stronglyMeasurable_inner_survival μN).comp_measurable (measurable_const.mul measurable_id)
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 ?_
    filter_upwards [hX_map] with x hx
    have hnonneg : 0 ≤ ∫ n : ℕ, (1 - ε * x) ^ n ∂μN :=
      integral_nonneg fun n ↦ pow_nonneg (sub_nonneg.mpr hx.2) n
    have hle : ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ≤ 1 := by
      calc
        ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ≤ ∫ _ : ℕ, (1 : ℝ) ∂μN :=
          integral_mono (integrable_inner_survival_nat hx μN) (integrable_const 1)
            fun n ↦ pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
        _ = 1 := by simp
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have hinner_bound : ∀ᵐ x ∂μX,
      |∫ n : ℕ, (1 - ε * x) ^ n ∂μN - ∫ n : ℕ, p x n ∂μN| ≤ ∫ n : ℕ, M n ∂μN := by
    filter_upwards [hX, hf_int_n] with x hx hfn
    rw [← integral_sub hfn (hp_int_n x)]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono (hfn.sub (hp_int_n x)).abs hM_int (hM_pt x hx))
  rw [← integral_sub hf_int_x hp_int_x]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    ∫ x, |∫ n : ℕ, (1 - ε * x) ^ n ∂μN - ∫ n : ℕ, p x n ∂μN| ∂μX
      ≤ ∫ _ : ℝ, ∫ n : ℕ, M n ∂μN ∂μX :=
        integral_mono_ae (hf_int_x.sub hp_int_x).abs (integrable_const _) hinner_bound
    _ = ∫ n : ℕ, M n ∂μN := by simp

private theorem abs_expectedInfectionProb_sub_smallInfectivityApprox_le
    {μX : Measure ℝ} [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    {μN : Measure ℕ} [IsProbabilityMeasure μN]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) μN)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεK : ε * (|(∫ x, x ∂μX) * (∫ n : ℕ, (n : ℝ) ∂μN)| +
      |(∫ x, x ∂μX) ^ 2 / 2 * (variance (Nat.cast : ℕ → ℝ) μN - ∫ n : ℕ, (n : ℝ) ∂μN) +
        variance id μX / 2 * ((∫ n : ℕ, (n : ℝ) ∂μN) ^ 2 - (∫ n : ℕ, (n : ℝ) ∂μN) +
          variance (Nat.cast : ℕ → ℝ) μN)| + 1) ≤ 1)
    {M : ℕ → ℝ} (hM_int : Integrable M μN)
    (hM_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ,
      |(1 - ε * x) ^ n -
        (1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2)| ≤ M n) :
    let μx := ∫ x, x ∂μX
    let vx := variance id μX
    let μn := ∫ n : ℕ, (n : ℝ) ∂μN
    let vn := variance (Nat.cast : ℕ → ℝ) μN
    let C := μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)
    let K := |μx * μn| + |C|
    |expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN -
        smallInfectivityApprox (ε * μx) (ε ^ 2 * vx) μn vn| ≤
      (K ^ 3 + |μx * μn * C| + C ^ 2 / 2) * ε ^ 3 + ∫ n : ℕ, M n ∂μN := by
  intro μx vx μn vn C K
  have hεK' : ε * (K + 1) ≤ 1 := hεK
  let u : ℝ → ℝ := fun t ↦
    -(t * μx) * μn + (t * μx) ^ 2 / 2 * (vn - μn) + (t ^ 2 * vx) / 2 * (μn ^ 2 - μn + vn)
  have hu_abs : |u ε| ≤ K * ε := by
    have hu_eq : u ε = -ε * (μx * μn) + ε ^ 2 * C := by simp only [u, C]; ring
    rw [hu_eq]
    calc
      |-ε * (μx * μn) + ε ^ 2 * C| ≤ |-ε * (μx * μn)| + |ε ^ 2 * C| := abs_add_le _ _
      _ = ε * |μx * μn| + ε ^ 2 * |C| := by
        rw [abs_mul (-ε), abs_neg, abs_of_pos hε0, abs_mul (ε ^ 2), abs_of_nonneg (sq_nonneg ε)]
      _ ≤ ε * |μx * μn| + ε * |C| := by
        have hε2 : ε ^ 2 ≤ ε := by nlinarith
        gcongr
      _ = K * ε := by simp only [K]; ring
  have hu1 : |u ε| ≤ 1 := hu_abs.trans (by nlinarith [le_add_of_nonneg_right (a := K) zero_le_one])
  have hexp_err : |Real.exp (u ε) - (1 + u ε + (u ε) ^ 2 / 2)| ≤ K ^ 3 * ε ^ 3 := by
    have hb := Real.exp_bound hu1 (by norm_num : 0 < 3)
    have hsum : ∑ m ∈ Finset.range 3, (u ε) ^ m / m.factorial = 1 + u ε + (u ε) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    have hconst : ((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ)) ≤ 1 := by norm_num
    rw [hsum] at hb
    calc
      |Real.exp (u ε) - (1 + u ε + (u ε) ^ 2 / 2)|
        ≤ |u ε| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) := hb
      _ ≤ |u ε| ^ 3 * 1 := mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg _) 3)
      _ = |u ε| ^ 3 := mul_one _
      _ ≤ (K * ε) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 3
      _ = K ^ 3 * ε ^ 3 := by ring
  let w : ℝ → ℝ := fun t ↦
    -t * μx * μn + t ^ 2 / 2 * (vn + μn ^ 2 - μn) * (vx + μx ^ 2)
  have hpoly_err : |(1 + u ε + (u ε) ^ 2 / 2) - (1 + w ε)| ≤
      (|μx * μn * C| + C ^ 2 / 2) * ε ^ 3 := by
    have hid : (1 + u ε + (u ε) ^ 2 / 2) - (1 + w ε) =
        -ε ^ 3 * (μx * μn * C) + ε ^ 4 * (C ^ 2 / 2) := by simp only [u, w, C]; ring
    rw [hid]
    calc
      |-ε ^ 3 * (μx * μn * C) + ε ^ 4 * (C ^ 2 / 2)|
        ≤ |-ε ^ 3 * (μx * μn * C)| + |ε ^ 4 * (C ^ 2 / 2)| := abs_add_le _ _
      _ = ε ^ 3 * |μx * μn * C| + ε ^ 4 * (C ^ 2 / 2) := by
        rw [abs_mul (-ε ^ 3) (μx * μn * C), abs_neg, abs_of_pos (pow_pos hε0 3),
          abs_mul (ε ^ 4) (C ^ 2 / 2), abs_of_nonneg (pow_nonneg hε0.le 4),
          abs_of_nonneg (div_nonneg (sq_nonneg C) zero_le_two)]
      _ ≤ ε ^ 3 * |μx * μn * C| + ε ^ 3 * (C ^ 2 / 2) := by
        have hε4 : ε ^ 4 ≤ ε ^ 3 := by
          calc
            ε ^ 4 = ε ^ 3 * ε := by ring
            _ ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left hε1 (pow_nonneg hε0.le 3)
            _ = ε ^ 3 := mul_one _
        gcongr
      _ = (|μx * μn * C| + C ^ 2 / 2) * ε ^ 3 := by ring
  have hint_err : |∫ x, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ∂μX - (1 + w ε)| ≤ ∫ n : ℕ, M n ∂μN := by
    have hw : 1 + w ε =
        1 - ε * μx * μn + ε ^ 2 / 2 * (vn + μn ^ 2 - μn) * (vx + μx ^ 2) := by
      simp only [w]; ring
    rw [hw]
    exact abs_integral_survival_sub_poly_le_of_bound hX hN1 hN2 hε0.le hε1 hM_int hM_pt
  have hdiff_eq :
      expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN -
          smallInfectivityApprox (ε * μx) (ε ^ 2 * vx) μn vn =
        (Real.exp (u ε) - (1 + u ε + (u ε) ^ 2 / 2)) +
          ((1 + u ε + (u ε) ^ 2 / 2) - (1 + w ε)) -
          (∫ x, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ∂μX - (1 + w ε)) := by
    rw [expectedInfectionProb_def, integral_map_mul_survival, smallInfectivityApprox_def]
    simp only [u]; ring
  rw [hdiff_eq]
  calc
    |(Real.exp (u ε) - (1 + u ε + (u ε) ^ 2 / 2)) +
        ((1 + u ε + (u ε) ^ 2 / 2) - (1 + w ε)) -
        (∫ x, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ∂μX - (1 + w ε))|
      ≤ (|Real.exp (u ε) - (1 + u ε + (u ε) ^ 2 / 2)| +
          |(1 + u ε + (u ε) ^ 2 / 2) - (1 + w ε)|) +
          |∫ x, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN ∂μX - (1 + w ε)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (K ^ 3 * ε ^ 3 + (|μx * μn * C| + C ^ 2 / 2) * ε ^ 3) + ∫ n : ℕ, M n ∂μN := by linarith
    _ = (K ^ 3 + |μx * μn * C| + C ^ 2 / 2) * ε ^ 3 + ∫ n : ℕ, M n ∂μN := by ring

/-- Rigorous `O(ε ^ 3)` asymptotic error bound for `smallInfectivityApprox` in the
small-infectivity limit `ε → 0⁺` under finite third dose moment. -/
theorem expectedInfectionProb_sub_smallInfectivityApprox_isBigO
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] (hN0 : μN {0} = 0)
    (hN3 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 3) μN) :
    (fun ε : ℝ ↦
      expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN -
        smallInfectivityApprox (ε * ∫ x, x ∂μX) (ε ^ 2 * variance id μX)
          (∫ n : ℕ, (n : ℝ) ∂μN) (variance (Nat.cast : ℕ → ℝ) μN))
      =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  set μx : ℝ := ∫ x, x ∂μX
  set vx : ℝ := variance id μX
  set μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  set vn : ℝ := variance (Nat.cast : ℕ → ℝ) μN
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) μN := integrable_natCast_of_cube hN0 hN3
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN := integrable_natCast_sq_of_cube hN0 hN3
  let C : ℝ := μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)
  let K : ℝ := |μx * μn| + |C|
  let M3 : ℝ := ∫ n : ℕ, (n : ℝ) ^ 3 ∂μN
  let B : ℝ := K ^ 3 + |μx * μn * C| + C ^ 2 / 2 + M3 / 6
  let δ : ℝ := min 1 (1 / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (one_div_pos.mpr (by positivity))
  rw [Asymptotics.isBigO_iff]
  refine ⟨B, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hεK : ε * (K + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < K + 1)).mp (hε.2.le.trans (min_le_right _ _))
  have hb := abs_expectedInfectionProb_sub_smallInfectivityApprox_le hX hN1 hN2 hε0 hε1 hεK
    (M := fun n : ℕ ↦ ε ^ 3 / 6 * (n : ℝ) ^ 3) (hN3.const_mul (ε ^ 3 / 6))
    (fun x hx n ↦ by
      have hex0 : 0 ≤ ε * x := mul_nonneg hε0.le hx.1
      have hex1 : ε * x ≤ 1 := by nlinarith [hx.1, hx.2]
      refine (abs_one_sub_pow_sub_quad_le hex0 hex1 n).trans ?_
      have hex3 : (ε * x) ^ 3 ≤ ε ^ 3 := by
        rw [mul_pow]
        exact mul_le_of_le_one_right (pow_nonneg hε0.le 3) (pow_le_one₀ hx.1 hx.2)
      calc
        (n : ℝ) ^ 3 / 6 * (ε * x) ^ 3 ≤ (n : ℝ) ^ 3 / 6 * ε ^ 3 :=
          mul_le_mul_of_nonneg_left hex3 (by positivity)
        _ = ε ^ 3 / 6 * (n : ℝ) ^ 3 := by ring)
  dsimp only at hb
  rw [integral_const_mul] at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hε0.le 3)]
  refine hb.trans_eq ?_
  simp only [B, M3, K, C]
  ring

/-- Asymptotic `o(ε ^ 2)` error bound for `smallInfectivityApprox` in the small-infectivity limit
`ε → 0⁺` requiring only finite dose variance (`Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN`). -/
theorem expectedInfectionProb_sub_smallInfectivityApprox_isLittleO
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] (hN0 : μN {0} = 0)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN) :
    (fun ε : ℝ ↦
      expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN -
        smallInfectivityApprox (ε * ∫ x, x ∂μX) (ε ^ 2 * variance id μX)
          (∫ n : ℕ, (n : ℝ) ∂μN) (variance (Nat.cast : ℕ → ℝ) μN))
      =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  set μx : ℝ := ∫ x, x ∂μX
  set vx : ℝ := variance id μX
  set μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  set vn : ℝ := variance (Nat.cast : ℕ → ℝ) μN
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) μN := integrable_natCast_of_sq hN0 hN2
  let C : ℝ := μx ^ 2 / 2 * (vn - μn) + vx / 2 * (μn ^ 2 - μn + vn)
  let K : ℝ := |μx * μn| + |C|
  let B₀ : ℝ := K ^ 3 + |μx * μn * C| + C ^ 2 / 2
  let g : ℝ → ℕ → ℝ := fun ε n ↦ min ((n : ℝ) ^ 2 / 2) ((n : ℝ) ^ 3 / 6 * |ε|)
  have hg_tendsto : Tendsto (fun ε : ℝ ↦ ∫ n : ℕ, g ε n ∂μN) (𝓝[>] 0) (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := μN) (l := 𝓝[>] (0 : ℝ)) (F := g) (f := fun _ ↦ (0 : ℝ))
      (bound := fun n : ℕ ↦ (n : ℝ) ^ 2 / 2)
      (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun n ↦ by
        have hnn : 0 ≤ g ε n := le_min (by positivity) (by positivity)
        rw [Real.norm_of_nonneg hnn]
        exact min_le_left _ _)
      (hN2.div_const 2)
      (Eventually.of_forall fun n ↦ by
        have h0 : Tendsto (fun ε : ℝ ↦ (n : ℝ) ^ 3 / 6 * |ε|) (𝓝[>] 0) (𝓝 0) := by
          have habs : Tendsto (fun ε : ℝ ↦ |ε|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          simpa using habs.const_mul ((n : ℝ) ^ 3 / 6)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun ε ↦ le_min (by positivity) (by positivity))
          (fun ε ↦ min_le_right _ _))
    simpa using hdom
  have hE_tendsto : Tendsto (fun ε : ℝ ↦ B₀ * ε + ∫ n : ℕ, g ε n ∂μN) (𝓝[>] 0) (𝓝 0) := by
    have hB : Tendsto (fun ε : ℝ ↦ B₀ * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul B₀
    simpa using hB.add hg_tendsto
  let δ : ℝ := min 1 (1 / (K + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (one_div_pos.mpr (by positivity))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Ioo_mem_nhdsGT hδ, hE_tendsto.eventually (gt_mem_nhds hc)] with ε hε hEc
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hεK : ε * (K + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < K + 1)).mp (hε.2.le.trans (min_le_right _ _))
  have hgε_int : Integrable (g ε) μN := by
    refine Integrable.mono' (hN2.div_const 2) Measurable.of_discrete.aestronglyMeasurable ?_
    filter_upwards with n
    have hnn : 0 ≤ g ε n := le_min (by positivity) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    exact min_le_left _ _
  have hb := abs_expectedInfectionProb_sub_smallInfectivityApprox_le hX hN1 hN2 hε0 hε1 hεK
    (M := fun n : ℕ ↦ ε ^ 2 * g ε n) (hgε_int.const_mul (ε ^ 2))
    (fun x hx n ↦ by
      have hex0 : 0 ≤ ε * x := mul_nonneg hε0.le hx.1
      have hex1 : ε * x ≤ 1 := by nlinarith [hx.1, hx.2]
      have hb2 : |(1 - ε * x) ^ n -
          (1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2)| ≤
          ε ^ 2 * ((n : ℝ) ^ 2 / 2) := by
        refine (abs_one_sub_pow_sub_quad_le_sq hex0 hex1 n).trans ?_
        have hex2 : (ε * x) ^ 2 ≤ ε ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg ε) (pow_le_one₀ hx.1 hx.2)
        calc
          (n : ℝ) ^ 2 / 2 * (ε * x) ^ 2 ≤ (n : ℝ) ^ 2 / 2 * ε ^ 2 :=
            mul_le_mul_of_nonneg_left hex2 (by positivity)
          _ = ε ^ 2 * ((n : ℝ) ^ 2 / 2) := by ring
      have hb3 : |(1 - ε * x) ^ n -
          (1 - (n : ℝ) * (ε * x) + (n : ℝ) * ((n : ℝ) - 1) / 2 * (ε * x) ^ 2)| ≤
          ε ^ 2 * ((n : ℝ) ^ 3 / 6 * |ε|) := by
        refine (abs_one_sub_pow_sub_quad_le hex0 hex1 n).trans ?_
        have hex3 : (ε * x) ^ 3 ≤ ε ^ 3 := by
          rw [mul_pow]
          exact mul_le_of_le_one_right (pow_nonneg hε0.le 3) (pow_le_one₀ hx.1 hx.2)
        calc
          (n : ℝ) ^ 3 / 6 * (ε * x) ^ 3 ≤ (n : ℝ) ^ 3 / 6 * ε ^ 3 :=
            mul_le_mul_of_nonneg_left hex3 (by positivity)
          _ = ε ^ 2 * ((n : ℝ) ^ 3 / 6 * |ε|) := by rw [abs_of_pos hε0]; ring
      dsimp only [g]
      rw [mul_min_of_nonneg _ _ (sq_nonneg ε)]
      exact le_min hb2 hb3)
  dsimp only at hb
  rw [integral_const_mul] at hb
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε)]
  have htot :
      |expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN -
          smallInfectivityApprox (ε * μx) (ε ^ 2 * vx) μn vn| ≤
        (B₀ * ε + ∫ n : ℕ, g ε n ∂μN) * ε ^ 2 := by
    refine hb.trans_eq ?_
    simp only [B₀, K, C]
    ring
  exact htot.trans (mul_le_mul_of_nonneg_right hEc.le (sq_nonneg ε))

private theorem eventually_lt_of_sub_one_sub_exp_isLittleO {P₁ P₂ : ℝ → ℝ} {a b₁ b₂ : ℝ}
    (h₁ : (fun ε : ℝ ↦ P₁ ε - (1 - Real.exp (-ε * a + ε ^ 2 * b₁))) =o[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 2))
    (h₂ : (fun ε : ℝ ↦ P₂ ε - (1 - Real.exp (-ε * a + ε ^ 2 * b₂))) =o[𝓝[>] (0 : ℝ)]
      (fun ε ↦ ε ^ 2))
    (hb : b₁ < b₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P₂ ε < P₁ ε := by
  let c₀ : ℝ := Real.exp (-|a| - |b₁|) * (b₂ - b₁)
  have hc₀ : 0 < c₀ := mul_pos (Real.exp_pos _) (sub_pos.mpr hb)
  have hsub := (h₁.sub h₂).bound (half_pos hc₀)
  filter_upwards [hsub, Ioo_mem_nhdsGT zero_lt_one] with ε hbound hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.le
  have hexp_lb : Real.exp (-|a| - |b₁|) ≤ Real.exp (-ε * a + ε ^ 2 * b₁) := by
    refine Real.exp_le_exp.mpr ?_
    have ha : -|a| ≤ -ε * a := by
      have h1 : ε * a ≤ |ε * a| := le_abs_self _
      have h2 : |ε * a| ≤ |a| := by
        rw [abs_mul, abs_of_pos hε0]
        exact mul_le_of_le_one_left (abs_nonneg a) hε1
      linarith
    have hb1 : -|b₁| ≤ ε ^ 2 * b₁ := by
      have h1 : -(ε ^ 2 * b₁) ≤ |-(ε ^ 2 * b₁)| := le_abs_self _
      have h2 : |-(ε ^ 2 * b₁)| ≤ |b₁| := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_left (abs_nonneg b₁) hε2
      linarith
    linarith
  have hexp_diff :
      c₀ * ε ^ 2 ≤ (1 - Real.exp (-ε * a + ε ^ 2 * b₁)) -
        (1 - Real.exp (-ε * a + ε ^ 2 * b₂)) := by
    have hfactor :
        (1 - Real.exp (-ε * a + ε ^ 2 * b₁)) - (1 - Real.exp (-ε * a + ε ^ 2 * b₂)) =
          Real.exp (-ε * a + ε ^ 2 * b₁) * (Real.exp (ε ^ 2 * (b₂ - b₁)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have hadd : -ε * a + ε ^ 2 * b₁ + ε ^ 2 * (b₂ - b₁) = -ε * a + ε ^ 2 * b₂ := by ring
      rw [hadd]
      ring
    have hlin : ε ^ 2 * (b₂ - b₁) ≤ Real.exp (ε ^ 2 * (b₂ - b₁)) - 1 := by
      linarith [Real.add_one_le_exp (ε ^ 2 * (b₂ - b₁))]
    rw [hfactor]
    calc
      c₀ * ε ^ 2 = Real.exp (-|a| - |b₁|) * (ε ^ 2 * (b₂ - b₁)) := by
        simp only [c₀]
        ring
      _ ≤ Real.exp (-ε * a + ε ^ 2 * b₁) * (Real.exp (ε ^ 2 * (b₂ - b₁)) - 1) :=
        mul_le_mul hexp_lb hlin (mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hb.le))
          (Real.exp_pos _).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ε)] at hbound
  have herr_ub :
      |(P₁ ε - (1 - Real.exp (-ε * a + ε ^ 2 * b₁))) -
        (P₂ ε - (1 - Real.exp (-ε * a + ε ^ 2 * b₂)))| < c₀ * ε ^ 2 := by
    have h3 : (c₀ / 2) * ε ^ 2 < c₀ * ε ^ 2 :=
      mul_lt_mul_of_pos_right (half_lt_self hc₀) (sq_pos_of_pos hε0)
    linarith
  have herr_neg :
      -(c₀ * ε ^ 2) <
        (P₁ ε - (1 - Real.exp (-ε * a + ε ^ 2 * b₁))) -
          (P₂ ε - (1 - Real.exp (-ε * a + ε ^ 2 * b₂))) :=
    (abs_lt.mp herr_ub).1
  linarith

/-- In the small-infectivity limit `ε → 0⁺`, larger between-host variance in infectivity strictly
decreases the expected probability of infection when the mean infectivity is held fixed, the dose
distribution on `ℕ \ {0}` has finite variance, and `μ_n ^ 2 - μ_n + v_n > 0`. -/
theorem expectedInfectionProb_lt_of_varInfectivity_lt_eventually
    (μX₁ μX₂ : Measure ℝ) [IsProbabilityMeasure μX₁] [IsProbabilityMeasure μX₂]
    (hX₁ : ∀ᵐ x ∂μX₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hX₂ : ∀ᵐ x ∂μX₂, x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂μX₁ = ∫ x, x ∂μX₂)
    (hvar : variance id μX₁ < variance id μX₂)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] (hN0 : μN {0} = 0)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN)
    (hpos : 0 < (∫ n : ℕ, (n : ℝ) ∂μN) ^ 2 - (∫ n : ℕ, (n : ℝ) ∂μN) +
      variance (Nat.cast : ℕ → ℝ) μN) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      expectedInfectionProb (μX₂.map (fun x ↦ ε * x)) μN <
        expectedInfectionProb (μX₁.map (fun x ↦ ε * x)) μN := by
  let μx : ℝ := ∫ x, x ∂μX₁
  let vx₁ : ℝ := variance id μX₁
  let vx₂ : ℝ := variance id μX₂
  let μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  let vn : ℝ := variance (Nat.cast : ℕ → ℝ) μN
  have ho₁ := expectedInfectionProb_sub_smallInfectivityApprox_isLittleO μX₁ hX₁ μN hN0 hN2
  have ho₂ := expectedInfectionProb_sub_smallInfectivityApprox_isLittleO μX₂ hX₂ μN hN0 hN2
  rw [← hmean] at ho₂
  let a : ℝ := μx * μn
  let b₁ : ℝ := μx ^ 2 / 2 * (vn - μn) + vx₁ / 2 * (μn ^ 2 - μn + vn)
  let b₂ : ℝ := μx ^ 2 / 2 * (vn - μn) + vx₂ / 2 * (μn ^ 2 - μn + vn)
  have hexp₁ : ∀ ε : ℝ,
      smallInfectivityApprox (ε * μx) (ε ^ 2 * vx₁) μn vn =
        1 - Real.exp (-ε * a + ε ^ 2 * b₁) := by
    intro ε
    simp only [smallInfectivityApprox_def, a, b₁]
    ring_nf
  have hexp₂ : ∀ ε : ℝ,
      smallInfectivityApprox (ε * μx) (ε ^ 2 * vx₂) μn vn =
        1 - Real.exp (-ε * a + ε ^ 2 * b₂) := by
    intro ε
    simp only [smallInfectivityApprox_def, a, b₂]
    ring_nf
  dsimp only [μx, vx₁, vx₂, μn, vn] at hexp₁ hexp₂
  simp_rw [hexp₁] at ho₁
  simp_rw [hexp₂] at ho₂
  have hb : b₁ < b₂ := by
    have hdiff : b₂ - b₁ = (vx₂ - vx₁) / 2 * (μn ^ 2 - μn + vn) := by
      simp only [b₁, b₂]
      ring
    have h1 : 0 < (vx₂ - vx₁) / 2 := by linarith
    linarith [mul_pos h1 hpos]
  exact eventually_lt_of_sub_one_sub_exp_isLittleO ho₁ ho₂ hb

/-- Unconditional weak antitonicity in infectivity variance in the small-infectivity limit `ε → 0⁺`
under finite dose variance on `ℕ \ {0}` (covering the single-microbe boundary `μN = δ_1` where
`μ_n ^ 2 - μ_n + v_n = 0` and equality holds identically). -/
theorem expectedInfectionProb_le_of_varInfectivity_lt_eventually
    (μX₁ μX₂ : Measure ℝ) [IsProbabilityMeasure μX₁] [IsProbabilityMeasure μX₂]
    (hX₁ : ∀ᵐ x ∂μX₁, x ∈ Set.Icc (0 : ℝ) 1)
    (hX₂ : ∀ᵐ x ∂μX₂, x ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∫ x, x ∂μX₁ = ∫ x, x ∂μX₂)
    (hvar : variance id μX₁ < variance id μX₂)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] (hN0 : μN {0} = 0)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      expectedInfectionProb (μX₂.map (fun x ↦ ε * x)) μN ≤
        expectedInfectionProb (μX₁.map (fun x ↦ ε * x)) μN := by
  set μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  set vn : ℝ := variance (Nat.cast : ℕ → ℝ) μN
  rcases lt_or_ge 0 (μn ^ 2 - μn + vn) with hpos | hnonpos
  · exact (expectedInfectionProb_lt_of_varInfectivity_lt_eventually μX₁ μX₂ hX₁ hX₂ hmean hvar
      μN hN0 hN2 hpos).mono fun _ h ↦ h.le
  · have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) μN := integrable_natCast_of_sq hN0 hN2
    have hNmem : MemLp (Nat.cast : ℕ → ℝ) 2 μN :=
      (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hN2
    have hNsq_int : ∫ n : ℕ, (n : ℝ) ^ 2 ∂μN = vn + μn ^ 2 := by
      have hv := variance_eq_sub hNmem
      simp only [Pi.pow_apply] at hv
      linarith
    have hint_diff : ∫ n : ℕ, ((n : ℝ) ^ 2 - (n : ℝ)) ∂μN = μn ^ 2 - μn + vn := by
      rw [integral_sub hN2 hN1, hNsq_int]
      dsimp only [μn]
      ring
    have hae_nn : 0 ≤ᵐ[μN] fun n : ℕ ↦ (n : ℝ) ^ 2 - (n : ℝ) := by
      filter_upwards [ae_ne_zero_of_singleton_zero hN0] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
      dsimp only [Pi.zero_apply]
      nlinarith
    have hint_nonneg : 0 ≤ ∫ n : ℕ, ((n : ℝ) ^ 2 - (n : ℝ)) ∂μN := integral_nonneg_of_ae hae_nn
    have hint_zero : ∫ n : ℕ, ((n : ℝ) ^ 2 - (n : ℝ)) ∂μN = 0 := by linarith
    have hae_zero : (fun n : ℕ ↦ (n : ℝ) ^ 2 - (n : ℝ)) =ᵐ[μN] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn (hN2.sub hN1)).mp hint_zero
    have hae_one : ∀ᵐ n : ℕ ∂μN, n = 1 := by
      filter_upwards [ae_ne_zero_of_singleton_zero hN0, hae_zero] with n hn0 hsq0
      dsimp only [Pi.zero_apply] at hsq0
      have hfac : (n : ℝ) * ((n : ℝ) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact False.elim (hn0 (Nat.cast_eq_zero.mp h0))
      · have hn_eq : (n : ℝ) = (1 : ℕ) := by push_cast; linarith
        exact Nat.cast_injective hn_eq
    refine Eventually.of_forall fun ε ↦ ?_
    have heval : ∀ (μX : Measure ℝ) [IsProbabilityMeasure μX]
        (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1),
        expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN = ε * ∫ x, x ∂μX := by
      intro μX _ hX
      rw [expectedInfectionProb_def, integral_map_mul_survival]
      have hinner : ∀ x : ℝ, ∫ n : ℕ, (1 - ε * x) ^ n ∂μN = 1 - ε * x := by
        intro x
        have hcongr : (fun n : ℕ ↦ (1 - ε * x) ^ n) =ᵐ[μN] fun _ : ℕ ↦ 1 - ε * x :=
          hae_one.mono fun n hn ↦ by dsimp only; rw [hn, pow_one]
        rw [integral_congr_ae hcongr, integral_const]
        simp [measureReal_def, measure_univ]
      simp_rw [hinner]
      have hεx_int : Integrable (fun x : ℝ ↦ ε * x) μX := (integrable_id_of_Icc hX).const_mul ε
      rw [integral_sub (integrable_const 1) hεx_int, integral_const, integral_const_mul]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      ring
    rw [heval μX₂ hX₂, heval μX₁ hX₁, hmean]

/-- In the small-infectivity limit `ε → 0⁺`, larger between-host variance in dose strictly
decreases the expected probability of infection when the mean dose is held fixed, both dose
distributions on `ℕ \ {0}` have finite variance, and `0 < μ_x`. -/
theorem expectedInfectionProb_lt_of_varDose_lt_eventually
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (hμx : 0 < ∫ x, x ∂μX)
    (μN₁ μN₂ : Measure ℕ) [IsProbabilityMeasure μN₁] [IsProbabilityMeasure μN₂]
    (hN₁0 : μN₁ {0} = 0) (hN₂0 : μN₂ {0} = 0)
    (hN₁2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN₁)
    (hN₂2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN₂)
    (hmean : ∫ n : ℕ, (n : ℝ) ∂μN₁ = ∫ n : ℕ, (n : ℝ) ∂μN₂)
    (hvar : variance (Nat.cast : ℕ → ℝ) μN₁ < variance (Nat.cast : ℕ → ℝ) μN₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN₂ <
        expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN₁ := by
  let μx : ℝ := ∫ x, x ∂μX
  let vx : ℝ := variance id μX
  let μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN₁
  let vn₁ : ℝ := variance (Nat.cast : ℕ → ℝ) μN₁
  let vn₂ : ℝ := variance (Nat.cast : ℕ → ℝ) μN₂
  have ho₁ := expectedInfectionProb_sub_smallInfectivityApprox_isLittleO μX hX μN₁ hN₁0 hN₁2
  have ho₂ := expectedInfectionProb_sub_smallInfectivityApprox_isLittleO μX hX μN₂ hN₂0 hN₂2
  rw [← hmean] at ho₂
  let a : ℝ := μx * μn
  let b₁ : ℝ := μx ^ 2 / 2 * (vn₁ - μn) + vx / 2 * (μn ^ 2 - μn + vn₁)
  let b₂ : ℝ := μx ^ 2 / 2 * (vn₂ - μn) + vx / 2 * (μn ^ 2 - μn + vn₂)
  have hexp₁ : ∀ ε : ℝ,
      smallInfectivityApprox (ε * μx) (ε ^ 2 * vx) μn vn₁ =
        1 - Real.exp (-ε * a + ε ^ 2 * b₁) := by
    intro ε
    simp only [smallInfectivityApprox_def, a, b₁]
    ring_nf
  have hexp₂ : ∀ ε : ℝ,
      smallInfectivityApprox (ε * μx) (ε ^ 2 * vx) μn vn₂ =
        1 - Real.exp (-ε * a + ε ^ 2 * b₂) := by
    intro ε
    simp only [smallInfectivityApprox_def, a, b₂]
    ring_nf
  dsimp only [μx, vx, μn, vn₁, vn₂] at hexp₁ hexp₂
  simp_rw [hexp₁] at ho₁
  simp_rw [hexp₂] at ho₂
  have hb : b₁ < b₂ := by
    have hdiff : b₂ - b₁ = (μx ^ 2 + vx) / 2 * (vn₂ - vn₁) := by
      simp only [b₁, b₂]
      ring
    have hvx : 0 ≤ vx := variance_nonneg id μX
    have h1 : 0 < (μx ^ 2 + vx) / 2 := by positivity
    linarith [mul_pos h1 (sub_pos.mpr hvar)]
  exact eventually_lt_of_sub_one_sub_exp_isLittleO ho₁ ho₂ hb

/-- Unconditional weak antitonicity in dose variance in the small-infectivity limit `ε → 0⁺` under
finite dose variance on `ℕ \ {0}` (covering the zero-infectivity boundary `μ_x = 0` where equality
holds identically). -/
theorem expectedInfectionProb_le_of_varDose_lt_eventually
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN₁ μN₂ : Measure ℕ) [IsProbabilityMeasure μN₁] [IsProbabilityMeasure μN₂]
    (hN₁0 : μN₁ {0} = 0) (hN₂0 : μN₂ {0} = 0)
    (hN₁2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN₁)
    (hN₂2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN₂)
    (hmean : ∫ n : ℕ, (n : ℝ) ∂μN₁ = ∫ n : ℕ, (n : ℝ) ∂μN₂)
    (hvar : variance (Nat.cast : ℕ → ℝ) μN₁ < variance (Nat.cast : ℕ → ℝ) μN₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN₂ ≤
        expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN₁ := by
  rcases lt_or_ge 0 (∫ x, x ∂μX) with hμx | hnonpos
  · exact (expectedInfectionProb_lt_of_varDose_lt_eventually μX hX hμx μN₁ μN₂ hN₁0 hN₂0
      hN₁2 hN₂2 hmean hvar).mono fun _ h ↦ h.le
  · have hae_nn : 0 ≤ᵐ[μX] fun x : ℝ ↦ x := hX.mono fun _ hx ↦ hx.1
    have hint_nn : 0 ≤ ∫ x, x ∂μX := integral_nonneg_of_ae hae_nn
    have hint_zero : ∫ x, x ∂μX = 0 := by linarith
    have hae_zero : (fun x : ℝ ↦ x) =ᵐ[μX] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hae_nn (integrable_id_of_Icc hX)).mp hint_zero
    refine Eventually.of_forall fun ε ↦ ?_
    have heval : ∀ (μN : Measure ℕ) [IsProbabilityMeasure μN],
        expectedInfectionProb (μX.map (fun x ↦ ε * x)) μN = 0 := by
      intro μN _
      rw [expectedInfectionProb_def, integral_map_mul_survival]
      have hcongr : (fun x : ℝ ↦ ∫ n : ℕ, (1 - ε * x) ^ n ∂μN) =ᵐ[μX] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [hae_zero] with x hx
        dsimp only [Pi.zero_apply] at hx
        simp [hx]
      rw [integral_congr_ae hcongr, integral_const]
      simp [measureReal_def, measure_univ]
    rw [heval μN₂, heval μN₁]

/-- Concrete measure-level intended-domain witness with genuine probability distributions on
`[0, 1]` and `ℕ \ {0}`: for `μX₁ = δ_{1/4}`, `μX₂ = Ber(3/20, 7/20, 1/2)` (both with mean `1/4`,
and variances `0 < 1/100`), and `μN = Ber(1, 3, 1/2)` (supported on `{1, 3}`, mean `2`, variance
`1`), `expectedInfectionProb μX₂ μN = 1289 / 3200 < 53 / 128 = expectedInfectionProb μX₁ μN`,
and all hypotheses of `expectedInfectionProb_lt_of_varInfectivity_lt_eventually` are satisfied. -/
theorem expectedInfectionProb_witness_heterogeneous :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let μX₁ : Measure ℝ := Measure.dirac (1 / 4)
    let μX₂ : Measure ℝ := bernoulliMeasure (3 / 20) (7 / 20) pHalf
    let μN : Measure ℕ := bernoulliMeasure (1 : ℕ) (3 : ℕ) pHalf
    expectedInfectionProb μX₂ μN = 1289 / 3200 ∧
    expectedInfectionProb μX₁ μN = 53 / 128 ∧
    expectedInfectionProb μX₂ μN < expectedInfectionProb μX₁ μN ∧
    expectedInfectionProb μX₁ μN < homogeneousInfectionProb (1 / 4) 2 ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      expectedInfectionProb (μX₂.map (fun x ↦ ε * x)) μN <
        expectedInfectionProb (μX₁.map (fun x ↦ ε * x)) μN := by
  intro pHalf μX₁ μX₂ μN
  have hp : (pHalf : ℝ) = 1 / 2 := rfl
  have hP₁ : expectedInfectionProb μX₁ μN = 53 / 128 := by
    rw [expectedInfectionProb_def, integral_dirac]; simp only [μN]
    rw [integral_bernoulliMeasure]; simp only [smul_eq_mul, hp]; norm_num
  have hP₂ : expectedInfectionProb μX₂ μN = 1289 / 3200 := by
    rw [expectedInfectionProb_def]; simp only [μX₂]; rw [integral_bernoulliMeasure]; simp only [μN]
    rw [integral_bernoulliMeasure, integral_bernoulliMeasure]; simp only [smul_eq_mul, hp]; norm_num
  have hX₁ : ∀ᵐ x ∂μX₁, x ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [μX₁, ae_dirac_eq, eventually_pure]; norm_num
  have hX₂ : ∀ᵐ x ∂μX₂, x ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_iff).mpr (bernoulliMeasure_apply_of_notMem_of_notMem pHalf measurableSet_Icc.compl
      (by norm_num) (by norm_num))
  have hmean : ∫ x, x ∂μX₁ = ∫ x, x ∂μX₂ := by
    simp only [μX₁, μX₂]; rw [integral_dirac, integral_bernoulliMeasure]
    simp only [smul_eq_mul, hp]; norm_num
  have hvar : variance id μX₁ < variance id μX₂ := by
    have hv₁ : variance id μX₁ = 0 := by rw [variance_eq_integral aemeasurable_id]; simp [μX₁]
    have hv₂ : variance id μX₂ = 1 / 100 := by
      rw [variance_eq_integral aemeasurable_id]; simp only [μX₂]; rw [integral_bernoulliMeasure]
      simp only [id_eq, smul_eq_mul, hp]; rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul, hp]; norm_num
    linarith
  have hN0 : μN {0} = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem pHalf (measurableSet_singleton 0)
      (by norm_num) (by norm_num)
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN := integrable_bernoulliMeasure 1 3 pHalf _
  have hpos : 0 < (∫ n : ℕ, (n : ℝ) ∂μN) ^ 2 - (∫ n : ℕ, (n : ℝ) ∂μN) +
      variance (Nat.cast : ℕ → ℝ) μN := by
    have hμn : ∫ n : ℕ, (n : ℝ) ∂μN = 2 := by
      simp only [μN]; rw [integral_bernoulliMeasure]; simp only [smul_eq_mul, hp]; norm_num
    rw [hμn]; linarith [variance_nonneg (Nat.cast : ℕ → ℝ) μN]
  have hev := expectedInfectionProb_lt_of_varInfectivity_lt_eventually
    μX₁ μX₂ hX₁ hX₂ hmean hvar μN hN0 hN2 hpos
  exact ⟨hP₂, hP₁, by rw [hP₂, hP₁]; norm_num,
    by rw [hP₁, homogeneousInfectionProb_def]; norm_num, hev⟩

/-- Continuous intended-domain witness on `[0, 1]`: `μX₁ = Beta(2, 2)` and `μX₂ = Beta(1, 1)` are
atomless continuous probability laws on `[0, 1]` with identical mean `1 / 2` and strictly ordered
variances `1 / 20 < 1 / 12`, satisfying all hypotheses of
`expectedInfectionProb_lt_of_varInfectivity_lt_eventually` for `μN = Ber(1, 3, 1/2)` on
`ℕ \ {0}`. -/
theorem expectedInfectionProb_witness_continuous_beta :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    let μX₁ : Measure ℝ := betaMeasure 2 2
    let μX₂ : Measure ℝ := betaMeasure 1 1
    let μN : Measure ℕ := bernoulliMeasure (1 : ℕ) (3 : ℕ) pHalf
    IsProbabilityMeasure μX₁ ∧ IsProbabilityMeasure μX₂ ∧
    ∫ x, x ∂μX₁ = 1 / 2 ∧ ∫ x, x ∂μX₂ = 1 / 2 ∧
    variance id μX₁ = 1 / 20 ∧ variance id μX₂ = 1 / 12 ∧
    variance id μX₁ < variance id μX₂ ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      expectedInfectionProb (μX₂.map (fun x ↦ ε * x)) μN <
        expectedInfectionProb (μX₁.map (fun x ↦ ε * x)) μN := by
  intro pHalf μX₁ μX₂ μN
  have hp : (pHalf : ℝ) = 1 / 2 := rfl
  let _ : IsProbabilityMeasure μX₁ := isProbabilityMeasureBeta two_pos two_pos
  let _ : IsProbabilityMeasure μX₂ := isProbabilityMeasureBeta one_pos one_pos
  have hX₁ : ∀ᵐ x ∂μX₁, x ∈ Set.Icc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Icc_betaMeasure 2 2
  have hX₂ : ∀ᵐ x ∂μX₂, x ∈ Set.Icc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Icc_betaMeasure 1 1
  have hm₁ : ∫ x, x ∂μX₁ = 1 / 2 := by
    rw [show μX₁ = betaMeasure 2 2 from rfl,
      TauCeti.Probability.integral_id_betaMeasure two_pos two_pos]
    norm_num
  have hm₂ : ∫ x, x ∂μX₂ = 1 / 2 := by
    rw [show μX₂ = betaMeasure 1 1 from rfl,
      TauCeti.Probability.integral_id_betaMeasure one_pos one_pos]
    norm_num
  have hv₁ : variance id μX₁ = 1 / 20 := by
    rw [show μX₁ = betaMeasure 2 2 from rfl,
      TauCeti.Probability.variance_id_betaMeasure two_pos two_pos]
    norm_num
  have hv₂ : variance id μX₂ = 1 / 12 := by
    rw [show μX₂ = betaMeasure 1 1 from rfl,
      TauCeti.Probability.variance_id_betaMeasure one_pos one_pos]
    norm_num
  have hmean : ∫ x, x ∂μX₁ = ∫ x, x ∂μX₂ := by linarith
  have hvar : variance id μX₁ < variance id μX₂ := by linarith
  have hN0 : μN {0} = 0 :=
    bernoulliMeasure_apply_of_notMem_of_notMem pHalf (measurableSet_singleton 0)
      (by norm_num) (by norm_num)
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) μN := integrable_bernoulliMeasure 1 3 pHalf _
  have hpos : 0 < (∫ n : ℕ, (n : ℝ) ∂μN) ^ 2 - (∫ n : ℕ, (n : ℝ) ∂μN) +
      variance (Nat.cast : ℕ → ℝ) μN := by
    have hμn : ∫ n : ℕ, (n : ℝ) ∂μN = 2 := by
      simp only [μN]; rw [integral_bernoulliMeasure]; simp only [smul_eq_mul, hp]; norm_num
    rw [hμn]; linarith [variance_nonneg (Nat.cast : ℕ → ℝ) μN]
  have hev := expectedInfectionProb_lt_of_varInfectivity_lt_eventually
    μX₁ μX₂ hX₁ hX₂ hmean hvar μN hN0 hN2 hpos
  exact ⟨inferInstance, inferInstance, hm₁, hm₂, hv₁, hv₂, hvar, hev⟩

end Papers.arxiv_2404_00822
