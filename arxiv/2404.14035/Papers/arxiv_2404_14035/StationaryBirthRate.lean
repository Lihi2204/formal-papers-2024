module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Barril, Àngel Calsina, József Z.
   Farkas, "A stochastic population model with hierarchic size-structure", arXiv:2404.14035,
   https://arxiv.org/abs/2404.14035, DOI: https://doi.org/10.1007/s12190-024-02187-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14035.DeterministicModel
public import Papers.arxiv_2404_14035.PureDeathSojourn

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Stochastic Stationary Birth Rate and Threshold Coincidence

Formalization of the quasi-stationary birth-rate consistency equation, `stochReproductionNumber`,
`poissonGrowthAvg`, existence and uniqueness of the quasi-stationary birth rate
`stochStationaryBirthRate` (Theorem 1), and deterministic--stochastic threshold coincidence for
Barril, Calsina, and Farkas, *A stochastic population model with hierarchic size-structure*
(`arXiv:2404.14035`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.14035».stochBirthEqRHS`,
  `Papers.«arxiv-2404.14035».stochReproductionNumber`,
  `Papers.«arxiv-2404.14035».nonneg_and_bdd_of_antitone_tendsto_zero`,
  `Papers.«arxiv-2404.14035».stochBirthEqRHS_linear_eq_stochReproductionNumber`: consistency
  equation and Tonelli/Fubini reduction for linear fertility.
- `Papers.«arxiv-2404.14035».poissonGrowthAvg`,
  `Papers.«arxiv-2404.14035».poissonGrowthAvg_zero`,
  `Papers.«arxiv-2404.14035».stochReproductionNumber_eq_tsum_lowerIncompleteGamma`,
  `Papers.«arxiv-2404.14035».stochReproductionNumber_eq_integral_poissonGrowthAvg`: Poisson-weighted
  growth average and exact incomplete-Gamma series and integral-average representations.
- `Papers.«arxiv-2404.14035».hasDerivAt_poissonGrowthAvg`,
  `Papers.«arxiv-2404.14035».strictAntiOn_poissonGrowthAvg`,
  `Papers.«arxiv-2404.14035».tendsto_poissonGrowthAvg_atTop_zero`,
  `Papers.«arxiv-2404.14035».strictAntiOn_stochReproductionNumber`,
  `Papers.«arxiv-2404.14035».tendsto_stochReproductionNumber_nhdsGT_zero`,
  `Papers.«arxiv-2404.14035».tendsto_stochReproductionNumber_atTop_zero`: derivative, strict
  decrease, and boundary limits at $0^+$ and $+\infty$.
- `Papers.«arxiv-2404.14035».existsUnique_pos_stochStationaryBirthRate`,
  `Papers.«arxiv-2404.14035».not_exists_pos_stochStationaryBirthRate_of_le_one`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRateSeq`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRate`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRateSeq_pos`,
  `Papers.«arxiv-2404.14035».stochReproductionNumber_stochStationaryBirthRateSeq`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRateSeq_unique`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRate_pos`,
  `Papers.«arxiv-2404.14035».stochReproductionNumber_stochStationaryBirthRate`,
  `Papers.«arxiv-2404.14035».stochStationaryBirthRate_unique`,
  `Papers.«arxiv-2404.14035».exists_pos_det_iff_exists_pos_stoch`: Theorem 1 existence/uniqueness,
  subcritical non-existence, birth-rate API, and threshold coincidence.

## Source correspondence

Labels in `new-arxive-BCF-stochastic.tex` (`arXiv:2404.14035`):

- `\label{exUniqQSBR}`, `\label{BEqSth1}`: `stochBirthEqRHS`, `stochReproductionNumber`,
  `stochBirthEqRHS_linear_eq_stochReproductionNumber`, `exists_pos_det_iff_exists_pos_stoch`.
- `\label{BbarFunctionThm}`, `\label{RBAform}`: `poissonGrowthAvg`,
  `stochReproductionNumber_eq_tsum_lowerIncompleteGamma`,
  `stochReproductionNumber_eq_integral_poissonGrowthAvg`, `hasDerivAt_poissonGrowthAvg`,
  `strictAntiOn_poissonGrowthAvg`, `tendsto_poissonGrowthAvg_atTop_zero`,
  `strictAntiOn_stochReproductionNumber`, `tendsto_stochReproductionNumber_nhdsGT_zero`,
  `tendsto_stochReproductionNumber_atTop_zero`, `existsUnique_pos_stochStationaryBirthRate`,
  `not_exists_pos_stochStationaryBirthRate_of_le_one`, `stochStationaryBirthRateSeq`,
  `stochStationaryBirthRate`.

-/

public section

noncomputable section

open Finset Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2404_14035

/-! ### 1. Stationary Birth-Rate Consistency Equation and Reproduction Functional -/

/-- Right-hand side of the general quasi-stationary birth-rate consistency equation
for nonlinear fertility:
$\sum_{k=0}^\infty p_k(B) \int_0^\infty \beta(s_k(a)) e^{-\mu a}\,\mathrm{d}a$. -/
def stochBirthEqRHS (β : ℝ → ℝ) (gSeq : ℕ → ℝ) (mu B : ℝ) : ℝ :=
  ∑' k : ℕ, stationaryPopPMF B mu k *
    ∫ a in Set.Ioi (0 : ℝ), β (cohortExpectedSize gSeq mu k a) * Real.exp (-(mu * a))
theorem stochBirthEqRHS_def (β : ℝ → ℝ) (gSeq : ℕ → ℝ) (mu B : ℝ) : stochBirthEqRHS β gSeq mu B =
    ∑' k : ℕ, stationaryPopPMF B mu k *
      ∫ a in Set.Ioi (0 : ℝ), β (cohortExpectedSize gSeq mu k a) * Real.exp (-(mu * a)) := by rfl
@[simp, grind =] theorem stochBirthEqRHS_apply (β : ℝ → ℝ) (gSeq : ℕ → ℝ) (mu B : ℝ) :
    stochBirthEqRHS β gSeq mu B = ∑' k : ℕ, stationaryPopPMF B mu k *
      ∫ a in Set.Ioi (0 : ℝ), β (cohortExpectedSize gSeq mu k a) * Real.exp (-(mu * a)) := by rfl

/-- Stochastic reproduction functional
$R(B; g_{\bullet}) = \beta_0 \int_0^\infty \bar{s}(a; B) e^{-\mu a}\,\mathrm{d}a$ for linear
fertility $\beta(x) = \beta_0 x$. -/
def stochReproductionNumber (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu B : ℝ) : ℝ :=
  β₀ * ∫ a in Set.Ioi (0 : ℝ), stochExpectedSize gSeq B mu a * Real.exp (-(mu * a))
theorem stochReproductionNumber_def (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu B : ℝ) :
    stochReproductionNumber β₀ gSeq mu B = β₀ * ∫ a in Set.Ioi (0 : ℝ),
      stochExpectedSize gSeq B mu a * Real.exp (-(mu * a)) := by rfl
@[simp, grind =] theorem stochReproductionNumber_apply (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu B : ℝ) :
    stochReproductionNumber β₀ gSeq mu B = β₀ * ∫ a in Set.Ioi (0 : ℝ),
      stochExpectedSize gSeq B mu a * Real.exp (-(mu * a)) := by rfl

/-- Any antitone sequence tending to `0` is nonnegative and bounded above by its initial term
`gSeq 0`. -/
theorem nonneg_and_bdd_of_antitone_tendsto_zero {gSeq : ℕ → ℝ} (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) :
    ∀ m : ℕ, 0 ≤ gSeq m ∧ gSeq m ≤ gSeq 0 := fun m ↦
  ⟨le_of_tendsto_of_tendsto hLim tendsto_const_nhds
    (eventually_atTop.mpr ⟨m, fun _ hn ↦ hAnti hn⟩), hAnti (Nat.zero_le m)⟩

private lemma bdd_of_antitone_tendsto_zero {gSeq : ℕ → ℝ} (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) : ∃ C, ∀ m, |gSeq m| ≤ C :=
  ⟨gSeq 0, fun m ↦ by
    have ⟨hnn, hle⟩ := nonneg_and_bdd_of_antitone_tendsto_zero hAnti hLim m
    rwa [abs_of_nonneg hnn]⟩

private lemma nonneg_seq_of_antitone_tendsto_zero {gSeq : ℕ → ℝ} (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) (m : ℕ) : 0 ≤ gSeq m :=
  (nonneg_and_bdd_of_antitone_tendsto_zero hAnti hLim m).1

private lemma rpow_sub_one_mul_self {y : ℝ} (hy : 0 < y) (s : ℝ) :
    y ^ (s - 1) * y = y ^ s := by
  conv_lhs => rhs; rw [← Real.rpow_one y]
  rw [← Real.rpow_add hy, sub_add_cancel]

private lemma summable_of_abs_le_const_mul_pow_div_factorial {f : ℕ → ℝ} (C r : ℝ)
    (hf : ∀ m : ℕ, |f m| ≤ C * (r ^ m / (m.factorial : ℝ))) : Summable f :=
  ((Real.summable_pow_div_factorial r).mul_left C).of_norm_bounded fun m ↦
    (Real.norm_eq_abs _).symm ▸ hf m

private lemma pos_params_of_R₀_gt_one {β₀ g₀ mu : ℝ} (hmu : 0 < mu) (hg0_nn : 0 ≤ g₀)
    (hR₀ : 1 < β₀ * g₀ / mu ^ 2) : 0 < β₀ ∧ 0 < g₀ := by
  have hprod : mu ^ 2 < β₀ * g₀ := by linarith [(lt_div_iff₀ (sq_pos_of_pos hmu)).mp hR₀]
  have hg0 : 0 < g₀ := by
    rcases hg0_nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, mul_zero] at hprod; linarith [sq_pos_of_pos hmu]
    · exact hpos
  exact ⟨pos_of_mul_pos_left ((sq_pos_of_pos hmu).trans hprod) hg0.le, hg0⟩

private lemma hasDerivAt_c_exp_neg_mul (c mu a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Real.exp (-(mu * t))) (-(mu * c * Real.exp (-(mu * a)))) a := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(mu * t)) (-mu) a := by
    simpa using ((hasDerivAt_id a).const_mul mu).fun_neg
  exact (hlin.exp.const_mul c).congr_deriv (by ring)

private lemma sojournLapse_nonneg_of_pos {mu : ℝ} (hmu : 0 < mu) (k m : ℕ) {tau : ℝ}
    (htau : 0 ≤ tau) : 0 ≤ sojournLapse mu k m tau := by
  by_cases hmk : m ≤ k
  · rw [sojournLapse_eq_integral_binomial hmu hmk htau]
    exact intervalIntegral.integral_nonneg htau fun t ht ↦ mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (Real.exp_nonneg _)) (pow_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le ht.1)))) _)
  · rw [sojournLapse_def, ite_eq_right hmk]

private lemma sojournLapse_le_self_of_pos {mu : ℝ} (hmu : 0 < mu) (k m : ℕ) {tau : ℝ}
    (htau : 0 ≤ tau) : sojournLapse mu k m tau ≤ tau := by
  by_cases hmk : m ≤ k
  · calc sojournLapse mu k m tau = sojournLapse mu k (k - (k - m)) tau := by
          rw [Nat.sub_sub_self hmk]
      _ ≤ ∑ j ∈ Finset.range (k + 1), sojournLapse mu k (k - j) tau := Finset.single_le_sum
          (fun j _ ↦ sojournLapse_nonneg_of_pos hmu k (k - j) htau)
          (Finset.mem_range.mpr (by omega))
      _ = tau := sum_sojournLapse_eq hmu k htau
  · rw [sojournLapse_def, ite_eq_right hmk]; exact htau

private lemma cohortExpectedSize_abs_le {gSeq : ℕ → ℝ} {C : ℝ} (hC : ∀ m, |gSeq m| ≤ C)
    {mu : ℝ} (hmu : 0 < mu) (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    |cohortExpectedSize gSeq mu k a| ≤ C * a := by
  rw [cohortExpectedSize_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range (k + 1), |gSeq (k - j) * sojournLapse mu k (k - j) a|
    _ = ∑ j ∈ Finset.range (k + 1), |gSeq (k - j)| * sojournLapse mu k (k - j) a :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (sojournLapse_nonneg_of_pos hmu k (k - j) ha)]
    _ ≤ ∑ j ∈ Finset.range (k + 1), C * sojournLapse mu k (k - j) a := Finset.sum_le_sum
        fun j _ ↦ mul_le_mul_of_nonneg_right (hC _) (sojournLapse_nonneg_of_pos hmu k (k - j) ha)
    _ = C * a := by rw [← Finset.mul_sum, sum_sojournLapse_eq hmu k ha]

private lemma cohortExpectedSize_continuousOn {gSeq : ℕ → ℝ} {mu : ℝ} (hmu : 0 < mu) (k : ℕ) :
    ContinuousOn (cohortExpectedSize gSeq mu k) (Set.Ici 0) := by
  have hsl : ∀ m : ℕ, ContinuousOn (sojournLapse mu k m) (Set.Ici 0) := fun m ↦ by
    by_cases hmk : m ≤ k
    · exact (intervalIntegral.continuous_primitive (fun _ _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
          (k.choose m : ℝ) * Real.exp (-((m : ℝ) * mu * t)) *
            (1 - Real.exp (-(mu * t))) ^ (k - m)).intervalIntegrable _ _) 0).continuousOn.congr
        fun tau htau ↦ sojournLapse_eq_integral_binomial hmu hmk htau
    · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0)).congr
        fun tau _ ↦ by rw [sojournLapse_def, ite_eq_right hmk]
  rw [show cohortExpectedSize gSeq mu k =
      fun a ↦ ∑ j ∈ Finset.range (k + 1), gSeq (k - j) * sojournLapse mu k (k - j) a from
    funext fun a ↦ cohortExpectedSize_def gSeq mu k a]
  exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul (hsl (k - j))

private lemma integral_Ioi_mul_exp_neg_mul {mu : ℝ} (hmu : 0 < mu) :
    (∫ a in Set.Ioi (0 : ℝ), a * Real.exp (-(mu * a))) = 1 / mu ^ 2 := by
  have h1 := basicReproductionNumber_linear (β₀ := 1) (fun _ ↦ (1 : ℝ)) hmu
  rw [basicReproductionNumber_def] at h1; simpa using h1

private lemma integrableOn_mul_exp_neg_mul_Ioi {mu : ℝ} (hmu : 0 < mu) :
    IntegrableOn (fun a : ℝ ↦ a * Real.exp (-(mu * a))) (Set.Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (2 : ℝ)) zero_lt_two hmu le_rfl).congr_fun
    (fun a _ ↦ by dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one])
    measurableSet_Ioi

/-- When fertility is linear ($\beta(x) = \beta_0 x$), the cohort-averaged consistency equation
reduces by Tonelli/Fubini to `stochReproductionNumber`. -/
theorem stochBirthEqRHS_linear_eq_stochReproductionNumber (β₀ : ℝ) {gSeq : ℕ → ℝ} {mu B : ℝ}
    (hB : 0 < B) (hmu : 0 < mu) (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) :
    stochBirthEqRHS (fun x ↦ β₀ * x) gSeq mu B = stochReproductionNumber β₀ gSeq mu B := by
  obtain ⟨C, hC⟩ := hgBdd
  have hp_nn : ∀ k, 0 ≤ stationaryPopPMF B mu k := fun k ↦ stationaryPopPMF_nonneg hB.le hmu k
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun k a ↦
    stationaryPopPMF B mu k * cohortExpectedSize gSeq mu k a * Real.exp (-(mu * a))
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) ν := fun k ↦
    ((((cohortExpectedSize_continuousOn (gSeq := gSeq) hmu k).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).const_mul
      (stationaryPopPMF B mu k)).mul
      (by fun_prop : Continuous fun a ↦ Real.exp (-(mu * a))).aestronglyMeasurable |>.congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hdom := (integrableOn_mul_exp_neg_mul_Ioi hmu).const_mul C
  have hF_bd : ∀ k, ∀ᵐ a ∂ν, ‖F k a‖ ≤
      stationaryPopPMF B mu k * (C * (a * Real.exp (-(mu * a)))) := fun k ↦
    ae_restrict_mem measurableSet_Ioi |>.mono fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nn k),
        abs_of_pos (Real.exp_pos (-(mu * a)))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (cohortExpectedSize_abs_le hC hmu k ha.le) (hp_nn k)) (Real.exp_pos _).le).trans_eq
        (by ring)
  have hF_int : ∀ k, Integrable (F k) ν := fun k ↦
    (hdom.const_mul (stationaryPopPMF B mu k)).mono' (hF_meas k) (hF_bd k)
  have hnorm_sum : Summable fun k : ℕ ↦ ∫ a, ‖F k a‖ ∂ν :=
    ((summable_stationaryPopPMF B mu).mul_right (C / mu ^ 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ by
        refine (integral_mono_ae (hF_int k).norm (hdom.const_mul _) (hF_bd k)).trans_eq ?_
        rw [integral_const_mul, integral_const_mul, integral_Ioi_mul_exp_neg_mul hmu]; ring
  have hlhs : stochBirthEqRHS (fun x ↦ β₀ * x) gSeq mu B = β₀ * ∑' k : ℕ, ∫ a, F k a ∂ν := by
    rw [stochBirthEqRHS_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [show (fun a ↦ β₀ * cohortExpectedSize gSeq mu k a * Real.exp (-(mu * a))) = fun a ↦
        β₀ * (cohortExpectedSize gSeq mu k a * Real.exp (-(mu * a))) from funext fun a ↦ by ring,
      integral_const_mul, show F k = fun a ↦ stationaryPopPMF B mu k *
        (cohortExpectedSize gSeq mu k a * Real.exp (-(mu * a))) from funext fun a ↦ by
        dsimp only [F]; ring, integral_const_mul]; ring
  rw [hlhs, stochReproductionNumber_def]; congr 1
  change _ = ∫ a, stochExpectedSize gSeq B mu a * Real.exp (-(mu * a)) ∂ν
  rw [integral_tsum_of_summable_integral_norm hF_int hnorm_sum]
  exact setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ by
    rw [show (fun k : ℕ ↦ F k a) = fun k ↦
        (stationaryPopPMF B mu k * cohortExpectedSize gSeq mu k a) * Real.exp (-(mu * a)) from rfl,
      tsum_mul_right, stochExpectedSize_def]

/-! ### 2. Poisson-Weighted Growth Average `f(x, A)` and Exact Reductions of `R(B, A)` -/

/-- Poisson-weighted average growth rate
$f(x) = \frac{\beta_0}{\mu^2} \sum_{m=0}^\infty \frac{g_m}{m!} x^m e^{-x}$. -/
def poissonGrowthAvg (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu x : ℝ) : ℝ :=
  (β₀ / mu ^ 2) * ∑' m : ℕ, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x)
theorem poissonGrowthAvg_def (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu x : ℝ) : poissonGrowthAvg β₀ gSeq mu x =
    (β₀ / mu ^ 2) * ∑' m : ℕ, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x) := by rfl
@[grind =] theorem poissonGrowthAvg_apply (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu x : ℝ) :
    poissonGrowthAvg β₀ gSeq mu x =
      (β₀ / mu ^ 2) * ∑' m : ℕ, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x) := by rfl

/-- At `x = 0`, `poissonGrowthAvg β₀ gSeq mu 0 = β₀ * gSeq 0 / mu ^ 2`. -/
@[simp, grind =] theorem poissonGrowthAvg_zero (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu : ℝ) :
    poissonGrowthAvg β₀ gSeq mu 0 = β₀ * gSeq 0 / mu ^ 2 := by
  rw [poissonGrowthAvg_def, tsum_eq_single 0 (by intro m hm; simp [hm])]; simp; ring

private lemma summable_poissonGrowthAvg_term (gSeq : ℕ → ℝ) (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C)
    (x : ℝ) : Summable fun m : ℕ ↦ (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x) := by
  obtain ⟨C, hC⟩ := hgBdd
  refine summable_of_abs_le_const_mul_pow_div_factorial (C * Real.exp (-x)) |x| fun m ↦ ?_
  rw [abs_mul, abs_mul, abs_div,
    abs_of_pos (Nat.cast_pos.mpr m.factorial_pos : (0 : ℝ) < m.factorial),
    abs_of_pos (Real.exp_pos (-x)), abs_pow]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hC m) (Nat.cast_nonneg _)) (pow_nonneg (abs_nonneg _) m))
    (Real.exp_pos _).le).trans_eq (by ring)

private lemma upperIncompleteGamma_diff_le_mul {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
        Real.upperIncompleteGamma (m : ℝ) (lam / mu) ∧
      Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu) ≤ mu * (m.factorial : ℝ) * a := by
  have hc : 0 < lam / mu := div_pos hlam hmu
  have hle : (lam / mu) * Real.exp (-(mu * a)) ≤ lam / mu :=
    mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hmu.le ha)))
  refine ⟨sub_nonneg.mpr ((Real.strictAntiOn_upperIncompleteGamma_Ioi (m : ℝ)).antitoneOn
    (mul_pos hc (Real.exp_pos _)) hc hle), ?_⟩
  have hle_a := (summable_stationaryPopPMF_mul_sojournLapse hlam.le hmu m ha).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_left (sojournLapse_le_self_of_pos hmu k m ha)
      (stationaryPopPMF_nonneg hlam.le hmu k)) ((summable_stationaryPopPMF lam mu).mul_right a)
  rw [tsum_stationaryPopPMF_mul_sojournLapse hlam hmu m ha, tsum_mul_right,
    tsum_stationaryPopPMF hlam.le hmu, one_mul] at hle_a
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have h1 := mul_le_mul_of_nonneg_left hle_a (mul_pos hmu hfac_pos).le
  have hmu_ne := hmu.ne'; have hfac_ne := hfac_pos.ne'
  calc Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
        Real.upperIncompleteGamma (m : ℝ) (lam / mu)
    _ = (mu * (m.factorial : ℝ)) * ((1 / mu) * (1 / (m.factorial : ℝ)) *
          (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
            Real.upperIncompleteGamma (m : ℝ) (lam / mu))) := by field_simp [hmu_ne, hfac_ne]
    _ ≤ mu * (m.factorial : ℝ) * a := h1.trans_eq (by ring)

private lemma integral_Ioi_upperIncompleteGamma_diff_exp_neg_mul {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (m : ℕ) :
    (∫ a in Set.Ioi (0 : ℝ),
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) * Real.exp (-(mu * a))) =
      TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (lam / mu) / lam := by
  let c : ℝ := lam / mu
  let F : ℝ → ℝ := fun t ↦ Real.upperIncompleteGamma (m : ℝ) (c * Real.exp (-(mu * t))) -
    Real.upperIncompleteGamma (m : ℝ) c
  let G : ℝ → ℝ := fun t ↦ -(1 / mu) * F t * Real.exp (-(mu * t)) -
    (1 / lam) * TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (c * Real.exp (-(mu * t)))
  have hG_deriv : ∀ a : ℝ, HasDerivAt G (F a * Real.exp (-(mu * a))) a := fun a ↦ by
    have harg_pos : 0 < c * Real.exp (-(mu * a)) := mul_pos (div_pos hlam hmu) (Real.exp_pos _)
    have harg_deriv := hasDerivAt_c_exp_neg_mul c mu a
    have hF_deriv : HasDerivAt F (mu * (c * Real.exp (-(mu * a))) ^ (m : ℝ) *
        Real.exp (-(c * Real.exp (-(mu * a))))) a := by
      refine (((Real.hasDerivAt_upperIncompleteGamma (m : ℝ) harg_pos).comp a harg_deriv).sub_const
        _).congr_deriv ?_
      have hpow := rpow_sub_one_mul_self harg_pos (m : ℝ)
      calc -((c * Real.exp (-(mu * a))) ^ ((m : ℝ) - 1) *
              Real.exp (-(c * Real.exp (-(mu * a))))) * -(mu * c * Real.exp (-(mu * a)))
        _ = mu * ((c * Real.exp (-(mu * a))) ^ ((m : ℝ) - 1) * (c * Real.exp (-(mu * a)))) *
              Real.exp (-(c * Real.exp (-(mu * a)))) := by ring
        _ = _ := by rw [hpow]
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(mu * t))) (-mu * Real.exp (-(mu * a))) a :=
      by have hlin : HasDerivAt (fun t ↦ -(mu * t)) (-mu) a := by
          simpa using ((hasDerivAt_id a).const_mul mu).fun_neg
         exact hlin.exp.congr_deriv (by ring)
    have hlow := ((TauCeti.hasDerivAt_lowerIncompleteGamma (by positivity : (0 : ℝ) < (m : ℝ) + 1)
      harg_pos).comp a harg_deriv).const_mul (1 / lam)
    refine (((hF_deriv.const_mul (-(1 / mu))).mul h2).sub hlow).congr_deriv ?_
    change -(1 / mu) * (mu * (c * Real.exp (-(mu * a))) ^ (m : ℝ) *
          Real.exp (-(c * Real.exp (-(mu * a))))) * Real.exp (-(mu * a)) +
        -(1 / mu) * F a * (-mu * Real.exp (-(mu * a))) - 1 / lam * ((c * Real.exp (-(mu * a))) ^
          ((m : ℝ) + 1 - 1) * Real.exp (-(c * Real.exp (-(mu * a)))) *
          -(mu * c * Real.exp (-(mu * a)))) = F a * Real.exp (-(mu * a))
    rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]; dsimp only [c]
    field_simp [hmu.ne', hlam.ne']; ring
  have hscale : Filter.Tendsto (fun a : ℝ ↦ mu * a) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hmu tendsto_id
  have h1 : Filter.Tendsto (fun a : ℝ ↦ (mu * a) * Real.exp (-(mu * a))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hscale
  have hF_exp_tend : Filter.Tendsto (fun a : ℝ ↦ F a * Real.exp (-(mu * a)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (h1.const_mul (m.factorial : ℝ)).congr fun a ↦ by ring : Filter.Tendsto
        (fun a : ℝ ↦ mu * (m.factorial : ℝ) * a * Real.exp (-(mu * a))) Filter.atTop (nhds 0))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun a ha ↦ mul_nonneg
        (upperIncompleteGamma_diff_le_mul hlam hmu m ha).1 (Real.exp_pos _).le)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun a ha ↦ (mul_le_mul_of_nonneg_right
        (upperIncompleteGamma_diff_le_mul hlam hmu m ha).2 (Real.exp_pos _).le).trans_eq (by ring))
  have hG_tend : Filter.Tendsto G Filter.atTop (nhds 0) := by
    have harg : Filter.Tendsto (fun a : ℝ ↦ c * Real.exp (-(mu * a))) Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hscale)).const_mul c
    have hc0 := (TauCeti.continuous_lowerIncompleteGamma ((m : ℝ) + 1)).tendsto 0
    rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl] at hc0
    simpa [G] using (by simpa using (hF_exp_tend.const_mul (-(1 / mu))).congr fun a ↦ by ring :
      Filter.Tendsto (fun a ↦ -(1 / mu) * F a * Real.exp (-(mu * a))) atTop (nhds 0)).sub
      (by simpa using (hc0.comp harg).const_mul (1 / lam) : Filter.Tendsto (fun a ↦ (1 / lam) *
        TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (c * Real.exp (-(mu * a)))) atTop (nhds 0))
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' (fun a _ ↦ hG_deriv a)
    (fun a ha ↦
      mul_nonneg (upperIncompleteGamma_diff_le_mul hlam hmu m ha.le).1 (Real.exp_pos _).le)
    hG_tend
  rw [hftc]; dsimp only [G, F]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_self]; ring

private lemma integrableOn_upperIncompleteGamma_diff_exp_neg_mul {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (m : ℕ) :
    IntegrableOn (fun a : ℝ ↦
        (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
          Real.upperIncompleteGamma (m : ℝ) (lam / mu)) * Real.exp (-(mu * a)))
      (Set.Ioi 0) := by
  have hcont : Continuous fun a : ℝ ↦
      (Real.upperIncompleteGamma (m : ℝ) ((lam / mu) * Real.exp (-(mu * a))) -
        Real.upperIncompleteGamma (m : ℝ) (lam / mu)) * Real.exp (-(mu * a)) :=
    (((Real.continuousOn_upperIncompleteGamma_Ioi (m : ℝ)).comp_continuous (by fun_prop)
      fun a ↦ mul_pos (div_pos hlam hmu) (Real.exp_pos _)).sub continuous_const).mul (by fun_prop)
  refine ((integrableOn_mul_exp_neg_mul_Ioi hmu).const_mul (mu * (m.factorial : ℝ))).mono'
    hcont.aestronglyMeasurable (ae_restrict_mem measurableSet_Ioi |>.mono fun a ha ↦ ?_)
  have hbd := upperIncompleteGamma_diff_le_mul hlam hmu m ha.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hbd.1 (Real.exp_pos _).le)]
  exact (mul_le_mul_of_nonneg_right hbd.2 (Real.exp_pos _).le).trans_eq (by ring)

private lemma summable_lowerIncompleteGamma_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    Summable fun m : ℕ ↦ TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x / (m.factorial : ℝ) := by
  refine ((Real.summable_pow_div_factorial x).mul_left x).of_nonneg_of_le
    (fun m ↦ div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (Nat.cast_nonneg _)) fun m ↦ ?_
  have hle : TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) x ≤ x * x ^ m := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
    simp_rw [add_sub_cancel_right, Real.rpow_natCast]
    have hmon := intervalIntegral.integral_mono_on hx
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ m * Real.exp (-t)).intervalIntegrable
        (μ := volume) 0 x)
      (intervalIntegrable_const (c := x ^ m)) fun t ht ↦
        (mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 m)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)) (Real.exp_pos _).le
          (pow_nonneg hx m)).trans_eq (mul_one _)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmon
  exact (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Exact incomplete-Gamma series formula for `stochReproductionNumber`:
$R(B; g_{\bullet}) = \frac{\beta_0}{B \mu} \sum_{m=0}^\infty \frac{g_m}{m!}
\gamma(m+1, B/\mu)$. -/
theorem stochReproductionNumber_eq_tsum_lowerIncompleteGamma (β₀ : ℝ) {gSeq : ℕ → ℝ} {mu B : ℝ}
    (hmu : 0 < mu) (hB : 0 < B) (hgNN : ∀ m, 0 ≤ gSeq m) (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) :
    stochReproductionNumber β₀ gSeq mu B = (β₀ / (B * mu)) * ∑' m : ℕ,
      (gSeq m / (m.factorial : ℝ)) * TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (B / mu) := by
  obtain ⟨C, hC⟩ := hgBdd
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun m a ↦ gSeq m * (1 / (m.factorial : ℝ)) *
    (Real.upperIncompleteGamma (m : ℝ) ((B / mu) * Real.exp (-(mu * a))) -
      Real.upperIncompleteGamma (m : ℝ) (B / mu)) * Real.exp (-(mu * a))
  have hF_rw : ∀ m, F m = fun a ↦ (gSeq m * (1 / (m.factorial : ℝ))) * ((Real.upperIncompleteGamma
      (m : ℝ) ((B / mu) * Real.exp (-(mu * a))) - Real.upperIncompleteGamma (m : ℝ) (B / mu)) *
      Real.exp (-(mu * a))) := fun m ↦ funext fun a ↦ by ring
  have hF_eval : ∀ m, ∫ a, F m a ∂ν = gSeq m * (1 / (m.factorial : ℝ)) *
      (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (B / mu) / B) := fun m ↦
    by rw [hF_rw m, integral_const_mul, integral_Ioi_upperIncompleteGamma_diff_exp_neg_mul hB hmu m]
  have hF_norm_sum : Summable fun m : ℕ ↦ ∫ a, ‖F m a‖ ∂ν := by
    have hnorm_eq : ∀ m, ∫ a, ‖F m a‖ ∂ν = gSeq m * (1 / (m.factorial : ℝ)) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (B / mu) / B) := fun m ↦
      hF_eval m ▸ integral_congr_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun a ha ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hgNN m)
          (by positivity)) (upperIncompleteGamma_diff_le_mul hB hmu m ha.le).1)
          (Real.exp_pos _).le)])
    simp_rw [hnorm_eq]
    refine ((summable_lowerIncompleteGamma_div_factorial (div_pos hB hmu).le).mul_left
      (C / B)).of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (hgNN m) (by positivity))
        (div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) hB.le)) fun m ↦
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC m))
        (by positivity)) (div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) hB.le)).trans_eq
        (by ring)
  have hrepr : ∀ a ∈ Set.Ioi (0 : ℝ),
      stochExpectedSize gSeq B mu a * Real.exp (-(mu * a)) = (1 / mu) * ∑' m : ℕ, F m a :=
    fun a ha ↦ by
      rw [stochExpectedSize_eq_tsum_upperIncompleteGamma gSeq ⟨C, hC⟩ hB hmu ha.le, mul_assoc]
      congr 1; rw [← tsum_mul_right]
  rw [stochReproductionNumber_def, setIntegral_congr_fun measurableSet_Ioi hrepr,
    integral_const_mul]
  change β₀ * (1 / mu * ∫ a, ∑' m : ℕ, F m a ∂ν) = _
  rw [← integral_tsum_of_summable_integral_norm (fun m ↦ hF_rw m ▸
    (integrableOn_upperIncompleteGamma_diff_exp_neg_mul hB hmu m).const_mul _) hF_norm_sum]
  simp_rw [hF_eval]
  rw [show (fun m : ℕ ↦ gSeq m * (1 / (m.factorial : ℝ)) *
        (TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (B / mu) / B)) = fun m ↦ (1 / B) *
        ((gSeq m / (m.factorial : ℝ)) * TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (B / mu)) from
    funext fun m ↦ by ring, tsum_mul_left]; ring

/-- Integral-average representation of the stochastic reproduction functional:
$R(B; g_{\bullet}) = \frac{1}{B/\mu} \int_0^{B/\mu} f(x)\,\mathrm{d}x$. -/
theorem stochReproductionNumber_eq_integral_poissonGrowthAvg (β₀ : ℝ) {gSeq : ℕ → ℝ} {mu B : ℝ}
    (hmu : 0 < mu) (hB : 0 < B) (hgNN : ∀ m, 0 ≤ gSeq m) (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) :
    stochReproductionNumber β₀ gSeq mu B =
      (1 / (B / mu)) * ∫ x in (0 : ℝ)..(B / mu), poissonGrowthAvg β₀ gSeq mu x := by
  rw [stochReproductionNumber_eq_tsum_lowerIncompleteGamma β₀ hmu hB hgNN hgBdd]
  obtain ⟨C, hC⟩ := hgBdd; let L : ℝ := B / mu; have hL : 0 < L := div_pos hB hmu
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let F : ℕ → ℝ → ℝ := fun m x ↦ (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x)
  have hF_int : ∀ m, Integrable (F m) ν := fun m ↦
    (by fun_prop : Continuous fun x : ℝ ↦ F m x).integrableOn_Ioc
  have hF_eval : ∀ m, ∫ x, F m x ∂ν =
      (gSeq m / (m.factorial : ℝ)) * TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) L := fun m ↦ by
    rw [← intervalIntegral.integral_of_le hL.le, show F m = fun x ↦
        (gSeq m / (m.factorial : ℝ)) * (x ^ (((m : ℝ) + 1) - 1) * Real.exp (-x)) from funext fun x ↦
        by dsimp only [F]; rw [add_sub_cancel_right, Real.rpow_natCast]; ring,
      intervalIntegral.integral_const_mul, ← TauCeti.lowerIncompleteGamma_eq_integral hL.le]
  have hF_norm_sum : Summable fun m : ℕ ↦ ∫ x, ‖F m x‖ ∂ν := by
    have hnorm_eq : ∀ m, ∫ x, ‖F m x‖ ∂ν =
        (gSeq m / (m.factorial : ℝ)) * TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) L := fun m ↦
      hF_eval m ▸ integral_congr_ae (ae_restrict_mem measurableSet_Ioc |>.mono fun x hx ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
          (div_nonneg (hgNN m) (Nat.cast_nonneg _)) (pow_nonneg hx.1.le m)) (Real.exp_pos _).le)])
    simp_rw [hnorm_eq]
    refine ((summable_lowerIncompleteGamma_div_factorial hL.le).mul_left C).of_nonneg_of_le
      (fun m ↦ mul_nonneg (div_nonneg (hgNN m) (Nat.cast_nonneg _))
        (TauCeti.lowerIncompleteGamma_nonneg _ _)) fun m ↦ (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((le_abs_self _).trans (hC m)) (Nat.cast_nonneg _))
        (TauCeti.lowerIncompleteGamma_nonneg _ _)).trans_eq (by ring)
  rw [show ∫ x in (0 : ℝ)..L, poissonGrowthAvg β₀ gSeq mu x =
      (β₀ / mu ^ 2) * ∫ x, ∑' m : ℕ, F m x ∂ν by
    rw [intervalIntegral.integral_of_le hL.le, show (fun x : ℝ ↦ poissonGrowthAvg β₀ gSeq mu x) =
      fun x ↦ (β₀ / mu ^ 2) * ∑' m : ℕ, F m x from funext fun x ↦ poissonGrowthAvg_def _ _ _ _,
      integral_const_mul], ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  simp_rw [hF_eval]; dsimp only [L]; rw [← mul_assoc]; congr 1; field_simp [hmu.ne', hB.ne']

/-! ### 3. Derivative, Monotonicity, and Boundary Limits of `f` and `R` -/

/-- Exact derivative of the Poisson-weighted growth average `poissonGrowthAvg`:
$f'(x) = \frac{\beta_0}{\mu^2} e^{-x} \sum_{m=0}^\infty \frac{g_{m+1} - g_m}{m!} x^m$. -/
theorem hasDerivAt_poissonGrowthAvg (β₀ : ℝ) {gSeq : ℕ → ℝ} (mu : ℝ)
    (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) (x : ℝ) : HasDerivAt (poissonGrowthAvg β₀ gSeq mu)
      ((β₀ / mu ^ 2) * Real.exp (-x) *
        ∑' m : ℕ, ((gSeq (m + 1) - gSeq m) / (m.factorial : ℝ)) * x ^ m) x := by
  obtain ⟨C, hC⟩ := hgBdd; let R : ℝ := |x| + 1
  let S : ℕ → ℝ → ℝ := fun m y ↦ (gSeq m / (m.factorial : ℝ)) * y ^ m
  let S' : ℕ → ℝ → ℝ := fun m y ↦
    if m = 0 then 0 else (gSeq m / ((m - 1).factorial : ℝ)) * y ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ if m = 0 then 0 else C * (R ^ (m - 1) / ((m - 1).factorial : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact ((Real.summable_pow_div_factorial R).mul_left C).congr fun n ↦ by simp [u]
  have hS_deriv : ∀ m y, y ∈ Metric.ball x 1 → HasDerivAt (S m) (S' m y) y := fun m y _ ↦ by
    cases m with
    | zero => simpa [S, S'] using hasDerivAt_const y (gSeq 0)
    | succ k =>
      refine ((hasDerivAt_pow (k + 1) y).const_mul
        (gSeq (k + 1) / ((k + 1).factorial : ℝ))).congr_deriv ?_
      simp [S', Nat.factorial_succ]; field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0)]
  have hS_bound : ∀ m y, y ∈ Metric.ball x 1 → ‖S' m y‖ ≤ u m := fun m y hy ↦ by
    cases m with
    | zero => simp [S', u]
    | succ k =>
      have hy_le : |y| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hy; dsimp only [R]
        linarith [abs_sub_abs_le_abs_sub y x]
      rw [Real.norm_eq_abs]; dsimp only [S', u]; simp only [Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, abs_mul, abs_div, abs_pow,
        abs_of_pos (Nat.cast_pos.mpr k.factorial_pos : (0 : ℝ) < k.factorial)]
      exact (mul_le_mul (div_le_div_of_nonneg_right (hC (k + 1)) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (abs_nonneg _) hy_le k) (pow_nonneg (abs_nonneg _) k)
        (div_nonneg ((abs_nonneg _).trans (hC 0)) (Nat.cast_nonneg _))).trans_eq (by ring)
  have hS0 : Summable fun m ↦ S m x :=
    summable_of_abs_le_const_mul_pow_div_factorial C |x| fun m ↦ by
    dsimp only [S]; rw [abs_mul, abs_div, abs_pow,
      abs_of_pos (Nat.cast_pos.mpr m.factorial_pos : (0 : ℝ) < m.factorial)]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC m) (Nat.cast_nonneg _))
      (pow_nonneg (abs_nonneg _) m)).trans_eq (by ring)
  have hsum_deriv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x 1).isPreconnected hS_deriv hS_bound (Metric.mem_ball_self zero_lt_one) hS0
    (Metric.mem_ball_self zero_lt_one)
  have hp_eq : poissonGrowthAvg β₀ gSeq mu =
      fun y ↦ (β₀ / mu ^ 2) * ((∑' m, S m y) * Real.exp (-y)) := by
    ext y; rw [poissonGrowthAvg_def, ← tsum_mul_right]
  rw [hp_eq]
  refine ((hsum_deriv.mul (by simpa using (hasDerivAt_neg x).exp)).const_mul
    (β₀ / mu ^ 2)).congr_deriv ?_
  have hs'_summ := hu.of_norm_bounded fun m ↦ hS_bound m x (Metric.mem_ball_self zero_lt_one)
  have hs1 : Summable fun m : ℕ ↦ (gSeq (m + 1) / (m.factorial : ℝ)) * x ^ m :=
    ((summable_nat_add_iff 1).mpr hs'_summ).congr fun m ↦ by simp [S']
  have hS_shift : (∑' m : ℕ, S' m x) = ∑' m : ℕ, (gSeq (m + 1) / (m.factorial : ℝ)) * x ^ m := by
    rw [← hs'_summ.sum_add_tsum_nat_add 1]; simp [S']
  have hs_split : (∑' m : ℕ, (gSeq (m + 1) / (m.factorial : ℝ)) * x ^ m) - ∑' m : ℕ, S m x =
      ∑' m : ℕ, ((gSeq (m + 1) - gSeq m) / (m.factorial : ℝ)) * x ^ m := by
    rw [← hs1.tsum_sub hS0]; exact tsum_congr fun m ↦ by dsimp only [S]; ring
  rw [hS_shift, ← hs_split]; ring

private lemma continuous_poissonGrowthAvg (β₀ : ℝ) {gSeq : ℕ → ℝ} (mu : ℝ)
    (hgBdd : ∃ C, ∀ m, |gSeq m| ≤ C) : Continuous (poissonGrowthAvg β₀ gSeq mu) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_poissonGrowthAvg β₀ mu hgBdd x).continuousAt

private lemma exists_strict_drop_of_antitone_tendsto_zero {gSeq : ℕ → ℝ} (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) (hg0 : 0 < gSeq 0) :
    ∃ m₀ : ℕ, gSeq (m₀ + 1) < gSeq m₀ := by
  by_contra hAll; push Not at hAll
  have hconst : ∀ m : ℕ, gSeq m = gSeq 0 := fun m ↦ Nat.rec rfl
    (fun k ih ↦ le_antisymm (hAnti (Nat.zero_le (k + 1))) (ih.symm.le.trans (hAll k))) m
  linarith [tendsto_nhds_unique tendsto_const_nhds (hLim.congr hconst)]

private lemma deriv_poissonGrowthAvg_neg {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu x : ℝ}
    (hβ₀ : 0 < β₀) (hmu : 0 < mu) (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) (hg0 : 0 < gSeq 0) (hx : 0 < x) :
    deriv (poissonGrowthAvg β₀ gSeq mu) x < 0 := by
  obtain ⟨C, hC⟩ := bdd_of_antitone_tendsto_zero hAnti hLim
  rw [(hasDerivAt_poissonGrowthAvg β₀ mu ⟨C, hC⟩ x).deriv]
  obtain ⟨m₀, hm₀⟩ := exists_strict_drop_of_antitone_tendsto_zero hAnti hLim hg0
  have hsumm : Summable fun m : ℕ ↦ ((gSeq m - gSeq (m + 1)) / (m.factorial : ℝ)) * x ^ m := by
    refine ((Real.summable_pow_div_factorial |x|).mul_left (2 * C)).of_norm_bounded fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Nat.cast_pos.mpr m.factorial_pos : (0 : ℝ) < m.factorial), abs_pow]
    have hdiff : |gSeq m - gSeq (m + 1)| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith [hC m, hC (m + 1)])
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiff (Nat.cast_nonneg _))
      (pow_nonneg (abs_nonneg _) m)).trans_eq (by ring)
  have hpos_sum : 0 < ∑' m : ℕ, ((gSeq m - gSeq (m + 1)) / (m.factorial : ℝ)) * x ^ m :=
    hsumm.tsum_pos (fun m ↦ mul_nonneg (div_nonneg (sub_nonneg.mpr (hAnti (Nat.le_succ m)))
      (Nat.cast_nonneg _)) (pow_nonneg hx.le m)) m₀
      (mul_pos (div_pos (sub_pos.mpr hm₀) (Nat.cast_pos.mpr m₀.factorial_pos)) (pow_pos hx m₀))
  rw [show (∑' m : ℕ, ((gSeq (m + 1) - gSeq m) / (m.factorial : ℝ)) * x ^ m) =
      -∑' m : ℕ, ((gSeq m - gSeq (m + 1)) / (m.factorial : ℝ)) * x ^ m by
    rw [← tsum_neg]; exact tsum_congr fun m ↦ by ring]
  exact mul_neg_of_pos_of_neg (mul_pos (div_pos hβ₀ (sq_pos_of_pos hmu)) (Real.exp_pos _))
    (neg_lt_zero.mpr hpos_sum)

/-- Strict decrease of $f$ on $[0, \infty)$ when $\beta_0, \mu, g_0 > 0$ and
$g_m \downarrow 0$. -/
theorem strictAntiOn_poissonGrowthAvg {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ} (hβ₀ : 0 < β₀)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hg0 : 0 < gSeq 0) : StrictAntiOn (poissonGrowthAvg β₀ gSeq mu) (Set.Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun x _ ↦ (hasDerivAt_poissonGrowthAvg β₀ mu
      (bdd_of_antitone_tendsto_zero hAnti hLim) x).continuousAt.continuousWithinAt)
    fun x hx ↦ deriv_poissonGrowthAvg_neg hβ₀ hmu hAnti hLim hg0 (by rwa [interior_Ici] at hx)

/-- Tail limit $\lim_{x \to \infty} f(x) = 0$ for any antitone sequence $g_m \downarrow 0$. -/
theorem tendsto_poissonGrowthAvg_atTop_zero (β₀ : ℝ) {gSeq : ℕ → ℝ} (mu : ℝ)
    (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto (poissonGrowthAvg β₀ gSeq mu) Filter.atTop (nhds 0) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  have hgBdd := bdd_of_antitone_tendsto_zero hAnti hLim
  have hsum_zero : Filter.Tendsto
      (fun x : ℝ ↦ ∑' m : ℕ, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hLim.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    have hM_bound : gSeq M < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (hgNN M)] using hM M le_rfl
    have hpoly : Filter.Tendsto
        (fun x : ℝ ↦ gSeq 0 * Real.exp (-x) * ∑ m ∈ Finset.range M, x ^ m / (m.factorial : ℝ))
        Filter.atTop (nhds 0) := by
      have hfin := tendsto_finsetSum (Finset.range M) fun m _ ↦ by
        simpa [div_eq_mul_inv] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).div_const
          (m.factorial : ℝ)
      simp only [Finset.sum_const_zero] at hfin
      simpa using (hfin.const_mul (gSeq 0)).congr fun x ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    obtain ⟨X, hX⟩ := eventually_atTop.mp (hpoly.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    refine ⟨max X 0, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x := (le_max_right X 0).trans hx
    have hsumm := summable_poissonGrowthAvg_term gSeq hgBdd x
    have hsum_nn : 0 ≤ ∑' m : ℕ, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x) :=
      tsum_nonneg fun m ↦ mul_nonneg (mul_nonneg (div_nonneg (hgNN m) (Nat.cast_nonneg _))
        (pow_nonneg hx0 m)) (Real.exp_pos _).le
    have hhead : (∑ m ∈ Finset.range M, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x)) ≤
        gSeq 0 * Real.exp (-x) * ∑ m ∈ Finset.range M, x ^ m / (m.factorial : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hAnti (Nat.zero_le m)) (Nat.cast_nonneg _))
        (pow_nonneg hx0 m)) (Real.exp_pos _).le).trans_eq (by ring)
    have hhead_lt : (∑ m ∈ Finset.range M, (gSeq m / (m.factorial : ℝ)) * x ^ m * Real.exp (-x)) <
        ε / 2 := by
      have hpx := hX x ((le_max_left X 0).trans hx)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
        (mul_nonneg (hgNN 0) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun m _ ↦ div_nonneg (pow_nonneg hx0 m) (Nat.cast_nonneg _)))] at hpx
      exact hhead.trans_lt hpx
    have htail : (∑' k : ℕ,
        (gSeq (k + M) / ((k + M).factorial : ℝ)) * x ^ (k + M) * Real.exp (-x)) ≤ gSeq M := by
      have hexp_summ : Summable fun m : ℕ ↦ gSeq M * (x ^ m / (m.factorial : ℝ) *
          Real.exp (-x)) := ((Real.summable_pow_div_factorial x).mul_right _).mul_left (gSeq M)
      have hshift_le := ((summable_nat_add_iff M).mpr hsumm).tsum_le_tsum (fun k ↦
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hAnti (Nat.le_add_left M k)) (Nat.cast_nonneg _))
          (pow_nonneg hx0 _)) (Real.exp_pos _).le).trans_eq (by ring))
        ((summable_nat_add_iff M).mpr hexp_summ)
      have hfull := (hexp_summ.sum_add_tsum_nat_add M).symm
      have hnn_head : 0 ≤ ∑ m ∈ Finset.range M,
          gSeq M * (x ^ m / (m.factorial : ℝ) * Real.exp (-x)) := Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hgNN M) (mul_nonneg (div_nonneg (pow_nonneg hx0 m) (Nat.cast_nonneg _))
          (Real.exp_pos _).le)
      have hfull_eq : (∑' m : ℕ,
          gSeq M * (x ^ m / (m.factorial : ℝ) * Real.exp (-x))) = gSeq M := by
        rw [tsum_mul_left, tsum_mul_right, show (∑' m : ℕ, x ^ m / (m.factorial : ℝ)) = Real.exp x
          from by rw [congr_fun Real.exp_eq_exp_ℝ x, NormedSpace.exp_eq_tsum_div],
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn, (hsumm.sum_add_tsum_nat_add M).symm]
    linarith
  simpa using
    (hsum_zero.const_mul (β₀ / mu ^ 2)).congr fun x ↦ (poissonGrowthAvg_def β₀ gSeq mu x).symm

/-- Strict decrease of $B \mapsto R(B; g_{\bullet})$ on $(0, \infty)$ when $\beta_0, \mu, g_0 > 0$
and $g_m \downarrow 0$. -/
theorem strictAntiOn_stochReproductionNumber {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ} (hβ₀ : 0 < β₀)
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hg0 : 0 < gSeq 0) : StrictAntiOn (stochReproductionNumber β₀ gSeq mu) (Set.Ioi 0) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  have hgBdd := bdd_of_antitone_tendsto_zero hAnti hLim
  have hf_strict := strictAntiOn_poissonGrowthAvg hβ₀ hmu hAnti hLim hg0
  have hf_cont := continuous_poissonGrowthAvg β₀ mu hgBdd
  intro B₁ hB₁ B₂ hB₂ hlt
  rw [stochReproductionNumber_eq_integral_poissonGrowthAvg β₀ hmu hB₁ hgNN hgBdd,
    stochReproductionNumber_eq_integral_poissonGrowthAvg β₀ hmu hB₂ hgNN hgBdd]
  set L₁ : ℝ := B₁ / mu; set L₂ : ℝ := B₂ / mu
  have hL₁ : 0 < L₁ := div_pos hB₁ hmu
  have hLlt : L₁ < L₂ := div_lt_div_of_pos_right hlt hmu
  have hL₂ : 0 < L₂ := hL₁.trans hLlt
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 L₁)
    (hf_cont.intervalIntegrable (μ := volume) L₁ L₂)).symm
  have havg1 : poissonGrowthAvg β₀ gSeq mu L₁ <
      (1 / L₁) * ∫ x in (0 : ℝ)..L₁, poissonGrowthAvg β₀ gSeq mu x := by
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL₁
      continuousOn_const hf_cont.continuousOn
      (fun x hx ↦ hf_strict.antitoneOn hx.1.le hL₁.le hx.2)
      ⟨0, ⟨le_rfl, hL₁.le⟩, hf_strict le_rfl hL₁.le hL₁⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hlt_int
    rw [one_div, mul_comm L₁⁻¹]; exact (lt_mul_inv_iff₀ hL₁).mpr hlt_int
  have htail_le : (∫ x in L₁..L₂, poissonGrowthAvg β₀ gSeq mu x) ≤
      (L₂ - L₁) * poissonGrowthAvg β₀ gSeq mu L₁ := by
    have hm := intervalIntegral.integral_mono_on hLlt.le
      (hf_cont.intervalIntegrable (μ := volume) L₁ L₂) intervalIntegrable_const
      fun x hx ↦ hf_strict.antitoneOn hL₁.le (hL₁.le.trans hx.1) hx.1
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  have htail_lt := htail_le.trans_lt (mul_lt_mul_of_pos_left havg1 (sub_pos.mpr hLlt))
  refine lt_of_mul_lt_mul_left ?_ hL₂.le
  have hL1_ne := hL₁.ne'; have hL2_ne := hL₂.ne'
  have hlhs : L₂ * ((1 / L₂) * ∫ x in (0 : ℝ)..L₂, poissonGrowthAvg β₀ gSeq mu x) =
      (∫ x in (0 : ℝ)..L₁, poissonGrowthAvg β₀ gSeq mu x) +
        ∫ x in L₁..L₂, poissonGrowthAvg β₀ gSeq mu x := by
    rw [← mul_assoc, mul_one_div_cancel hL2_ne, one_mul, hsplit]
  have hrhs : L₂ * ((1 / L₁) * ∫ x in (0 : ℝ)..L₁, poissonGrowthAvg β₀ gSeq mu x) =
      (∫ x in (0 : ℝ)..L₁, poissonGrowthAvg β₀ gSeq mu x) +
        (L₂ - L₁) * ((1 / L₁) * ∫ x in (0 : ℝ)..L₁, poissonGrowthAvg β₀ gSeq mu x) := by
    field_simp [hL1_ne]; ring
  linarith

/-- Right limit at $0^+$: $\lim_{B \to 0^+} R(B; g_{\bullet}) = \beta_0 g_0 / \mu^2 = R_0$. -/
theorem tendsto_stochReproductionNumber_nhdsGT_zero (β₀ : ℝ) {gSeq : ℕ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto (stochReproductionNumber β₀ gSeq mu) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (β₀ * gSeq 0 / mu ^ 2)) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  have hgBdd := bdd_of_antitone_tendsto_zero hAnti hLim
  let F : ℝ → ℝ := fun L ↦ ∫ x in (0 : ℝ)..L, poissonGrowthAvg β₀ gSeq mu x
  have hf_cont := continuous_poissonGrowthAvg β₀ mu hgBdd
  have hF_deriv : HasDerivAt F (poissonGrowthAvg β₀ gSeq mu 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 0)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hslope : Filter.Tendsto (fun L : ℝ ↦ (F L - F 0) / (L - 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (poissonGrowthAvg β₀ gSeq mu 0)) := ((hasDerivAt_iff_tendsto_slope_zero.mp
    hF_deriv).mono_left (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun _ hx ↦
      ne_of_gt (Set.mem_Ioi.mp hx))).congr fun _ ↦ by
    simp only [zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hL_tend : Filter.Tendsto (fun B : ℝ ↦ B / mu) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, by filter_upwards [self_mem_nhdsWithin] with B hB; exact div_pos hB hmu⟩
    simpa [zero_div] using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      ((continuous_id.div_const mu).tendsto 0)
  have hcomp : Filter.Tendsto (stochReproductionNumber β₀ gSeq mu) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (poissonGrowthAvg β₀ gSeq mu 0)) := (hslope.comp hL_tend).congr'
    (Filter.Eventually.mono self_mem_nhdsWithin fun B hB ↦ by
      rw [stochReproductionNumber_eq_integral_poissonGrowthAvg β₀ hmu hB hgNN hgBdd]
      dsimp only [Function.comp_def, F]
      rw [intervalIntegral.integral_same, sub_zero, sub_zero, one_div, div_eq_mul_inv, mul_comm])
  rwa [poissonGrowthAvg_zero] at hcomp

/-- Tail limit at $+\infty$: $\lim_{B \to \infty} R(B; g_{\bullet}) = 0$. -/
theorem tendsto_stochReproductionNumber_atTop_zero (β₀ : ℝ) {gSeq : ℕ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hAnti : Antitone gSeq)
    (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0)) :
    Filter.Tendsto (stochReproductionNumber β₀ gSeq mu) Filter.atTop (nhds 0) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  have hgBdd := bdd_of_antitone_tendsto_zero hAnti hLim
  have hf_lim := tendsto_poissonGrowthAvg_atTop_zero β₀ mu hAnti hLim
  have hf_cont := continuous_poissonGrowthAvg β₀ mu hgBdd
  have havg_zero : Filter.Tendsto
      (fun L : ℝ ↦ (1 / L) * ∫ x in (0 : ℝ)..L, poissonGrowthAvg β₀ gSeq mu x)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε / 2) (half_pos hε)
    let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right M₀ 0
    let I₀ : ℝ := |∫ x in (0 : ℝ)..M, poissonGrowthAvg β₀ gSeq mu x|
    refine ⟨max (M + 1) (2 * (I₀ + 1) / ε), fun L hL ↦ ?_⟩
    have hML : M < L := (lt_add_one M).trans_le ((le_max_left _ _).trans hL)
    have hL_pos : 0 < L := hM0.trans_lt hML
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 M)
      (hf_cont.intervalIntegrable (μ := volume) M L)).symm
    have htail_abs : |∫ x in M..L, poissonGrowthAvg β₀ gSeq mu x| ≤ (L - M) * (ε / 2) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hML.le).trans ?_
      have hm := intervalIntegral.integral_mono_on hML.le
        (hf_cont.abs.intervalIntegrable (μ := volume) M L) intervalIntegrable_const fun x hx ↦ by
          have hdx := hM₀ x ((le_max_left M₀ 0).trans hx.1); rw [Real.dist_eq, sub_zero] at hdx
          exact hdx.le
      rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
    have h1 : |∫ x in (0 : ℝ)..L, poissonGrowthAvg β₀ gSeq mu x| ≤ I₀ + (L - M) * (ε / 2) :=
      hsplit ▸ (abs_add_le _ _).trans (add_le_add_right htail_abs I₀)
    have h2 : I₀ / L < ε / 2 :=
      (div_lt_iff₀ hL_pos).mpr (by linarith [(div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)])
    have h4 : (1 / L) * ((L - M) * (ε / 2)) ≤ ε / 2 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hL_pos]; nlinarith [hM0, hε]
    linarith [(mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hL_pos).le).trans_eq (by ring :
      (1 / L) * (I₀ + (L - M) * (ε / 2)) = I₀ / L + (1 / L) * ((L - M) * (ε / 2)))]
  exact (havg_zero.comp (Filter.Tendsto.atTop_div_const hmu tendsto_id)).congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun B hB ↦
      (stochReproductionNumber_eq_integral_poissonGrowthAvg β₀ hmu hB hgNN hgBdd).symm)

/-! ### 4. Existence, Uniqueness, and Threshold Coincidence of the Stationary Birth Rate -/

/-- Supercritical existence and uniqueness of the quasi-stationary birth rate $\bar{B} > 0$: for
$\mu > 0$, antitone $g_m \downarrow 0$, and $R_0 = \beta_0 g_0 / \mu^2 > 1$, there exists a unique
$B > 0$ solving the linear-fertility consistency equation $R(B; g_{\bullet}) = 1$. -/
theorem existsUnique_pos_stochStationaryBirthRate {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hR₀ : 1 < β₀ * gSeq 0 / mu ^ 2) :
    ∃! B : ℝ, 0 < B ∧
      1 = β₀ * ∫ a in Set.Ioi (0 : ℝ), stochExpectedSize gSeq B mu a * Real.exp (-(mu * a)) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  have hgBdd := bdd_of_antitone_tendsto_zero hAnti hLim
  obtain ⟨hβ₀_pos, hg0_pos⟩ := pos_params_of_R₀_gt_one hmu (hgNN 0) hR₀
  have hf_cont := continuous_poissonGrowthAvg β₀ mu hgBdd
  have hR_cont : ContinuousOn (stochReproductionNumber β₀ gSeq mu) (Set.Ioi 0) :=
    ((continuousOn_const.div (continuousOn_id.div_const mu) fun B hB ↦ (div_pos hB hmu).ne').mul
      ((intervalIntegral.continuous_primitive (fun _ _ ↦ hf_cont.intervalIntegrable (μ := volume)
        _ _) 0).comp (continuous_id.div_const mu)).continuousOn).congr
      fun B hB ↦ stochReproductionNumber_eq_integral_poissonGrowthAvg β₀ hmu hB hgNN hgBdd
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((tendsto_stochReproductionNumber_nhdsGT_zero β₀ hmu hAnti hLim).eventually (Ioi_mem_nhds hR₀)))
  set B₁ : ℝ := δ / 2; have hB₁_pos : 0 < B₁ := half_pos hδ_pos
  have hB₁_gt : 1 < stochReproductionNumber β₀ gSeq mu B₁ :=
    hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hB₁_pos]; exact half_lt_self hδ_pos) hB₁_pos
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_stochReproductionNumber_atTop_zero β₀ hmu hAnti hLim).eventually
      (Iio_mem_nhds zero_lt_one))
  obtain ⟨BRoot, hBRoot_mem, hRoot_eq⟩ := intermediate_value_Icc'
    ((lt_add_one B₁).le.trans (le_max_left (B₁ + 1) M))
    (hR_cont.mono fun _ hx ↦ hB₁_pos.trans_le hx.1)
    ⟨(hM (max (B₁ + 1) M) (le_max_right _ _)).le, hB₁_gt.le⟩
  have hStrict := strictAntiOn_stochReproductionNumber hβ₀_pos hmu hAnti hLim hg0_pos
  refine ⟨BRoot, ⟨hB₁_pos.trans_le hBRoot_mem.1, by rw [← stochReproductionNumber_def]; exact
    hRoot_eq.symm⟩, fun B ⟨hB_pos, hB_eq⟩ ↦ ?_⟩
  rw [← stochReproductionNumber_def] at hB_eq
  rcases lt_trichotomy B BRoot with hlt | rfl | hgt
  · linarith [hStrict hB_pos (hB₁_pos.trans_le hBRoot_mem.1) hlt]
  · rfl
  · linarith [hStrict (hB₁_pos.trans_le hBRoot_mem.1) hB_pos hgt]

/-- Subcritical and critical non-existence of a positive quasi-stationary birth rate: if
$\mu > 0$, $g_m \downarrow 0$, and $R_0 = \beta_0 g_0 / \mu^2 \le 1$, then no $B > 0$ solves the
linear-fertility consistency equation $R(B; g_{\bullet}) = 1$. -/
theorem not_exists_pos_stochStationaryBirthRate_of_le_one {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hR₀ : β₀ * gSeq 0 / mu ^ 2 ≤ 1) :
    ¬ ∃ B : ℝ, 0 < B ∧
      1 = β₀ * ∫ a in Set.Ioi (0 : ℝ), stochExpectedSize gSeq B mu a * Real.exp (-(mu * a)) := by
  have hgNN := nonneg_seq_of_antitone_tendsto_zero hAnti hLim
  have hgBdd := bdd_of_antitone_tendsto_zero hAnti hLim
  rintro ⟨B, hB, hEq⟩; rw [← stochReproductionNumber_def] at hEq
  rcases (hgNN 0).eq_or_lt with hg0_eq | hg0_pos
  · have hzero : ∀ m : ℕ, gSeq m = 0 := fun m ↦
      le_antisymm ((hAnti (Nat.zero_le m)).trans_eq hg0_eq.symm) (hgNN m)
    rw [stochReproductionNumber_eq_tsum_lowerIncompleteGamma β₀ hmu hB hgNN hgBdd] at hEq
    simp [hzero] at hEq
  · rcases le_or_gt β₀ 0 with hβ_le | hβ_pos
    · rw [stochReproductionNumber_eq_tsum_lowerIncompleteGamma β₀ hmu hB hgNN hgBdd] at hEq
      have htsum_nn : 0 ≤ ∑' m : ℕ, (gSeq m / (m.factorial : ℝ)) *
          TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (B / mu) :=
        tsum_nonneg fun m ↦ mul_nonneg (div_nonneg (hgNN m) (Nat.cast_nonneg _))
          (TauCeti.lowerIncompleteGamma_nonneg _ _)
      linarith [mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hβ_le (mul_pos hB hmu).le) htsum_nn]
    · have hf_strict := strictAntiOn_poissonGrowthAvg hβ_pos hmu hAnti hLim hg0_pos
      have hf_cont := continuous_poissonGrowthAvg β₀ mu hgBdd
      set L : ℝ := B / mu; have hL : 0 < L := div_pos hB hmu
      have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
        hf_cont.continuousOn continuousOn_const (fun x hx ↦ hf_strict.antitoneOn le_rfl hx.1.le
          hx.1.le) ⟨L, ⟨hL.le, le_rfl⟩, hf_strict le_rfl hL.le hL⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, poissonGrowthAvg_zero] at hlt_int
      have hR_lt : stochReproductionNumber β₀ gSeq mu B < β₀ * gSeq 0 / mu ^ 2 := by
        rw [stochReproductionNumber_eq_integral_poissonGrowthAvg β₀ hmu hB hgNN hgBdd]
        exact (mul_lt_mul_of_pos_left hlt_int (one_div_pos.mpr hL)).trans_eq
          (by field_simp [hL.ne'])
      linarith

/-- Quasi-stationary birth rate $\bar{B}(g_{\bullet})$: unique positive root of
`stochReproductionNumber β₀ gSeq mu B = 1` when one exists, and `0` otherwise. -/
def stochStationaryBirthRateSeq (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu : ℝ) : ℝ := by
  classical
  exact if h : ∃ B : ℝ, 0 < B ∧ stochReproductionNumber β₀ gSeq mu B = 1 then
    Classical.choose h else 0
theorem stochStationaryBirthRateSeq_def (β₀ : ℝ) (gSeq : ℕ → ℝ) (mu : ℝ)
    [Decidable (∃ B : ℝ, 0 < B ∧ stochReproductionNumber β₀ gSeq mu B = 1)] :
    stochStationaryBirthRateSeq β₀ gSeq mu =
      if h : ∃ B : ℝ, 0 < B ∧ stochReproductionNumber β₀ gSeq mu B = 1 then
        Classical.choose h else 0 := by
  unfold stochStationaryBirthRateSeq; congr!

/-- Area-indexed quasi-stationary birth rate
$\bar{B}(A) = \bar{B}(\{g(m/A)\}_{m\in\mathbb{N}})$. -/
def stochStationaryBirthRate (β₀ : ℝ) (g : ℝ → ℝ) (mu A : ℝ) : ℝ :=
  stochStationaryBirthRateSeq β₀ (fun m ↦ g ((m : ℝ) / A)) mu
theorem stochStationaryBirthRate_def (β₀ : ℝ) (g : ℝ → ℝ) (mu A : ℝ) : stochStationaryBirthRate
    β₀ g mu A = stochStationaryBirthRateSeq β₀ (fun m ↦ g ((m : ℝ) / A)) mu := by rfl
@[simp, grind =] theorem stochStationaryBirthRate_apply (β₀ : ℝ) (g : ℝ → ℝ) (mu A : ℝ) :
    stochStationaryBirthRate β₀ g mu A = stochStationaryBirthRateSeq β₀ (fun m ↦ g ((m : ℝ) / A))
      mu := by rfl

private lemma stochStationaryBirthRateSeq_spec {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hR₀ : 1 < β₀ * gSeq 0 / mu ^ 2) :
    0 < stochStationaryBirthRateSeq β₀ gSeq mu ∧
      stochReproductionNumber β₀ gSeq mu (stochStationaryBirthRateSeq β₀ gSeq mu) = 1 := by
  classical
  have hEx : ∃ B : ℝ, 0 < B ∧ stochReproductionNumber β₀ gSeq mu B = 1 :=
    let ⟨B, hB, hEq⟩ := (existsUnique_pos_stochStationaryBirthRate hmu hAnti hLim hR₀).exists
    ⟨B, hB, by rw [stochReproductionNumber_def, ← hEq]⟩
  rw [stochStationaryBirthRateSeq_def]; simp only [hEx, ↓reduceDIte]
  exact Classical.choose_spec hEx

/-- Positivity of `stochStationaryBirthRateSeq` when $R_0 > 1$. -/
theorem stochStationaryBirthRateSeq_pos {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ} (hmu : 0 < mu)
    (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hR₀ : 1 < β₀ * gSeq 0 / mu ^ 2) : 0 < stochStationaryBirthRateSeq β₀ gSeq mu :=
  (stochStationaryBirthRateSeq_spec hmu hAnti hLim hR₀).1

/-- Under $R_0 > 1$, `stochStationaryBirthRateSeq` solves `stochReproductionNumber = 1`. -/
theorem stochReproductionNumber_stochStationaryBirthRateSeq {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu : ℝ}
    (hmu : 0 < mu) (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hR₀ : 1 < β₀ * gSeq 0 / mu ^ 2) :
    stochReproductionNumber β₀ gSeq mu (stochStationaryBirthRateSeq β₀ gSeq mu) = 1 :=
  (stochStationaryBirthRateSeq_spec hmu hAnti hLim hR₀).2

/-- Uniqueness of `stochStationaryBirthRateSeq` among positive roots. -/
theorem stochStationaryBirthRateSeq_unique {β₀ : ℝ} {gSeq : ℕ → ℝ} {mu B : ℝ} (hmu : 0 < mu)
    (hAnti : Antitone gSeq) (hLim : Filter.Tendsto gSeq Filter.atTop (nhds 0))
    (hR₀ : 1 < β₀ * gSeq 0 / mu ^ 2) (hB : 0 < B)
    (hEq : stochReproductionNumber β₀ gSeq mu B = 1) :
    B = stochStationaryBirthRateSeq β₀ gSeq mu := by
  have hSpec := stochStationaryBirthRateSeq_spec hmu hAnti hLim hR₀
  exact (existsUnique_pos_stochStationaryBirthRate hmu hAnti hLim hR₀).unique
    ⟨hB, by rw [← stochReproductionNumber_def, hEq]⟩
    ⟨hSpec.1, by rw [← stochReproductionNumber_def, hSpec.2]⟩

private lemma antitone_seq_of_antitoneOn {g : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hAnti : AntitoneOn g (Set.Ici 0)) : Antitone (fun m : ℕ ↦ g ((m : ℝ) / A)) :=
  fun m n hmn ↦ hAnti (div_nonneg (Nat.cast_nonneg m) hA.le)
    (div_nonneg (Nat.cast_nonneg n) hA.le) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmn) hA.le)

private lemma tendsto_seq_of_tendsto {g : ℝ → ℝ} {A : ℝ} (hA : 0 < A)
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ ↦ g ((m : ℝ) / A)) Filter.atTop (nhds 0) :=
  hLim.comp (Filter.Tendsto.atTop_div_const hA tendsto_natCast_atTop_atTop)

/-- Positivity of `stochStationaryBirthRate` when $R_0 > 1$. -/
theorem stochStationaryBirthRate_pos {β₀ : ℝ} {g : ℝ → ℝ} {mu A : ℝ} (hmu : 0 < mu) (hA : 0 < A)
    (hAnti : AntitoneOn g (Set.Ici 0)) (hLim : Filter.Tendsto g Filter.atTop (nhds 0))
    (hR₀ : 1 < β₀ * g 0 / mu ^ 2) : 0 < stochStationaryBirthRate β₀ g mu A := by
  rw [stochStationaryBirthRate_def]; exact stochStationaryBirthRateSeq_pos hmu
    (antitone_seq_of_antitoneOn hA hAnti) (tendsto_seq_of_tendsto hA hLim) (by simpa using hR₀)

/-- Fixed-point property of `stochStationaryBirthRate` when $R_0 > 1$. -/
theorem stochReproductionNumber_stochStationaryBirthRate {β₀ : ℝ} {g : ℝ → ℝ} {mu A : ℝ}
    (hmu : 0 < mu) (hA : 0 < A) (hAnti : AntitoneOn g (Set.Ici 0))
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) :
    stochReproductionNumber β₀ (fun m ↦ g ((m : ℝ) / A)) mu
      (stochStationaryBirthRate β₀ g mu A) = 1 := by
  rw [stochStationaryBirthRate_def]; exact stochReproductionNumber_stochStationaryBirthRateSeq hmu
    (antitone_seq_of_antitoneOn hA hAnti) (tendsto_seq_of_tendsto hA hLim) (by simpa using hR₀)

/-- Uniqueness of `stochStationaryBirthRate` among positive roots. -/
theorem stochStationaryBirthRate_unique {β₀ : ℝ} {g : ℝ → ℝ} {mu A B : ℝ} (hmu : 0 < mu)
    (hA : 0 < A) (hAnti : AntitoneOn g (Set.Ici 0))
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) (hR₀ : 1 < β₀ * g 0 / mu ^ 2) (hB : 0 < B)
    (hEq : stochReproductionNumber β₀ (fun m ↦ g ((m : ℝ) / A)) mu B = 1) :
    B = stochStationaryBirthRate β₀ g mu A := by
  rw [stochStationaryBirthRate_def]; exact stochStationaryBirthRateSeq_unique hmu
    (antitone_seq_of_antitoneOn hA hAnti) (tendsto_seq_of_tendsto hA hLim)
    (by simpa using hR₀) hB hEq

/-- Threshold coincidence between the deterministic and stochastic models: for $\mu, A > 0$ and
strictly decreasing $g$ on $[0, \infty)$ right-continuous at $0$ with $g(z) \to 0$ as
$z \to \infty$, a positive deterministic stationary birth rate $\bar{b} > 0$ exists if and only if
a positive stochastic quasi-stationary birth rate $\bar{B} > 0$ exists. -/
theorem exists_pos_det_iff_exists_pos_stoch {β₀ : ℝ} {g : ℝ → ℝ} {mu A : ℝ} (hmu : 0 < mu)
    (hA : 0 < A) (hStrict : StrictAntiOn g (Set.Ici 0))
    (hCont0 : ContinuousWithinAt g (Set.Ici 0) 0)
    (hLim : Filter.Tendsto g Filter.atTop (nhds 0)) :
    (∃ b : ℝ, 0 < b ∧ detReproductionNumber β₀ g mu b = 1) ↔
      (∃ B : ℝ, 0 < B ∧ stochReproductionNumber β₀ (fun m ↦ g ((m : ℝ) / A)) mu B = 1) := by
  have hAnti := hStrict.antitoneOn
  have hSeqAnti := antitone_seq_of_antitoneOn hA hAnti
  have hSeqLim := tendsto_seq_of_tendsto hA hLim
  rcases lt_or_ge 1 (β₀ * g 0 / mu ^ 2) with hgt | hle
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨B, hB, hEq⟩ := (existsUnique_pos_stochStationaryBirthRate hmu hSeqAnti hSeqLim
        (by simpa using hgt)).exists
      exact ⟨B, hB, by rw [stochReproductionNumber_def, ← hEq]⟩
    · obtain ⟨b, hb, hEq⟩ :=
        (existsUnique_pos_detStationaryBirthRate hmu hAnti hCont0 hLim hgt).exists
      exact ⟨b, hb, hEq⟩
  · refine ⟨fun h ↦ absurd h (not_exists_pos_detStationaryBirthRate_of_le_one hmu hStrict hLim hle),
      fun ⟨B, hB, hEq⟩ ↦ absurd ⟨B, hB, by rw [← stochReproductionNumber_def, hEq]⟩
        (not_exists_pos_stochStationaryBirthRate_of_le_one hmu hSeqAnti hSeqLim
          (by simpa using hle))⟩

end Papers.arxiv_2404_14035

end
