module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.Setting

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.TimeMeasure

/-!
# Moment Grönwall Bounds (Lemma B.1) and Counterexamples for Strong Itô SDEs

This module establishes the stopped linear-growth `2q`-moment Grönwall theory and Appendix B.1
moment estimates for Wiltzer, Bellemare, Meger, Shafto, and Jhaveri, *Action Gaps and Advantages
in Continuous-Time Distributional Reinforcement Learning* (`arXiv:2410.11022v1`), under standard
Lean axioms:

1. **Norm, Hölder, and stopped SDE moment utilities**: row/entry bounds for the `L2Operator`
   matrix norm (`sum_sq_row_le_norm_sq`, `abs_entry_le_norm`), power-sum inequalities
   (`real_add_rpow_le`, `ennreal_add_rpow_le`, `ennreal_euclidean_enorm_rpow_le`), interval
   Hölder/time-change estimates (`setLIntegral_Ioc_rpow_le`, `lintegral_nnvolume_Ioc_le_volume_Ioc`,
   `lintegral_enorm_zero_init_sde_rpow_le`), and an interval-integrable Grönwall lemma
   (`le_mul_exp_of_le_add_mul_integral_of_intervalIntegrable`).
2. **Stopped linear-growth `2q`-moment Grönwall theorem and Lemma B.1**:
   `actionGronwallConst`, `lintegral_enorm_sub_init_rpow_le_of_linear_growth`,
   `memLp_sub_init_of_linear_growth`, `integral_norm_sub_init_rpow_le_of_linear_growth`,
   `integral_norm_actionSDE_sub_init_rpow_le`, and `integral_norm_policySDE_sub_init_rpow_le`.
3. **Canonical Wiener-space counterexamples to the literal `4 ^ (2 * q - 1)` constant**:
   `not_literal_four_pow_actionGronwall_dim5` (`n = 5`, `q = 1`, `s = 1 / 100`) and
   `not_literal_four_pow_actionGronwall_dim1` (`n = 1`, `q = 21`, `s = 1 / 100`).

## Main declarations

* `Papers.«arxiv-2410.11022».sum_sq_row_le_norm_sq`,
  `Papers.«arxiv-2410.11022».abs_entry_le_norm`,
  `Papers.«arxiv-2410.11022».real_add_rpow_le`,
  `Papers.«arxiv-2410.11022».ennreal_add_rpow_le`,
  `Papers.«arxiv-2410.11022».ennreal_euclidean_enorm_rpow_le`,
  `Papers.«arxiv-2410.11022».setLIntegral_Ioc_rpow_le`,
  `Papers.«arxiv-2410.11022».lintegral_nnvolume_Ioc_le_volume_Ioc`,
  `Papers.«arxiv-2410.11022».lintegral_enorm_zero_init_sde_rpow_le`,
  `Papers.«arxiv-2410.11022».le_mul_exp_of_le_add_mul_integral_of_intervalIntegrable`.
* `Papers.«arxiv-2410.11022».actionGronwallConst`,
  `Papers.«arxiv-2410.11022».lintegral_enorm_sub_init_rpow_le_of_linear_growth`,
  `Papers.«arxiv-2410.11022».memLp_sub_init_of_linear_growth`,
  `Papers.«arxiv-2410.11022».integral_norm_sub_init_rpow_le_of_linear_growth`,
  `Papers.«arxiv-2410.11022».integral_norm_actionSDE_sub_init_rpow_le`,
  `Papers.«arxiv-2410.11022».integral_norm_policySDE_sub_init_rpow_le`.
* `Papers.«arxiv-2410.11022».not_literal_four_pow_actionGronwall_dim5`,
  `Papers.«arxiv-2410.11022».not_literal_four_pow_actionGronwall_dim1`.

## Source correspondence

* `sections/background.tex`: `\label{eq:ito:action}`,
  `\label{eq:ito:policy:averaged}`.
* `sections/appendix/proofs.tex`: `\label{lem:action:gronwall}`.

## Formalization notes

* In `sections/appendix/proofs.tex` (`\label{lem:action:gronwall}`),
  the literal constant `C_q = 4 ^ (2 * q - 1)` omits the Euclidean dimension factor and the
  Burkholder–Davis–Gundy `2q`-moment factor (`not_literal_four_pow_actionGronwall_dim5` at
  `n = 5, q = 1` and `not_literal_four_pow_actionGronwall_dim1` at `n = 1, q = 21`). Replaced by
  `actionGronwallConst n q`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter Set TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Matrix Norm, Power-Sum, and Stopped SDE Moment Helpers -/

section Helpers

/-- Under the `L²` operator norm on `Matrix (Fin n) (Fin n) ℝ`, the Euclidean squared norm of any
row `i` is bounded by `‖M‖ ^ 2`. -/
theorem sum_sq_row_le_norm_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, (M i j) ^ 2 ≤ ‖M‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Mᵀ e
  have hv_coord : ∀ j : Fin n, v j = M i j := fun j ↦ by
    simp [v, e, Matrix.toLpLin_apply]
  have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin n, (M i j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_coord j, Real.norm_eq_abs, sq_abs]
  have htr : ‖Mᵀ‖ = ‖M‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.l2_opNorm_conjTranspose M
  have hv_le : ‖v‖ ≤ ‖M‖ := by
    calc
      ‖v‖ ≤ ‖Mᵀ‖ * ‖e‖ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Mᵀ).le_opNorm e
      _ = ‖M‖ := by rw [htr, he, mul_one]
  exact hv_sq ▸ pow_le_pow_left₀ (norm_nonneg v) hv_le 2

/-- Every matrix entry `|M i j|` is bounded by the `L²` operator norm `‖M‖`. -/
theorem abs_entry_le_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  have h1 : (M i j) ^ 2 ≤ ∑ k : Fin n, (M i k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (M i k)) (Finset.mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg M)).mp ((sq_abs (M i j)).trans_le
    (h1.trans (sum_sq_row_le_norm_sq M i)))

/-- Two-term `L^p` power-sum inequality `(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)` on
nonnegative reals for `p ≥ 1`. -/
theorem real_add_rpow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℝ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 2)) ![a, b] hp
  simpa [Fin.sum_univ_two, abs_of_nonneg ha, abs_of_nonneg hb] using h

/-- Two-term `L^p` power-sum inequality `(a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p)` in `ℝ≥0∞`
for `p ≥ 1`. -/
theorem ennreal_add_rpow_le (a b : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (a + b) ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc_ne0 : ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_cases ha : a = ⊤
  · subst ha; simp [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hc_ne0]
  · by_cases hb : b = ⊤
    · subst hb; simp [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hc_ne0]
    · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (real_add_rpow_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg hp)

/-- Euclidean `‖v‖ₑ ^ (2 * q)` bounded by `(max n 1) ^ (q - 1) * ∑ i, ‖v i‖ₑ ^ (2 * q)` for
`q ≥ 1`. -/
theorem ennreal_euclidean_enorm_rpow_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {q : ℝ} (hq : 1 ≤ q) :
    ‖v‖ₑ ^ (2 * q) ≤
      ENNReal.ofReal ((max (n : ℝ) 1) ^ (q - 1)) * ∑ i : Fin n, ‖v i‖ₑ ^ (2 * q) := by
  have hq0 : 0 < 2 * q := by positivity
  by_cases hn : n = 0
  · subst hn
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0, ENNReal.zero_rpow_of_pos hq0]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hmax : max (n : ℝ) 1 = (n : ℝ) := max_eq_left hn1
    have hreal : ‖v‖ ^ (2 * q) ≤ (n : ℝ) ^ (q - 1) * ∑ i : Fin n, ‖v i‖ ^ (2 * q) := by
      have hsq : ‖v‖ ^ (2 * q) = (∑ i : Fin n, |‖v i‖ ^ 2|) ^ q := by
        rw [Real.rpow_mul (norm_nonneg v) 2 q, Real.rpow_two, EuclideanSpace.norm_sq_eq]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (sq_nonneg _)).symm
      rw [hsq]
      refine (Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i ↦ ‖v i‖ ^ 2) hq).trans_eq ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _) 2 q]
    rw [hmax, ← eNorm_norm v, Real.eNorm_eq_ofReal (norm_nonneg v),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hq0.le]
    have hsum_eq : (∑ i : Fin n, ‖v i‖ₑ ^ (2 * q)) =
        ENNReal.ofReal (∑ i : Fin n, ‖v i‖ ^ (2 * q)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← eNorm_norm (v i), Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    rw [hsum_eq, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Hölder inequality on `Set.Ioc t₀ s`:
`(∫⁻ u in Ioc t₀ s, f u) ^ p ≤ (s - t₀) ^ (p - 1) * ∫⁻ u in Ioc t₀ s, f u ^ p` for `p ≥ 1`. -/
theorem setLIntegral_Ioc_rpow_le {t₀ s : ℝ} (hts : t₀ ≤ s) {p : ℝ} (hp : 1 ≤ p)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in Set.Ioc t₀ s, f u ∂volume) ^ p ≤
      ENNReal.ofReal ((s - t₀) ^ (p - 1)) * ∫⁻ u in Set.Ioc t₀ s, f u ^ p ∂volume := by
  rcases hp.eq_or_lt with rfl | hp_gt
  · simp
  · have hp0 : 0 < p := zero_lt_one.trans hp_gt
    have hp1 : 0 < p - 1 := sub_pos.mpr hp_gt
    let p' : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate p' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp_gt, ?_⟩
      dsimp only [p']
      field_simp [hp0.ne', hp1.ne']
      ring
    let μ := volume.restrict (Set.Ioc t₀ s)
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aemeasurable aemeasurable_const
      (g := fun _ ↦ 1)
    dsimp only [μ] at hhold
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ, Real.volume_Ioc] at hhold
    have hrpow := ENNReal.rpow_le_rpow hhold hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← ENNReal.rpow_mul] at hrpow
    have hexp : 1 / p' * p = p - 1 := by
      dsimp only [p']; field_simp [hp0.ne', hp1.ne']
    rw [hexp, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hts) hp1.le, mul_comm] at hrpow
    exact hrpow

/-- Pushforward bound converting `nnvolume` Lebesgue integrals on `(0, s.toNNReal]` into `volume`
integrals on `(t₀, s]` when the integrand vanishes on `(0, t₀]`. -/
theorem lintegral_nnvolume_Ioc_le_volume_Ioc {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s)
    (f : ℝ≥0 → ℝ≥0∞) (g : ℝ → ℝ≥0∞)
    (h0 : ∀ u ∈ Set.Ioo 0 s.toNNReal, (u : ℝ) ≤ t₀ → f u = 0)
    (hle : ∀ u ∈ Set.Ioo 0 s.toNNReal, t₀ < (u : ℝ) → f u ≤ g (u : ℝ)) :
    ∫⁻ u in Set.Ioc 0 s.toNNReal, f u ∂nnvolume ≤ ∫⁻ r in Set.Ioc t₀ s, g r ∂volume := by
  have hs0 : 0 ≤ s := ht₀.trans hts
  have hind : ∀ u : ℝ≥0,
      (Set.Ioo 0 s.toNNReal).indicator f u ≤ (Set.Ioc t₀ s).indicator g (u : ℝ) := fun u ↦ by
    by_cases hu : u ∈ Set.Ioo 0 s.toNNReal
    · rw [Set.indicator_of_mem hu]
      by_cases htu : (u : ℝ) ≤ t₀
      · rw [h0 u hu htu]; exact zero_le
      · push Not at htu
        have hus : (u : ℝ) ≤ s := by
          simpa [Real.coe_toNNReal s hs0] using (NNReal.coe_lt_coe.mpr hu.2).le
        rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨htu, hus⟩)]; exact hle u hu htu
    · rw [Set.indicator_of_notMem hu]; exact zero_le
  calc
    ∫⁻ u in Set.Ioc 0 s.toNNReal, f u ∂nnvolume
      = ∫⁻ u in Set.Ioo 0 s.toNNReal, f u ∂nnvolume := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    _ = ∫⁻ u, (Set.Ioo 0 s.toNNReal).indicator f u ∂nnvolume :=
        (lintegral_indicator measurableSet_Ioo f).symm
    _ ≤ ∫⁻ u, (Set.Ioc t₀ s).indicator g (u : ℝ) ∂nnvolume := lintegral_mono hind
    _ = ∫⁻ r, (Set.Ioc t₀ s).indicator g r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) :=
        ((MeasurableEmbedding.subtype_coe measurableSet_Ici).lintegral_map _).symm
    _ = ∫⁻ r in Set.Ici (0 : ℝ), (Set.Ioc t₀ s).indicator g r ∂volume := by rw [map_coe_nnvolume]
    _ ≤ ∫⁻ r, (Set.Ioc t₀ s).indicator g r ∂volume := setLIntegral_le_lintegral _ _
    _ = ∫⁻ r in Set.Ioc t₀ s, g r ∂volume := lintegral_indicator measurableSet_Ioc g

private lemma measurable_uncurry_of_adapted_continuous {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → E}
    (hY : Adapted ℱ Y) (hc : ∀ ω, Continuous (fun u ↦ Y u ω)) :
    Measurable (Function.uncurry Y) :=
  ((hY.stronglyAdapted.isStronglyPredictable_of_continuous hc).measurable.mono
    ℱ.predictable_le_prod le_rfl)

/-- Core `2q`-moment estimate for an `EuclideanSpace ℝ (Fin n)`-valued random vector `Y` dominated
coordinatewise by a drift integral of `g` plus a multi-Brownian Itô integral of `H i` over
`(t₀, s]`. -/
theorem lintegral_enorm_zero_init_sde_rpow_le
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) {q : ℝ} (hq : 1 ≤ q)
    {Y : Ω → EuclideanSpace ℝ (Fin n)} (hY : Measurable Y)
    {H : Fin n → Fin n → ℝ≥0 → Ω → ℝ} (hH : ∀ i j, BrownianIntegrable ℱ P (H i j))
    {g : ℝ → Ω → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hsde : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖Y ω i‖ₑ ≤
      (∫⁻ u in Set.Ioc t₀ s, g u ω ∂volume) + ‖indepMultiIto hB (H i) s.toNNReal ω‖ₑ)
    (hH0 : ∀ᵐ ω ∂P, ∀ i j : Fin n, ∀ u ∈ Set.Ioo 0 s.toNNReal, (u : ℝ) ≤ t₀ → H i j u ω = 0)
    (hH_le : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u ∈ Set.Ioo 0 s.toNNReal, t₀ < (u : ℝ) →
      ENNReal.ofReal (∑ j : Fin n, (H i j u ω) ^ 2) ≤ g (u : ℝ) ω ^ 2) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal ((max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
        ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) *
        ∫⁻ u in Set.Ioc t₀ s, (∫⁻ ω, g u ω ^ (2 * q) ∂P) ∂volume := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have h2q1 : 1 ≤ 2 * q := by linarith
  have h2q0 : 0 < 2 * q := by positivity
  let J : ℝ≥0∞ := ∫⁻ u in Set.Ioc t₀ s, (∫⁻ ω, g u ω ^ (2 * q) ∂P) ∂volume
  have hcoord : ∀ i : Fin n, ∫⁻ ω, ‖Y ω i‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
        ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) * J := fun i ↦ by
    have hpt : ∀ᵐ ω ∂P, ‖Y ω i‖ₑ ^ (2 * q) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
          ((∫⁻ u in Set.Ioc t₀ s, g u ω ∂volume) ^ (2 * q) +
            ‖indepMultiIto hB (H i) s.toNNReal ω‖ₑ ^ (2 * q)) := by
      filter_upwards [hsde] with ω hω
      exact (ENNReal.rpow_le_rpow (hω i) h2q0.le).trans (ennreal_add_rpow_le _ _ h2q1)
    have hdrift : ∫⁻ ω, (∫⁻ u in Set.Ioc t₀ s, g u ω ∂volume) ^ (2 * q) ∂P ≤
        ENNReal.ofReal ((s - t₀) ^ (2 * q - 1)) * J := by
      calc
        ∫⁻ ω, (∫⁻ u in Set.Ioc t₀ s, g u ω ∂volume) ^ (2 * q) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal ((s - t₀) ^ (2 * q - 1)) *
              (∫⁻ u in Set.Ioc t₀ s, g u ω ^ (2 * q) ∂volume) ∂P :=
            lintegral_mono fun ω ↦
              setLIntegral_Ioc_rpow_le hts h2q1 (hg.comp (measurable_id.prodMk measurable_const))
        _ = ENNReal.ofReal ((s - t₀) ^ (2 * q - 1)) *
              ∫⁻ ω, (∫⁻ u in Set.Ioc t₀ s, g u ω ^ (2 * q) ∂volume) ∂P :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal ((s - t₀) ^ (2 * q - 1)) * J := by
            congr 1
            exact lintegral_lintegral_swap
              ((Measurable.pow_const hg (2 * q)).comp measurable_swap).aemeasurable
    have hmart : ∫⁻ ω, ‖indepMultiIto hB (H i) s.toNNReal ω‖ₑ ^ (2 * q) ∂P ≤
        ENNReal.ofReal (bdgConst (2 * q) * (s - t₀) ^ (q - 1)) * J := by
      have hqv_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (multiItoQuadVar (H i) s.toNNReal ω) ^ q ≤
          ENNReal.ofReal ((s - t₀) ^ (q - 1)) *
            ∫⁻ u in Set.Ioc t₀ s, g u ω ^ (2 * q) ∂volume := by
        filter_upwards [hH0, hH_le] with ω h0 hle
        have hqv_le : ENNReal.ofReal (multiItoQuadVar (H i) s.toNNReal ω) ≤
            ∫⁻ u in Set.Ioc t₀ s, g u ω ^ 2 ∂volume := by
          have h1 : ENNReal.ofReal (multiItoQuadVar (H i) s.toNNReal ω) ≤
              ∑ j : Fin n, ∫⁻ u in Set.Ioc 0 s.toNNReal,
                ENNReal.ofReal ((H i j u ω) ^ 2) ∂nnvolume := by
            rw [multiItoQuadVar_apply,
              ENNReal.ofReal_sum_of_nonneg fun j _ ↦ itoQuadVar_nonneg _ _ _]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [itoQuadVar_apply]
            refine (Real.ofReal_le_eNorm _).trans
              ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_))
            rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
          have h2 : (∑ j : Fin n, ∫⁻ u in Set.Ioc 0 s.toNNReal,
              ENNReal.ofReal ((H i j u ω) ^ 2) ∂nnvolume) =
              ∫⁻ u in Set.Ioc 0 s.toNNReal,
                ENNReal.ofReal (∑ j : Fin n, (H i j u ω) ^ 2) ∂nnvolume := by
            have hmeas_j : ∀ j : Fin n,
                Measurable (fun u ↦ ENNReal.ofReal ((H i j u ω) ^ 2)) := fun j ↦
              (Measurable.pow_const
                (((hH i j).isStronglyPredictable.measurable.mono ℱ.predictable_le_prod
                  le_rfl).comp (measurable_id.prodMk measurable_const)) 2).ennreal_ofReal
            rw [← lintegral_finsetSum Finset.univ fun j _ ↦ hmeas_j j]
            refine lintegral_congr fun u ↦ ?_
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sq_nonneg _]
          refine (h1.trans_eq h2).trans
            (lintegral_nnvolume_Ioc_le_volume_Ioc ht₀ hts _ (fun r ↦ g r ω ^ 2)
              (fun u hu htu ↦ ?_) (fun u hu htu ↦ hle i u hu htu))
          rw [Finset.sum_eq_zero fun j _ ↦ by rw [h0 i j u hu htu, zero_pow two_ne_zero],
            ENNReal.ofReal_zero]
        have hg2_meas : Measurable (fun r ↦ g r ω ^ 2) :=
          (hg.comp (measurable_id.prodMk measurable_const)).pow_const 2
        refine (ENNReal.rpow_le_rpow hqv_le (zero_lt_one.trans_le hq).le).trans ?_
        refine (setLIntegral_Ioc_rpow_le hts hq hg2_meas).trans_eq ?_
        congr 2; ext u
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat]
      calc
        ∫⁻ ω, ‖indepMultiIto hB (H i) s.toNNReal ω‖ₑ ^ (2 * q) ∂P
          ≤ ENNReal.ofReal (bdgConst (2 * q)) *
              ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar (H i) s.toNNReal ω) ^ (2 * q / 2) ∂P :=
            lintegral_enorm_indepMultiIto_rpow_le hB hc (hH i) s.toNNReal h2q0
        _ = ENNReal.ofReal (bdgConst (2 * q)) *
              ∫⁻ ω, ENNReal.ofReal (multiItoQuadVar (H i) s.toNNReal ω) ^ q ∂P := by
            rw [mul_div_cancel_left₀ q two_ne_zero]
        _ ≤ ENNReal.ofReal (bdgConst (2 * q)) *
              (ENNReal.ofReal ((s - t₀) ^ (q - 1)) *
                ∫⁻ ω, (∫⁻ u in Set.Ioc t₀ s, g u ω ^ (2 * q) ∂volume) ∂P) := by
            gcongr
            exact (lintegral_mono_ae hqv_ae).trans_eq
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ = ENNReal.ofReal (bdgConst (2 * q) * (s - t₀) ^ (q - 1)) * J := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (bdgConst_nonneg _)]
            congr 1
            exact lintegral_lintegral_swap
              ((Measurable.pow_const hg (2 * q)).comp measurable_swap).aemeasurable
    have hdt0 : 0 ≤ (s - t₀) ^ (2 * q - 1) := Real.rpow_nonneg (sub_nonneg.mpr hts) _
    have hdt1 : 0 ≤ (s - t₀) ^ (q - 1) := Real.rpow_nonneg (sub_nonneg.mpr hts) _
    have hbdg_nn : 0 ≤ bdgConst (2 * q) := bdgConst_nonneg _
    have hsum_le : (s - t₀) ^ (2 * q - 1) + bdgConst (2 * q) * (s - t₀) ^ (q - 1) ≤
        (1 + bdgConst (2 * q)) * ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1)) := by nlinarith
    have hg_int_meas : Measurable (fun ω ↦ (∫⁻ u in Set.Ioc t₀ s, g u ω ∂volume) ^ (2 * q)) :=
      Measurable.pow_const ((hg.comp measurable_swap).lintegral_prod_right') (2 * q)
    calc
      ∫⁻ ω, ‖Y ω i‖ₑ ^ (2 * q) ∂P
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
            ((∫⁻ ω, (∫⁻ u in Set.Ioc t₀ s, g u ω ∂volume) ^ (2 * q) ∂P) +
              ∫⁻ ω, ‖indepMultiIto hB (H i) s.toNNReal ω‖ₑ ^ (2 * q) ∂P) := by
          refine (lintegral_mono_ae hpt).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr; exact (lintegral_add_left hg_int_meas _).le
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1)) *
            (ENNReal.ofReal ((s - t₀) ^ (2 * q - 1)) * J +
              ENNReal.ofReal (bdgConst (2 * q) * (s - t₀) ^ (q - 1)) * J) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) *
            ((s - t₀) ^ (2 * q - 1) + bdgConst (2 * q) * (s - t₀) ^ (q - 1))) * J := by
          rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add hdt0 (mul_nonneg hbdg_nn hdt1),
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
            ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) * J := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  have hYi_meas : ∀ i : Fin n, Measurable (fun ω ↦ ‖Y ω i‖ₑ ^ (2 * q)) := fun i ↦
    Measurable.pow_const
      (Measurable.eNorm (Measurable.comp
        (Continuous.measurable (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) i)))
        hY))
      (2 * q)
  have hcard_le : (n : ℝ) * (max (n : ℝ) 1) ^ (q - 1) ≤ (max (n : ℝ) 1) ^ q := by
    have hm_pos : 0 < max (n : ℝ) 1 := by positivity
    calc
      (n : ℝ) * (max (n : ℝ) 1) ^ (q - 1)
        ≤ max (n : ℝ) 1 * (max (n : ℝ) 1) ^ (q - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = (max (n : ℝ) 1) ^ (1 : ℝ) * (max (n : ℝ) 1) ^ (q - 1) := by rw [Real.rpow_one]
      _ = (max (n : ℝ) 1) ^ q := by rw [← Real.rpow_add hm_pos, add_sub_cancel]
  have hdt_nn : 0 ≤ (s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1) :=
    add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _) (Real.rpow_nonneg (sub_nonneg.mpr hts) _)
  calc
    ∫⁻ ω, ‖Y ω‖ₑ ^ (2 * q) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((max (n : ℝ) 1) ^ (q - 1)) *
          ∑ i : Fin n, ‖Y ω i‖ₑ ^ (2 * q) ∂P :=
        lintegral_mono fun ω ↦ ennreal_euclidean_enorm_rpow_le (Y ω) hq
    _ = ENNReal.ofReal ((max (n : ℝ) 1) ^ (q - 1)) *
          ∑ i : Fin n, ∫⁻ ω, ‖Y ω i‖ₑ ^ (2 * q) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum Finset.univ fun i _ ↦ hYi_meas i]
    _ ≤ ENNReal.ofReal ((max (n : ℝ) 1) ^ (q - 1)) *
          ∑ _i : Fin n, ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
            ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) * J := by
        gcongr with i; exact hcoord i
    _ = ENNReal.ofReal ((max (n : ℝ) 1) ^ (q - 1) * ((n : ℝ) *
          ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
            ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))))) * J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← mul_assoc (ENNReal.ofReal (n : ℝ)),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
          ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) * J := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        calc
          (max (n : ℝ) 1) ^ (q - 1) * ((n : ℝ) *
              ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
                ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))))
            = ((n : ℝ) * (max (n : ℝ) 1) ^ (q - 1)) *
                ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
                  ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) := by ring
          _ ≤ (max (n : ℝ) 1) ^ q *
                ((2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
                  ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1))) :=
              mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (mul_nonneg (by positivity)
                (by linarith [bdgConst_nonneg (2 * q)])) hdt_nn)
          _ = (max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
                ((s - t₀) ^ (2 * q - 1) + (s - t₀) ^ (q - 1)) := by ring

/-- Integral Grönwall inequality for an interval-integrable (not necessarily continuous) function
`φ` on `[a, b]`. -/
theorem le_mul_exp_of_le_add_mul_integral_of_intervalIntegrable
    {φ : ℝ → ℝ} {a b c K : ℝ} (hab : a ≤ b) (hφ : IntervalIntegrable φ volume a b)
    (hK : 0 ≤ K) (h : ∀ r ∈ Set.Icc a b, φ r ≤ c + K * ∫ u in a..r, φ u) :
    ∀ r ∈ Set.Icc a b, φ r ≤ c * Real.exp (K * (r - a)) := by
  let G : ℝ → ℝ := fun r ↦ c + K * ∫ u in a..r, φ u
  have hint : IntegrableOn φ (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]; exact hφ.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hG_cont : ContinuousOn G (Set.Icc a b) := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    simpa [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint
  have hG_ineq : ∀ r ∈ Set.Icc a b, G r ≤ c + K * ∫ u in a..r, G u := fun r hr ↦ by
    have hφ_ar : IntervalIntegrable φ volume a r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr
        (hφ.1.mono_set (Set.Ioc_subset_Ioc_right hr.2))
    have hG_ar : IntervalIntegrable G volume a r :=
      (hG_cont.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hmono := intervalIntegral.integral_mono_on hr.1 hφ_ar hG_ar
      fun u hu ↦ h u ⟨hu.1, hu.2.trans hr.2⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hK)
  intro r hr
  exact (h r hr).trans (TauCeti.le_mul_exp_of_le_add_mul_integral hG_cont hK hG_ineq r hr)

end Helpers

/-! ### 2. Linear-Growth `2q`-Moment Grönwall Theorem and Lemma B.1 -/

section MomentGronwallAndLemmaB1

/-- Dimension- and moment-order-dependent Grönwall constant for `2q`-moments of linear-growth
`n`-dimensional Itô SDEs (repairing the literal `4 ^ (2 * q - 1)` constant in Lemma B.1). -/
noncomputable def actionGronwallConst (n : ℕ) (q : ℝ) : ℝ :=
  (max (n : ℝ) 1) ^ q * (4 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q))

/-- Definitional expansion of `actionGronwallConst`. -/
theorem actionGronwallConst_def (n : ℕ) (q : ℝ) :
    actionGronwallConst n q =
      (max (n : ℝ) 1) ^ q * (4 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) := by rfl

/-- `actionGronwallConst n q` is strictly positive for all `q ≥ 1`. -/
theorem actionGronwallConst_pos {n : ℕ} {q : ℝ} (_hq : 1 ≤ q) :
    0 < actionGronwallConst n q := by
  rw [actionGronwallConst_def]
  exact mul_pos (mul_pos (by positivity) (by positivity)) (by linarith [bdgConst_pos (2 * q)])

private lemma rpow_two_mul_sub_one_add_mul {Δ q : ℝ} (hΔ : 0 ≤ Δ) (hq : 1 ≤ q) :
    (Δ ^ (2 * q - 1) + Δ ^ (q - 1)) * Δ = (Δ ^ q + 1) * Δ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · rw [mul_zero, Real.zero_rpow hq0.ne', mul_zero]
  · have h1 : Δ ^ (2 * q - 1) * Δ = Δ ^ (2 * q) := by
      rw [← Real.rpow_add_one hΔ_pos.ne', sub_add_cancel]
    have h2 : Δ ^ (q - 1) * Δ = Δ ^ q := by
      rw [← Real.rpow_add_one hΔ_pos.ne', sub_add_cancel]
    have h3 : Δ ^ (2 * q) = Δ ^ q * Δ ^ q := by
      rw [← Real.rpow_add hΔ_pos]; ring_nf
    rw [add_mul, h1, h2, h3]; ring

private lemma stopped_norm_hittingAfter_le {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {a : ℝ≥0} {R : ℝ}
    (hc : ∀ ω, Continuous (fun u ↦ Z u ω)) (ha0 : ∀ u ≤ a, ∀ ω, Z u ω = 0) (hR : 0 < R)
    (u : ℝ≥0) (ω : Ω) :
    stoppedProcess Z (hittingAfter Z (Set.Ici R) a) u ω ≤ R := by
  let τ := hittingAfter Z (Set.Ici R) a
  by_cases hlt : (u : WithTop ℝ≥0) < τ ω
  · rw [stoppedProcess_eq_of_le hlt.le]
    by_cases hau : a ≤ u
    · by_contra hge; push Not at hge
      exact not_le_of_gt hlt (hittingAfter_le_of_mem hau (Set.mem_Ici.mpr hge.le))
    · push Not at hau; rw [ha0 u hau.le ω]; exact hR.le
  · push Not at hlt
    rw [stoppedProcess_eq_of_ge hlt]
    obtain ⟨v, hv_eq, hav, _⟩ := isClosed_Ici.exists_hittingAfter_eq (hc ω)
      (ne_top_of_le_ne_top WithTop.coe_ne_top hlt)
    rw [show (τ ω).untopA = v by dsimp only [τ]; rw [hv_eq]; rfl]
    by_contra hgt; push Not at hgt
    have hav_lt : (a : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr
      (hav.lt_of_ne fun h ↦ by linarith [h ▸ ha0 a le_rfl ω])
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const (hc ω)) v hgt
    let w : ℝ≥0 := max a ((v : ℝ) - δ / 2).toNNReal
    have hw_coe : (w : ℝ) = max (a : ℝ) (max ((v : ℝ) - δ / 2) 0) := by
      simp [w, Real.coe_toNNReal']
    have hwv : w < v := NNReal.coe_lt_coe.mp (by rw [hw_coe]; simp [hav_lt, hδ,
      show (0 : ℝ) < (v : ℝ) from (NNReal.coe_nonneg a).trans_lt hav_lt])
    have hdist : dist w v < δ := by
      rw [NNReal.dist_eq, abs_lt, hw_coe]
      have h1 : (v : ℝ) - δ / 2 ≤ max (a : ℝ) (max ((v : ℝ) - δ / 2) 0) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have h2 : max (a : ℝ) (max ((v : ℝ) - δ / 2) 0) < (v : ℝ) :=
        max_lt hav_lt (max_lt (by linarith) ((NNReal.coe_nonneg a).trans_lt hav_lt))
      constructor <;> linarith
    exact not_lt_of_ge (hv_eq ▸ hittingAfter_le_of_mem (le_max_left _ _)
      (Set.mem_Ici.mpr (le_of_lt (hball hdist)))) (WithTop.coe_lt_coe.mpr hwv)

/-- `ℝ≥0∞` Lebesgue integral `2q`-moment Grönwall bound for linear-growth strong Itô SDE
solutions, proved via stopping at `hittingAfter (‖X - x‖) [R, ∞)` and Fatou's lemma. -/
theorem lintegral_enorm_sub_init_rpow_le_of_linear_growth
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X) {K : ℝ} (hK : 0 < K)
    (hb₀ : ∀ r y, ‖b₀ r y‖ ≤ K * (1 + ‖y‖)) (hσ₀ : ∀ r y, ‖σ₀ r y‖ ≤ K * (1 + ‖y‖))
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    ∫⁻ ω, ‖X s ω - x‖ₑ ^ (2 * q) ∂P ≤
      ENNReal.ofReal (actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q *
        Real.exp (actionGronwallConst n q * K ^ (2 * q) *
          ((s - t) ^ q + 1) * (s - t) ^ q)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have ht0 : 0 ≤ t := hX.nonneg_init
  have h2q0 : 0 < 2 * q := by positivity
  have h2q1 : 1 ≤ 2 * q := by linarith
  let X_ext : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun u ω ↦ X (max t (u : ℝ)) ω - X t ω
  have hX_ext_adap : Adapted ℱ X_ext := fun u ↦ by
    by_cases htu : t ≤ (u : ℝ)
    · have ht_le_u : t.toNNReal ≤ u := by
        simpa [Real.toNNReal_coe] using Real.toNNReal_mono htu
      have hm1 : Measurable[ℱ u] (X (max t (u : ℝ))) := by
        simpa [max_eq_right htu] using hX.measurable_eval u htu
      have hm2 : Measurable[ℱ u] (X t) := by
        have h := (hX.measurable_eval t.toNNReal
          (by simp [Real.coe_toNNReal t ht0])).mono (ℱ.mono ht_le_u) le_rfl
        simpa [Real.coe_toNNReal t ht0] using h
      exact hm1.sub hm2
    · push Not at htu
      have hzero : X_ext u = fun _ ↦ 0 := by ext ω; simp [X_ext, max_eq_left htu.le]
      rw [hzero]; exact measurable_const
  have hX_ext_cont : ∀ ω, Continuous (fun u ↦ X_ext u ω) := fun ω ↦
    ((hX.continuousOn ω).comp_continuous (continuous_const.max NNReal.continuous_coe)
      fun _ ↦ le_max_left _ _).sub continuous_const
  let Z : ℝ≥0 → Ω → ℝ := fun u ω ↦ ‖X_ext u ω‖
  have hZ_adap : Adapted ℱ Z := fun u ↦ continuous_norm.measurable.comp (hX_ext_adap u)
  have hZ_cont : ∀ ω, Continuous (fun u ↦ Z u ω) := fun ω ↦ continuous_norm.comp (hX_ext_cont ω)
  have hZ_zero : ∀ u ≤ t.toNNReal, ∀ ω, Z u ω = 0 := fun u hu ω ↦ by
    have htu : (u : ℝ) ≤ t := by simpa [Real.coe_toNNReal t ht0] using NNReal.coe_le_coe.mpr hu
    simp [Z, X_ext, max_eq_left htu]
  let RHS : ℝ := actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
    ((s - t) ^ q + 1) * (s - t) ^ q *
    Real.exp (actionGronwallConst n q * K ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q)
  have hstopped_bound : ∀ R : ℝ, 0 < R →
      ∫⁻ ω, ‖stoppedProcess X_ext (hittingAfter Z (Set.Ici R) t.toNNReal) s.toNNReal ω‖ₑ ^
        (2 * q) ∂P ≤ ENNReal.ofReal RHS := fun R hR ↦ by
    let τ := hittingAfter Z (Set.Ici R) t.toNNReal
    have hτ : IsStoppingTime ℱ τ :=
      hZ_adap.isStoppingTime_hittingAfter_of_isClosed hZ_cont isClosed_Ici t.toNNReal
    let Y_R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := stoppedProcess X_ext τ
    have hYR_prog : IsStronglyProgressive ℱ Y_R :=
      (hX_ext_adap.stronglyAdapted.isStronglyProgressive_of_continuous hX_ext_cont).stoppedProcess
        hτ
    have hYR_adap : Adapted ℱ Y_R := hYR_prog.stronglyAdapted.adapted
    have hYR_cont : ∀ ω, Continuous (fun u ↦ Y_R u ω) :=
      fun ω ↦ continuous_stoppedProcess (hX_ext_cont ω) τ
    have hYR_le : ∀ u ω, ‖Y_R u ω‖ ≤ R := fun u ω ↦
      stopped_norm_hittingAfter_le hZ_cont hZ_zero hR u ω
    let H_R : Fin n → Fin n → ℝ≥0 → Ω → ℝ := fun i j u ω ↦
      if (u : WithTop ℝ≥0) ≤ τ ω then itoDiffIntegrand t σ₀ X i j u ω else 0
    have hHR_bi : ∀ i j : Fin n, BrownianIntegrable ℱ P (H_R i j) := fun i j ↦ by
      have hpred : IsStronglyPredictable ℱ (H_R i j) :=
        (hX.locallyBrownianIntegrable i j).isStronglyPredictable.ite_le hτ
      refine ⟨hpred, fun S ↦ ?_⟩
      refine MemLp.of_bound
        ((hpred.measurable.mono ℱ.predictable_le_prod le_rfl).aestronglyMeasurable)
        (K * (1 + ‖x‖ + R)) ?_
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      have hinit_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure S).prod P), X t p.2 = x :=
        (Measure.quasiMeasurePreserving_snd (μ := timeMeasure S) (ν := P)).ae hX.init_ae_eq
      filter_upwards [hinit_prod] with ⟨u, ω⟩ hxt
      simp only [Function.uncurry_apply_pair, H_R, itoDiffIntegrand_apply]
      split_ifs with h1 h2
      · have hnorm_u : ‖X (u : ℝ) ω - X t ω‖ ≤ R := by
          have hmax : max t (u : ℝ) = (u : ℝ) := max_eq_right h2.le
          have hsp : Y_R u ω = X (u : ℝ) ω - X t ω := by
            dsimp only [Y_R]
            rw [stoppedProcess_eq_of_le h1]
            simp [X_ext, hmax]
          simpa [← hsp] using hYR_le u ω
        have hnorm_X : ‖X (u : ℝ) ω‖ ≤ ‖x‖ + R := by
          calc
            ‖X (u : ℝ) ω‖ = ‖X t ω + (X (u : ℝ) ω - X t ω)‖ := by rw [add_sub_cancel]
            _ ≤ ‖X t ω‖ + ‖X (u : ℝ) ω - X t ω‖ := norm_add_le _ _
            _ ≤ ‖x‖ + R := by dsimp only at hxt; rw [hxt] at hnorm_u; rw [hxt]; linarith
        calc
          ‖σ₀ (u : ℝ) (X (u : ℝ) ω) i j‖ ≤ ‖σ₀ (u : ℝ) (X (u : ℝ) ω)‖ := by
            rw [Real.norm_eq_abs]; exact abs_entry_le_norm _ i j
          _ ≤ K * (1 + ‖X (u : ℝ) ω‖) := hσ₀ (u : ℝ) _
          _ ≤ K * (1 + ‖x‖ + R) := by nlinarith
      · rw [norm_zero]; positivity
      · rw [norm_zero]; positivity
    let φ : ℝ → ℝ := fun r ↦ ∫ ω, ‖Y_R r.toNNReal ω‖ ^ (2 * q) ∂P
    have hYR_joint : Measurable (Function.uncurry Y_R) :=
      measurable_uncurry_of_adapted_continuous hYR_adap hYR_cont
    have hφ_meas : Measurable φ := by
      have hm : Measurable (fun p : ℝ × Ω ↦ ‖Y_R p.1.toNNReal p.2‖ ^ (2 * q)) :=
        Measurable.pow_const
          (Measurable.norm (hYR_joint.comp (measurable_real_toNNReal.prodMap measurable_id)))
          (2 * q)
      exact hm.stronglyMeasurable.integral_prod_right' |>.measurable
    have hφ_bdd : ∀ r, ‖φ r‖ ≤ R ^ (2 * q) := fun r ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ by positivity)]
      calc
        ∫ ω, ‖Y_R r.toNNReal ω‖ ^ (2 * q) ∂P ≤ ∫ _ω, R ^ (2 * q) ∂P :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (integrable_const _)
            (.of_forall fun ω ↦ Real.rpow_le_rpow (norm_nonneg _) (hYR_le _ ω) h2q0.le)
        _ = R ^ (2 * q) := by simp
    have hφ_int : IntervalIntegrable φ volume t s :=
      ⟨Integrable.of_bound hφ_meas.aestronglyMeasurable (R ^ (2 * q)) (.of_forall hφ_bdd),
        Integrable.of_bound hφ_meas.aestronglyMeasurable (R ^ (2 * q)) (.of_forall hφ_bdd)⟩
    let g : ℝ → Ω → ℝ≥0∞ :=
      fun u ω ↦ ENNReal.ofReal (K * ((1 + ‖x‖) + ‖Y_R u.toNNReal ω‖))
    have hg_meas : Measurable (Function.uncurry g) :=
      (((hYR_joint.comp (measurable_real_toNNReal.prodMap measurable_id)).norm.const_add
        (1 + ‖x‖)).const_mul K).ennreal_ofReal
    have hindist : ∀ i : Fin n,
        stoppedProcess (multiLocalItoIntegral hB (itoDiffIntegrand t σ₀ X i)) τ ≡ᵐ[P]
          indepMultiIto hB (H_R i) := fun i ↦ by
      have h1 := hB.stoppedProcess_multiLocalItoIntegral_indist hc
        (hX.locallyBrownianIntegrable i) hτ
      have h2 := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hc (hHR_bi i)
      filter_upwards [h1, h2] with ω hω1 hω2 u
      exact (hω1 u).trans (hω2 u)
    let C₀ : ℝ := actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
      ((s - t) ^ q + 1) * (s - t) ^ q
    let K₀ : ℝ := actionGronwallConst n q * K ^ (2 * q) *
      ((s - t) ^ (2 * q - 1) + (s - t) ^ (q - 1))
    have hφ_step : ∀ r ∈ Set.Icc t s, φ r ≤ C₀ + K₀ * ∫ u in t..r, φ u := fun r hr ↦ by
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hsde_r : ∀ᵐ ω ∂P, ∀ i : Fin n, ‖Y_R r.toNNReal ω i‖ₑ ≤
          (∫⁻ u in Set.Ioc t r, g u ω ∂volume) +
            ‖indepMultiIto hB (H_R i) r.toNNReal ω‖ₑ := by
        filter_upwards [hX.init_ae_eq, hX.ae_forall_ge_sde hc,
          ae_all_iff.mpr hindist] with ω hxt hsde hind i
        let v : ℝ≥0 := (min (r.toNNReal : WithTop ℝ≥0) (τ ω)).untopA
        have htv : t ≤ (v : ℝ) := by
          have hle1 : (t.toNNReal : WithTop ℝ≥0) ≤ min (r.toNNReal : WithTop ℝ≥0) (τ ω) :=
            le_min (WithTop.coe_le_coe.mpr (Real.toNNReal_mono hr.1)) (le_hittingAfter ω)
          have hv_ge : t.toNNReal ≤ v := by
            have hfin : min (r.toNNReal : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
              ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
            exact (WithTop.le_untopA_iff hfin).mpr hle1
          simpa [Real.coe_toNNReal t ht0] using NNReal.coe_le_coe.mpr hv_ge
        have hvr : (v : ℝ) ≤ r := by
          have hv_le : v ≤ r.toNNReal := by
            have hfin : min (r.toNNReal : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
              ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
            exact (WithTop.untopA_le_iff hfin).mpr (min_le_left _ _)
          simpa [Real.coe_toNNReal r hr0] using NNReal.coe_le_coe.mpr hv_le
        have hYR_eq : Y_R r.toNNReal ω i = (X (v : ℝ) ω - x) i := by
          change (X (max t (v : ℝ)) ω - X t ω) i = _
          rw [max_eq_right htv, hxt]
        have hsde_v := hsde (v : ℝ) htv i
        have hsub : (X (v : ℝ) ω - x) i = (∫ u in t..(v : ℝ), b₀ u (X u ω) i) +
            indepMultiIto hB (H_R i) r.toNNReal ω := by
          have hm : multiLocalItoIntegral hB (itoDiffIntegrand t σ₀ X i)
              ((v : ℝ).toNNReal) ω = indepMultiIto hB (H_R i) r.toNNReal ω := by
            rw [Real.toNNReal_coe]
            exact hind i r.toNNReal
          simp only [PiLp.sub_apply]
          linarith [hsde_v, hm]
        rw [hYR_eq, hsub]
        refine (eNorm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [intervalIntegral.integral_of_le htv]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
          (.of_forall fun u hu ↦ ?_))).trans
          (lintegral_mono_set (Set.Ioc_subset_Ioc_right hvr))
        have hu0 : 0 ≤ u := ht0.trans hu.1.le
        have hu_tau : (u.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
          have huv : u.toNNReal ≤ v := by
            simpa [Real.toNNReal_coe] using Real.toNNReal_mono hu.2
          have hfin : min (r.toNNReal : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
            ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
          exact (WithTop.coe_le_coe.mpr huv).trans
            (((WithTop.le_untopA_iff hfin).mp le_rfl).trans (min_le_right _ _))
        have hsp_u : Y_R u.toNNReal ω = X u ω - x := by
          change stoppedProcess X_ext τ u.toNNReal ω = _
          rw [stoppedProcess_eq_of_le hu_tau]
          simp [X_ext, Real.coe_toNNReal u hu0, max_eq_right hu.1.le, hxt]
        have hbu : ‖b₀ u (X u ω) i‖ ≤ K * ((1 + ‖x‖) + ‖Y_R u.toNNReal ω‖) := by
          have htri : ‖X u ω‖ ≤ ‖x‖ + ‖X u ω - x‖ := by
            calc
              ‖X u ω‖ = ‖X t ω + (X u ω - X t ω)‖ := by rw [add_sub_cancel]
              _ ≤ ‖X t ω‖ + ‖X u ω - X t ω‖ := norm_add_le _ _
              _ = ‖x‖ + ‖X u ω - x‖ := by rw [hxt]
          calc
            ‖b₀ u (X u ω) i‖ ≤ ‖b₀ u (X u ω)‖ := PiLp.norm_apply_le _ i
            _ ≤ K * (1 + ‖X u ω‖) := hb₀ u (X u ω)
            _ ≤ K * (1 + (‖x‖ + ‖X u ω - x‖)) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl htri) hK.le
            _ = K * ((1 + ‖x‖) + ‖Y_R u.toNNReal ω‖) := by rw [hsp_u]; ring
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal hbu
      have hH0 : ∀ᵐ ω ∂P, ∀ i j : Fin n, ∀ u ∈ Set.Ioo 0 r.toNNReal,
          (u : ℝ) ≤ t → H_R i j u ω = 0 :=
        .of_forall fun ω i j u _ htu ↦ by
          simp only [H_R, itoDiffIntegrand_apply, not_lt.mpr htu, ↓reduceIte]
          split_ifs <;> rfl
      have hH_le : ∀ᵐ ω ∂P, ∀ i : Fin n, ∀ u ∈ Set.Ioo 0 r.toNNReal, t < (u : ℝ) →
          ENNReal.ofReal (∑ j : Fin n, (H_R i j u ω) ^ 2) ≤ g (u : ℝ) ω ^ 2 := by
        filter_upwards [hX.init_ae_eq] with ω hxt i u _ htu
        simp only [H_R, itoDiffIntegrand_apply, g, htu, ↓reduceIte]
        by_cases htau : (u : WithTop ℝ≥0) ≤ τ ω
        · simp only [htau, ↓reduceIte, Real.toNNReal_coe]
          have hsp_u : Y_R u ω = X (u : ℝ) ω - x := by
            change stoppedProcess X_ext τ u ω = _
            rw [stoppedProcess_eq_of_le htau]
            simp [X_ext, max_eq_right htu.le, hxt]
          have htri : ‖X (u : ℝ) ω‖ ≤ ‖x‖ + ‖X (u : ℝ) ω - x‖ := by
            calc
              ‖X (u : ℝ) ω‖ = ‖X t ω + (X (u : ℝ) ω - X t ω)‖ := by rw [add_sub_cancel]
              _ ≤ ‖X t ω‖ + ‖X (u : ℝ) ω - X t ω‖ := norm_add_le _ _
              _ = ‖x‖ + ‖X (u : ℝ) ω - x‖ := by rw [hxt]
          have hrow : ∑ j : Fin n, (σ₀ (u : ℝ) (X (u : ℝ) ω) i j) ^ 2 ≤
              (K * ((1 + ‖x‖) + ‖Y_R u ω‖)) ^ 2 := by
            refine (sum_sq_row_le_norm_sq _ i).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
            calc
              ‖σ₀ (u : ℝ) (X (u : ℝ) ω)‖ ≤ K * (1 + ‖X (u : ℝ) ω‖) := hσ₀ _ _
              _ ≤ K * (1 + (‖x‖ + ‖X (u : ℝ) ω - x‖)) :=
                  mul_le_mul_of_nonneg_left (add_le_add le_rfl htri) hK.le
              _ = K * ((1 + ‖x‖) + ‖Y_R u ω‖) := by rw [hsp_u]; ring
          rw [← ENNReal.ofReal_pow (by positivity)]
          exact ENNReal.ofReal_le_ofReal hrow
        · simp only [htau, ↓reduceIte, zero_pow two_ne_zero, Finset.sum_const_zero,
            ENNReal.ofReal_zero, zero_le]
      have hmain := lintegral_enorm_zero_init_sde_rpow_le hB hc ht0 hr.1 hq
        ((hYR_adap r.toNNReal).mono (ℱ.le r.toNNReal) le_rfl) hHR_bi hg_meas hsde_r hH0 hH_le
      have hg_bound : ∀ u, ∫⁻ ω, g u ω ^ (2 * q) ∂P ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
            ((1 + ‖x‖) ^ (2 * q) + φ u)) := fun u ↦ by
        have hgu_le : ∀ ω, g u ω ^ (2 * q) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q)) *
              (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) + ‖Y_R u.toNNReal ω‖ₑ ^ (2 * q)) := fun ω ↦ by
          dsimp only [g]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h2q0.le]
          have hadd := real_add_rpow_le (by positivity : 0 ≤ 1 + ‖x‖)
            (norm_nonneg (Y_R u.toNNReal ω)) h2q1
          have hmul : (K * ((1 + ‖x‖) + ‖Y_R u.toNNReal ω‖)) ^ (2 * q) ≤
              (2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
                ((1 + ‖x‖) ^ (2 * q) + ‖Y_R u.toNNReal ω‖ ^ (2 * q)) := by
            rw [Real.mul_rpow hK.le (by positivity)]; nlinarith [Real.rpow_pos_of_pos hK (2 * q)]
          rw [← eNorm_norm (Y_R u.toNNReal ω), Real.eNorm_eq_ofReal (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2q0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hmul
        calc
          ∫⁻ ω, g u ω ^ (2 * q) ∂P
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q)) *
                (ENNReal.ofReal ((1 + ‖x‖) ^ (2 * q)) +
                  ∫⁻ ω, ‖Y_R u.toNNReal ω‖ₑ ^ (2 * q) ∂P) := by
              refine (lintegral_mono hgu_le).trans ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left measurable_const]; simp
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
                ((1 + ‖x‖) ^ (2 * q) + φ u)) := by
              have hint_u : Integrable (fun ω ↦ ‖Y_R u.toNNReal ω‖ ^ (2 * q)) P :=
                Integrable.of_bound
                  ((Measurable.pow_const (Measurable.norm
                    ((hYR_adap u.toNNReal).mono (ℱ.le _) le_rfl)) (2 * q)).aestronglyMeasurable)
                  (R ^ (2 * q))
                  (.of_forall fun ω ↦ by
                    rw [Real.norm_of_nonneg (by positivity)]
                    exact Real.rpow_le_rpow (norm_nonneg _) (hYR_le _ ω) h2q0.le)
              have hφ_eq : ∫⁻ ω, ‖Y_R u.toNNReal ω‖ₑ ^ (2 * q) ∂P = ENNReal.ofReal (φ u) := by
                dsimp only [φ]
                rw [ofReal_integral_eq_lintegral_ofReal hint_u
                  (.of_forall fun _ ↦ by positivity)]
                refine lintegral_congr fun ω ↦ ?_
                rw [← eNorm_norm (Y_R u.toNNReal ω), Real.eNorm_eq_ofReal (norm_nonneg _),
                  ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2q0.le]
              rw [hφ_eq, ← ENNReal.ofReal_add (by positivity)
                (integral_nonneg fun _ ↦ by positivity), ← ENNReal.ofReal_mul (by positivity)]
      have hJ_le : (∫⁻ u in Set.Ioc t r, (∫⁻ ω, g u ω ^ (2 * q) ∂P) ∂volume) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
            ((r - t) * (1 + ‖x‖) ^ (2 * q) + ∫ u in t..r, φ u)) := by
        have hφ_tr : IntegrableOn φ (Set.Ioc t r) volume :=
          hφ_int.1.mono_set (Set.Ioc_subset_Ioc_right hr.2)
        have hint_sum : IntegrableOn (fun u ↦ (2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
            ((1 + ‖x‖) ^ (2 * q) + φ u)) (Set.Ioc t r) volume :=
          ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).add hφ_tr).const_mul _
        calc
          ∫⁻ u in Set.Ioc t r, (∫⁻ ω, g u ω ^ (2 * q) ∂P) ∂volume
            ≤ ∫⁻ u in Set.Ioc t r, ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
                ((1 + ‖x‖) ^ (2 * q) + φ u)) ∂volume := lintegral_mono hg_bound
          _ = ENNReal.ofReal (∫ u in Set.Ioc t r, (2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
                ((1 + ‖x‖) ^ (2 * q) + φ u) ∂volume) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_sum (.of_forall fun u ↦
                mul_nonneg (by positivity) (add_nonneg (by positivity)
                  (integral_nonneg fun _ ↦ by positivity)))]
          _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
                ((r - t) * (1 + ‖x‖) ^ (2 * q) + ∫ u in t..r, φ u)) := by
              congr 1
              rw [integral_const_mul,
                integral_add (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hφ_tr,
                setIntegral_const, Measure.real_def, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr hr.1), smul_eq_mul,
                intervalIntegral.integral_of_le hr.1]
      have hφ_r_enn : ENNReal.ofReal (φ r) ≤
          ENNReal.ofReal (actionGronwallConst n q * K ^ (2 * q) *
            ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) *
            ((r - t) * (1 + ‖x‖) ^ (2 * q) + ∫ u in t..r, φ u)) := by
        have hint_r : Integrable (fun ω ↦ ‖Y_R r.toNNReal ω‖ ^ (2 * q)) P :=
          Integrable.of_bound
            ((Measurable.pow_const (Measurable.norm
              ((hYR_adap r.toNNReal).mono (ℱ.le _) le_rfl)) (2 * q)).aestronglyMeasurable)
            (R ^ (2 * q))
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (by positivity)]
              exact Real.rpow_le_rpow (norm_nonneg _) (hYR_le _ ω) h2q0.le)
        have hLHS_eq : ENNReal.ofReal (φ r) = ∫⁻ ω, ‖Y_R r.toNNReal ω‖ₑ ^ (2 * q) ∂P := by
          dsimp only [φ]
          rw [ofReal_integral_eq_lintegral_ofReal hint_r (.of_forall fun _ ↦ by positivity)]
          refine lintegral_congr fun ω ↦ ?_
          rw [← eNorm_norm (Y_R r.toNNReal ω), Real.eNorm_eq_ofReal (norm_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2q0.le]
        rw [hLHS_eq]
        refine (hmain.trans (mul_le_mul_of_nonneg_left hJ_le zero_le)).trans_eq ?_
        have hnn1 : 0 ≤ (max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
            ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (by linarith [bdgConst_nonneg (2 * q)]))
            (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)
              (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _))
        rw [← ENNReal.ofReal_mul hnn1]
        congr 1
        have hpow4 : (2 : ℝ) ^ (2 * q - 1) * (2 : ℝ) ^ (2 * q - 1) = (4 : ℝ) ^ (2 * q - 1) := by
          rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
        rw [actionGronwallConst_def]
        calc
          (max (n : ℝ) 1) ^ q * (2 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) *
              ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) *
              ((2 : ℝ) ^ (2 * q - 1) * K ^ (2 * q) *
                ((r - t) * (1 + ‖x‖) ^ (2 * q) + ∫ u in t..r, φ u))
            = (max (n : ℝ) 1) ^ q * ((2 : ℝ) ^ (2 * q - 1) * (2 : ℝ) ^ (2 * q - 1)) *
                (1 + bdgConst (2 * q)) * K ^ (2 * q) *
                ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) *
                ((r - t) * (1 + ‖x‖) ^ (2 * q) + ∫ u in t..r, φ u) := by ring
          _ = (max (n : ℝ) 1) ^ q * (4 : ℝ) ^ (2 * q - 1) * (1 + bdgConst (2 * q)) * K ^ (2 * q) *
                ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) *
                ((r - t) * (1 + ‖x‖) ^ (2 * q) + ∫ u in t..r, φ u) := by rw [hpow4]
      have hrt_le : r - t ≤ s - t := sub_le_sub_right hr.2 t
      have hker_le : (r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1) ≤
          (s - t) ^ (2 * q - 1) + (s - t) ^ (q - 1) :=
        add_le_add (Real.rpow_le_rpow (sub_nonneg.mpr hr.1) hrt_le (by linarith))
          (Real.rpow_le_rpow (sub_nonneg.mpr hr.1) hrt_le (by linarith))
      have hpsi_le : ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) * (r - t) ≤
          ((s - t) ^ q + 1) * (s - t) ^ q := by
        rw [rpow_two_mul_sub_one_add_mul (sub_nonneg.mpr hr.1) hq]
        have hrq : (r - t) ^ q ≤ (s - t) ^ q :=
          Real.rpow_le_rpow (sub_nonneg.mpr hr.1) hrt_le (zero_lt_one.trans_le hq).le
        exact mul_le_mul (add_le_add hrq le_rfl) hrq
          (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _) (by positivity)
      have hint_nn : 0 ≤ ∫ u in t..r, φ u :=
        intervalIntegral.integral_nonneg hr.1 fun u _ ↦ integral_nonneg fun _ ↦ by positivity
      have hAK_pos : 0 ≤ actionGronwallConst n q * K ^ (2 * q) :=
        mul_nonneg (actionGronwallConst_pos hq).le (by positivity)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hAK_pos
        (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)
          (Real.rpow_nonneg (sub_nonneg.mpr hr.1) _)))
        (add_nonneg (mul_nonneg (sub_nonneg.mpr hr.1) (by positivity)) hint_nn))).mp hφ_r_enn
      calc
        φ r ≤ actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
              (((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) * (r - t)) +
              actionGronwallConst n q * K ^ (2 * q) *
              ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) * ∫ u in t..r, φ u := by linarith
        _ ≤ C₀ + K₀ * ∫ u in t..r, φ u := by
            dsimp only [C₀, K₀]
            have h1 : actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
                (((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) * (r - t)) ≤
                actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
                ((s - t) ^ q + 1) * (s - t) ^ q := by
              rw [mul_assoc _ ((s - t) ^ q + 1)]
              exact mul_le_mul_of_nonneg_left hpsi_le (by positivity)
            have h2 : actionGronwallConst n q * K ^ (2 * q) *
                ((r - t) ^ (2 * q - 1) + (r - t) ^ (q - 1)) * ∫ u in t..r, φ u ≤
                actionGronwallConst n q * K ^ (2 * q) *
                ((s - t) ^ (2 * q - 1) + (s - t) ^ (q - 1)) * ∫ u in t..r, φ u :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hker_le hAK_pos) hint_nn
            linarith
    have hK₀_nn : 0 ≤ K₀ := mul_nonneg
      (mul_nonneg (actionGronwallConst_pos hq).le (by positivity))
      (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hts) _))
    have hgron := le_mul_exp_of_le_add_mul_integral_of_intervalIntegrable hts hφ_int hK₀_nn
      hφ_step s ⟨hts, le_rfl⟩
    have hexp_eq : K₀ * (s - t) =
        actionGronwallConst n q * K ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q := by
      dsimp only [K₀]
      rw [mul_assoc, rpow_two_mul_sub_one_add_mul (sub_nonneg.mpr hts) hq, ← mul_assoc]
    have hφ_s : φ s ≤ RHS := by rw [hexp_eq] at hgron; exact hgron
    have hint_s : Integrable (fun ω ↦ ‖Y_R s.toNNReal ω‖ ^ (2 * q)) P :=
      Integrable.of_bound
        ((Measurable.pow_const (Measurable.norm
          ((hYR_adap s.toNNReal).mono (ℱ.le _) le_rfl)) (2 * q)).aestronglyMeasurable)
        (R ^ (2 * q))
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hYR_le _ ω) h2q0.le)
    have hLHS_s : ∫⁻ ω, ‖Y_R s.toNNReal ω‖ₑ ^ (2 * q) ∂P = ENNReal.ofReal (φ s) := by
      dsimp only [φ]
      rw [ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← eNorm_norm (Y_R s.toNNReal ω), Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) h2q0.le]
    rw [hLHS_s]
    exact ENNReal.ofReal_le_ofReal hφ_s
  let f_seq : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
    ‖stoppedProcess X_ext (hittingAfter Z (Set.Ici ((m : ℝ) + 1)) t.toNNReal)
      s.toNNReal ω‖ₑ ^ (2 * q)
  have hf_meas : ∀ m : ℕ, AEMeasurable (f_seq m) P := fun m ↦ by
    have hτm : IsStoppingTime ℱ (hittingAfter Z (Set.Ici ((m : ℝ) + 1)) t.toNNReal) :=
      hZ_adap.isStoppingTime_hittingAfter_of_isClosed hZ_cont isClosed_Ici t.toNNReal
    have hp := (hX_ext_adap.stronglyAdapted.isStronglyProgressive_of_continuous
      hX_ext_cont).stoppedProcess hτm
    exact (Measurable.pow_const (Measurable.eNorm
      ((hp.stronglyAdapted.adapted s.toNNReal).mono (ℱ.le _) le_rfl)) (2 * q)).aemeasurable
  have hae_lim : ∀ᵐ ω ∂P, ‖X s ω - x‖ₑ ^ (2 * q) ≤ liminf (fun m ↦ f_seq m ω) atTop := by
    filter_upwards [hX.init_ae_eq] with ω hxt
    obtain ⟨M, hM⟩ := (isCompact_Icc.image (hZ_cont ω)).bddAbove
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt M
    have hev : ∀ᶠ m in atTop, f_seq m ω = ‖X s ω - x‖ₑ ^ (2 * q) := by
      refine eventually_atTop.mpr ⟨m₀, fun m hm ↦ ?_⟩
      have hnot_hit : ¬ (hittingAfter Z (Set.Ici ((m : ℝ) + 1)) t.toNNReal ω ≤ s.toNNReal) := by
        rw [isClosed_Ici.hittingAfter_le_iff (hZ_cont ω)]
        rintro ⟨u, hu_mem, hu_ge⟩
        have hu_le_M : Z u ω ≤ M := hM ⟨u, ⟨zero_le, hu_mem.2⟩, rfl⟩
        have hm_gt : M < (m : ℝ) + 1 := by
          have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          linarith
        linarith [Set.mem_Ici.mp hu_ge]
      push Not at hnot_hit
      dsimp only [f_seq]
      rw [stoppedProcess_eq_of_le hnot_hit.le]
      have hs0 : 0 ≤ s := ht0.trans hts
      simp [X_ext, Real.coe_toNNReal s hs0, max_eq_right hts, hxt]
    rw [liminf_congr hev, liminf_const]
  calc
    ∫⁻ ω, ‖X s ω - x‖ₑ ^ (2 * q) ∂P
      ≤ ∫⁻ ω, liminf (fun m ↦ f_seq m ω) atTop ∂P := lintegral_mono_ae hae_lim
    _ ≤ liminf (fun m ↦ ∫⁻ ω, f_seq m ω ∂P) atTop := lintegral_liminf_le' hf_meas
    _ ≤ ENNReal.ofReal RHS := liminf_le_of_frequently_le'
        (Frequently.of_forall fun m ↦ hstopped_bound ((m : ℝ) + 1) (by positivity))

/-- Every linear-growth strong Itô SDE solution belongs to `L^{2q}(P)` at every time `s ≥ t` for
all `q ≥ 1`. -/
theorem memLp_sub_init_of_linear_growth
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X) {K : ℝ} (hK : 0 < K)
    (hb₀ : ∀ r y, ‖b₀ r y‖ ≤ K * (1 + ‖y‖)) (hσ₀ : ∀ r y, ‖σ₀ r y‖ ≤ K * (1 + ‖y‖))
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    MemLp (fun ω ↦ X s ω - x) (ENNReal.ofReal (2 * q)) P := by
  have hp0 : ENNReal.ofReal (2 * q) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hm : AEStronglyMeasurable (fun ω ↦ X s ω - x) P :=
    ((hX.measurable_of_ge hts).sub measurable_const).aestronglyMeasurable
  change eLpNorm (fun ω ↦ X s ω - x) (ENNReal.ofReal (2 * q)) P < ∞
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal (by positivity)]
  exact (lintegral_enorm_sub_init_rpow_le_of_linear_growth hB hc hX hK hb₀ hσ₀ hq hts).trans_lt
    ENNReal.ofReal_lt_top

/-- **General `2q`-moment Grönwall inequality for linear-growth strong Itô SDE solutions**:
for `q ≥ 1` and `s ≥ t`, `∫ ω, ‖X s ω - x‖ ^ (2 * q) ∂P` is bounded by the Grönwall exponential
envelope in `K * (1 + ‖x‖)` and `s - t`. -/
theorem integral_norm_sub_init_rpow_le_of_linear_growth
    {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {b₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ₀ : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsStrongItoSDESolution hB t x b₀ σ₀ X) {K : ℝ} (hK : 0 < K)
    (hb₀ : ∀ r y, ‖b₀ r y‖ ≤ K * (1 + ‖y‖)) (hσ₀ : ∀ r y, ‖σ₀ r y‖ ≤ K * (1 + ‖y‖))
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    ∫ ω, ‖X s ω - x‖ ^ (2 * q) ∂P ≤
      actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q *
        Real.exp (actionGronwallConst n q * K ^ (2 * q) *
          ((s - t) ^ q + 1) * (s - t) ^ q) := by
  have hRHS_nn : 0 ≤ actionGronwallConst n q * K ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
      ((s - t) ^ q + 1) * (s - t) ^ q *
      Real.exp (actionGronwallConst n q * K ^ (2 * q) * ((s - t) ^ q + 1) * (s - t) ^ q) :=
    mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (actionGronwallConst_pos hq).le (by positivity)) (by positivity))
      (add_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hts) _) zero_le_one))
      (Real.rpow_nonneg (sub_nonneg.mpr hts) _)) (Real.exp_pos _).le
  refine (ENNReal.ofReal_le_ofReal_iff hRHS_nn).mp ?_
  refine (Real.ofReal_le_eNorm _).trans
    ((eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun ω ↦ ?_).trans
      (lintegral_enorm_sub_init_rpow_le_of_linear_growth hB hc hX hK hb₀ hσ₀ hq hts)))
  rw [Real.eNorm_eq_ofReal (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
    ← Real.eNorm_eq_ofReal (norm_nonneg _), eNorm_norm]

/-- **Lemma B.1 (fixed-action SDE)**: under `IsActionItoRegular b σ C₁`, any strong solution
`X_a` to the fixed-action SDE starting at `(t, x)` satisfies the `2q`-moment Grönwall bound for
all `q ≥ 1` and `s ≥ t`. -/
theorem integral_norm_actionSDE_sub_init_rpow_le
    {n : ℕ} {A Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin n → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ} {C₁ : ℝ}
    (hreg : IsActionItoRegular b σ C₁)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} {a : A}
    {X_a : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_a : IsStrongItoSDESolution hB t x (fun r y ↦ b r y a) (fun r y ↦ σ r y a) X_a)
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    ∫ ω, ‖X_a s ω - x‖ ^ (2 * q) ∂P ≤
      actionGronwallConst n q * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q *
        Real.exp (actionGronwallConst n q * C₁ ^ (2 * q) *
          ((s - t) ^ q + 1) * (s - t) ^ q) := by
  have hreg' := isActionItoRegular_iff.mp hreg
  exact integral_norm_sub_init_rpow_le_of_linear_growth hB hc hX_a hreg'.1
    (fun r y ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hreg'.2.1 r y a))
    (fun r y ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hreg'.2.1 r y a)) hq hts

/-- **Lemma B.1 (policy-averaged SDE)**: under `IsActionItoRegular b σ C₁` and `IsPolicy π`, any
strong solution `X_π` to the policy-averaged SDE `(avgDrift b π, avgDiffusion σ π)` starting at
`(t, x)` satisfies the `2q`-moment Grönwall bound for all `q ≥ 1` and `s ≥ t`. -/
theorem integral_norm_policySDE_sub_init_rpow_le
    {n : ℕ} {A Ω : Type*} [MeasurableSpace A] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j : Fin n, ∀ᵐ ω ∂P, Continuous (fun u ↦ B j u ω))
    {b : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ → EuclideanSpace ℝ (Fin n) → A → Matrix (Fin n) (Fin n) ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin n) → Measure A} {C₁ : ℝ}
    (hreg : IsActionItoRegular b σ C₁) (hπ : IsPolicy π)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {X_pi : ℝ → Ω → EuclideanSpace ℝ (Fin n)}
    (hX_pi : IsStrongItoSDESolution hB t x (avgDrift b π) (avgDiffusion σ π) X_pi)
    {q s : ℝ} (hq : 1 ≤ q) (hts : t ≤ s) :
    ∫ ω, ‖X_pi s ω - x‖ ^ (2 * q) ∂P ≤
      actionGronwallConst n q * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
        ((s - t) ^ q + 1) * (s - t) ^ q *
        Real.exp (actionGronwallConst n q * C₁ ^ (2 * q) *
          ((s - t) ^ q + 1) * (s - t) ^ q) := by
  have hreg' := isActionItoRegular_iff.mp hreg
  exact integral_norm_sub_init_rpow_le_of_linear_growth hB hc hX_pi hreg'.1
    (hreg.norm_avgDrift_le hπ) (hreg.norm_avgDiffusion_le hπ) hq hts

end MomentGronwallAndLemmaB1

/-! ### 3. Wiener-Space Counterexamples to Literal `C_q = 4 ^ (2 * q - 1)` in Lemma B.1 -/

section LiteralFourPowCounterexamples

private lemma l2_opNorm_one_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) 1).opNorm_le_bound zero_le_one fun v ↦ ?_
  change ‖Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ 1 * ‖v‖
  simp [Matrix.toEuclideanLin]

/-- Zero drift and identity diffusion satisfy `IsActionItoRegular` with constant `C₁ = 1`. -/
theorem isActionItoRegular_zero_one (n : ℕ) (A : Type*) :
    IsActionItoRegular (0 : ℝ → EuclideanSpace ℝ (Fin n) → A → EuclideanSpace ℝ (Fin n))
      (fun _ _ _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 1 := by
  refine isActionItoRegular_iff.mpr ⟨zero_lt_one, fun _ x _ ↦ ?_, fun _ x y _ ↦ ?_⟩
  · simpa using (l2_opNorm_one_le n).trans (le_add_of_nonneg_right (norm_nonneg x))
  · simp [norm_nonneg]

private lemma constCoeffWienerProcess_one_coord {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (ω : MultiWienerSpace (Fin n)) (i : Fin n) :
    (constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) s ω - 0) i =
      multiWienerCoord i s.toNNReal ω - multiWienerCoord i 0 ω := by
  simp only [sub_zero, constCoeffWienerProcess_apply, max_eq_left hs, smul_zero, add_zero,
    zero_add, Real.toNNReal_zero, PiLp.continuousLinearEquiv_symm_apply]
  simp [Matrix.one_apply]

/-- Exact `2`-moment of the canonical `n`-dimensional Brownian motion `constCoeffWienerProcess`
with identity diffusion at `s ≥ 0`. -/
theorem integral_norm_sq_constCoeffWienerProcess_one {n : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) s ω - 0‖ ^ 2
        ∂(multiWienerMeasure (Fin n)) = (n : ℝ) * s := by
  let P := multiWienerMeasure (Fin n)
  have hnorm_sq : ∀ ω,
      ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin n) (Fin n) ℝ) s ω - 0‖ ^ 2 =
        ∑ i : Fin n, (multiWienerCoord i s.toNNReal ω - multiWienerCoord i 0 ω) ^ 2 := fun ω ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [constCoeffWienerProcess_one_coord hs ω i, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_sq]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ (multiWienerCoord i s.toNNReal ω - multiWienerCoord i 0 ω) ^ 2) P :=
    fun i _ ↦ (memLp_sub_multiWienerCoord i (zero_le (a := s.toNNReal)) 2).integrable_sq
  rw [integral_finsetSum Finset.univ hint]
  have hterm : ∀ i : Fin n,
      ∫ ω, (multiWienerCoord i s.toNNReal ω - multiWienerCoord i 0 ω) ^ 2 ∂P = s := fun i ↦ by
    have hlaw := hasLaw_sub_multiWienerCoord i (zero_le (a := s.toNNReal))
    have hcomp := hlaw.integral_comp (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    have hmom := integral_sub_pow_two_mul_gaussianReal 0 (s.toNNReal - 0) 1
    simp only [sub_zero, NNReal.coe_sub (zero_le (a := s.toNNReal)), NNReal.coe_zero,
      Real.coe_toNNReal s hs, pow_one] at hmom
    rw [show (2 * 1 - 1 : ℕ).doubleFactorial = 1 from rfl, Nat.cast_one,
      show (2 * 1 : ℕ) = 2 from rfl, mul_one] at hmom
    simp only [Function.comp_def, Pi.sub_apply] at hcomp
    exact hcomp.trans hmom
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact `2m`-moment of the canonical `1`-dimensional Brownian motion `constCoeffWienerProcess`
with unit diffusion at `s ≥ 0`. -/
theorem integral_norm_rpow_constCoeffWienerProcess_dim1 {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    ∫ ω, ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^ (2 * (m : ℝ))
        ∂(multiWienerMeasure (Fin 1)) =
      s ^ m * ((2 * m - 1 : ℕ).doubleFactorial : ℝ) := by
  have hnorm_pow : ∀ ω,
      ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^ (2 * (m : ℝ)) =
        (multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord 0 0 ω) ^ (2 * m) :=
    fun ω ↦ by
      have hsq :
          ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^ 2 =
            (multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord 0 0 ω) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Finset.sum_singleton,
          show (default : Fin 1) = 0 from rfl, constCoeffWienerProcess_one_coord hs ω 0,
          Real.norm_eq_abs, sq_abs]
      calc
        ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^ (2 * (m : ℝ))
          = ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^
              ((2 * m : ℕ) : ℝ) := by simp [Nat.cast_mul, Nat.cast_ofNat]
        _ = ‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^ (2 * m) :=
            Real.rpow_natCast _ _
        _ = (‖constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) s ω - 0‖ ^ 2) ^ m := by
            rw [pow_mul]
        _ = ((multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord 0 0 ω) ^ 2) ^ m := by
            rw [hsq]
        _ = (multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord 0 0 ω) ^ (2 * m) := by
            rw [← pow_mul]
  simp_rw [hnorm_pow]
  have hlaw := hasLaw_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le (a := s.toNNReal))
  have hcomp := hlaw.integral_comp (f := fun y : ℝ ↦ y ^ (2 * m)) (by fun_prop)
  have hmom := integral_sub_pow_two_mul_gaussianReal 0 (s.toNNReal - 0) m
  simp only [sub_zero, NNReal.coe_sub (zero_le (a := s.toNNReal)), NNReal.coe_zero,
    Real.coe_toNNReal s hs] at hmom
  simp only [Function.comp_def, Pi.sub_apply] at hcomp
  exact hcomp.trans hmom

/-- **Dimension-5 counterexample to the literal `C_q = 4 ^ (2 * q - 1)` constant in Lemma B.1**:
even at `q = 1`, `n = 5` standard Brownian motion on `MultiWienerSpace (Fin 5)` strictly exceeds
the literal `4 ^ (2 * 1 - 1)` Grönwall bound at `s = 1 / 100`. -/
theorem not_literal_four_pow_actionGronwall_dim5 :
    ¬ (∀ {A : Type} (b : ℝ → EuclideanSpace ℝ (Fin 5) → A → EuclideanSpace ℝ (Fin 5))
        (σ : ℝ → EuclideanSpace ℝ (Fin 5) → A → Matrix (Fin 5) (Fin 5) ℝ) (C₁ : ℝ),
        IsActionItoRegular b σ C₁ →
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 5)) (a : A)
          (X_a : ℝ → MultiWienerSpace (Fin 5) → EuclideanSpace ℝ (Fin 5)),
          IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 5))
            t x (fun r y ↦ b r y a) (fun r y ↦ σ r y a) X_a →
          ∀ s : ℝ, t ≤ s →
            ∫ ω, ‖X_a s ω - x‖ ^ (2 * (1 : ℝ)) ∂(multiWienerMeasure (Fin 5)) ≤
              (4 : ℝ) ^ (2 * (1 : ℝ) - 1) * C₁ ^ (2 * (1 : ℝ)) * (1 + ‖x‖) ^ (2 * (1 : ℝ)) *
                ((s - t) ^ (1 : ℝ) + 1) * (s - t) ^ (1 : ℝ) *
                Real.exp ((4 : ℝ) ^ (2 * (1 : ℝ) - 1) * C₁ ^ (2 * (1 : ℝ)) *
                  ((s - t) ^ (1 : ℝ) + 1) * (s - t) ^ (1 : ℝ))) := by
  intro hclaim
  let b : ℝ → EuclideanSpace ℝ (Fin 5) → Unit → EuclideanSpace ℝ (Fin 5) := 0
  let σ : ℝ → EuclideanSpace ℝ (Fin 5) → Unit → Matrix (Fin 5) (Fin 5) ℝ := fun _ _ _ ↦ 1
  let X := constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 5) (Fin 5) ℝ)
  have hreg : IsActionItoRegular b σ 1 := isActionItoRegular_zero_one 5 Unit
  have hX : IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 5))
      0 0 (fun r y ↦ b r y ()) (fun r y ↦ σ r y ()) X :=
    isStrongItoSDESolution_constCoeffWienerProcess le_rfl 0 0 1 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hs : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hbound := hclaim b σ 1 hreg 0 0 () X hX (1 / 100) hs
  have hLHS : ∫ ω, ‖X (1 / 100) ω - 0‖ ^ (2 * (1 : ℝ)) ∂(multiWienerMeasure (Fin 5)) =
      5 / 100 := by
    have h2 : (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    simp_rw [h2, Real.rpow_natCast]
    rw [integral_norm_sq_constCoeffWienerProcess_one hs]
    norm_num
  have hexp_le : Real.exp ((4 : ℝ) * (1 / 100 + 1) * (1 / 100)) ≤ 10000 / 9596 := by
    have hle := Real.exp_bound_div_one_sub_of_interval
      (x := (4 : ℝ) * (1 / 100 + 1) * (1 / 100)) (by norm_num) (by norm_num)
    refine hle.trans ?_; norm_num
  have hRHS_lt :
      (4 : ℝ) ^ (2 * (1 : ℝ) - 1) * (1 : ℝ) ^ (2 * (1 : ℝ)) *
          (1 + ‖(0 : EuclideanSpace ℝ (Fin 5))‖) ^ (2 * (1 : ℝ)) *
          (((1 / 100 : ℝ) - 0) ^ (1 : ℝ) + 1) * ((1 / 100 : ℝ) - 0) ^ (1 : ℝ) *
          Real.exp ((4 : ℝ) ^ (2 * (1 : ℝ) - 1) * (1 : ℝ) ^ (2 * (1 : ℝ)) *
            (((1 / 100 : ℝ) - 0) ^ (1 : ℝ) + 1) * ((1 / 100 : ℝ) - 0) ^ (1 : ℝ)) < 5 / 100 := by
    simp only [norm_zero, add_zero, sub_zero, Real.rpow_one, Real.one_rpow, mul_one]
    rw [show (4 : ℝ) ^ (2 - 1 : ℝ) = 4 by norm_num]
    have hmul : (4 : ℝ) * (1 / 100 + 1) * (1 / 100) *
        Real.exp ((4 : ℝ) * (1 / 100 + 1) * (1 / 100)) ≤
        (4 : ℝ) * (1 / 100 + 1) * (1 / 100) * (10000 / 9596) :=
      mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    linarith
  linarith

/-- **Dimension-1 high-moment counterexample to the literal `C_q = 4 ^ (2 * q - 1)` constant in
Lemma B.1**: even in dimension `n = 1`, `1`-dimensional Brownian motion on
`MultiWienerSpace (Fin 1)` violates the literal `4 ^ (2 * q - 1)` bound at `q = 21`, `s = 1 / 100`
because `(2 * q - 1)‼` grows super-exponentially faster than `4 ^ (2 * q - 1)`. -/
theorem not_literal_four_pow_actionGronwall_dim1 :
    ¬ (∀ {A : Type} (b : ℝ → EuclideanSpace ℝ (Fin 1) → A → EuclideanSpace ℝ (Fin 1))
        (σ : ℝ → EuclideanSpace ℝ (Fin 1) → A → Matrix (Fin 1) (Fin 1) ℝ) (C₁ : ℝ),
        IsActionItoRegular b σ C₁ →
        ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : A)
          (X_a : ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1)),
          IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
            t x (fun r y ↦ b r y a) (fun r y ↦ σ r y a) X_a →
          ∀ q s : ℝ, 1 ≤ q → t ≤ s →
            ∫ ω, ‖X_a s ω - x‖ ^ (2 * q) ∂(multiWienerMeasure (Fin 1)) ≤
              (4 : ℝ) ^ (2 * q - 1) * C₁ ^ (2 * q) * (1 + ‖x‖) ^ (2 * q) *
                ((s - t) ^ q + 1) * (s - t) ^ q *
                Real.exp ((4 : ℝ) ^ (2 * q - 1) * C₁ ^ (2 * q) *
                  ((s - t) ^ q + 1) * (s - t) ^ q)) := by
  intro hclaim
  let b : ℝ → EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) := 0
  let σ : ℝ → EuclideanSpace ℝ (Fin 1) → Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
  let X := constCoeffWienerProcess 0 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hreg : IsActionItoRegular b σ 1 := isActionItoRegular_zero_one 1 Unit
  have hX : IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1))
      0 0 (fun r y ↦ b r y ()) (fun r y ↦ σ r y ()) X :=
    isStrongItoSDESolution_constCoeffWienerProcess le_rfl 0 0 1 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hq : (1 : ℝ) ≤ (21 : ℕ) := by norm_num
  have hs : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have hbound := hclaim b σ 1 hreg 0 0 () X hX (21 : ℕ) (1 / 100) hq hs
  have hLHS : ∫ ω, ‖X (1 / 100) ω - 0‖ ^ (2 * ((21 : ℕ) : ℝ)) ∂(multiWienerMeasure (Fin 1)) =
      (1 / 100 : ℝ) ^ 21 * ((41 : ℕ).doubleFactorial : ℝ) :=
    integral_norm_rpow_constCoeffWienerProcess_dim1 hs 21
  have hu_le : (4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21 ≤ 1 / 100 := by
    norm_num
  have hexp_le :
      Real.exp ((4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21) ≤ 100 / 99 := by
    have hle := Real.exp_bound_div_one_sub_of_interval
      (x := (4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21)
      (by positivity) (by linarith)
    refine hle.trans ?_
    have hsub : (99 : ℝ) / 100 ≤
        1 - (4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21 := by linarith
    have hdiv := one_div_le_one_div_of_le (by norm_num) hsub
    exact hdiv.trans (by norm_num)
  have hfac_nat : 2 * 4 ^ 41 < (41 : ℕ).doubleFactorial := by decide
  have hfac : 2 * (4 : ℝ) ^ 41 < ((41 : ℕ).doubleFactorial : ℝ) := by exact_mod_cast hfac_nat
  have hRHS_lt :
      (4 : ℝ) ^ (2 * ((21 : ℕ) : ℝ) - 1) * (1 : ℝ) ^ (2 * ((21 : ℕ) : ℝ)) *
          (1 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖) ^ (2 * ((21 : ℕ) : ℝ)) *
          (((1 / 100 : ℝ) - 0) ^ ((21 : ℕ) : ℝ) + 1) * ((1 / 100 : ℝ) - 0) ^ ((21 : ℕ) : ℝ) *
          Real.exp ((4 : ℝ) ^ (2 * ((21 : ℕ) : ℝ) - 1) * (1 : ℝ) ^ (2 * ((21 : ℕ) : ℝ)) *
            (((1 / 100 : ℝ) - 0) ^ ((21 : ℕ) : ℝ) + 1) * ((1 / 100 : ℝ) - 0) ^ ((21 : ℕ) : ℝ)) <
        (1 / 100 : ℝ) ^ 21 * ((41 : ℕ).doubleFactorial : ℝ) := by
    simp only [norm_zero, add_zero, sub_zero, Real.one_rpow, mul_one]
    have h41 : (4 : ℝ) ^ (2 * ((21 : ℕ) : ℝ) - 1) = (4 : ℝ) ^ 41 := by
      rw [show (2 * ((21 : ℕ) : ℝ) - 1) = ((41 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs21 : (1 / 100 : ℝ) ^ ((21 : ℕ) : ℝ) = (1 / 100 : ℝ) ^ 21 := by
      exact Real.rpow_natCast _ 21
    rw [h41, hs21]
    have hcoeff : ((1 / 100 : ℝ) ^ 21 + 1) *
        Real.exp ((4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21) ≤ 2 := by
      have h1 : ((1 / 100 : ℝ) ^ 21 + 1) ≤ 101 / 100 := by norm_num
      have h2 := mul_le_mul h1 hexp_le (Real.exp_pos _).le (by norm_num)
      linarith
    have hstep1 :
        (4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21 *
            Real.exp ((4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21) ≤
          2 * (4 : ℝ) ^ 41 * (1 / 100 : ℝ) ^ 21 := by
      calc
        (4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21 *
            Real.exp ((4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21)
          = (4 : ℝ) ^ 41 * (1 / 100 : ℝ) ^ 21 * (((1 / 100 : ℝ) ^ 21 + 1) *
              Real.exp ((4 : ℝ) ^ 41 * ((1 / 100 : ℝ) ^ 21 + 1) * (1 / 100 : ℝ) ^ 21)) := by
            ring
        _ ≤ (4 : ℝ) ^ 41 * (1 / 100 : ℝ) ^ 21 * 2 :=
            mul_le_mul_of_nonneg_left hcoeff (by positivity)
        _ = 2 * (4 : ℝ) ^ 41 * (1 / 100 : ℝ) ^ 21 := by ring
    have hstep2 :
        2 * (4 : ℝ) ^ 41 * (1 / 100 : ℝ) ^ 21 <
          (1 / 100 : ℝ) ^ 21 * ((41 : ℕ).doubleFactorial : ℝ) := by
      rw [mul_comm ((1 / 100 : ℝ) ^ 21)]
      exact mul_lt_mul_of_pos_right hfac (by positivity)
    exact hstep1.trans_lt hstep2
  linarith

end LiteralFourPowCounterexamples

end Papers.arxiv_2410_11022
