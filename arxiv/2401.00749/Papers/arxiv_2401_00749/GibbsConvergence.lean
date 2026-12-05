module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Peña, Michael Jauch, "Properties of
   the generalized inverse Gaussian with applications to Monte Carlo simulation and distribution
   function evaluation", arXiv:2401.00749 (v1), https://arxiv.org/abs/2401.00749. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.RosenthalDrift
public import Papers.arxiv_2401_00749.GibbsDriftMinorization
public import Papers.arxiv_2401_00749.GibbsSampler
public import Papers.arxiv_2401_00749.InverseGaussianMixture

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.InverseGaussian.Moments
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Geometric Ergodicity of the Data-Augmented GIG Gibbs Sampler

Formalization of Section 2 (`prop:geo`), Appendix A.1 (`prop:geo` proof), and Appendix A.2
(`alg:gibbs`) of Peña and Jauch (`arXiv:2401.00749v1`), combining Foster--Lyapunov drift and
one-step Doeblin minorization with Rosenthal's coupling theorem to obtain quantitative geometric
total-variation convergence for the `Y`-marginal, `X`-marginal, joint `(X, Y)` chain, and
Algorithm 1 sampler under standard Lean axioms.

## Main declarations

* `gibbsNegYKernel_tvDist_le`, `gibbsNegXKernel_tvDist_le`, `gibbsNegJointKernel_tvDist_le`:
  quantitative geometric total-variation convergence of the `Y`-marginal, `X`-marginal, and joint
  `(X, Y)` Gibbs kernels for `p < -1 / 2`.
* `gibbsPosYKernel_tvDist_le`, `gibbsPosXKernel_tvDist_le`, `gibbsPosJointKernel_tvDist_le`:
  quantitative geometric total-variation convergence of the `Y`-marginal, `X`-marginal, and joint
  `(X, Y)` Gibbs kernels for `-1 / 2 < p`.
* `algGibbsLaw_tvDist_le`, `tendsto_tvDist_algGibbsLaw`: quantitative geometric total-variation
  convergence and limits to `0` of the Algorithm 1 sampler for all `p : ℝ`.

## Source correspondence

* `output.tex` (`arXiv:2401.00749v1`):
  - Section 2 (`prop:geo`, lines 138--141) and Appendix A.1 (lines 412--508).
  - Appendix A.2 (`alg:gibbs`, lines 598--622).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00749

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Bivariate residual domination and Rosenthal geometric convergence -/

private lemma bivariateResidualApply_le_of_univariateDrift {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} {ε : ℝ} {ν : Measure E}
    {V : E → ℝ} {lam b d : ℝ}
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hε_lt : ε < 1)
    (hdrift : SatisfiesUnivariateDrift κ C V lam b) (hd_pos : 0 < d)
    (hC_sub : ∀ x ∈ C, V x ≤ d) :
    let h := fun p : E × E ↦ (V p.1 + V p.2) / 2
    let M := (1 - ε)⁻¹ ^ 2 * (lam * d + b)
    0 ≤ M ∧
      (∀ x ∈ C, ∀ y ∈ C, Integrable h ((doeblinResidualMeasure (κ x) ν ε).prod
        (doeblinResidualMeasure (κ y) ν ε))) ∧
      (∀ x ∈ C, ∀ y ∈ C, Kernel.bivariateResidualApply κ 1 ν ε h x y ≤ M) := by
  intro h M
  have _ := hmin.isProbabilityMeasure
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hM_nn : 0 ≤ M := mul_nonneg (sq_nonneg _)
    (add_nonneg (mul_nonneg hdrift.lam_nonneg hd_pos.le) hdrift.b_nonneg)
  have hres_dom : ∀ x ∈ C, doeblinResidualMeasure (κ x) ν ε ≤ (ENNReal.ofReal (1 - ε))⁻¹ • κ x := by
    intro x hx; refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [doeblinResidualMeasure_apply_of_le (hmin.smul_le hx) hA, _root_.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left tsub_le_self zero_le
  have hc_ne : (ENNReal.ofReal (1 - ε))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h1ε).ne'
  have hprod_dom : ∀ x ∈ C, ∀ y ∈ C,
      (doeblinResidualMeasure (κ x) ν ε).prod (doeblinResidualMeasure (κ y) ν ε) ≤
        ((ENNReal.ofReal (1 - ε))⁻¹ * (ENNReal.ofReal (1 - ε))⁻¹) • ((κ x).prod (κ y)) := by
    intro x hx y hy
    have _ := isProbabilityMeasure_doeblinResidualMeasure hmin.eps_nonneg hε_lt (hmin.smul_le hy)
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.prod_apply hs, _root_.smul_apply, smul_eq_mul, Measure.prod_apply hs]
    calc ∫⁻ u, doeblinResidualMeasure (κ y) ν ε (Prod.mk u ⁻¹' s)
          ∂(doeblinResidualMeasure (κ x) ν ε)
        ≤ ∫⁻ u, (ENNReal.ofReal (1 - ε))⁻¹ * (κ y (Prod.mk u ⁻¹' s))
            ∂(doeblinResidualMeasure (κ x) ν ε) :=
          lintegral_mono fun u ↦ (hres_dom y hy) (Prod.mk u ⁻¹' s)
      _ = (ENNReal.ofReal (1 - ε))⁻¹ *
            ∫⁻ u, κ y (Prod.mk u ⁻¹' s) ∂(doeblinResidualMeasure (κ x) ν ε) :=
          lintegral_const_mul _ (measurable_measure_prodMk_left hs)
      _ ≤ (ENNReal.ofReal (1 - ε))⁻¹ *
            ((ENNReal.ofReal (1 - ε))⁻¹ * ∫⁻ u, κ y (Prod.mk u ⁻¹' s) ∂(κ x)) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          calc ∫⁻ u, κ y (Prod.mk u ⁻¹' s) ∂(doeblinResidualMeasure (κ x) ν ε)
              ≤ ∫⁻ u, κ y (Prod.mk u ⁻¹' s) ∂((ENNReal.ofReal (1 - ε))⁻¹ • κ x) :=
                lintegral_mono' (hres_dom x hx) fun _ ↦ le_rfl
            _ = (ENNReal.ofReal (1 - ε))⁻¹ * ∫⁻ u, κ y (Prod.mk u ⁻¹' s) ∂(κ x) := by
                rw [lintegral_smul_measure, smul_eq_mul]
      _ = ((ENNReal.ofReal (1 - ε))⁻¹ * (ENNReal.ofReal (1 - ε))⁻¹) *
            ∫⁻ u, κ y (Prod.mk u ⁻¹' s) ∂(κ x) := by ring
  have hint_prod : ∀ x y, Integrable h ((κ x).prod (κ y)) := fun x y ↦
    (((hdrift.integrable x).comp_fst (κ y)).add ((hdrift.integrable y).comp_snd (κ x))).div_const 2
  refine ⟨hM_nn, fun x hx y hy ↦
    ((hint_prod x y).smul_measure (ENNReal.mul_ne_top hc_ne hc_ne)).mono_measure
      (hprod_dom x hx y hy), fun x hx y hy ↦ ?_⟩
  rw [Kernel.bivariateResidualApply_def, pow_one]
  have hh_nn : ∀ p : E × E, 0 ≤ h p := fun p ↦ by
    dsimp [h]; linarith [hdrift.one_le p.1, hdrift.one_le p.2]
  have hmono := integral_mono_measure (hprod_dom x hx y hy) (Eventually.of_forall hh_nn)
    ((hint_prod x y).smul_measure (ENNReal.mul_ne_top hc_ne hc_ne))
  rw [integral_smul_measure, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal h1ε.le] at hmono
  have hint_eq : ∫ p, h p ∂((κ x).prod (κ y)) = (∫ z, V z ∂(κ x) + ∫ w, V w ∂(κ y)) / 2 := by
    dsimp [h]; rw [integral_div, integral_add ((hdrift.integrable x).comp_fst _)
      ((hdrift.integrable y).comp_snd _), integral_prod _ ((hdrift.integrable x).comp_fst _),
      integral_prod _ ((hdrift.integrable y).comp_snd _)]; simp [probReal_univ]
  have hsum : (∫ z, V z ∂(κ x) + ∫ w, V w ∂(κ y)) / 2 ≤ lam * d + b := by
    have := hdrift.integral_le_of_mem hx; have := hdrift.integral_le_of_mem hy
    have := mul_le_mul_of_nonneg_left (hC_sub x hx) hdrift.lam_nonneg
    have := mul_le_mul_of_nonneg_left (hC_sub y hy) hdrift.lam_nonneg; linarith
  refine hmono.trans ?_
  rw [hint_eq]; dsimp [M]
  calc (1 - ε)⁻¹ * (1 - ε)⁻¹ * ((∫ z, V z ∂(κ x) + ∫ w, V w ∂(κ y)) / 2)
      = (1 - ε)⁻¹ ^ 2 * ((∫ z, V z ∂(κ x) + ∫ w, V w ∂(κ y)) / 2) := by ring
    _ ≤ (1 - ε)⁻¹ ^ 2 * (lam * d + b) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

private lemma rosenthal_geometric_decay_of_univariateDrift {E : Type*} [MeasurableSpace E]
    [Nonempty E] {κ : Kernel E E} [IsMarkovKernel κ] {C : Set E} (hC : MeasurableSet C)
    {ε : ℝ} {ν : Measure E} {V : E → ℝ} {lam b d_in d_out : ℝ} {μ_inv : Measure E}
    [IsProbabilityMeasure μ_inv]
    (hmin : IsSmallSetDoeblinMinorized κ C ε ν) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hdrift : SatisfiesUnivariateDrift κ C V lam b) (hd_in_pos : 0 < d_in)
    (hC_sub : ∀ x ∈ C, V x ≤ d_in) (hd : ∀ x ∉ C, d_out ≤ V x)
    (hd_gt : b / (1 - lam) - 1 < d_out)
    (hπ : κ.Invariant μ_inv) (hV_π : Integrable V μ_inv) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∃ C₀ > 0,
      (∀ x : E, ∀ n : ℕ, tvDist ((κ ^ n) x) μ_inv ≤ C₀ * (1 + V x) * ρ ^ n) ∧
      (∀ (μ₀ : Measure E) [IsProbabilityMeasure μ₀], Integrable V μ₀ →
        ∀ n : ℕ, tvDist ((κ ^ n) ∘ₘ μ₀) μ_inv ≤ C₀ * (1 + ∫ x, V x ∂μ₀) * ρ ^ n) := by
  obtain ⟨_, hα_gt1, hbiv⟩ := hdrift.satisfiesBivariateDrift hd hd_gt
  obtain ⟨_, hres_int, hres_le⟩ :=
    bivariateResidualApply_le_of_univariateDrift hmin hε_lt hdrift hd_in_pos hC_sub
  set α : ℝ := (lam + b / (1 + d_out))⁻¹
  set M : ℝ := (1 - ε)⁻¹ ^ 2 * (lam * d_in + b)
  set B : ℝ := rosenthalDriftConst α 1 ε M
  have hBpos : 0 < B := zero_lt_one.trans_le (one_le_rosenthalDriftConst α 1 ε M)
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hα_gt1).eventually (eventually_gt_atTop B)
    |>.exists
  set k : ℕ := N + 1
  have hk_pos : 0 < k := Nat.succ_pos N
  have hBk : B < α ^ k := hN.trans_le (pow_le_pow_right₀ hα_gt1.le (Nat.le_succ N))
  set r₁ : ℝ := 1 - ε
  set r₂ : ℝ := B / α ^ k
  have hr₁_pos : 0 < r₁ := sub_pos.mpr hε_lt
  have hr₁_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := div_pos hBpos (pow_pos (zero_lt_one.trans hα_gt1) k)
  have hr₂_lt1 : r₂ < 1 := (div_lt_one (pow_pos (zero_lt_one.trans hα_gt1) k)).mpr hBk
  set r_max : ℝ := max r₁ r₂
  have hr_pos : 0 < r_max := lt_max_of_lt_left hr₁_pos
  have hr_lt1 : r_max < 1 := max_lt hr₁_lt1 hr₂_lt1
  set ρ : ℝ := r_max ^ ((1 : ℝ) / k)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hr_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hr_pos.le hr_lt1
    (div_pos zero_lt_one (Nat.cast_pos.mpr hk_pos))
  have hρ_pow_k : ρ ^ k = r_max := by
    dsimp [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hk_pos.ne'), Real.rpow_one]
  have hrate_step : ∀ n : ℕ,
      r₁ ^ (n / k + 1) ≤ r_max⁻¹ * ρ ^ n ∧ (α⁻¹) ^ n * B ^ (n / k) ≤ r_max⁻¹ * ρ ^ n := by
    intro n; set m : ℕ := n / k
    have hn_lt : n < k * (m + 1) := by
      calc n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
        _ < k * (n / k) + k := Nat.add_lt_add_left (Nat.mod_lt n hk_pos) _
        _ = k * (m + 1) := by dsimp [m]; ring
    have hrm_le : r_max ^ m ≤ r_max⁻¹ * ρ ^ n := by
      have hρ_n : r_max * r_max ^ m ≤ ρ ^ n := by
        calc r_max * r_max ^ m = (ρ ^ k) ^ (m + 1) := by rw [pow_succ', hρ_pow_k]
          _ = ρ ^ (k * (m + 1)) := by rw [← pow_mul]
          _ ≤ ρ ^ n := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hn_lt.le
      calc r_max ^ m = r_max⁻¹ * (r_max * r_max ^ m) := by field_simp [hr_pos.ne']
        _ ≤ r_max⁻¹ * ρ ^ n := mul_le_mul_of_nonneg_left hρ_n (inv_nonneg.mpr hr_pos.le)
    refine ⟨?_, ?_⟩
    · calc r₁ ^ (m + 1) = r₁ * r₁ ^ m := by rw [pow_succ']
        _ ≤ 1 * r_max ^ m := mul_le_mul hr₁_lt1.le (pow_le_pow_left₀ hr₁_pos.le (le_max_left _ _) m)
            (pow_nonneg hr₁_pos.le m) zero_le_one
        _ ≤ r_max⁻¹ * ρ ^ n := by simpa only [one_mul] using hrm_le
    · have hkm : k * m ≤ n := Nat.mul_div_le n k
      calc (α⁻¹) ^ n * B ^ m ≤ (α⁻¹) ^ (k * m) * B ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans
              hα_gt1.le)) (inv_le_one_of_one_le₀ hα_gt1.le) hkm) (pow_nonneg hBpos.le m)
        _ = r₂ ^ m := by rw [pow_mul, ← mul_pow]; congr 1; dsimp [r₂]; rw [inv_pow]; ring
        _ ≤ r_max ^ m := pow_le_pow_left₀ hr₂_pos.le (le_max_right _ _) m
        _ ≤ r_max⁻¹ * ρ ^ n := hrm_le
  set Iπ : ℝ := ∫ y, V y ∂μ_inv
  have hIπ_nn : 0 ≤ Iπ := integral_nonneg fun y ↦ zero_le_one.trans (hdrift.one_le y)
  set C₀ : ℝ := 2 * r_max⁻¹ * (1 + (1 + Iπ) / 2)
  refine ⟨ρ, ⟨hρ_pos, hρ_lt1⟩, C₀, by dsimp [C₀]; positivity, ?_, ?_⟩
  · intro x n
    have hros := rosenthal_tvDist_div_two_pow_apply_invariant_le (n₀ := 1) le_rfl hC
      (by simpa using hmin) hbiv (by simpa using hres_int) hres_le hπ x
      (((integrable_const (V x)).add hV_π).div_const 2) n (n / k + 1) (Nat.succ_pos _)
    simp only [Nat.cast_one, add_sub_cancel_right, zpow_natCast, Nat.add_sub_cancel] at hros
    rw [show ∫ y, (V x + V y) / 2 ∂μ_inv = (V x + Iπ) / 2 by
      rw [integral_div, integral_add (integrable_const _) hV_π, integral_const,
        probReal_univ, one_smul]] at hros
    change tvDist ((κ ^ n) x) μ_inv / 2 ≤
      r₁ ^ (n / k + 1) + (α⁻¹) ^ n * B ^ (n / k) * ((V x + Iπ) / 2) at hros
    have hVx_ge : 1 ≤ V x := hdrift.one_le x
    have havg : (V x + Iπ) / 2 ≤ ((1 + Iπ) / 2) * (1 + V x) := by nlinarith
    obtain ⟨hs1, hs2⟩ := hrate_step n
    have hcomb : tvDist ((κ ^ n) x) μ_inv / 2 ≤
        (r_max⁻¹ * (1 + (1 + Iπ) / 2) * (1 + V x)) * ρ ^ n := by
      calc tvDist ((κ ^ n) x) μ_inv / 2
          ≤ r₁ ^ (n / k + 1) + (α⁻¹) ^ n * B ^ (n / k) * ((V x + Iπ) / 2) := hros
        _ ≤ r_max⁻¹ * ρ ^ n + (r_max⁻¹ * ρ ^ n) * (((1 + Iπ) / 2) * (1 + V x)) :=
            add_le_add hs1 (mul_le_mul hs2 havg (by positivity) (by positivity))
        _ = r_max⁻¹ * (1 + ((1 + Iπ) / 2) * (1 + V x)) * ρ ^ n := by ring
        _ ≤ r_max⁻¹ * ((1 + V x) + ((1 + Iπ) / 2) * (1 + V x)) * ρ ^ n := by
            gcongr; linarith
        _ = (r_max⁻¹ * (1 + (1 + Iπ) / 2) * (1 + V x)) * ρ ^ n := by ring
    dsimp [C₀]; linarith
  · intro μ₀ _ hV_μ₀ n
    have hros := rosenthal_tvDist_div_two_pow_comp_invariant_le (n₀ := 1) le_rfl hC
      (by simpa using hmin) hbiv (by simpa using hres_int) hres_le hπ
      (((hV_μ₀.comp_fst μ_inv).add (hV_π.comp_snd μ₀)).div_const 2) n (n / k + 1) (Nat.succ_pos _)
    simp only [Nat.cast_one, add_sub_cancel_right, zpow_natCast, Nat.add_sub_cancel] at hros
    rw [show ∫ p, (V p.1 + V p.2) / 2 ∂(μ₀.prod μ_inv) = (∫ x, V x ∂μ₀ + Iπ) / 2 by
      rw [integral_div, integral_add (hV_μ₀.comp_fst _) (hV_π.comp_snd _),
        integral_prod _ (hV_μ₀.comp_fst _), integral_prod _ (hV_π.comp_snd _)]
      simp [probReal_univ, Iπ]] at hros
    change tvDist ((κ ^ n) ∘ₘ μ₀) μ_inv / 2 ≤
      r₁ ^ (n / k + 1) + (α⁻¹) ^ n * B ^ (n / k) * ((∫ x, V x ∂μ₀ + Iπ) / 2) at hros
    have hIμ_ge : 1 ≤ ∫ x, V x ∂μ₀ := by
      simpa [probReal_univ] using integral_mono (integrable_const (1 : ℝ)) hV_μ₀ hdrift.one_le
    have havg : (∫ x, V x ∂μ₀ + Iπ) / 2 ≤ ((1 + Iπ) / 2) * (1 + ∫ x, V x ∂μ₀) := by nlinarith
    obtain ⟨hs1, hs2⟩ := hrate_step n
    have hcomb : tvDist ((κ ^ n) ∘ₘ μ₀) μ_inv / 2 ≤
        (r_max⁻¹ * (1 + (1 + Iπ) / 2) * (1 + ∫ x, V x ∂μ₀)) * ρ ^ n := by
      calc tvDist ((κ ^ n) ∘ₘ μ₀) μ_inv / 2
          ≤ r₁ ^ (n / k + 1) + (α⁻¹) ^ n * B ^ (n / k) * ((∫ x, V x ∂μ₀ + Iπ) / 2) := hros
        _ ≤ r_max⁻¹ * ρ ^ n + (r_max⁻¹ * ρ ^ n) * (((1 + Iπ) / 2) * (1 + ∫ x, V x ∂μ₀)) :=
            add_le_add hs1 (mul_le_mul hs2 havg (by positivity) (by positivity))
        _ = r_max⁻¹ * (1 + ((1 + Iπ) / 2) * (1 + ∫ x, V x ∂μ₀)) * ρ ^ n := by ring
        _ ≤ r_max⁻¹ * ((1 + ∫ x, V x ∂μ₀) +
              ((1 + Iπ) / 2) * (1 + ∫ x, V x ∂μ₀)) * ρ ^ n := by
            gcongr; linarith
        _ = (r_max⁻¹ * (1 + (1 + Iπ) / 2) * (1 + ∫ x, V x ∂μ₀)) * ρ ^ n := by ring
    dsimp [C₀]; linarith

private lemma integrable_gibbsNegLyap_stationary {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    Integrable (gibbsNegLyap p b) (mixtNegIoiMeasure p a b) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  rw [← gibbsNegYCondX_comp_gigIoi ha hb hp]
  set β : ℝ := 3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)
  have hp2 : 0 < p ^ 2 - 1 / 4 := by nlinarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hV_meas : Measurable (gibbsNegLyap p b) := by
    change Measurable fun y : Ioi (0 : ℝ) ↦ 1 + β * ((y : ℝ) - 3 * (1 / 2 - p) / (2 * b)) ^ 2
    fun_prop
  have hV_nn : ∀ y : Ioi (0 : ℝ), 0 ≤ gibbsNegLyap p b y := fun y ↦ by
    change 0 ≤ 1 + β * ((y : ℝ) - 3 * (1 / 2 - p) / (2 * b)) ^ 2; positivity
  have hstageY := fun x ↦ negStageY_drift_le hb hp zero_lt_one hβ x
  have hgig_inv_sq : Integrable (fun x : Ioi (0 : ℝ) ↦ ((x : ℝ)⁻¹) ^ 2) (gigIoiMeasure p a b) := by
    refine (integrable_comap_Ioi (ae_pos_gigMeasure p a b) (by fun_prop)
      (integrable_rpow_gigMeasure p a b (-2))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_neg x.2.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_pow]
  have hgig_inv : Integrable (fun x : Ioi (0 : ℝ) ↦ (x : ℝ)⁻¹) (gigIoiMeasure p a b) := by
    refine (integrable_comap_Ioi (ae_pos_gigMeasure p a b) (by fun_prop)
      (integrable_rpow_gigMeasure p a b (-1))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_neg x.2.le, Real.rpow_one]
  set c₀ : ℝ := 1 + 9 * β * (1 / 2 - p) / (4 * b ^ 2) + β * (p ^ 2 - 1 / 4) * (3 / (2 * b)) ^ 2
  set c₁ : ℝ := -2 * β * (p ^ 2 - 1 / 4) * (3 / (2 * b))
  set c₂ : ℝ := β * (p ^ 2 - 1 / 4)
  have hdom := ((integrable_const c₀).add (hgig_inv.const_mul c₁)).add (hgig_inv_sq.const_mul c₂)
  rw [Measure.integrable_bind_iff (gibbsNegYCondX p).measurable hV_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ (hstageY x).1, hdom.mono'
    (hV_meas.norm.stronglyMeasurable.integral_kernel).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
  have hnorm_eq : ∫ y, ‖gibbsNegLyap p b y‖ ∂(gibbsNegYCondX p x) =
      ∫ y, gibbsNegLyap p b y ∂(gibbsNegYCondX p x) :=
    integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hV_nn y))
  have hle_x := (hstageY x).2.1
  change ∫ y, gibbsNegLyap p b y ∂(gibbsNegYCondX p x) = _ at hle_x
  rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg hV_nn), hle_x]
  dsimp [c₀, c₁, c₂]; ring_nf; exact le_rfl

private lemma integrable_gibbsPosLyap_stationary {p a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    Integrable gibbsPosLyap (mixtPosIoiMeasure p a b) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  rw [← gibbsPosYCondX_comp_gigIoi ha hb hp]
  have hp1 : 0 < p + 1 / 2 := by linarith
  have hV_meas : Measurable gibbsPosLyap := by
    change Measurable fun y : Ioi (0 : ℝ) ↦ 1 + (y : ℝ); fun_prop
  have hV_nn : ∀ y : Ioi (0 : ℝ), 0 ≤ gibbsPosLyap y := fun y ↦ by
    change 0 ≤ 1 + (y : ℝ); linarith [y.2.le]
  have hstageY := fun x ↦ posStageY_integral_eq hp x
  have hgig_id : Integrable (fun x : Ioi (0 : ℝ) ↦ (x : ℝ)) (gigIoiMeasure p a b) := by
    refine (integrable_comap_Ioi (ae_pos_gigMeasure p a b) (by fun_prop)
      (integrable_rpow_gigMeasure p a b 1)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [Real.rpow_one]
  rw [Measure.integrable_bind_iff (gibbsPosYCondX p).measurable hV_meas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ (hstageY x).1,
    ((integrable_const (1 : ℝ)).add (hgig_id.const_mul (p + 1 / 2))).mono'
      (hV_meas.norm.stronglyMeasurable.integral_kernel).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)⟩
  have hnorm_eq : ∫ y, ‖gibbsPosLyap y‖ ∂(gibbsPosYCondX p x) =
      ∫ y, gibbsPosLyap y ∂(gibbsPosYCondX p x) :=
    integral_congr_ae (ae_of_all _ fun y ↦ Real.norm_of_nonneg (hV_nn y))
  rw [hnorm_eq, Real.norm_of_nonneg (integral_nonneg hV_nn), (hstageY x).2]
  exact le_rfl

private lemma kernel_pow_succ_right {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (n : ℕ) : κ ^ (n + 1) = (κ ^ n) ∘ₖ κ := rfl

private lemma kernel_pow_succ_left {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (n : ℕ) : κ ^ (n + 1) = κ ∘ₖ (κ ^ n) :=
  (Kernel.comp_pow_eq_pow_comp_of_comp_eq rfl n).symm

private lemma xKernel_tvDist_le_of_yKernel {E : Type*} [MeasurableSpace E]
    (κX κY : Kernel E E) [IsMarkovKernel κX] [IsMarkovKernel κY]
    (πX πY : Measure E) [IsProbabilityMeasure πX] [IsProbabilityMeasure πY]
    (hXY : κX ∘ₘ πY = πX) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x : E)
    (hY_decay : ∃ C₁ ≥ 0,
      ∀ n : ℕ, tvDist (((κY ∘ₖ κX) ^ n) ∘ₘ (κY x)) πY ≤ C₁ * ρ ^ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist (((κX ∘ₖ κY) ^ n) x) πX ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist (((κX ∘ₖ κY) ^ n) x) πX) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁, hμ_bound⟩ := hY_decay
  set C : ℝ := max 2 (C₁ / ρ)
  have hbound : ∀ n : ℕ, tvDist (((κX ∘ₖ κY) ^ n) x) πX ≤ C * ρ ^ n := by
    intro n; cases n with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      have hle2 := tvDist_le_add (μ := Measure.dirac x) (ν := πX)
      rw [probReal_univ, probReal_univ] at hle2
      exact hle2.trans (by norm_num; exact le_max_left _ _)
    | succ n =>
      have hcomm : ((κX ∘ₖ κY) ^ n) ∘ₖ κX = κX ∘ₖ ((κY ∘ₖ κX) ^ n) :=
        (Kernel.comp_pow_eq_pow_comp_of_comp_eq (Kernel.comp_assoc κX κY κX).symm n).symm
      have hpow : ((κX ∘ₖ κY) ^ (n + 1)) x = κX ∘ₘ (((κY ∘ₖ κX) ^ n) ∘ₘ (κY x)) := by
        rw [kernel_pow_succ_right, ← Kernel.comp_assoc, hcomm, Kernel.comp_assoc, Kernel.comp_apply,
          Kernel.comp_apply]
      rw [hpow, ← hXY]
      refine (tvDist_comp_le κX (by simp)).trans ((hμ_bound n).trans ?_)
      calc C₁ * ρ ^ n = (C₁ / ρ) * ρ ^ (n + 1) := by rw [pow_succ]; field_simp [hρ.1.ne']
        _ ≤ C * ρ ^ (n + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le _)
  exact ⟨C, le_trans zero_le_two (le_max_left _ _), hbound,
    squeeze_zero (fun _ ↦ tvDist_nonneg) hbound
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C)⟩

private lemma jointKernel_tvDist_le_of_yKernel {E : Type*} [MeasurableSpace E]
    (κX κY : Kernel E E) [IsMarkovKernel κX] [IsMarkovKernel κY]
    (πX πY : Measure E) [IsProbabilityMeasure πX] [IsProbabilityMeasure πY]
    (hXY : κX ∘ₘ πY = πX) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (x y : E)
    (hY_decay : ∃ C₁ ≥ 0,
      ∀ n : ℕ, tvDist (((κY ∘ₖ κX) ^ n) y) πY ≤ C₁ * ρ ^ n) :
    let liftK : Kernel E (E × E) := κX ⊗ₖ (κY.comap Prod.snd measurable_snd)
    let jointK : Kernel (E × E) (E × E) := liftK.comap Prod.snd measurable_snd
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((jointK ^ n) (x, y)) (πX ⊗ₘ κY) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((jointK ^ n) (x, y)) (πX ⊗ₘ κY)) atTop (𝓝 0) := by
  intro liftK jointK
  have hstep : jointK ∘ₖ liftK = liftK ∘ₖ (κY ∘ₖ κX) := by
    ext1 z
    rw [Kernel.comp_apply, Kernel.comp_apply]
    dsimp only [jointK]
    rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, ← Measure.snd, lift_comp_snd_eq]
  have hpow_succ : ∀ n : ℕ, (jointK ^ (n + 1)) (x, y) = liftK ∘ₘ (((κY ∘ₖ κX) ^ n) y) := by
    intro n; induction n with
    | zero =>
      rw [pow_one, pow_zero, Kernel.one_def, Kernel.id_apply]
      ext s hs
      rw [Measure.bind_apply hs liftK.aemeasurable, lintegral_dirac' _ (liftK.measurable_coe hs)]
      rfl
    | succ n ih =>
      rw [kernel_pow_succ_left jointK, Kernel.comp_apply, ih, Measure.comp_assoc, hstep,
        ← Measure.comp_assoc, ← Kernel.comp_apply, ← kernel_pow_succ_left (κY ∘ₖ κX)]
  obtain ⟨C₁, hC₁, hY_bound⟩ := hY_decay
  set C : ℝ := max 2 (C₁ / ρ)
  have hbound : ∀ n : ℕ, tvDist ((jointK ^ n) (x, y)) (πX ⊗ₘ κY) ≤ C * ρ ^ n := by
    intro n; cases n with
    | zero =>
      rw [pow_zero, Kernel.one_def, Kernel.id_apply]
      have hle2 := tvDist_le_add (μ := Measure.dirac (x, y)) (ν := πX ⊗ₘ κY)
      rw [probReal_univ, probReal_univ] at hle2
      exact hle2.trans (by norm_num; exact le_max_left _ _)
    | succ n =>
      rw [hpow_succ n, ← hXY, ← lift_comp_measure_eq_compProd]
      refine (tvDist_comp_le liftK (by simp)).trans ((hY_bound n).trans ?_)
      calc C₁ * ρ ^ n = (C₁ / ρ) * ρ ^ (n + 1) := by rw [pow_succ]; field_simp [hρ.1.ne']
        _ ≤ C * ρ ^ (n + 1) := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le _)
  exact ⟨C, le_trans zero_le_two (le_max_left _ _), hbound,
    squeeze_zero (fun _ ↦ tvDist_nonneg) hbound
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C)⟩

/-! ### Proposition 3 (`prop:geo`) and Algorithm 1 (`alg:gibbs`) geometric ergodicity -/

private lemma gibbsNegLyap_le_of_le {p b M : ℝ} (hp : p < -1 / 2)
    {z : Ioi (0 : ℝ)} (hz : (z : ℝ) ≤ M) :
    gibbsNegLyap p b z ≤
      1 + (3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)) * (M + |3 * (1 / 2 - p) / (2 * b)|) ^ 2 := by
  have hp2 : 0 < p ^ 2 - 1 / 4 := by nlinarith
  have hc : 0 ≤ 3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2) := by positivity
  set μ : ℝ := 3 * (1 / 2 - p) / (2 * b)
  have habs : |(z : ℝ) - μ| ≤ M + |μ| := by
    calc |(z : ℝ) - μ| ≤ |(z : ℝ)| + |μ| := abs_sub _ _
      _ = (z : ℝ) + |μ| := by rw [abs_of_pos z.2]
      _ ≤ M + |μ| := by linarith
  have hsq : ((z : ℝ) - μ) ^ 2 ≤ (M + |μ|) ^ 2 := by
    rw [← sq_abs ((z : ℝ) - μ)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [gibbsNegLyap_apply]
  gcongr

/-- **Proposition 3 (`prop:geo`, `Y`-marginal, `p < -1 / 2`)**: quantitative geometric
total-variation convergence of `gibbsNegYKernel p a b` to `mixtNegIoiMeasure p a b`. -/
theorem gibbsNegYKernel_tvDist_le {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (y : Ioi (0 : ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((gibbsNegYKernel p a b ^ n) y) (mixtNegIoiMeasure p a b) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((gibbsNegYKernel p a b ^ n) y) (mixtNegIoiMeasure p a b))
        atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_mixtNegIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsNegYKernel ha hb hp
  obtain ⟨_, d, M, _, _, _, hC_meas, hC_le, hd_out, hd_gt, hdrift⟩ :=
    satisfiesUnivariateDrift_gibbsNegYKernel ha hb hp
  obtain ⟨ε, hε_pos, hε_lt, hmin⟩ :=
    isSmallSetDoeblinMinorized_gibbsNegYKernel ha hb hp hC_le
  have hp2 : 0 < p ^ 2 - 1 / 4 := by nlinarith
  set d_in : ℝ :=
    1 + (3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)) * (M + |3 * (1 / 2 - p) / (2 * b)|) ^ 2
  obtain ⟨ρ, hρ, C₀, hC₀, hY_bound, _⟩ :=
    rosenthal_geometric_decay_of_univariateDrift hC_meas hmin hε_pos hε_lt hdrift
      (by positivity) (fun z hz ↦ gibbsNegLyap_le_of_le hp (hC_le z hz))
      hd_out hd_gt (gibbsNegYKernel_invariant ha hb hp)
      (integrable_gibbsNegLyap_stationary ha hb hp)
  refine ⟨ρ, hρ, fun y ↦ ?_⟩
  have hVnn : 0 ≤ gibbsNegLyap p b y := zero_le_one.trans (hdrift.one_le y)
  exact ⟨C₀ * (1 + gibbsNegLyap p b y), by positivity, fun n ↦ hY_bound y n,
    squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ hY_bound y n)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul _)⟩

/-- **Proposition 3 (`prop:geo`, `X`-marginal, `p < -1 / 2`)**: quantitative geometric
total-variation convergence of `gibbsNegXKernel p a b` to `gigIoiMeasure p a b`. -/
theorem gibbsNegXKernel_tvDist_le {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (x : Ioi (0 : ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((gibbsNegXKernel p a b ^ n) x) (gigIoiMeasure p a b) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((gibbsNegXKernel p a b ^ n) x) (gigIoiMeasure p a b))
        atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isProbabilityMeasure_mixtNegIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  have _ := isMarkovKernel_gibbsNegYKernel ha hb hp
  obtain ⟨_, d, M, _, _, _, hC_meas, hC_le, hd_out, hd_gt, hdrift⟩ :=
    satisfiesUnivariateDrift_gibbsNegYKernel ha hb hp
  obtain ⟨ε, hε_pos, hε_lt, hmin⟩ :=
    isSmallSetDoeblinMinorized_gibbsNegYKernel ha hb hp hC_le
  have hp2 : 0 < p ^ 2 - 1 / 4 := by nlinarith
  set d_in : ℝ :=
    1 + (3 * b ^ 2 / (8 * (p ^ 2 - 1 / 4) ^ 2)) * (M + |3 * (1 / 2 - p) / (2 * b)|) ^ 2
  obtain ⟨ρ, hρ, C₀, hC₀, _, hμ_bound⟩ :=
    rosenthal_geometric_decay_of_univariateDrift hC_meas hmin hε_pos hε_lt hdrift
      (by positivity) (fun z hz ↦ gibbsNegLyap_le_of_le hp (hC_le z hz))
      hd_out hd_gt (gibbsNegYKernel_invariant ha hb hp)
      (integrable_gibbsNegLyap_stationary ha hb hp)
  refine ⟨ρ, hρ, fun x ↦ ?_⟩
  have hY_x := negStageY_drift_le hb hp zero_lt_one (by positivity : 0 < 3 * b ^ 2 /
    (8 * (p ^ 2 - 1 / 4) ^ 2)) x
  have hI_nn : 0 ≤ ∫ y, gibbsNegLyap p b y ∂(gibbsNegYCondX p x) :=
    integral_nonneg fun y ↦ zero_le_one.trans (hdrift.one_le y)
  rw [gibbsNegXKernel_def]
  exact xKernel_tvDist_le_of_yKernel (gibbsNegXCondY p a b) (gibbsNegYCondX p)
    (gigIoiMeasure p a b) (mixtNegIoiMeasure p a b) (gibbsNegXCondY_comp_mixtNegIoi ha hb hp)
    hρ x ⟨C₀ * (1 + ∫ y, gibbsNegLyap p b y ∂(gibbsNegYCondX p x)), by positivity,
      fun n ↦ hμ_bound _ hY_x.1 n⟩

/-- **Proposition 3 (`prop:geo`, joint `(X, Y)` chain, `p < -1 / 2`)**: quantitative geometric
total-variation convergence of `gibbsNegJointKernel p a b`. -/
theorem gibbsNegJointKernel_tvDist_le {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : p < -1 / 2) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (x y : Ioi (0 : ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((gibbsNegJointKernel p a b ^ n) (x, y))
        (gigIoiMeasure p a b ⊗ₘ gibbsNegYCondX p) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((gibbsNegJointKernel p a b ^ n) (x, y))
        (gigIoiMeasure p a b ⊗ₘ gibbsNegYCondX p)) atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isProbabilityMeasure_mixtNegIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsNegYCondX hp
  obtain ⟨ρ, hρ, hY⟩ := gibbsNegYKernel_tvDist_le ha hb hp
  refine ⟨ρ, hρ, fun x y ↦ ?_⟩
  obtain ⟨C₁, hC₁, hY_bound, _⟩ := hY y
  rw [gibbsNegJointKernel_def, gibbsNegLiftKernel_def]
  simpa only using jointKernel_tvDist_le_of_yKernel (gibbsNegXCondY p a b) (gibbsNegYCondX p)
    (gigIoiMeasure p a b) (mixtNegIoiMeasure p a b) (gibbsNegXCondY_comp_mixtNegIoi ha hb hp)
    hρ x y ⟨C₁, hC₁, hY_bound⟩

/-- **Proposition 3 (`prop:geo`, `Y`-marginal, `-1 / 2 < p`)**: quantitative geometric
total-variation convergence of `gibbsPosYKernel p a b` to `mixtPosIoiMeasure p a b`. -/
theorem gibbsPosYKernel_tvDist_le {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (y : Ioi (0 : ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((gibbsPosYKernel p a b ^ n) y) (mixtPosIoiMeasure p a b) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((gibbsPosYKernel p a b ^ n) y) (mixtPosIoiMeasure p a b))
        atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_mixtPosIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsPosYKernel ha hb hp
  obtain ⟨_, d, M, _, _, _, hC_meas, hC_le, hd_out, hd_gt, hdrift⟩ :=
    satisfiesUnivariateDrift_gibbsPosYKernel ha hb hp
  obtain ⟨ε, hε_pos, hε_lt, hmin⟩ :=
    isSmallSetDoeblinMinorized_gibbsPosYKernel ha hb hp hC_le
  obtain ⟨ρ, hρ, C₀, hC₀, hY_bound, _⟩ :=
    rosenthal_geometric_decay_of_univariateDrift hC_meas hmin hε_pos hε_lt hdrift
      (by positivity : 0 < 1 + M) (fun z hz ↦ by rw [gibbsPosLyap_apply]; linarith [hC_le z hz])
      hd_out hd_gt (gibbsPosYKernel_invariant ha hb hp)
      (integrable_gibbsPosLyap_stationary ha hb hp)
  refine ⟨ρ, hρ, fun y ↦ ?_⟩
  have hVnn : 0 ≤ gibbsPosLyap y := zero_le_one.trans (hdrift.one_le y)
  exact ⟨C₀ * (1 + gibbsPosLyap y), by positivity, fun n ↦ hY_bound y n,
    squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ hY_bound y n)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul _)⟩

/-- **Proposition 3 (`prop:geo`, `X`-marginal, `-1 / 2 < p`)**: quantitative geometric
total-variation convergence of `gibbsPosXKernel p a b` to `gigIoiMeasure p a b`. -/
theorem gibbsPosXKernel_tvDist_le {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (x : Ioi (0 : ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((gibbsPosXKernel p a b ^ n) x) (gigIoiMeasure p a b) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((gibbsPosXKernel p a b ^ n) x) (gigIoiMeasure p a b))
        atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isProbabilityMeasure_mixtPosIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  have _ := isMarkovKernel_gibbsPosYKernel ha hb hp
  obtain ⟨_, d, M, _, _, _, hC_meas, hC_le, hd_out, hd_gt, hdrift⟩ :=
    satisfiesUnivariateDrift_gibbsPosYKernel ha hb hp
  obtain ⟨ε, hε_pos, hε_lt, hmin⟩ :=
    isSmallSetDoeblinMinorized_gibbsPosYKernel ha hb hp hC_le
  obtain ⟨ρ, hρ, C₀, hC₀, _, hμ_bound⟩ :=
    rosenthal_geometric_decay_of_univariateDrift hC_meas hmin hε_pos hε_lt hdrift
      (by positivity : 0 < 1 + M) (fun z hz ↦ by rw [gibbsPosLyap_apply]; linarith [hC_le z hz])
      hd_out hd_gt (gibbsPosYKernel_invariant ha hb hp)
      (integrable_gibbsPosLyap_stationary ha hb hp)
  refine ⟨ρ, hρ, fun x ↦ ?_⟩
  have hY_x := posStageY_integral_eq hp x
  have hI_nn : 0 ≤ ∫ y, gibbsPosLyap y ∂(gibbsPosYCondX p x) :=
    integral_nonneg fun y ↦ zero_le_one.trans (hdrift.one_le y)
  rw [gibbsPosXKernel_def]
  exact xKernel_tvDist_le_of_yKernel (gibbsPosXCondY p a b) (gibbsPosYCondX p)
    (gigIoiMeasure p a b) (mixtPosIoiMeasure p a b) (gibbsPosXCondY_comp_mixtPosIoi ha hb hp)
    hρ x ⟨C₀ * (1 + ∫ y, gibbsPosLyap y ∂(gibbsPosYCondX p x)), by positivity,
      fun n ↦ hμ_bound _ hY_x.1 n⟩

/-- **Proposition 3 (`prop:geo`, joint `(X, Y)` chain, `-1 / 2 < p`)**: quantitative geometric
total-variation convergence of `gibbsPosJointKernel p a b`. -/
theorem gibbsPosJointKernel_tvDist_le {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : -1 / 2 < p) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (x y : Ioi (0 : ℝ)), ∃ C : ℝ, 0 ≤ C ∧
      (∀ n : ℕ, tvDist ((gibbsPosJointKernel p a b ^ n) (x, y))
        (gigIoiMeasure p a b ⊗ₘ gibbsPosYCondX p) ≤ C * ρ ^ n) ∧
      Tendsto (fun n : ℕ ↦ tvDist ((gibbsPosJointKernel p a b ^ n) (x, y))
        (gigIoiMeasure p a b ⊗ₘ gibbsPosYCondX p)) atTop (𝓝 0) := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  have _ := isProbabilityMeasure_mixtPosIoiMeasure ha hb hp
  have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
  have _ := isMarkovKernel_gibbsPosYCondX hp
  obtain ⟨ρ, hρ, hY⟩ := gibbsPosYKernel_tvDist_le ha hb hp
  refine ⟨ρ, hρ, fun x y ↦ ?_⟩
  obtain ⟨C₁, hC₁, hY_bound, _⟩ := hY y
  rw [gibbsPosJointKernel_def, gibbsPosLiftKernel_def]
  simpa only using jointKernel_tvDist_le_of_yKernel (gibbsPosXCondY p a b) (gibbsPosYCondX p)
    (gigIoiMeasure p a b) (mixtPosIoiMeasure p a b) (gibbsPosXCondY_comp_mixtPosIoi ha hb hp)
    hρ x y ⟨C₁, hC₁, hY_bound⟩

/-- **Algorithm 1 (`alg:gibbs`) geometric convergence for all `p : ℝ`**: for any `0 < a`, `0 < b`,
and `p : ℝ`, the `n`-th draw law `algGibbsLaw p a b n` converges geometrically in total variation
to `gigMeasure p a b` (and exactly in one step when `p = -1 / 2`). -/
theorem algGibbsLaw_tvDist_le (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ (C : ℝ) (ρ : ℝ), 0 ≤ C ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, tvDist (algGibbsLaw p a b n) (gigMeasure p a b) ≤ C * ρ ^ n := by
  have _ := isProbabilityMeasure_gigIoiMeasure p ha hb
  rcases lt_trichotomy p (-1 / 2) with hlt | rfl | hgt
  · have _ := isProbabilityMeasure_mixtNegIoiMeasure ha hb hlt
    have _ := isMarkovKernel_gibbsNegXCondY (p := p) ha hb
    have _ := isMarkovKernel_gibbsNegYKernel ha hb hlt
    let y₀ : Ioi (0 : ℝ) := ⟨algGibbsInitY p a b, algGibbsInitY_pos ha hb hlt.ne⟩
    obtain ⟨ρ, hρ, hY⟩ := gibbsNegYKernel_tvDist_le ha hb hlt
    obtain ⟨C, hC, hY_bound, _⟩ := hY y₀
    refine ⟨C, ρ, hC, hρ, fun n ↦ ?_⟩
    have hlaw : algGibbsLaw p a b n =
        ((gibbsNegXCondY p a b ∘ₘ ((gibbsNegYKernel p a b ^ n) y₀))).map Subtype.val :=
      algGibbsLaw_of_lt ha hb hlt n
    have hgig : gigMeasure p a b =
        (gibbsNegXCondY p a b ∘ₘ mixtNegIoiMeasure p a b).map Subtype.val := by
      rw [gibbsNegXCondY_comp_mixtNegIoi ha hb hlt, map_val_gigIoiMeasure p a b]
    rw [hlaw, hgig]
    exact (tvDist_map_coe_le _ _).trans
      ((tvDist_comp_le (gibbsNegXCondY p a b) (by simp)).trans (hY_bound n))
  · refine ⟨0, 1 / 2, le_rfl, ⟨by norm_num, by norm_num⟩, fun n ↦ ?_⟩
    rw [algGibbsLaw_neg_one_half, gigMeasure_neg_one_half ha hb, tvDist_self, zero_mul]
  · have _ := isProbabilityMeasure_mixtPosIoiMeasure ha hb hgt
    have _ := isMarkovKernel_gibbsPosXCondY (p := p) ha hb
    have _ := isMarkovKernel_gibbsPosYKernel ha hb hgt
    let y₀ : Ioi (0 : ℝ) := ⟨algGibbsInitY p a b, algGibbsInitY_pos ha hb hgt.ne'⟩
    obtain ⟨ρ, hρ, hY⟩ := gibbsPosYKernel_tvDist_le ha hb hgt
    obtain ⟨C, hC, hY_bound, _⟩ := hY y₀
    refine ⟨C, ρ, hC, hρ, fun n ↦ ?_⟩
    have hlaw : algGibbsLaw p a b n =
        ((gibbsPosXCondY p a b ∘ₘ ((gibbsPosYKernel p a b ^ n) y₀))).map Subtype.val :=
      algGibbsLaw_of_gt ha hb hgt n
    have hgig : gigMeasure p a b =
        (gibbsPosXCondY p a b ∘ₘ mixtPosIoiMeasure p a b).map Subtype.val := by
      rw [gibbsPosXCondY_comp_mixtPosIoi ha hb hgt, map_val_gigIoiMeasure p a b]
    rw [hlaw, hgig]
    exact (tvDist_map_coe_le _ _).trans
      ((tvDist_comp_le (gibbsPosXCondY p a b) (by simp)).trans (hY_bound n))

/-- **Algorithm 1 (`alg:gibbs`) total-variation ergodicity**: `algGibbsLaw p a b n` converges to
`gigMeasure p a b` in total variation as `n → ∞` for all `0 < a`, `0 < b`, and `p : ℝ`. -/
theorem tendsto_tvDist_algGibbsLaw (p : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ tvDist (algGibbsLaw p a b n) (gigMeasure p a b)) atTop (𝓝 0) := by
  obtain ⟨C, ρ, _, hρ, hbound⟩ := algGibbsLaw_tvDist_le p ha hb
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) hbound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2).const_mul C)

end Papers.arxiv_2401_00749

end
