module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06615.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Univariate Gaussian Mixture Total-Variation Approximation

Constructive total-variation convergence of equally spaced one-dimensional Gaussian mixtures with
uniform component standard deviation $\sigma_N = N^{-p}$ ($p \in (0, 1)$) to the standard normal
measure $\nu_0 = \mathcal{N}(0, 1)$, formalizing the univariate approximation theory of D. Luo,
J. Chen, P. Chen, and O. Ghattas, *Gaussian mixture Taylor approximations of risk measures
constrained by PDEs with Gaussian random field inputs* (`arXiv:2408.06615v1`).

## Main declarations

* `Papers.«arxiv-2408.06615».unifGridScale`: reduced Gaussian scale
  $s_N = \sigma_N \sqrt{1 - \sigma_N^2}$ arising from completing the square in the density ratio.
* `Papers.«arxiv-2408.06615».gaussianPDFReal_mul_unifGridVar_div`: completing-the-square identity
  for $\pi_0(\mu)\,\mathcal{N}(\mu, \sigma_N^2)(x) / \pi_0(x)$.
* `Papers.«arxiv-2408.06615».tendsto_midpointRiemannSum_gaussianPDFReal`: convergence of the
  midpoint Riemann sum $\frac{2L}{N}\sum_{k=1}^N \pi_0(\mu_N^k)$ to $\nu_0((-L, L))$.
* `Papers.«arxiv-2408.06615».tendsto_unifGridMixturePDFReal_div_of_abs_lt`,
  `Papers.«arxiv-2408.06615».tendsto_unifGridMixturePDFReal_div_of_lt_abs`,
  `Papers.«arxiv-2408.06615».eventually_unifGridMixturePDFReal_div_le`: pointwise convergence and
  eventual uniform upper bound for the density ratio $\pi_N(x) / \pi_0(x)$.
* `Papers.«arxiv-2408.06615».probTvDist_gaussianReal_unifGridMixture`: representation of
  $d_{\mathrm{TV}}(\nu_0, \nu_{0,N})$ as
  $\frac{1}{2}\int_{\mathbb{R}} |1 - \pi_N(x)/\pi_0(x)|\,d\nu_0(x)$.
* `Papers.«arxiv-2408.06615».exists_unifGridMixture_probTvDist_le`,
  `Papers.«arxiv-2408.06615».exists_univariate_gaussianMixture_probTvDist_le`: existence of
  $N$-component univariate Gaussian mixtures with uniform variance $\sigma_N^2 = N^{-2p}$ within
  arbitrary total-variation tolerance $\varepsilon > 0$ of $\mathcal{N}(0, 1)$.

## Source correspondence

* `taylorgm_main.tex` Section 5.1 Proposition 5.1 (`\label{thm:gm_1d}`, lines 607–616) and
  `appendix_proofs.tex` Section B.1 proof of Proposition 5.1 (lines 3–77) and Lemma B.1
  (`\label{lemma:ratio_convergence}`, lines 80–304) of `arXiv:2408.06615v1`.

## Formalization notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Convexity Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Reduced scale and completing-the-square identity -/

/-- Reduced component scale $s_N = \sigma_N \sqrt{1 - \sigma_N^2}$ associated with uniform
standard deviation $\sigma_N = N^{-p}$. -/
def unifGridScale (p : ℝ) (N : ℕ) : ℝ :=
  unifGridStdDev p N * √(1 - unifGridStdDev p N ^ 2)

/-- Definitional unfolding of `unifGridScale`. -/
theorem unifGridScale_def :
    unifGridScale = fun p N ↦ unifGridStdDev p N * √(1 - unifGridStdDev p N ^ 2) := by rfl

/-- Pointwise evaluation of `unifGridScale`. -/
@[simp, grind =]
theorem unifGridScale_apply (p : ℝ) (N : ℕ) :
    unifGridScale p N = unifGridStdDev p N * √(1 - unifGridStdDev p N ^ 2) := by rfl

private lemma unifGridStdDev_pos (p : ℝ) {N : ℕ} [NeZero N] : 0 < unifGridStdDev p N := by
  rw [unifGridStdDev_apply]; exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_neZero N)) _

private lemma unifGridVar_ne_zero (p : ℝ) (N : ℕ) [NeZero N] : unifGridVar p N ≠ 0 := by
  intro h
  have hc : ((unifGridVar p N : ℝ≥0) : ℝ) = 0 := by rw [h, NNReal.coe_zero]
  rw [coe_unifGridVar] at hc; exact (pow_ne_zero 2 (unifGridStdDev_pos p).ne') hc

private lemma one_sub_unifGridStdDev_sq_pos {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 2 ≤ N) :
    0 < 1 - unifGridStdDev p N ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  have h0 : 0 < unifGridStdDev p N := unifGridStdDev_pos p
  have h1 : unifGridStdDev p N < 1 := by
    rw [unifGridStdDev_apply]
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    exact (Real.rpow_lt_rpow_of_exponent_lt hN1 (neg_lt_zero.mpr hp)).trans_eq (Real.rpow_zero _)
  nlinarith

private lemma unifGridScale_pos {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 2 ≤ N) :
    0 < unifGridScale p N := by
  have : NeZero N := ⟨by omega⟩
  rw [unifGridScale_apply]
  exact mul_pos (unifGridStdDev_pos p) (Real.sqrt_pos.mpr (one_sub_unifGridStdDev_sq_pos hp hN))

/-- The reduced scale $s_N = \sigma_N \sqrt{1 - \sigma_N^2}$ never exceeds $\sigma_N$. -/
theorem unifGridScale_le_unifGridStdDev (p : ℝ) (N : ℕ) :
    unifGridScale p N ≤ unifGridStdDev p N := by
  have hσ : 0 ≤ unifGridStdDev p N := by
    rw [unifGridStdDev_apply]; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [unifGridScale_apply]
  exact mul_le_of_le_one_right hσ
    (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (unifGridStdDev p N)]))

/-- Completing-the-square identity expressing the product of the standard normal prior density
$\pi_0(\mu)$ and a component Gaussian density $\mathcal{N}(\mu, \sigma_N^2)(x)$ divided by
$\pi_0(x)$ in terms of a Gaussian kernel in $\mu$ centered at $(1 - \sigma_N^2)x$ with standard
deviation $s_N = \sigma_N \sqrt{1 - \sigma_N^2}$. -/
theorem gaussianPDFReal_mul_unifGridVar_div {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (μ x : ℝ) :
    gaussianPDFReal 0 1 μ * gaussianPDFReal μ (unifGridVar p N) x / gaussianPDFReal 0 1 x =
      √(1 - unifGridStdDev p N ^ 2) *
        Real.exp ((unifGridStdDev p N * μ) ^ 2 / (2 * (1 - unifGridStdDev p N ^ 2))) *
        (1 / (unifGridScale p N * √(2 * π))) *
        Real.exp (-(μ - (1 - unifGridStdDev p N ^ 2) * x) ^ 2 / (2 * unifGridScale p N ^ 2)) := by
  have : NeZero N := ⟨by omega⟩
  have hsq : unifGridScale p N ^ 2 = unifGridStdDev p N ^ 2 * (1 - unifGridStdDev p N ^ 2) := by
    rw [unifGridScale_apply, mul_pow, Real.sq_sqrt (one_sub_unifGridStdDev_sq_pos hp.1 hN).le]
  rw [hsq, unifGridScale_apply]
  set σ := unifGridStdDev p N
  have hσ : 0 < σ := unifGridStdDev_pos p
  have h1σ : 0 < 1 - σ ^ 2 := one_sub_unifGridStdDev_sq_pos hp.1 hN
  have hsqrt2pi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_var : √(2 * π * (unifGridVar p N : ℝ)) = √(2 * π) * σ := by
    rw [coe_unifGridVar, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [TauCeti.Probability.gaussianPDFReal_zero_one μ,
    TauCeti.Probability.gaussianPDFReal_zero_one x, gaussianPDFReal_def, hsqrt_var, coe_unifGridVar]
  have hexp_lhs : (√(2 * π))⁻¹ * Real.exp (-(μ ^ 2 / 2)) *
        ((√(2 * π) * σ)⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))) /
        ((√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      (σ * √(2 * π))⁻¹ * Real.exp (-(μ ^ 2 / 2) + -(x - μ) ^ 2 / (2 * σ ^ 2) - -(x ^ 2 / 2)) := by
    rw [Real.exp_sub, Real.exp_add]
    field_simp [hsqrt2pi.ne', hσ.ne', Real.exp_ne_zero (-(x ^ 2 / 2))]
  have hexp_rhs : √(1 - σ ^ 2) * Real.exp ((σ * μ) ^ 2 / (2 * (1 - σ ^ 2))) *
        (1 / (σ * √(1 - σ ^ 2) * √(2 * π))) *
        Real.exp (-(μ - (1 - σ ^ 2) * x) ^ 2 / (2 * (σ ^ 2 * (1 - σ ^ 2)))) =
      (σ * √(2 * π))⁻¹ * Real.exp ((σ * μ) ^ 2 / (2 * (1 - σ ^ 2)) +
        -(μ - (1 - σ ^ 2) * x) ^ 2 / (2 * (σ ^ 2 * (1 - σ ^ 2)))) := by
    rw [Real.exp_add]; field_simp [hsqrt2pi.ne', hσ.ne', (Real.sqrt_pos.mpr h1σ).ne']
  rw [hexp_lhs, hexp_rhs]; congr 2; field_simp [hσ.ne', h1σ.ne']; ring

/-! ### Total-variation midpoint Riemann-sum bound for the standard Gaussian density -/

private def stdNormalVarFun (u : ℝ) : ℝ :=
  if u ≤ 0 then gaussianPDFReal 0 1 u else 2 * gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 u

private lemma gaussianPDFReal_zero_one_le_at_zero (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ gaussianPDFReal 0 1 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  rcases le_total 0 u with hu | hu
  · exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 h0_mem hu hu
  · rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 u]
    exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 h0_mem
      (neg_nonneg.mpr hu) (neg_nonneg.mpr hu)

private lemma monotone_stdNormalVarFun : Monotone stdNormalVarFun := by
  intro x y hxy; unfold stdNormalVarFun; split_ifs with hx hy hy
  · rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 x,
      ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 y]
    exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
      (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_le_neg hxy)
  · linarith [gaussianPDFReal_zero_one_le_at_zero x, gaussianPDFReal_zero_one_le_at_zero y]
  · linarith
  · linarith [TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
      (le_of_not_ge hx) (le_of_not_ge hy) hxy]

private lemma abs_gaussianPDFReal_sub_le_varFun_of_le {m t : ℝ} (hmt : m ≤ t) :
    |gaussianPDFReal 0 1 m - gaussianPDFReal 0 1 t| ≤
      stdNormalVarFun t - stdNormalVarFun m := by
  unfold stdNormalVarFun; split_ifs with ht hm hm
  · have hle : gaussianPDFReal 0 1 m ≤ gaussianPDFReal 0 1 t := by
      rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 m,
        ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 t]
      exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
        (neg_nonneg.mpr ht) (neg_nonneg.mpr hm) (neg_le_neg hmt)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
  · linarith
  · rw [abs_sub_le_iff]
    exact ⟨by linarith [gaussianPDFReal_zero_one_le_at_zero m],
      by linarith [gaussianPDFReal_zero_one_le_at_zero t]⟩
  · have hge := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
      (le_of_not_ge hm) (le_of_not_ge ht) hmt
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

private lemma abs_gaussianPDFReal_sub_le_varFun {a b s t : ℝ}
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |gaussianPDFReal 0 1 s - gaussianPDFReal 0 1 t| ≤
      stdNormalVarFun b - stdNormalVarFun a := by
  rcases le_total s t with hst | hts
  · exact (abs_gaussianPDFReal_sub_le_varFun_of_le hst).trans
      (sub_le_sub (monotone_stdNormalVarFun ht.2) (monotone_stdNormalVarFun hs.1))
  · rw [abs_sub_comm]
    exact (abs_gaussianPDFReal_sub_le_varFun_of_le hts).trans
      (sub_le_sub (monotone_stdNormalVarFun hs.2) (monotone_stdNormalVarFun ht.1))

private lemma abs_midpointRiemannSum_gaussianPDFReal_sub_le
    (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (M : ℕ) :
    |h * ∑ k : Fin M, gaussianPDFReal 0 1 (a + ((k : ℝ) + 1 / 2) * h) -
        ∫ t in a..(a + (M : ℝ) * h), gaussianPDFReal 0 1 t| ≤
      h * (2 * gaussianPDFReal 0 1 0) := by
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
  let z : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hz_sub : ∀ k : ℕ, z (k + 1) - z k = h := fun k ↦ by dsimp [z]; push_cast; ring
  have hz_le : ∀ k : ℕ, z k ≤ z (k + 1) := fun k ↦ by linarith [hz_sub k]
  have hint : ∀ k < M, IntervalIntegrable (gaussianPDFReal 0 1) volume (z k) (z (k + 1)) :=
    fun k _ ↦ hcont.intervalIntegrable _ _
  have hsum_int : (∫ t in a..(a + (M : ℝ) * h), gaussianPDFReal 0 1 t) =
      ∑ k : Fin M, ∫ t in (z k)..(z (k + 1)), gaussianPDFReal 0 1 t := by
    rw [show a + (M : ℝ) * h = z M from rfl, show a = z 0 by simp [z],
      ← intervalIntegral.sum_integral_adjacent_intervals hint,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in (z k)..(z (k + 1)), gaussianPDFReal 0 1 t) M]
  have hterm : ∀ k : Fin M,
      |h * gaussianPDFReal 0 1 (a + ((k : ℝ) + 1 / 2) * h) -
          ∫ t in (z k)..(z (k + 1)), gaussianPDFReal 0 1 t| ≤
        h * (stdNormalVarFun (z ((k : ℕ) + 1)) - stdNormalVarFun (z k)) := fun k ↦ by
    set mk := a + ((k : ℝ) + 1 / 2) * h
    have hmk : mk ∈ Set.Icc (z k) (z ((k : ℕ) + 1)) := by
      dsimp [mk, z]; push_cast; constructor <;> linarith
    have hconst : h * gaussianPDFReal 0 1 mk =
        ∫ _ in (z k)..(z (k + 1)), gaussianPDFReal 0 1 mk := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hz_sub]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k k.isLt)]
    refine (intervalIntegral.abs_integral_le_integral_abs (hz_le k)).trans
      ((intervalIntegral.integral_mono_on (hz_le k)
        ((continuous_const.sub hcont).abs.intervalIntegrable _ _) intervalIntegrable_const
        (fun t ht ↦ abs_gaussianPDFReal_sub_le_varFun hmk ht)).trans_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul, hz_sub]
  have hv0 : 0 ≤ stdNormalVarFun (z 0) := by
    unfold stdNormalVarFun; split_ifs
    · exact gaussianPDFReal_nonneg 0 1 _
    · linarith [gaussianPDFReal_zero_one_le_at_zero (z 0), gaussianPDFReal_nonneg 0 1 0]
  have hvM : stdNormalVarFun (z M) ≤ 2 * gaussianPDFReal 0 1 0 := by
    unfold stdNormalVarFun; split_ifs
    · linarith [gaussianPDFReal_zero_one_le_at_zero (z M), gaussianPDFReal_nonneg 0 1 0]
    · linarith [gaussianPDFReal_nonneg 0 1 (z M)]
  rw [Finset.mul_sum, hsum_int, ← Finset.sum_sub_distrib]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)).trans ?_
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ stdNormalVarFun (z (k + 1)) - stdNormalVarFun (z k)) M,
    Finset.sum_range_sub (fun k ↦ stdNormalVarFun (z k)) M]
  exact mul_le_mul_of_nonneg_left (by linarith) hh

/-! ### Standard Gaussian ball measure and midpoint Riemann sum -/

private lemma gaussianReal_real_Ioo_eq_intervalIntegral {L : ℝ} (hL : 0 ≤ L) :
    (gaussianReal 0 1).real (Set.Ioo (-L) L) = ∫ t in (-L)..L, gaussianPDFReal 0 1 t := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x),
    intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma gaussianReal_real_Ioo_pos {L : ℝ} (hL : 0 < L) :
    0 < (gaussianReal 0 1).real (Set.Ioo (-L) L) :=
  TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
    (l := (-L : ℝ)) (r := (L : ℝ)) (by exact_mod_cast (by linarith : -L < L))
    (fun x hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩)

private lemma tendsto_gaussianReal_real_Ioo_atTop :
    Filter.Tendsto (fun L : ℝ ↦ (gaussianReal 0 1).real (Set.Ioo (-L) L))
      Filter.atTop (nhds 1) := by
  have hc : (0 : ℝ) < (√(2 * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
  have htop : Filter.Tendsto (fun L : ℝ ↦ (L - 0) / √(2 * ((1 : ℝ≥0) : ℝ)))
      Filter.atTop Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop hc tendsto_id).congr fun L ↦ by dsimp; ring
  have hbot : Filter.Tendsto (fun L : ℝ ↦ (-L - 0) / √(2 * ((1 : ℝ≥0) : ℝ)))
      Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_id)).congr fun L ↦ by dsimp; ring
  have herf : Filter.Tendsto
      (fun L : ℝ ↦ (TauCeti.Real.erf ((L - 0) / √(2 * ((1 : ℝ≥0) : ℝ))) -
        TauCeti.Real.erf ((-L - 0) / √(2 * ((1 : ℝ≥0) : ℝ)))) / 2) Filter.atTop (nhds 1) := by
    rw [show nhds (1 : ℝ) = nhds (((1 : ℝ) - -1) / 2) by congr 1; norm_num]
    exact ((TauCeti.Real.tendsto_erf_atTop.comp htop).sub
      (TauCeti.Real.tendsto_erf_atBot.comp hbot)).div_const (2 : ℝ)
  refine herf.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
  rw [gaussianReal_real_Ioo_eq_intervalIntegral hL,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (-L) L]

/-- For $L > 0$, the midpoint Riemann sum $\frac{2L}{N+1}\sum_{k=0}^{N} \pi_0(\mu_{N+1}^k)$ of the
standard normal density over $(-L, L)$ converges as $N \to \infty$ to $\nu_0((-L, L))$. -/
theorem tendsto_midpointRiemannSum_gaussianPDFReal {L : ℝ} (hL : 0 < L) :
    Filter.Tendsto
      (fun N : ℕ ↦ (2 * L / ((N + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (N + 1), gaussianPDFReal 0 1 (unifGridMean L (N + 1) k))
      Filter.atTop (nhds ((gaussianReal 0 1).real (Set.Ioo (-L) L))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have h_inv : Filter.Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h_err := (h_inv.const_mul (2 * L)).mul_const (2 * gaussianPDFReal 0 1 0)
  rw [mul_zero, zero_mul] at h_err
  filter_upwards [(tendsto_order.mp h_err).2 ε hε] with N hN
  rw [Real.dist_eq, gaussianReal_real_Ioo_eq_intervalIntegral hL.le]
  set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ := 2 * L / (M : ℝ)
  have haM : -L + (M : ℝ) * h = L := by dsimp [h]; field_simp [hM_pos.ne']; ring
  have hmid : ∀ k : Fin M, unifGridMean L M k = -L + ((k : ℝ) + 1 / 2) * h := fun k ↦ by
    rw [unifGridMean_eq_midpoint]; dsimp [h]; field_simp [hM_pos.ne']
  simp_rw [hmid]
  have hbound := abs_midpointRiemannSum_gaussianPDFReal_sub_le (-L) (by positivity : 0 ≤ h) M
  rw [haM] at hbound
  have heq : h * (2 * gaussianPDFReal 0 1 0) =
      (2 * L * ((N + 1 : ℕ) : ℝ)⁻¹) * (2 * gaussianPDFReal 0 1 0) := by dsimp [h, M]; ring
  linarith

/-! ### Asymptotics of $\sigma_N$, $s_N$, $\Delta z_N$, and moving-window sum $b_N(x)$ -/

private lemma tendsto_unifGridStdDev_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun N : ℕ ↦ unifGridStdDev p N) Filter.atTop (nhds 0) :=
  ((tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop).congr
    fun N ↦ (unifGridStdDev_apply p N).symm

private lemma tendsto_one_sub_unifGridStdDev_sq {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun N : ℕ ↦ 1 - unifGridStdDev p N ^ 2) Filter.atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_unifGridStdDev_zero hp).pow 2)
  rwa [zero_pow two_ne_zero, sub_zero] at h

private lemma tendsto_sqrt_one_sub_unifGridStdDev_sq {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun N : ℕ ↦ √(1 - unifGridStdDev p N ^ 2)) Filter.atTop (nhds 1) := by
  have h := (tendsto_one_sub_unifGridStdDev_sq hp).sqrt; rwa [Real.sqrt_one] at h

private lemma tendsto_exp_unifGridStdDev_sq_mul {p : ℝ} (hp : 0 < p) (L : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        Real.exp (unifGridStdDev p N ^ 2 * L ^ 2 / (2 * (1 - unifGridStdDev p N ^ 2))))
      Filter.atTop (nhds 1) := by
  have hnum := ((tendsto_unifGridStdDev_zero hp).pow 2).mul_const (L ^ 2)
  rw [zero_pow two_ne_zero, zero_mul] at hnum
  have hden := (tendsto_one_sub_unifGridStdDev_sq hp).const_mul 2; rw [mul_one] at hden
  have h0 := hnum.div hden two_ne_zero; rw [zero_div] at h0
  have hexp := h0.rexp; rwa [Real.exp_zero] at hexp

private lemma tendsto_unifGridScale_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun N : ℕ ↦ unifGridScale p N) Filter.atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
  · have hm := (tendsto_unifGridStdDev_zero hp).mul (tendsto_sqrt_one_sub_unifGridStdDev_sq hp)
    rw [zero_mul] at hm; exact hm.congr fun N ↦ (unifGridScale_apply p N).symm
  · filter_upwards [eventually_ge_atTop 2] with N hN; exact unifGridScale_pos hp hN

private lemma tendsto_gridStep_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (L : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ 2 * L / ((N : ℝ) * unifGridScale p N))
      Filter.atTop (nhds 0) := by
  have hmul_top := Filter.Tendsto.pos_mul_atTop zero_lt_one
    (tendsto_sqrt_one_sub_unifGridStdDev_sq hp.1)
    ((tendsto_rpow_atTop (sub_pos.mpr hp.2)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_const_nhds.div_atTop (hmul_top.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow : (N : ℝ) ^ (1 - p) = (N : ℝ) * (N : ℝ) ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
  dsimp; rw [unifGridScale_apply, unifGridStdDev_apply, hpow]; ring

private def movingWindowSum (L p : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (2 * L / ((N : ℝ) * unifGridScale p N)) *
    ∑ k : Fin N, gaussianPDFReal 0 1
      ((unifGridMean L N k - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N)

private def numeratorRiemannSum (L p : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (2 * L / ((N : ℝ) * unifGridScale p N)) *
    ∑ k : Fin N,
      √(1 - unifGridStdDev p N ^ 2) *
        Real.exp ((unifGridStdDev p N * unifGridMean L N k) ^ 2 /
          (2 * (1 - unifGridStdDev p N ^ 2))) *
        gaussianPDFReal 0 1
          ((unifGridMean L N k - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N)

private lemma unifGridMixturePDFReal_div_eq_numerator_div_denom
    {L : ℝ} (hL : 0 < L) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} [NeZero N] (hN : 2 ≤ N) (x : ℝ) :
    unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x =
      numeratorRiemannSum L p N x /
        ((2 * L / (N : ℝ)) * ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j)) := by
  have hs_pos : 0 < unifGridScale p N := unifGridScale_pos hp.1 hN
  have h2L : 2 * L / (N : ℝ) ≠ 0 :=
    div_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hterm : ∀ k : Fin N,
      gaussianPDFReal 0 1 (unifGridMean L N k) *
          gaussianPDFReal (unifGridMean L N k) (unifGridVar p N) x / gaussianPDFReal 0 1 x =
        (unifGridScale p N)⁻¹ *
          (√(1 - unifGridStdDev p N ^ 2) *
            Real.exp ((unifGridStdDev p N * unifGridMean L N k) ^ 2 /
              (2 * (1 - unifGridStdDev p N ^ 2))) *
            gaussianPDFReal 0 1
              ((unifGridMean L N k - (1 - unifGridStdDev p N ^ 2) * x) /
                unifGridScale p N)) := fun k ↦ by
    rw [gaussianPDFReal_mul_unifGridVar_div hp hN, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hpow : -(((unifGridMean L N k - (1 - unifGridStdDev p N ^ 2) * x) /
          unifGridScale p N) ^ 2 / 2) =
        -(unifGridMean L N k - (1 - unifGridStdDev p N ^ 2) * x) ^ 2 /
          (2 * unifGridScale p N ^ 2) := by ring
    rw [hpow]; field_simp [hs_pos.ne']
  have hd_pos : 0 < ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j) :=
    Finset.sum_pos (fun j _ ↦ gaussianPDFReal_pos 0 1 _ one_ne_zero)
      ⟨⟨0, Nat.pos_of_neZero N⟩, Finset.mem_univ _⟩
  rw [unifGridMixturePDFReal_apply, div_right_comm, Finset.sum_div]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [numeratorRiemannSum]
  field_simp [h2L, hs_pos.ne', hd_pos.ne']

private lemma numeratorRiemannSum_bounds
    {L : ℝ} (hL : 0 < L) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    √(1 - unifGridStdDev p N ^ 2) * movingWindowSum L p N x ≤ numeratorRiemannSum L p N x ∧
      numeratorRiemannSum L p N x ≤
        Real.exp (unifGridStdDev p N ^ 2 * L ^ 2 / (2 * (1 - unifGridStdDev p N ^ 2))) *
          movingWindowSum L p N x := by
  simp only [numeratorRiemannSum, movingWindowSum]
  set σ := unifGridStdDev p N; set s := unifGridScale p N
  have hs_pos : 0 < s := unifGridScale_pos hp.1 hN
  have h1σ : 0 < 1 - σ ^ 2 := one_sub_unifGridStdDev_sq_pos hp.1 hN
  have h1σ_le : √(1 - σ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg σ])
  have hh_nn : 0 ≤ 2 * L / ((N : ℝ) * s) := by positivity
  constructor
  · rw [← mul_assoc, mul_comm (√(1 - σ ^ 2)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh_nn
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (Real.one_le_exp (div_nonneg (sq_nonneg _) (by positivity))))
      (gaussianPDFReal_nonneg 0 1 _)
  · rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh_nn
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hμ_sq : (unifGridMean L N k) ^ 2 ≤ L ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hL]; exact (abs_unifGridMean_lt hL k).le)
    have hexp_le : Real.exp ((σ * unifGridMean L N k) ^ 2 / (2 * (1 - σ ^ 2))) ≤
        Real.exp (σ ^ 2 * L ^ 2 / (2 * (1 - σ ^ 2))) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg σ]) (by positivity))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul h1σ_le hexp_le (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _))
      (gaussianPDFReal_nonneg 0 1 _)

private lemma abs_movingWindowSum_sub_intervalIntegral_le
    {L : ℝ} (hL : 0 < L) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    |movingWindowSum L p N x -
        ∫ t in ((-L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N)..
          ((L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N),
          gaussianPDFReal 0 1 t| ≤
      (2 * L / ((N : ℝ) * unifGridScale p N)) * (2 * gaussianPDFReal 0 1 0) := by
  rw [movingWindowSum]
  set σ := unifGridStdDev p N; set s := unifGridScale p N
  have hs_pos : 0 < s := unifGridScale_pos hp.1 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set h : ℝ := 2 * L / ((N : ℝ) * s)
  set a : ℝ := (-L - (1 - σ ^ 2) * x) / s
  have haN : a + (N : ℝ) * h = (L - (1 - σ ^ 2) * x) / s := by
    dsimp [a, h]; field_simp [hN_pos.ne', hs_pos.ne']; ring
  have hmid : ∀ k : Fin N, (unifGridMean L N k - (1 - σ ^ 2) * x) / s =
      a + ((k : ℝ) + 1 / 2) * h := fun k ↦ by
    dsimp [a, h]; rw [unifGridMean_eq_midpoint]; field_simp [hN_pos.ne', hs_pos.ne']; ring
  simp_rw [hmid]
  have hb := abs_midpointRiemannSum_gaussianPDFReal_sub_le a (by positivity : 0 ≤ h) N
  rwa [haN] at hb

private lemma movingWindowSum_le_one_add_error
    {L : ℝ} (hL : 0 < L) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    movingWindowSum L p N x ≤
      1 + (2 * L / ((N : ℝ) * unifGridScale p N)) * (2 * gaussianPDFReal 0 1 0) := by
  have hs_pos : 0 < unifGridScale p N := unifGridScale_pos hp.1 hN
  set a := (-L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N
  set b := (L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hs_pos.le
  have hint_le : (∫ t in a..b, gaussianPDFReal 0 1 t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hab]
    exact (MeasureTheory.setIntegral_le_integral (integrable_gaussianPDFReal 0 1)
      (Eventually.of_forall (gaussianPDFReal_nonneg 0 1))).trans_eq
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero)
  linarith [(abs_sub_le_iff.mp (abs_movingWindowSum_sub_intervalIntegral_le hL hp hN x)).1]

private lemma tendsto_erf_movingWindowEndpoint_one_of_pos
    {p : ℝ} (hp : 0 < p) {c x : ℝ} (hcx : 0 < c - x) :
    Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.Real.erf
        (((c - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N - 0) /
          √(2 * ((1 : ℝ≥0) : ℝ)))) Filter.atTop (nhds 1) := by
  have hnum := (tendsto_const_nhds (x := c)).sub
    ((tendsto_one_sub_unifGridStdDev_sq hp).mul_const x)
  rw [one_mul] at hnum
  have htop := (Filter.Tendsto.pos_mul_atTop hcx hnum
    (tendsto_unifGridScale_nhdsGT_zero hp).inv_tendsto_nhdsGT_zero).congr
    fun _ ↦ (div_eq_mul_inv _ _).symm
  have hc : (0 : ℝ) < (√(2 * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
  exact TauCeti.Real.tendsto_erf_atTop.comp
    ((Filter.Tendsto.const_mul_atTop hc htop).congr fun _ ↦ by dsimp; ring)

private lemma tendsto_erf_movingWindowEndpoint_neg_one_of_neg
    {p : ℝ} (hp : 0 < p) {c x : ℝ} (hcx : c - x < 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.Real.erf
        (((c - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N - 0) /
          √(2 * ((1 : ℝ≥0) : ℝ)))) Filter.atTop (nhds (-1)) := by
  have hnum := (tendsto_const_nhds (x := c)).sub
    ((tendsto_one_sub_unifGridStdDev_sq hp).mul_const x)
  rw [one_mul] at hnum
  have hbot := (Filter.Tendsto.neg_mul_atTop hcx hnum
    (tendsto_unifGridScale_nhdsGT_zero hp).inv_tendsto_nhdsGT_zero).congr
    fun _ ↦ (div_eq_mul_inv _ _).symm
  have hc : (0 : ℝ) < (√(2 * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
  have hneg := Filter.tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop hc (Filter.tendsto_neg_atBot_atTop.comp hbot))
  exact TauCeti.Real.tendsto_erf_atBot.comp (hneg.congr fun _ ↦ by dsimp; ring)

private lemma tendsto_unifGridMixturePDFReal_div_of_erf
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ} (hL : 0 < L) {x la lb : ℝ}
    (ha : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.Real.erf
        (((-L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N - 0) /
          √(2 * ((1 : ℝ≥0) : ℝ)))) Filter.atTop (nhds la))
    (hb : Filter.Tendsto
      (fun N : ℕ ↦ TauCeti.Real.erf
        (((L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N - 0) /
          √(2 * ((1 : ℝ≥0) : ℝ)))) Filter.atTop (nhds lb)) :
    Filter.Tendsto
      (fun N : ℕ ↦ unifGridMixturePDFReal L p (N + 1) x / gaussianPDFReal 0 1 x)
      Filter.atTop (nhds (((lb - la) / 2) / (gaussianReal 0 1).real (Set.Ioo (-L) L))) := by
  have hint := ((hb.sub ha).div_const (2 : ℝ)).congr fun N ↦
    (TauCeti.Probability.intervalIntegral_gaussianPDFReal 0
      ((-L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N)
      ((L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N)).symm
  have herr := (tendsto_gridStep_zero hp L).mul_const (2 * gaussianPDFReal 0 1 0)
  rw [zero_mul] at herr
  have hdiff : Filter.Tendsto
      (fun N : ℕ ↦ movingWindowSum L p N x -
        ∫ t in ((-L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N)..
          ((L - (1 - unifGridStdDev p N ^ 2) * x) / unifGridScale p N),
          gaussianPDFReal 0 1 t) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Real.norm_eq_abs]; exact abs_movingWindowSum_sub_intervalIntegral_le hL hp hN x
  have hsum := hdiff.add hint; rw [zero_add] at hsum
  have hmov := hsum.congr fun _ ↦ sub_add_cancel _ _
  have hlow := (tendsto_sqrt_one_sub_unifGridStdDev_sq hp.1).mul hmov; rw [one_mul] at hlow
  have hupp := (tendsto_exp_unifGridStdDev_sq_mul hp.1 L).mul hmov; rw [one_mul] at hupp
  have hnum : Filter.Tendsto (fun N : ℕ ↦ numeratorRiemannSum L p N x)
      Filter.atTop (nhds ((lb - la) / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      exact (numeratorRiemannSum_bounds hL hp hN x).1
    · filter_upwards [eventually_ge_atTop 2] with N hN
      exact (numeratorRiemannSum_bounds hL hp hN x).2
  refine ((hnum.comp (tendsto_add_atTop_nat 1)).div
    (tendsto_midpointRiemannSum_gaussianPDFReal hL) (gaussianReal_real_Ioo_pos hL).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (unifGridMixturePDFReal_div_eq_numerator_div_denom hL hp (Nat.succ_le_succ hN) x).symm

/-! ### Pointwise ratio convergence and eventual uniform bound -/

/-- For $p \in (0, 1)$, $L > 0$, and $|x| < L$, the density ratio
$\pi_{N+1}(x) / \pi_0(x)$ converges as $N \to \infty$ to $1 / \nu_0((-L, L))$. -/
theorem tendsto_unifGridMixturePDFReal_div_of_abs_lt
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : |x| < L) :
    Filter.Tendsto
      (fun N : ℕ ↦ unifGridMixturePDFReal L p (N + 1) x / gaussianPDFReal 0 1 x)
      Filter.atTop (nhds (((gaussianReal 0 1).real (Set.Ioo (-L) L))⁻¹)) := by
  rw [abs_lt] at hx
  have hres := tendsto_unifGridMixturePDFReal_div_of_erf hp hL
    (tendsto_erf_movingWindowEndpoint_neg_one_of_neg hp.1 (c := -L) (x := x) (by linarith))
    (tendsto_erf_movingWindowEndpoint_one_of_pos hp.1 (c := L) (x := x) (by linarith))
  rwa [show ((1 : ℝ) - -1) / 2 / (gaussianReal 0 1).real (Set.Ioo (-L) L) =
    ((gaussianReal 0 1).real (Set.Ioo (-L) L))⁻¹ by ring] at hres

/-- For $p \in (0, 1)$, $L > 0$, and $|x| > L$, the density ratio
$\pi_{N+1}(x) / \pi_0(x)$ converges as $N \to \infty$ to $0$. -/
theorem tendsto_unifGridMixturePDFReal_div_of_lt_abs
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : L < |x|) :
    Filter.Tendsto
      (fun N : ℕ ↦ unifGridMixturePDFReal L p (N + 1) x / gaussianPDFReal 0 1 x)
      Filter.atTop (nhds 0) := by
  rcases lt_abs.mp hx with hLx | hxL
  · have hres := tendsto_unifGridMixturePDFReal_div_of_erf hp hL
      (tendsto_erf_movingWindowEndpoint_neg_one_of_neg hp.1 (c := -L) (x := x) (by linarith))
      (tendsto_erf_movingWindowEndpoint_neg_one_of_neg hp.1 (c := L) (x := x) (by linarith))
    rwa [sub_self, zero_div, zero_div] at hres
  · have hres := tendsto_unifGridMixturePDFReal_div_of_erf hp hL
      (tendsto_erf_movingWindowEndpoint_one_of_pos hp.1 (c := -L) (x := x) (by linarith))
      (tendsto_erf_movingWindowEndpoint_one_of_pos hp.1 (c := L) (x := x) (by linarith))
    rwa [sub_self, zero_div, zero_div] at hres

/-- For $p \in (0, 1)$ and $L > 0$, there exists a threshold $N^* > 0$ such that for all
$N \ge N^*$ and all $x \in \mathbb{R}$, the density ratio satisfies the uniform bound
$\pi_N(x) / \pi_0(x) \le 2 / \nu_0((-L, L))$. -/
theorem eventually_unifGridMixturePDFReal_div_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {L : ℝ} (hL : 0 < L) :
    ∃ N_star : ℕ, 0 < N_star ∧ ∀ (N : ℕ) [NeZero N], N_star ≤ N → ∀ x : ℝ,
      unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x ≤
        2 / (gaussianReal 0 1).real (Set.Ioo (-L) L) := by
  set νBL := (gaussianReal 0 1).real (Set.Ioo (-L) L)
  have hνBL : 0 < νBL := gaussianReal_real_Ioo_pos hL
  let envNum : ℕ → ℝ := fun M ↦
    Real.exp (unifGridStdDev p M ^ 2 * L ^ 2 / (2 * (1 - unifGridStdDev p M ^ 2))) *
      (1 + (2 * L / ((M : ℝ) * unifGridScale p M)) * (2 * gaussianPDFReal 0 1 0))
  have henv_lim : Filter.Tendsto envNum Filter.atTop (nhds 1) := by
    have hm := (tendsto_gridStep_zero hp L).mul_const (2 * gaussianPDFReal 0 1 0)
    rw [zero_mul] at hm
    have hrem := (tendsto_const_nhds (x := (1 : ℝ))).add hm; rw [add_zero] at hrem
    have hprod := (tendsto_exp_unifGridStdDev_sq_mul hp.1 L).mul hrem; rwa [one_mul] at hprod
  have hquot_lim := (henv_lim.comp (tendsto_add_atTop_nat 1)).div
    (tendsto_midpointRiemannSum_gaussianPDFReal hL) hνBL.ne'
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hquot_lim).2 (2 / νBL) (div_lt_div_of_pos_right one_lt_two hνBL))
  refine ⟨max 2 (K₀ + 1), by positivity, fun N _ hN x ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNs : N - 1 + 1 = N := by omega
  rw [unifGridMixturePDFReal_div_eq_numerator_div_denom hL hp hN2 x]
  have hd_pos : 0 < (2 * L / (N : ℝ)) * ∑ j : Fin N, gaussianPDFReal 0 1 (unifGridMean L N j) :=
    mul_pos (by positivity) (Finset.sum_pos (fun j _ ↦ gaussianPDFReal_pos 0 1 _ one_ne_zero)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have ha_le : numeratorRiemannSum L p N x ≤ envNum N :=
    ((numeratorRiemannSum_bounds hL hp hN2 x).2).trans
      (mul_le_mul_of_nonneg_left (movingWindowSum_le_one_add_error hL hp hN2 x)
        (Real.exp_nonneg _))
  refine (div_le_div_of_nonneg_right ha_le hd_pos.le).trans ?_
  have hk := (hK₀ (N - 1) (by omega)).le
  dsimp only [Function.comp_def, Pi.div_apply] at hk
  rwa [hNs] at hk

/-! ### Univariate Gaussian mixture total-variation approximation -/

private lemma integrable_unifGridMixturePDFReal (L p : ℝ) (N : ℕ) [NeZero N] :
    Integrable (unifGridMixturePDFReal L p N) volume := by
  rw [unifGridMixturePDFReal_def, funext (TauCeti.Probability.gaussianMixturePDFReal_def _ _ _)]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussianPDFReal _ _).const_mul _

private lemma integral_unifGridMixturePDFReal_eq_one (L p : ℝ) (N : ℕ) [NeZero N] :
    ∫ x, unifGridMixturePDFReal L p N x = 1 := by
  simp_rw [unifGridMixturePDFReal_def, TauCeti.Probability.gaussianMixturePDFReal_def]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussianPDFReal _ _).const_mul _]
  have hv : ∀ i : Fin N, ∫ x, ((unifGridWeights L N).weights i : ℝ) *
      gaussianPDFReal (unifGridMean L N i) (unifGridVar p N) x =
        ((unifGridWeights L N).weights i : ℝ) := fun i ↦ by
    rw [integral_const_mul,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (unifGridVar_ne_zero p N), mul_one]
  simp_rw [hv, coe_unifGridWeights_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ gaussianPDFReal_pos 0 1 _ one_ne_zero)
    ⟨⟨0, Nat.pos_of_neZero N⟩, Finset.mem_univ _⟩).ne'

private lemma gaussianPDFReal_mul_abs_one_sub_ratio (L p : ℝ) (N : ℕ) [NeZero N] (x : ℝ) :
    gaussianPDFReal 0 1 x * |1 - unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x| =
      |gaussianPDFReal 0 1 x - unifGridMixturePDFReal L p N x| := by
  have hp0 : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hsub : gaussianPDFReal 0 1 x - unifGridMixturePDFReal L p N x =
      gaussianPDFReal 0 1 x * (1 - unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x) := by
    field_simp [hp0.ne']
  rw [hsub, abs_mul, abs_of_pos hp0]

/-- Total-variation distance representation of $d_{\mathrm{TV}}(\nu_0, \nu_{0,N})$ as
$\frac{1}{2}\int_{\mathbb{R}} |1 - \pi_N(x)/\pi_0(x)|\,d\nu_0(x)$ between
$\nu_0 = \mathcal{N}(0, 1)$ and `unifGridMixture L p N`. -/
theorem probTvDist_gaussianReal_unifGridMixture (L p : ℝ) (N : ℕ) [NeZero N] :
    probTvDist (gaussianReal 0 1) (unifGridMixture L p N) =
      (1 / 2 : ℝ) *
        ∫ x, |1 - unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x| ∂gaussianReal 0 1 := by
  have hgN : unifGridMixture L p N =
      volume.withDensity (fun x ↦ ENNReal.ofReal (unifGridMixturePDFReal L p N x)) := by
    rw [unifGridMixture_def, TauCeti.Probability.gaussianMixtureMeasure_eq_withDensity
      (fun _ _ ↦ unifGridVar_ne_zero p N)]
    congr 1; ext x
    rw [TauCeti.Probability.gaussianMixturePDF_eq_ofReal, unifGridMixturePDFReal_def]
  have htv : probTvDist (gaussianReal 0 1) (unifGridMixture L p N) =
      (1 / 2 : ℝ) * ∫ x, |gaussianPDFReal 0 1 x - unifGridMixturePDFReal L p N x| := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def, hgN]
    exact ProbabilityTheory.probTvDist_withDensity_eq_half_integral_abs_sub volume
      (measurable_gaussianPDFReal 0 1)
      (by rw [unifGridMixturePDFReal_def]
          exact TauCeti.Probability.measurable_gaussianMixturePDFReal _ _ _)
      (gaussianPDFReal_nonneg 0 1)
      (fun x ↦ by rw [unifGridMixturePDFReal_def]
                  exact TauCeti.Probability.gaussianMixturePDFReal_nonneg _ _ _ x)
      (integrable_gaussianPDFReal 0 1) (integrable_unifGridMixturePDFReal L p N)
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero)
      (integral_unifGridMixturePDFReal_eq_one L p N)
  rw [htv, ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, gaussianPDFReal_mul_abs_one_sub_ratio]

private lemma integrable_abs_one_sub_ratio (L p : ℝ) (N : ℕ) [NeZero N] :
    Integrable (fun x ↦ |1 - unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x|)
      (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hcongr : (fun x ↦ gaussianPDFReal 0 1 x •
        |1 - unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x|) =
      fun x ↦ |gaussianPDFReal 0 1 x - unifGridMixturePDFReal L p N x| := by
    ext x; rw [smul_eq_mul, gaussianPDFReal_mul_abs_one_sub_ratio]
  rw [hcongr]
  exact ((integrable_gaussianPDFReal 0 1).sub (integrable_unifGridMixturePDFReal L p N)).abs

/-- For any $p \in (0, 1)$ and $\varepsilon > 0$, there exist a half-width $L > 0$ and a threshold
$N^* > 0$ such that for every $N \ge N^*$, the constructive $N$-component midpoint Gaussian
mixture `unifGridMixture L p N` with uniform component variance $\sigma_N^2 = N^{-2p}$ satisfies
$d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,N}) \le \varepsilon$. -/
theorem exists_unifGridMixture_probTvDist_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ N_star : ℕ, ∃ hN_pos : 0 < N_star, ∀ (N : ℕ) (hN : N_star ≤ N),
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
      probTvDist (gaussianReal 0 1) (unifGridMixture L p N) ≤ ε := by
  have htail2 : Filter.Tendsto
      (fun L : ℝ ↦ 1 - (gaussianReal 0 1).real (Set.Ioo (-L) L)) Filter.atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianReal_real_Ioo_atTop
    rwa [sub_self] at h
  have htail1 : Filter.Tendsto
      (fun L : ℝ ↦ (1 + 2 / (gaussianReal 0 1).real (Set.Ioo (-L) L)) *
        (1 - (gaussianReal 0 1).real (Set.Ioo (-L) L))) Filter.atTop (nhds 0) := by
    rw [show nhds (0 : ℝ) = nhds ((1 + 2 / (1 : ℝ)) * 0) by congr 1; norm_num]
    exact (tendsto_const_nhds.add
      (tendsto_const_nhds.div tendsto_gaussianReal_real_Ioo_atTop one_ne_zero)).mul htail2
  obtain ⟨L, hL, hL_out, hL_in⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_order.mp htail1).2 ε hε).and
      ((tendsto_order.mp htail2).2 (ε / 2) (half_pos hε)))).exists
  set B : Set ℝ := Set.Ioo (-L) L
  set νBL : ℝ := (gaussianReal 0 1).real B
  have hνBL_pos : 0 < νBL := gaussianReal_real_Ioo_pos hL
  obtain ⟨N₁, _, hN₁_bound⟩ := eventually_unifGridMixturePDFReal_div_le hp hL
  let C : ℝ := 1 + 2 / νBL
  have habs_bound : ∀ (N : ℕ) [NeZero N], N₁ ≤ N → ∀ x : ℝ,
      |1 - unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x| ≤ C := fun N _ hN x ↦ by
    have hr_nn : 0 ≤ unifGridMixturePDFReal L p N x / gaussianPDFReal 0 1 x :=
      div_nonneg (by rw [unifGridMixturePDFReal_def]
                     exact TauCeti.Probability.gaussianMixturePDFReal_nonneg _ _ _ x)
        (gaussianPDFReal_nonneg 0 1 x)
    have hr_le := hN₁_bound N hN x
    rw [abs_le]; refine ⟨?_, ?_⟩ <;> dsimp [C] <;> linarith [div_pos two_pos hνBL_pos]
  have hdct_succ : Filter.Tendsto
      (fun K : ℕ ↦ ∫ x in B, |1 - unifGridMixturePDFReal L p (K + 1) x / gaussianPDFReal 0 1 x|
        ∂gaussianReal 0 1) Filter.atTop (nhds (1 - νBL)) := by
    have hlim_eq : ∫ _ in B, |1 - νBL⁻¹| ∂gaussianReal 0 1 = 1 - νBL := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      have hinv_ge : 1 ≤ νBL⁻¹ := (one_le_inv₀ hνBL_pos).mpr measureReal_le_one
      rw [abs_of_nonpos (by linarith)]; field_simp [hνBL_pos.ne']; ring
    rw [← hlim_eq]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · exact Eventually.of_forall fun K ↦
        (integrable_abs_one_sub_ratio L p (K + 1)).aestronglyMeasurable.restrict
    · filter_upwards [eventually_ge_atTop N₁] with K hK
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact habs_bound (K + 1) (by omega) x
    · rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun x hx ↦ (tendsto_const_nhds.sub
        (tendsto_unifGridMixturePDFReal_div_of_abs_lt hp hL (abs_lt.mpr hx))).abs
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hdct_succ) (ε / 2) (half_pos hε))
  refine ⟨L, hL, max N₁ (K₂ + 1), by positivity, fun N hN ↦ ?_⟩
  have hN0 : N ≠ 0 := by omega
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hNN₁ : N₁ ≤ K + 1 := le_trans (le_max_left _ _) hN
  have hKK₂ : K₂ ≤ K := by omega
  dsimp only
  rw [probTvDist_gaussianReal_unifGridMixture L p (K + 1),
    ← MeasureTheory.integral_add_compl (s := B) measurableSet_Ioo
      (integrable_abs_one_sub_ratio L p (K + 1))]
  have hin_le : (∫ x in B, |1 - unifGridMixturePDFReal L p (K + 1) x / gaussianPDFReal 0 1 x|
        ∂gaussianReal 0 1) ≤ ε := by
    have hk := hK₂ K hKK₂
    rw [Real.dist_eq] at hk; linarith [(abs_sub_lt_iff.mp hk).1]
  have hout_le : (∫ x in Bᶜ, |1 - unifGridMixturePDFReal L p (K + 1) x / gaussianPDFReal 0 1 x|
        ∂gaussianReal 0 1) ≤ ε := by
    refine (integral_mono_ae (integrable_abs_one_sub_ratio L p (K + 1)).integrableOn
      (integrable_const C) (Eventually.of_forall fun x ↦ habs_bound (K + 1) hNN₁ x)).trans ?_
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      MeasureTheory.probReal_compl_eq_one_sub measurableSet_Ioo]
    dsimp [C]; linarith
  linarith

/-- Given $p \in (0, 1)$ and $\varepsilon > 0$, there exists $N^* > 0$ such that for every
$N \ge N^*$, there exist simplex weights $w \in \Delta_{N-1}$ and component means
$\mu_1, \dots, \mu_N \in \mathbb{R}$ whose univariate Gaussian mixture with uniform component
variance $\sigma_N^2 = N^{-2p}$ approximates $\mathcal{N}(0, 1)$ within total-variation distance
$\varepsilon$. -/
theorem exists_univariate_gaussianMixture_probTvDist_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_star : ℕ, 0 < N_star ∧ ∀ N : ℕ, N_star ≤ N →
      ∃ (w : StdSimplex ℝ≥0 (Fin N)) (μ : Fin N → ℝ),
        probTvDist (gaussianReal 0 1)
          (TauCeti.Probability.gaussianMixtureMeasure w μ (fun _ ↦ unifGridVar p N)) ≤ ε := by
  obtain ⟨L, _, N_star, hN_pos, hN_tv⟩ := exists_unifGridMixture_probTvDist_le hp hε
  refine ⟨N_star, hN_pos, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
  refine ⟨unifGridWeights L N, unifGridMean L N, ?_⟩
  rw [← unifGridMixture_def]; exact hN_tv N hN

end Papers.arxiv_2408_06615
