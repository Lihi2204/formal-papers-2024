module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v2), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Toy Model 1: Input Sensitivity Mismatch and Statistical Convergence of Diffusion Denoisers

This module formalizes Toy Model 1 from *Generative AI for fast and accurate statistical
computation of fluids* (`arXiv:2409.18359v2`) in Lean with standard axioms.

In Toy Model 1, a sequence of multi-scale one-dimensional maps
$$\mathcal{S}^\Delta(\bar{u}) = m(\bar{u}) + s_N(\bar{u}), \qquad s_N(\bar{u}) = \Lambda(N\bar{u}),
\qquad \Delta = \frac{1}{N},$$
combines a Lipschitz macro-scale mean profile $m : \mathbb{R} \to \mathbb{R}$ with a rapidly
oscillating micro-scale sawtooth perturbation built from the $1$-periodic piecewise-linear hat
function $\Lambda(x) = 1 - 4|\mathrm{fract}(x) - 1/2|$.

We prove that constrained Lipschitz minimizers of the deterministic mean-square loss collapse to the
macro-scale mean $m$ as $N \to \infty$ (losing the micro-scale variance $\mathrm{Var}(s_N) = 1/3$),
whereas both the constrained optimal denoiser $D^\Delta$ for the empirical law $\mu^\Delta$ and the
unconstrained optimal denoiser $\tilde{D}^\Delta$ for the locally perturbed conditional law
$\nu^\Delta(\cdot \mid \bar{u})$ converge in $L^2$ to the limiting conditional optimal denoiser
$D_{\mathrm{opt}}$ for $\mu(\cdot \mid \bar{u}) = \mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$
at rate $O(1/N)$ uniformly in the noise scale $\sigma > 0$.

## Main declarations

* `Papers.arxiv_2409_18359.hatLambda`: the $1$-periodic piecewise-linear hat function
  $\Lambda(x) = 1 - 4|\mathrm{fract}(x) - 1/2|$.
* `Papers.arxiv_2409_18359.toy1OscillatoryS`, `Papers.arxiv_2409_18359.toy1Map`: the
  micro-scale oscillation $s_N(\bar{u}) = \Lambda(N\bar{u})$ and multi-scale solution map
  $\mathcal{S}^\Delta(\bar{u}) = m(\bar{u}) + s_N(\bar{u})$.
* `Papers.arxiv_2409_18359.toy1EmpiricalMeasure`,
  `Papers.arxiv_2409_18359.toy1PerturbedMeasure`,
  `Papers.arxiv_2409_18359.toy1ConditionalPerturbedMeasure`,
  `Papers.arxiv_2409_18359.toy1ConditionalLimitMeasure`,
  `Papers.arxiv_2409_18359.toy1LimitMeasure`: the empirical law $\mu^\Delta$, perturbed joint
  law $\tilde{\mu}^\Delta$, perturbed conditional law $\nu^\Delta(\cdot \mid \bar{u})$, limiting
  conditional law $\mu(\cdot \mid \bar{u}) = \mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$, and
  limiting joint law $\mu$.
* `Papers.arxiv_2409_18359.rem_leading_order`: leading-order perturbation bounds and the rapid
  oscillation cancellation bound $|\tilde{\Psi}_{\mathrm{opt}}^\Delta(\bar{u})| \le \Delta /
  (4\tilde{\epsilon})$ when $m = 0$.
* `Papers.arxiv_2409_18359.prop_toy1_det`: collapse of the constrained deterministic minimizers
  $\Psi^{(1/N)}$ and perturbed averages $\tilde{\Psi}^{(1/N)}$ to the mean profile $m$ in
  $L^2(\mathcal{U}([0,1]))$ as $N \to \infty$.
* `Papers.arxiv_2409_18359.lem_sandwich_base`, `Papers.arxiv_2409_18359.lem_sandwich`: the
  measure sandwich inequality
  $(1 - C\Delta)\mu(\cdot \mid \bar{u}) \le \nu^\Delta(\cdot \mid \bar{u}) \le
  (1 + C\Delta)\mu(\cdot \mid \bar{u})$ with $C = 1 / (2\tilde{\epsilon})$.
* `Papers.arxiv_2409_18359.cor_tm1_pointwise`, `Papers.arxiv_2409_18359.cor_tm1`: uniform and
  $L^2$ convergence of the perturbed optimal denoiser $\tilde{D}_{\mathrm{opt}}^\Delta$ to the
  limiting optimal denoiser $D_{\mathrm{opt}}$.

## Source correspondence

* SI §1.6 (`\label{sec:toy1-desc}`, `eq:tm1`, lines 968–983) & SI §2.2 (`\label{sec:toy1}`,
  lines 1119–1148): `hatLambda`, `toy1OscillatoryS`, `toy1Map`, `toy1EmpiricalMeasure`,
  `toy1PerturbedMeasure`, `toy1ConditionalPerturbedMeasure`, `toy1ConditionalLimitMeasure`,
  `toy1LimitMeasure`.
* SI §2.2, Remark 2.4 (`\label{rem:leading-order}`, lines 1149–1166): `rem_leading_order`,
  `rem_leading_order_lipschitz`.
* SI §2.2, Proposition 2.5 (`\label{prop:toy1-det}`, lines 1190–1205; proof at lines 1952–2006):
  `prop_toy1_det_bound`, `prop_toy1_tildePsi_bound`, `prop_toy1_det`.
* SI §2.4.4, Lemma 2.15 (`\label{lem:sandwich}`, lines 2019–2025; proof at lines 2132–2164):
  `lem_sandwich_base`, `lem_sandwich`.
* SI §2.4.4, Corollary 2.17 (`\label{cor:tm1}`, lines 2043–2055): `cor_tm1_pointwise`, `cor_tm1`.

## Formalization Notes

None in this module (see `Papers.arxiv_2409_18359.ToyModel1Denoiser` for the Lemma 2.18 shift
analysis).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18359

/-! ### 1. The 1-Periodic Hat Function $\Lambda$ and Its Antiderivative -/

/-- The $1$-periodic piecewise-linear hat function $\Lambda : \mathbb{R} \to \mathbb{R}$ given by
$\Lambda(x) = 1 - 4|\mathrm{fract}(x) - 1/2|$, taking values $\Lambda(0) = \Lambda(1) = -1$ and
$\Lambda(1/2) = 1$. -/
def hatLambda (x : ℝ) : ℝ :=
  1 - 4 * |Int.fract x - 1 / 2|

/-- Definitional unfolding of `hatLambda`. -/
theorem hatLambda_def (x : ℝ) : hatLambda x = 1 - 4 * |Int.fract x - 1 / 2| := by
  rfl

/-- The hat function $\Lambda$ is $1$-periodic. -/
@[simp, grind =]
theorem hatLambda_add_one (x : ℝ) : hatLambda (x + 1) = hatLambda x := by
  simp [hatLambda, Int.fract_add_one]

/-- The hat function $\Lambda$ is periodic with respect to integer translations. -/
@[simp, grind =]
theorem hatLambda_add_int (x : ℝ) (k : ℤ) : hatLambda (x + (k : ℝ)) = hatLambda x := by
  simp [hatLambda, Int.fract_add_intCast]

/-- Evaluation of $\Lambda$ at $0$. -/
@[simp, grind =]
theorem hatLambda_zero : hatLambda 0 = -1 := by norm_num [hatLambda]

/-- Evaluation of $\Lambda$ at $1/2$. -/
@[simp, grind =]
theorem hatLambda_half : hatLambda 2⁻¹ = 1 := by
  have h : Int.fract (2⁻¹ : ℝ) = 2⁻¹ :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, ⟨0, by norm_num⟩⟩
  rw [hatLambda, h]; norm_num

/-- Evaluation of $\Lambda$ at $1$. -/
@[simp, grind =]
theorem hatLambda_one : hatLambda 1 = -1 := by norm_num [hatLambda]

/-- On the entire closed unit interval $[0, 1]$, $\Lambda(x) = 1 - 4|x - 1/2|$. -/
theorem hatLambda_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    hatLambda x = 1 - 4 * |x - 1 / 2| := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · norm_num [hatLambda]
  · rw [hatLambda, Int.fract_eq_iff.mpr ⟨hx.1, hlt, ⟨0, by ring⟩⟩]

/-- On $[0, 1/2]$, $\Lambda(x) = 4x - 1$. -/
theorem hatLambda_of_mem_Icc_left {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    hatLambda x = 4 * x - 1 := by
  rw [hatLambda_of_mem_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩, abs_of_nonpos (by linarith [hx.2])]
  ring

/-- On $[1/2, 1]$, $\Lambda(x) = 3 - 4x$. -/
theorem hatLambda_of_mem_Icc_right {x : ℝ} (hx : x ∈ Set.Icc (1 / 2 : ℝ) 1) :
    hatLambda x = 3 - 4 * x := by
  rw [hatLambda_of_mem_Icc ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩,
    abs_of_nonneg (by linarith [hx.1])]
  ring

/-- The hat function $\Lambda$ takes values in $[-1, 1]$. -/
theorem hatLambda_mem_Icc (x : ℝ) : hatLambda x ∈ Set.Icc (-1 : ℝ) 1 := by
  have habs : |Int.fract x - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
  have hnn : 0 ≤ |Int.fract x - 1 / 2| := abs_nonneg _
  rw [hatLambda]; exact ⟨by linarith, by linarith⟩

/-- The hat function $\Lambda$ is bounded in absolute value by $1$. -/
theorem abs_hatLambda_le_one (x : ℝ) : |hatLambda x| ≤ 1 :=
  abs_le.mpr (hatLambda_mem_Icc x)

private theorem abs_fract_sub_half_sub_le_of_le {x y : ℝ} (hxy : x ≤ y) :
    |(|Int.fract x - 1 / 2| - |Int.fract y - 1 / 2|)| ≤ y - x := by
  have hx0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hx1 : Int.fract x < 1 := Int.fract_lt_one x
  have hy0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hy1 : Int.fract y < 1 := Int.fract_lt_one y
  have hfx : x = (⌊x⌋ : ℝ) + Int.fract x := by linarith [Int.floor_add_fract x]
  have hfy : y = (⌊y⌋ : ℝ) + Int.fract y := by linarith [Int.floor_add_fract y]
  have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy
  by_cases h0 : ⌊y⌋ = ⌊x⌋
  · have h0R : (⌊y⌋ : ℝ) = (⌊x⌋ : ℝ) := by exact_mod_cast h0
    have hle := abs_abs_sub_abs_le_abs_sub (Int.fract x - 1 / 2) (Int.fract y - 1 / 2)
    have heq : |(Int.fract x - 1 / 2) - (Int.fract y - 1 / 2)| = y - x := by
      rw [show (Int.fract x - 1 / 2) - (Int.fract y - 1 / 2) = -(y - x) by linarith,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  · by_cases h1 : ⌊y⌋ = ⌊x⌋ + 1
    · have h1R : (⌊y⌋ : ℝ) = (⌊x⌋ : ℝ) + 1 := by exact_mod_cast h1
      have hax : 0 ≤ 1 / 2 - |Int.fract x - 1 / 2| ∧
          1 / 2 - |Int.fract x - 1 / 2| ≤ 1 - Int.fract x := by
        rcases le_or_gt (Int.fract x) (1 / 2) with h | h
        · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [abs_of_pos (by linarith)]; constructor <;> linarith
      have hay : 0 ≤ 1 / 2 - |Int.fract y - 1 / 2| ∧
          1 / 2 - |Int.fract y - 1 / 2| ≤ Int.fract y := by
        rcases le_or_gt (Int.fract y) (1 / 2) with h | h
        · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
        · rw [abs_of_pos (by linarith)]; constructor <;> linarith
      rw [abs_le]; constructor <;> linarith
    · have h2 : ⌊x⌋ + 2 ≤ ⌊y⌋ := by omega
      have h2R : (⌊x⌋ : ℝ) + 2 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast h2
      have hax : |Int.fract x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hay : |Int.fract y - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hax0 : 0 ≤ |Int.fract x - 1 / 2| := abs_nonneg _
      have hay0 : 0 ≤ |Int.fract y - 1 / 2| := abs_nonneg _
      rw [abs_le]; constructor <;> linarith

/-- The hat function $\Lambda$ satisfies the global Lipschitz estimate
$|\Lambda(x) - \Lambda(y)| \le 4|x - y|$. -/
theorem abs_hatLambda_sub_le (x y : ℝ) : |hatLambda x - hatLambda y| ≤ 4 * |x - y| := by
  have hrewrite : |hatLambda x - hatLambda y| =
      4 * |(|Int.fract x - 1 / 2| - |Int.fract y - 1 / 2|)| := by
    rw [hatLambda, hatLambda,
      show 1 - 4 * |Int.fract x - 1 / 2| - (1 - 4 * |Int.fract y - 1 / 2|) =
        (-4) * (|Int.fract x - 1 / 2| - |Int.fract y - 1 / 2|) by ring, abs_mul]
    norm_num
  rw [hrewrite]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    linarith [abs_fract_sub_half_sub_le_of_le hxy]
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm (|Int.fract x - 1 / 2|)]
    linarith [abs_fract_sub_half_sub_le_of_le hyx]

/-- The hat function $\Lambda$ is $4$-Lipschitz continuous on $\mathbb{R}$. -/
theorem lipschitzWith_hatLambda : LipschitzWith 4 hatLambda :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using abs_hatLambda_sub_le x y

/-- The hat function $\Lambda$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_hatLambda : Continuous hatLambda :=
  lipschitzWith_hatLambda.continuous

/-- The hat function $\Lambda$ is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_hatLambda : Measurable hatLambda :=
  continuous_hatLambda.measurable

/-- The $1$-periodic antiderivative of $\Lambda$, given by
$F(x) = (\mathrm{fract}(x) - 1/2)(1 - 2|\mathrm{fract}(x) - 1/2|)$. -/
def hatLambdaAntideriv (x : ℝ) : ℝ :=
  (Int.fract x - 1 / 2) * (1 - 2 * |Int.fract x - 1 / 2|)

/-- The antiderivative of $\Lambda$ is $1$-periodic. -/
@[simp, grind =]
theorem hatLambdaAntideriv_add_one (x : ℝ) :
    hatLambdaAntideriv (x + 1) = hatLambdaAntideriv x := by
  simp [hatLambdaAntideriv, Int.fract_add_one]

/-- The antiderivative of $\Lambda$ is invariant under integer shifts. -/
@[simp, grind =]
theorem hatLambdaAntideriv_add_int (x : ℝ) (k : ℤ) :
    hatLambdaAntideriv (x + (k : ℝ)) = hatLambdaAntideriv x := by
  simp [hatLambdaAntideriv, Int.fract_add_intCast]

/-- The antiderivative of $\Lambda$ vanishes at every integer. -/
@[simp, grind =]
theorem hatLambdaAntideriv_intCast (k : ℤ) : hatLambdaAntideriv (k : ℝ) = 0 := by
  simp [hatLambdaAntideriv]

/-- The antiderivative of $\Lambda$ is bounded in absolute value by $1/8$ everywhere on
$\mathbb{R}$. -/
theorem abs_hatLambdaAntideriv_le (x : ℝ) : |hatLambdaAntideriv x| ≤ 1 / 8 := by
  set t : ℝ := |Int.fract x - 1 / 2| with ht_def
  have ht1 : t ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
  have habs : |hatLambdaAntideriv x| = t * (1 - 2 * t) := by
    rw [hatLambdaAntideriv, abs_mul, ← ht_def, abs_of_nonneg (by linarith)]
  rw [habs]; nlinarith [sq_nonneg (t - 1 / 4)]

private theorem quad_abs_taylor_bound (u v : ℝ) :
    |(v * (1 - 2 * |v|)) - (u * (1 - 2 * |u|)) - (1 - 4 * |u|) * (v - u)| ≤
      4 * (v - u) ^ 2 := by
  rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_le]; constructor <;> nlinarith [sq_nonneg (v - u)]
  · rw [abs_of_nonneg hu, abs_of_neg hv, abs_le]; constructor <;> nlinarith
  · rw [abs_of_neg hu, abs_of_nonneg hv, abs_le]; constructor <;> nlinarith
  · rw [abs_of_neg hu, abs_of_neg hv, abs_le]; constructor <;> nlinarith [sq_nonneg (v - u)]

private theorem hatLambdaAntideriv_local_quad_bound (x : ℝ) :
    ∀ᶠ y in 𝓝 x, |hatLambdaAntideriv y - hatLambdaAntideriv x - hatLambda x * (y - x)| ≤
      4 * (y - x) ^ 2 := by
  by_cases hfx : Int.fract x = 0
  · have hxint : x = (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
    have hFl : hatLambdaAntideriv x = 0 := by rw [hxint, hatLambdaAntideriv_intCast]
    have hLl : hatLambda x = -1 := by rw [hatLambda, hfx]; norm_num
    filter_upwards [Ioo_mem_nhds (by linarith : x - 1 / 2 < x)
      (by linarith : x < x + 1 / 2)] with y hy
    rw [hFl, hLl]
    rcases le_or_gt x y with hxy | hyx
    · have hfy : Int.fract y = y - x :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hy.2], ⟨⌊x⌋, by linarith⟩⟩
      have hval : hatLambdaAntideriv y = -(y - x) + 2 * (y - x) ^ 2 := by
        rw [hatLambdaAntideriv, hfy, abs_of_nonpos (by linarith [hy.2])]; ring
      rw [hval, abs_le]; constructor <;> nlinarith [sq_nonneg (y - x)]
    · have hfy : Int.fract y = 1 + (y - x) :=
        Int.fract_eq_iff.mpr ⟨by linarith [hy.1], by linarith, ⟨⌊x⌋ - 1, by push_cast; linarith⟩⟩
      have hval : hatLambdaAntideriv y = -(y - x) - 2 * (y - x) ^ 2 := by
        rw [hatLambdaAntideriv, hfy, abs_of_nonneg (by linarith [hy.1])]; ring
      rw [hval, abs_le]; constructor <;> nlinarith [sq_nonneg (y - x)]
  · have hx0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hfx)
    have hlt1 : (⌊x⌋ : ℝ) < x := by linarith [Int.floor_add_fract x]
    have hlt2 : x < (⌊x⌋ : ℝ) + 1 := by linarith [Int.floor_add_fract x, Int.fract_lt_one x]
    filter_upwards [Ioo_mem_nhds hlt1 hlt2] with y hy
    have hfy : Int.fract y = y - (⌊x⌋ : ℝ) :=
      Int.fract_eq_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2], ⟨⌊x⌋, by ring⟩⟩
    have hfx_eq : Int.fract x = x - (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
    have huv : (Int.fract y - 1 / 2) - (Int.fract x - 1 / 2) = y - x := by
      rw [hfy, hfx_eq]; ring
    have hq := quad_abs_taylor_bound (Int.fract x - 1 / 2) (Int.fract y - 1 / 2)
    rw [huv] at hq
    simpa [hatLambdaAntideriv, hatLambda] using hq

/-- The function `hatLambdaAntideriv` has derivative `hatLambda x` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_hatLambdaAntideriv (x : ℝ) :
    HasDerivAt hatLambdaAntideriv (hatLambda x) x := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.trans_isBigO ?_
    (Asymptotics.isBigO_refl (fun y => y - x) (𝓝 x))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hatLambdaAntideriv_local_quad_bound x,
    Metric.ball_mem_nhds x (by positivity : 0 < c / 4)] with y hquad hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm (y - x) (hatLambda x)]
  have h1 : 4 * (y - x) ^ 2 = (4 * |y - x|) * |y - x| := by rw [← sq_abs]; ring
  have h2 : (4 * |y - x|) * |y - x| ≤ c * |y - x| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

/-- The antiderivative `hatLambdaAntideriv` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_hatLambdaAntideriv : Continuous hatLambdaAntideriv :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_hatLambdaAntideriv x).continuousAt

/-- For any interval $[a, b]$, $\int_a^b \Lambda(x)\, dx = F(b) - F(a)$. -/
theorem intervalIntegral_hatLambda (a b : ℝ) :
    ∫ x in a..b, hatLambda x = hatLambdaAntideriv b - hatLambdaAntideriv a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_hatLambdaAntideriv x) (continuous_hatLambda.intervalIntegrable a b)

/-- The integral of $\Lambda$ over any unit period $[a, a + 1]$ vanishes. -/
@[simp, grind =]
theorem intervalIntegral_hatLambda_add_one (a : ℝ) :
    ∫ x in a..(a + 1), hatLambda x = 0 := by
  rw [intervalIntegral_hatLambda, hatLambdaAntideriv_add_one, sub_self]

/-- The integral of $\Lambda$ over $[0, 1]$ vanishes. -/
@[simp, grind =]
theorem integral_hatLambda_zero_one : ∫ x in (0 : ℝ)..1, hatLambda x = 0 := by
  simpa using intervalIntegral_hatLambda_add_one 0

/-- The integral of $\Lambda$ over any interval $[a, b]$ is bounded in absolute value by $1/4$. -/
theorem abs_intervalIntegral_hatLambda_le (a b : ℝ) :
    |∫ x in a..b, hatLambda x| ≤ 1 / 4 := by
  rw [intervalIntegral_hatLambda]
  linarith [abs_hatLambdaAntideriv_le a, abs_hatLambdaAntideriv_le b,
    abs_sub (hatLambdaAntideriv b) (hatLambdaAntideriv a)]

/-- For any frequency $N \ge 1$ and interval $[a, b]$,
$\int_a^b \Lambda(N x)\, dx = (F(Nb) - F(Na)) / N$. -/
theorem intervalIntegral_hatLambda_mul (N : ℕ) (hN : 0 < N) (a b : ℝ) :
    ∫ x in a..b, hatLambda ((N : ℝ) * x) =
      (hatLambdaAntideriv ((N : ℝ) * b) - hatLambdaAntideriv ((N : ℝ) * a)) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => hatLambdaAntideriv ((N : ℝ) * t) / (N : ℝ))
        (hatLambda ((N : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (N : ℝ) * t) (N : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (N : ℝ)
    simpa [mul_div_cancel_right₀ _ hN0] using
      ((hasDerivAt_hatLambdaAntideriv ((N : ℝ) * x)).comp x h1).div_const (N : ℝ)
  have hint : IntervalIntegrable (fun x : ℝ => hatLambda ((N : ℝ) * x)) volume a b :=
    (continuous_hatLambda.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- For any frequency $N \ge 1$, the integral of $\Lambda(Nx)$ over a full period
$[a, a + 1/N]$ vanishes. -/
theorem intervalIntegral_hatLambda_mul_period (N : ℕ) (hN : 0 < N) (a : ℝ) :
    ∫ x in a..(a + 1 / (N : ℝ)), hatLambda ((N : ℝ) * x) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [intervalIntegral_hatLambda_mul N hN,
    show (N : ℝ) * (a + 1 / (N : ℝ)) = (N : ℝ) * a + 1 by field_simp,
    hatLambdaAntideriv_add_one, sub_self, zero_div]

/-- For any frequency $N \ge 1$ and interval $[a, b]$,
$\left|\int_a^b \Lambda(Nx)\, dx\right| \le \frac{1}{4N}$. -/
theorem abs_intervalIntegral_hatLambda_mul_le (N : ℕ) (hN : 0 < N) (a b : ℝ) :
    |∫ x in a..b, hatLambda ((N : ℝ) * x)| ≤ 1 / (4 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [intervalIntegral_hatLambda_mul N hN, abs_div, abs_of_pos hNpos]
  have hnum : |hatLambdaAntideriv ((N : ℝ) * b) - hatLambdaAntideriv ((N : ℝ) * a)| ≤ 1 / 4 := by
    linarith [abs_hatLambdaAntideriv_le ((N : ℝ) * a), abs_hatLambdaAntideriv_le ((N : ℝ) * b),
      abs_sub (hatLambdaAntideriv ((N : ℝ) * b)) (hatLambdaAntideriv ((N : ℝ) * a))]
  exact (div_le_div_of_nonneg_right hnum hNpos.le).trans_eq (by ring)

/-! ### Pushforward of Lebesgue Measure Under $\Lambda$ -/

private theorem map_volume_mul_add' {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    volume.map (fun t : ℝ => c * t + d) = ENNReal.ofReal |c⁻¹| • volume := by
  have hcomp : (fun t : ℝ => c * t + d) = (fun t => t + d) ∘ (fun t => c * t) := rfl
  rw [hcomp, ← Measure.map_map (measurable_add_const d) (measurable_const_mul c),
    Real.map_volume_mul_left hc, Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const d).aemeasurable

private theorem preimage_four_mul_sub_one :
    (fun t : ℝ => 4 * t + (-1)) ⁻¹' Set.Ioc (-1 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) := by
  ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem preimage_neg_four_mul_add_three :
    (fun t : ℝ => (-4) * t + 3) ⁻¹' Set.Ico (-1 : ℝ) 1 = Set.Ioc (1 / 2 : ℝ) 1 := by
  ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Pushing forward Lebesgue measure on $(0, 1]$ by $\Lambda$ yields the uniform probability
measure $\mathcal{U}([-1, 1])$. -/
theorem map_restrict_Ioc_zero_one_hatLambda :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)).map hatLambda = uniformMeasure (-1) 1 := by
  have hsplit : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) ∪ Set.Ioc (1 / 2 : ℝ) 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioc (1 / 2 : ℝ) 1) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [hsplit, Measure.restrict_union hdisj measurableSet_Ioc,
    Measure.map_add _ _ measurable_hatLambda]
  have hleft_eq : (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))).map hatLambda =
      (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))).map (fun t : ℝ => 4 * t + (-1)) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hatLambda_of_mem_Icc_left (Set.Ioc_subset_Icc_self ht)]; ring
  have hleft_map : (volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))).map (fun t : ℝ => 4 * t + (-1)) =
      ENNReal.ofReal (1 / 4) • volume.restrict (Set.Ioc (-1 : ℝ) 1) := by
    rw [← preimage_four_mul_sub_one, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      map_volume_mul_add' (by norm_num : (4 : ℝ) ≠ 0) (-1), Measure.restrict_smul]
    norm_num
  have hright_eq : (volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)).map hatLambda =
      (volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)).map (fun t : ℝ => (-4) * t + 3) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hatLambda_of_mem_Icc_right (Set.Ioc_subset_Icc_self ht)]; ring
  have hright_map : (volume.restrict (Set.Ioc (1 / 2 : ℝ) 1)).map (fun t : ℝ => (-4) * t + 3) =
      ENNReal.ofReal (1 / 4) • volume.restrict (Set.Ioc (-1 : ℝ) 1) := by
    rw [← preimage_neg_four_mul_add_three, ← Measure.restrict_map (by fun_prop) measurableSet_Ico,
      map_volume_mul_add' (by norm_num : (-4 : ℝ) ≠ 0) 3,
      Measure.restrict_smul, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    norm_num
  rw [hleft_eq, hleft_map, hright_eq, hright_map, ← add_smul, uniformMeasure_eq_smul,
    show (1 : ℝ) - (-1) = 2 by ring,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num

/-- Under the uniform law $\mathcal{U}([0, 1])$, the hat function $\Lambda$ is uniformly
distributed on $[-1, 1]$. -/
@[simp, grind =]
theorem map_uniformMeasure_zero_one_hatLambda :
    (uniformMeasure 0 1).map hatLambda = uniformMeasure (-1) 1 := by
  have h01 : uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]; norm_num
  rw [h01, map_restrict_Ioc_zero_one_hatLambda]

/-- Pushing forward Lebesgue measure on any unit period $(a, a + 1]$ by $\Lambda$ yields the
uniform probability measure $\mathcal{U}([-1, 1])$. -/
theorem map_restrict_Ioc_add_one_hatLambda (a : ℝ) :
    (volume.restrict (Set.Ioc a (a + 1))).map hatLambda = uniformMeasure (-1) 1 := by
  set k : ℤ := ⌊a⌋
  set r : ℝ := Int.fract a
  have hr0 : 0 ≤ r := Int.fract_nonneg a
  have hr1 : r < 1 := Int.fract_lt_one a
  have ha : a = (k : ℝ) + r := by linarith [Int.floor_add_fract a]
  have hsplit : Set.Ioc a (a + 1) = Set.Ioc a ((k : ℝ) + 1) ∪ Set.Ioc ((k : ℝ) + 1) (a + 1) :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
  rw [hsplit, Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Measure.map_add _ _ measurable_hatLambda]
  have hcomp1 : hatLambda = hatLambda ∘ (fun t : ℝ => 1 * t + (-(k : ℝ))) := by
    funext t; simp [one_mul, ← Int.cast_neg]
  have hpre1 : (fun t : ℝ => 1 * t + (-(k : ℝ))) ⁻¹' Set.Ioc r 1 = Set.Ioc a ((k : ℝ) + 1) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1_map : (volume.restrict (Set.Ioc a ((k : ℝ) + 1))).map hatLambda =
      (volume.restrict (Set.Ioc r 1)).map hatLambda := by
    conv_lhs => rw [hcomp1]
    rw [← Measure.map_map measurable_hatLambda (by fun_prop),
      ← hpre1, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      map_volume_mul_add' one_ne_zero (-(k : ℝ))]
    simp
  have hcomp2 : hatLambda = hatLambda ∘ (fun t : ℝ => 1 * t + (-((k : ℝ) + 1))) := by
    funext t
    simpa [one_mul, Int.cast_neg, Int.cast_add] using (hatLambda_add_int t (-(k + 1))).symm
  have hpre2 : (fun t : ℝ => 1 * t + (-((k : ℝ) + 1))) ⁻¹' Set.Ioc 0 r =
      Set.Ioc ((k : ℝ) + 1) (a + 1) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h2_map : (volume.restrict (Set.Ioc ((k : ℝ) + 1) (a + 1))).map hatLambda =
      (volume.restrict (Set.Ioc 0 r)).map hatLambda := by
    conv_lhs => rw [hcomp2]
    rw [← Measure.map_map measurable_hatLambda (by fun_prop),
      ← hpre2, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      map_volume_mul_add' one_ne_zero (-((k : ℝ) + 1))]
    simp
  rw [h1_map, h2_map, add_comm, ← Measure.map_add _ _ measurable_hatLambda,
    ← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Set.Ioc_union_Ioc_eq_Ioc hr0 hr1.le, map_restrict_Ioc_zero_one_hatLambda]

/-- Pushing forward Lebesgue measure on any period $(a, a + 1/N]$ by $x \mapsto \Lambda(Nx)$
yields $(1/N) \cdot \mathcal{U}([-1, 1])$. -/
theorem map_restrict_Ioc_period_hatLambda_mul (N : ℕ) (hN : 0 < N) (a : ℝ) :
    (volume.restrict (Set.Ioc a (a + 1 / (N : ℝ)))).map (fun x : ℝ => hatLambda ((N : ℝ) * x)) =
      ENNReal.ofReal (1 / (N : ℝ)) • uniformMeasure (-1) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpre : (fun x : ℝ => (N : ℝ) * x + 0) ⁻¹' Set.Ioc ((N : ℝ) * a) ((N : ℝ) * a + 1) =
      Set.Ioc a (a + 1 / (N : ℝ)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioc, add_zero]
    have hmul : (N : ℝ) * (a + 1 / (N : ℝ)) = (N : ℝ) * a + 1 := by field_simp
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
  have hcomp : (fun x : ℝ => hatLambda ((N : ℝ) * x)) =
      hatLambda ∘ (fun x : ℝ => (N : ℝ) * x + 0) := by funext x; simp
  rw [hcomp, ← Measure.map_map measurable_hatLambda (by fun_prop),
    ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
    map_volume_mul_add' hNpos.ne' 0, Measure.restrict_smul,
    Measure.map_smul, map_restrict_Ioc_add_one_hatLambda,
    abs_of_pos (inv_pos.mpr hNpos), one_div]
  exact measurable_hatLambda.aemeasurable

/-- For every integrable (or bounded measurable) function $f : \mathbb{R} \to \mathbb{R}$,
$\int_0^1 f(\Lambda(x))\, dx = \frac{1}{2} \int_{-1}^1 f(y)\, dy$. -/
theorem integral_hatLambda_comp {f : ℝ → ℝ} (hf : Integrable f (uniformMeasure (-1) 1)) :
    ∫ x in (0 : ℝ)..1, f (hatLambda x) = (1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1, f y := by
  have h01 : uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    rw [uniformMeasure_eq_smul]; norm_num
  have hmap := map_uniformMeasure_zero_one_hatLambda
  have hf_map : AEStronglyMeasurable f ((uniformMeasure 0 1).map hatLambda) :=
    hmap ▸ hf.aestronglyMeasurable
  have hint : ∫ x, f (hatLambda x) ∂uniformMeasure 0 1 = ∫ y, f y ∂uniformMeasure (-1) 1 := by
    rw [← integral_map measurable_hatLambda.aemeasurable hf_map, hmap]
  rw [h01, ← intervalIntegral.integral_of_le zero_le_one] at hint
  rw [hint, integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]; ring

/-- The second moment (and variance) of $\Lambda$ over $[0, 1]$ is $\int_0^1 \Lambda(x)^2\, dx =
1/3$. -/
theorem integral_hatLambda_sq_zero_one :
    ∫ x in (0 : ℝ)..1, (hatLambda x) ^ 2 = 1 / 3 := by
  rw [integral_hatLambda_comp (integrable_uniformMeasure ((continuous_pow 2).integrableOn_Ioc))]
  simp [integral_pow]; norm_num

/-! ### 2. Toy Model 1 Setup, Leading-Order Cancellation, and Deterministic Collapse -/

/-- The micro-scale oscillatory component $s_N(\bar{u}) = \Lambda(N\bar{u})$ of Toy Model 1. -/
def toy1OscillatoryS (N : ℕ) (uBar : ℝ) : ℝ :=
  hatLambda ((N : ℝ) * uBar)

/-- Definitional unfolding of `toy1OscillatoryS`. -/
@[simp, grind =]
theorem toy1OscillatoryS_apply (N : ℕ) (uBar : ℝ) :
    toy1OscillatoryS N uBar = hatLambda ((N : ℝ) * uBar) := by
  rfl

/-- The oscillatory component $s_N$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_toy1OscillatoryS (N : ℕ) : Continuous (toy1OscillatoryS N) :=
  continuous_hatLambda.comp (continuous_const.mul continuous_id)

/-- The oscillatory component $s_N$ is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_toy1OscillatoryS (N : ℕ) : Measurable (toy1OscillatoryS N) :=
  (continuous_toy1OscillatoryS N).measurable

/-- The multi-scale map $\mathcal{S}^\Delta(\bar{u}) = m(\bar{u}) + s_N(\bar{u})$ of Toy Model 1
for scale $\Delta = 1/N$. -/
def toy1Map (m : ℝ → ℝ) (N : ℕ) (uBar : ℝ) : ℝ :=
  m uBar + toy1OscillatoryS N uBar

/-- Definitional unfolding of `toy1Map`. -/
@[simp, grind =]
theorem toy1Map_apply (m : ℝ → ℝ) (N : ℕ) (uBar : ℝ) :
    toy1Map m N uBar = m uBar + hatLambda ((N : ℝ) * uBar) := by
  rfl

/-- The multi-scale map $\mathcal{S}^\Delta$ is continuous whenever $m$ is continuous. -/
@[fun_prop]
theorem continuous_toy1Map {m : ℝ → ℝ} (hm : Continuous m) (N : ℕ) :
    Continuous (toy1Map m N) :=
  hm.add (continuous_toy1OscillatoryS N)

/-- The multi-scale map $\mathcal{S}^\Delta$ is measurable whenever $m$ is measurable. -/
@[fun_prop]
theorem measurable_toy1Map {m : ℝ → ℝ} (hm : Measurable m) (N : ℕ) :
    Measurable (toy1Map m N) :=
  hm.add (measurable_toy1OscillatoryS N)

/-- The oscillatory component $s_N$ is bounded in absolute value by $1$. -/
theorem abs_toy1OscillatoryS_le_one (N : ℕ) (uBar : ℝ) :
    |toy1OscillatoryS N uBar| ≤ 1 :=
  abs_hatLambda_le_one ((N : ℝ) * uBar)

/-- The oscillatory component $s_N$ is $(4N)$-Lipschitz. -/
theorem abs_toy1OscillatoryS_sub_le (N : ℕ) (uBar₁ uBar₂ : ℝ) :
    |toy1OscillatoryS N uBar₁ - toy1OscillatoryS N uBar₂| ≤ 4 * (N : ℝ) * |uBar₁ - uBar₂| := by
  calc
    |toy1OscillatoryS N uBar₁ - toy1OscillatoryS N uBar₂| ≤
        4 * |(N : ℝ) * uBar₁ - (N : ℝ) * uBar₂| :=
      abs_hatLambda_sub_le ((N : ℝ) * uBar₁) ((N : ℝ) * uBar₂)
    _ = 4 * (N : ℝ) * |uBar₁ - uBar₂| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      ring

/-- The input marginal measure $\bar{\mu} = \mathcal{U}([0, 1])$ of Toy Model 1. -/
def toy1BaseMeasure : Measure ℝ :=
  uniformMeasure 0 1

/-- The joint empirical distribution $\mu^\Delta = (\mathcal{S}^\Delta \times \mathrm{id})_\#
\mathcal{U}([0, 1])$ of $(\mathcal{S}^\Delta(\bar{u}), \bar{u})$ for $\bar{u} \sim
\mathcal{U}([0, 1])$. -/
def toy1EmpiricalMeasure (m : ℝ → ℝ) (N : ℕ) : Measure (ℝ × ℝ) :=
  (uniformMeasure 0 1).map (fun uBar => (toy1Map m N uBar, uBar))

/-- Definitional unfolding of `toy1EmpiricalMeasure`. -/
theorem toy1EmpiricalMeasure_def (m : ℝ → ℝ) (N : ℕ) :
    toy1EmpiricalMeasure m N = (uniformMeasure 0 1).map (fun uBar => (toy1Map m N uBar, uBar)) := by
  rfl

/-- The perturbed joint distribution $\tilde{\mu}^\Delta$ of
$(\mathcal{S}^\Delta(\bar{u} + \epsilon), \bar{u})$ for $\bar{u} \sim \mathcal{U}([0, 1])$ and
$\epsilon \sim \mathcal{U}([-\tilde{\epsilon}, \tilde{\epsilon}])$. -/
def toy1PerturbedMeasure (m : ℝ → ℝ) (N : ℕ) (epsTilde : ℝ) : Measure (ℝ × ℝ) :=
  ((uniformMeasure 0 1).prod (uniformMeasure (-epsTilde) epsTilde)).map
    (fun p => (toy1Map m N (p.1 + p.2), p.1))

/-- The perturbed conditional distribution
$\nu^\Delta(\cdot \mid \bar{u}) = \mathrm{Law}_{\epsilon \sim \mathcal{U}([-\tilde{\epsilon},
\tilde{\epsilon}])}[m(\bar{u}) + s_N(\bar{u} + \epsilon)]$. -/
def toy1ConditionalPerturbedMeasure (m : ℝ → ℝ) (N : ℕ) (epsTilde uBar : ℝ) : Measure ℝ :=
  (uniformMeasure (-epsTilde) epsTilde).map (fun xi => m uBar + toy1OscillatoryS N (uBar + xi))

/-- The limiting conditional distribution
$\mu(\cdot \mid \bar{u}) = \mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$. -/
def toy1ConditionalLimitMeasure (m : ℝ → ℝ) (uBar : ℝ) : Measure ℝ :=
  uniformMeasure (m uBar - 1) (m uBar + 1)

/-- The limiting joint statistical measure $\mu$ on $\mathbb{R} \times [0, 1]$ with input marginal
$\bar{u} \sim \mathcal{U}([0, 1])$ and conditional law
$\mu(\cdot \mid \bar{u}) = \mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$. -/
def toy1LimitMeasure (m : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  ((uniformMeasure 0 1).prod (uniformMeasure (-1) 1)).map (fun p => (m p.1 + p.2, p.1))

/-- Definitional unfolding of `toy1LimitMeasure`. -/
theorem toy1LimitMeasure_def (m : ℝ → ℝ) :
    toy1LimitMeasure m =
      ((uniformMeasure 0 1).prod (uniformMeasure (-1) 1)).map (fun p => (m p.1 + p.2, p.1)) := by
  rfl

/-- The conditional limit measure $\mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$ is the
pushforward of $\mathcal{U}([-1, 1])$ under the shift $y \mapsto m(\bar{u}) + y$. -/
theorem toy1ConditionalLimitMeasure_eq_map (m : ℝ → ℝ) (uBar : ℝ) :
    toy1ConditionalLimitMeasure m uBar =
      (uniformMeasure (-1) 1).map (fun y => m uBar + y) := by
  rw [toy1ConditionalLimitMeasure,
    ← map_uniformMeasure_affine (by linarith : m uBar - 1 < m uBar + 1),
    ← map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; dsimp; ring

/-- The deterministic mean-square loss $\mathcal{J}_{\mathrm{det}}^\Delta(\Psi) =
\mathbb{E}_{\bar{u} \sim \mathcal{U}([0, 1])}[|\Psi(\bar{u}) - \mathcal{S}^\Delta(\bar{u})|^2]$. -/
def toy1DetLoss (m : ℝ → ℝ) (N : ℕ) (Psi : ℝ → ℝ) : ℝ :=
  ∫ uBar, (Psi uBar - toy1Map m N uBar) ^ 2 ∂uniformMeasure 0 1

/-- The unconstrained $L^2$-optimal deterministic estimator $\Psi_{\mathrm{opt}}^\Delta(\bar{u}) =
\mathcal{S}^\Delta(\bar{u})$. -/
def toy1UnconstrainedDetOpt (m : ℝ → ℝ) (N : ℕ) (uBar : ℝ) : ℝ :=
  toy1Map m N uBar

/-- The perturbed $L^2$-optimal deterministic estimator
$\tilde{\Psi}_{\mathrm{opt}}^\Delta(\bar{u}) = \mathbb{E}_{\epsilon \sim
\mathcal{U}([-\tilde{\epsilon}, \tilde{\epsilon}])}[\mathcal{S}^\Delta(\bar{u} + \epsilon)]$. -/
def toy1PerturbedDetOpt (m : ℝ → ℝ) (N : ℕ) (epsTilde uBar : ℝ) : ℝ :=
  ∫ xi, toy1Map m N (uBar + xi) ∂uniformMeasure (-epsTilde) epsTilde

/-- The leading-order local average $\tilde{\Psi}^\Delta(\bar{u}) = m(\bar{u}) +
\mathbb{E}_{\epsilon \sim \mathcal{U}([-\tilde{\epsilon}, \tilde{\epsilon}])}[s_N(\bar{u} +
\epsilon)]$. -/
def toy1TildePsi (m : ℝ → ℝ) (N : ℕ) (epsTilde uBar : ℝ) : ℝ :=
  m uBar + ∫ xi, toy1OscillatoryS N (uBar + xi) ∂uniformMeasure (-epsTilde) epsTilde

/-- When $m = 0$, the perturbed optimal deterministic estimator coincides with
$\tilde{\Psi}^\Delta$. -/
@[simp, grind =]
theorem toy1PerturbedDetOpt_zero_mean (N : ℕ) (epsTilde uBar : ℝ) :
    toy1PerturbedDetOpt (fun _ => 0) N epsTilde uBar =
      toy1TildePsi (fun _ => 0) N epsTilde uBar := by
  simp [toy1PerturbedDetOpt, toy1TildePsi, toy1Map]

/-- Leading-order perturbation bounds for $\mathcal{S}^\Delta$, $m$, and an $L^\ast$-Lipschitz
predictor $\Psi$ under an input shift $\delta\bar{u}$. -/
theorem rem_leading_order_lipschitz {m Psi : ℝ → ℝ} {Km Lstar : ℝ≥0}
    (hm : LipschitzWith Km m) (hPsi : LipschitzWith Lstar Psi) (N : ℕ) (uBar delta : ℝ) :
    |m (uBar + delta) - m uBar| ≤ (Km : ℝ) * |delta| ∧
      |Psi (uBar + delta) - Psi uBar| ≤ (Lstar : ℝ) * |delta| ∧
      |toy1Map m N (uBar + delta) - toy1Map m N uBar| ≤
        ((Km : ℝ) + 4 * (N : ℝ)) * |delta| := by
  have hm_bound : |m (uBar + delta) - m uBar| ≤ (Km : ℝ) * |delta| := by
    simpa [Real.dist_eq] using hm.dist_le_mul (uBar + delta) uBar
  have hPsi_bound : |Psi (uBar + delta) - Psi uBar| ≤ (Lstar : ℝ) * |delta| := by
    simpa [Real.dist_eq] using hPsi.dist_le_mul (uBar + delta) uBar
  have hs_bound : |toy1OscillatoryS N (uBar + delta) - toy1OscillatoryS N uBar| ≤
      4 * (N : ℝ) * |delta| := by
    simpa using abs_toy1OscillatoryS_sub_le N (uBar + delta) uBar
  refine ⟨hm_bound, hPsi_bound, ?_⟩
  have hsplit : toy1Map m N (uBar + delta) - toy1Map m N uBar =
      (m (uBar + delta) - m uBar) +
        (toy1OscillatoryS N (uBar + delta) - toy1OscillatoryS N uBar) := by
    simp [toy1Map]
    ring
  rw [hsplit]
  have htri := abs_add_le (m (uBar + delta) - m uBar)
    (toy1OscillatoryS N (uBar + delta) - toy1OscillatoryS N uBar)
  linarith

/-- Rapid oscillation cancellation bound for $\tilde{\Psi}^\Delta$: for any $\tilde{\epsilon} > 0$
and $N \ge 1$ ($\Delta = 1/N$),
$|\tilde{\Psi}^\Delta(\bar{u}) - m(\bar{u})| \le \frac{1 / N}{4\tilde{\epsilon}}$. -/
theorem abs_toy1TildePsi_sub_mean_le (m : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {epsTilde : ℝ} (heps : 0 < epsTilde) (uBar : ℝ) :
    |toy1TildePsi m N epsTilde uBar - m uBar| ≤ (1 / (N : ℝ)) / (4 * epsTilde) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub : toy1TildePsi m N epsTilde uBar - m uBar =
      (2 * epsTilde)⁻¹ * ∫ xi in (-epsTilde)..epsTilde, hatLambda ((N : ℝ) * (uBar + xi)) := by
    rw [toy1TildePsi, add_sub_cancel_left,
      integral_uniformMeasure (by linarith : -epsTilde ≤ epsTilde),
      show epsTilde - -epsTilde = 2 * epsTilde by ring, smul_eq_mul]
    rfl
  have hshift : (∫ xi in (-epsTilde)..epsTilde, hatLambda ((N : ℝ) * (uBar + xi))) =
      ∫ x in (uBar - epsTilde)..(uBar + epsTilde), hatLambda ((N : ℝ) * x) := by
    simpa only [sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_left (a := -epsTilde) (b := epsTilde)
        (fun x : ℝ => hatLambda ((N : ℝ) * x)) uBar)
  rw [hsub, hshift, abs_mul, abs_of_pos (inv_pos.mpr (by linarith))]
  have hint := abs_intervalIntegral_hatLambda_mul_le N hN (uBar - epsTilde) (uBar + epsTilde)
  refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans ?_
  have : (2 * epsTilde)⁻¹ * (1 / (4 * (N : ℝ))) = (1 / (N : ℝ)) / (8 * epsTilde) := by
    field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- For $m(\bar{u}) = 0$, the perturbed optimal deterministic estimator satisfies
$|\tilde{\Psi}_{\mathrm{opt}}^\Delta(\bar{u})| =
\left|\frac{1}{2\tilde{\epsilon}} \int_{-\tilde{\epsilon}}^{\tilde{\epsilon}}
\Lambda(N(\bar{u} + \epsilon))\, d\epsilon\right| \le \frac{\Delta}{4\tilde{\epsilon}}$
with $\Delta = 1/N$. -/
theorem rem_leading_order (N : ℕ) (hN : 0 < N) {epsTilde : ℝ} (heps : 0 < epsTilde) (uBar : ℝ) :
    |toy1PerturbedDetOpt (fun _ => 0) N epsTilde uBar| ≤ (1 / (N : ℝ)) / (4 * epsTilde) := by
  simpa using abs_toy1TildePsi_sub_mean_le (fun _ => 0) N hN heps uBar

/-- Period-wise cancellation bound for the inner product of any $K$-Lipschitz function with the
oscillatory sawtooth $s_N$: $\left|\int_0^1 \Phi(\bar{u}) s_N(\bar{u})\, d\bar{u}\right| \le
K / N$. -/
theorem abs_integral_lipschitz_mul_toy1OscillatoryS_le {Phi : ℝ → ℝ} {K : ℝ≥0}
    (hPhi : LipschitzWith K Phi) (N : ℕ) (hN : 0 < N) :
    |∫ uBar, Phi uBar * toy1OscillatoryS N uBar ∂uniformMeasure 0 1| ≤ (K : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcont : Continuous (fun x : ℝ => Phi x * toy1OscillatoryS N x) :=
    hPhi.continuous.mul (continuous_toy1OscillatoryS N)
  rw [integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) / (N : ℝ)) (n := N) (μ := volume)
    (fun k _ => hcont.intervalIntegrable _ _)).symm
  simp only [Nat.cast_zero, zero_div, div_self hNpos.ne'] at hsum
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range N,
      |∫ x in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        Phi x * toy1OscillatoryS N x| ≤ (K : ℝ) / (N : ℝ) ^ 2 := by
    intro k _
    set a : ℝ := (k : ℝ) / (N : ℝ)
    have hb : ((k + 1 : ℕ) : ℝ) / (N : ℝ) = a + 1 / (N : ℝ) := by simp [a, add_div]
    rw [hb]
    have hzero : ∫ x in a..(a + 1 / (N : ℝ)), Phi a * toy1OscillatoryS N x = 0 := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_eq_zero_of_right _ (intervalIntegral_hatLambda_mul_period N hN a)
    have hsub : (∫ x in a..(a + 1 / (N : ℝ)), Phi x * toy1OscillatoryS N x) =
        ∫ x in a..(a + 1 / (N : ℝ)), (Phi x - Phi a) * toy1OscillatoryS N x := by
      have hint1 := hcont.intervalIntegrable (μ := volume) a (a + 1 / (N : ℝ))
      have hint2 : IntervalIntegrable (fun x => Phi a * toy1OscillatoryS N x)
          volume a (a + 1 / (N : ℝ)) :=
        (continuous_const.mul (continuous_toy1OscillatoryS N)).intervalIntegrable _ _
      rw [← sub_zero (∫ x in a..(a + 1 / (N : ℝ)), Phi x * toy1OscillatoryS N x), ← hzero,
        ← intervalIntegral.integral_sub hint1 hint2]
      congr 1; funext x; ring
    rw [hsub]
    have hbound : ∀ x ∈ Set.Icc a (a + 1 / (N : ℝ)),
        ‖(Phi x - Phi a) * toy1OscillatoryS N x‖ ≤ (K : ℝ) / (N : ℝ) := by
      intro x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hlip : |Phi x - Phi a| ≤ (K : ℝ) * |x - a| := by
        simpa [Real.dist_eq] using hPhi.dist_le_mul x a
      have hxlen : |x - a| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
      have h1 := hlip.trans (mul_le_mul_of_nonneg_left hxlen (NNReal.coe_nonneg K))
      have h2 := mul_le_mul h1 (abs_toy1OscillatoryS_le_one N x) (abs_nonneg _) (by positivity)
      exact h2.trans_eq (by ring)
    have hle : a ≤ a + 1 / (N : ℝ) := by linarith [one_div_pos.mpr hNpos]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => (Phi x - Phi a) * toy1OscillatoryS N x) (C := (K : ℝ) / (N : ℝ))
      (fun x hx => hbound x (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le hle] at hx)))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a + 1 / (N : ℝ) - a)] at hnorm
    refine hnorm.trans_eq ?_
    ring
  have hsum_le := Finset.sum_le_sum hterm
  refine hsum_le.trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- Non-asymptotic $O(1/N)$ $L^2$-collapse bound for any $L^\ast$-Lipschitz deterministic
minimizer $\Psi^\Delta$ of $\mathcal{J}_{\mathrm{det}}^\Delta$:
$\mathbb{E}_{\bar{u} \sim \mathcal{U}([0,1])}[|\Psi^\Delta(\bar{u}) - m(\bar{u})|^2] \le
4 L^\ast / N$. -/
theorem prop_toy1_det_bound {m Psi : ℝ → ℝ} {Lstar : ℝ≥0}
    (hm : LipschitzWith Lstar m) (hPsi : LipschitzWith Lstar Psi)
    (N : ℕ) (hN : 0 < N) (hmin : toy1DetLoss m N Psi ≤ toy1DetLoss m N m) :
    ∫ uBar, (Psi uBar - m uBar) ^ 2 ∂uniformMeasure 0 1 ≤ 4 * (Lstar : ℝ) / (N : ℝ) := by
  have hcont_Psi : Continuous Psi := hPsi.continuous
  have hcont_m : Continuous m := hm.continuous
  have hcont_s : Continuous (toy1OscillatoryS N) := continuous_toy1OscillatoryS N
  have hint_diff_sq : Integrable (fun u => (Psi u - m u) ^ 2) (uniformMeasure 0 1) :=
    integrable_uniformMeasure (((hcont_Psi.sub hcont_m).pow 2).integrableOn_Ioc)
  have hint_s_sq : Integrable (fun u => (toy1OscillatoryS N u) ^ 2) (uniformMeasure 0 1) :=
    integrable_uniformMeasure ((hcont_s.pow 2).integrableOn_Ioc)
  have hint_cross : Integrable (fun u => 2 * ((Psi u - m u) * toy1OscillatoryS N u))
      (uniformMeasure 0 1) :=
    integrable_uniformMeasure
      ((continuous_const.mul ((hcont_Psi.sub hcont_m).mul hcont_s)).integrableOn_Ioc)
  have hint_sub : Integrable
      (fun u => (Psi u - m u) ^ 2 - 2 * ((Psi u - m u) * toy1OscillatoryS N u))
      (uniformMeasure 0 1) := hint_diff_sq.sub hint_cross
  have hloss_m : toy1DetLoss m N m = ∫ u, (toy1OscillatoryS N u) ^ 2 ∂uniformMeasure 0 1 := by
    unfold toy1DetLoss; congr 1; funext u; simp [toy1Map]
  have hloss_Psi : toy1DetLoss m N Psi =
      (∫ u, (Psi u - m u) ^ 2 ∂uniformMeasure 0 1) -
        2 * (∫ u, (Psi u - m u) * toy1OscillatoryS N u ∂uniformMeasure 0 1) +
        (∫ u, (toy1OscillatoryS N u) ^ 2 ∂uniformMeasure 0 1) := by
    unfold toy1DetLoss
    have hpt : (fun u => (Psi u - toy1Map m N u) ^ 2) =
        fun u => ((Psi u - m u) ^ 2 - 2 * ((Psi u - m u) * toy1OscillatoryS N u)) +
          (toy1OscillatoryS N u) ^ 2 := by
      funext u; simp [toy1Map]; ring
    rw [hpt, integral_add hint_sub hint_s_sq,
      integral_sub hint_diff_sq hint_cross, integral_const_mul]
  have hineq : ∫ u, (Psi u - m u) ^ 2 ∂uniformMeasure 0 1 ≤
      2 * |∫ u, (Psi u - m u) * toy1OscillatoryS N u ∂uniformMeasure 0 1| := by
    linarith [le_abs_self (∫ u, (Psi u - m u) * toy1OscillatoryS N u ∂uniformMeasure 0 1)]
  have hLipDiff : LipschitzWith (Lstar + Lstar) (fun u => Psi u - m u) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_add]
    have h1 : |Psi x - Psi y| ≤ (Lstar : ℝ) * |x - y| := by
      simpa [Real.dist_eq] using hPsi.dist_le_mul x y
    have h2 : |m x - m y| ≤ (Lstar : ℝ) * |x - y| := by
      simpa [Real.dist_eq] using hm.dist_le_mul x y
    have htri : |(Psi x - m x) - (Psi y - m y)| ≤ |Psi x - Psi y| + |m x - m y| := by
      simpa [sub_sub_sub_comm] using abs_sub (Psi x - Psi y) (m x - m y)
    linarith
  have hosc := abs_integral_lipschitz_mul_toy1OscillatoryS_le hLipDiff N hN
  simp only [NNReal.coe_add] at hosc
  exact (hineq.trans (mul_le_mul_of_nonneg_left hosc zero_le_two)).trans_eq (by ring)

private theorem toy1TildePsi_sub_mean_eq (m : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {epsTilde : ℝ} (heps : 0 < epsTilde) (uBar : ℝ) :
    toy1TildePsi m N epsTilde uBar - m uBar =
      (2 * epsTilde)⁻¹ *
        ((hatLambdaAntideriv ((N : ℝ) * (uBar + epsTilde)) -
          hatLambdaAntideriv ((N : ℝ) * (uBar - epsTilde))) / (N : ℝ)) := by
  rw [toy1TildePsi, add_sub_cancel_left,
    integral_uniformMeasure (by linarith : -epsTilde ≤ epsTilde),
    show epsTilde - -epsTilde = 2 * epsTilde by ring, smul_eq_mul]
  congr 1
  have hshift : (∫ xi in (-epsTilde)..epsTilde, toy1OscillatoryS N (uBar + xi)) =
      ∫ x in (uBar - epsTilde)..(uBar + epsTilde), hatLambda ((N : ℝ) * x) := by
    simpa only [toy1OscillatoryS, sub_eq_add_neg] using
      (intervalIntegral.integral_comp_add_left (a := -epsTilde) (b := epsTilde)
        (fun x : ℝ => hatLambda ((N : ℝ) * x)) uBar)
  rw [hshift, intervalIntegral_hatLambda_mul N hN]

/-- Non-asymptotic $L^2$ error bound for the local perturbation average $\tilde{\Psi}^\Delta$:
$\mathbb{E}_{\bar{u} \sim \mathcal{U}([0,1])}[|\tilde{\Psi}^\Delta(\bar{u}) - m(\bar{u})|^2] \le
\left(\frac{1/N}{4\tilde{\epsilon}}\right)^2$. -/
theorem prop_toy1_tildePsi_bound (m : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    {epsTilde : ℝ} (heps : 0 < epsTilde) :
    ∫ uBar, (toy1TildePsi m N epsTilde uBar - m uBar) ^ 2 ∂uniformMeasure 0 1 ≤
      ((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2 := by
  have hpt : ∀ uBar, (toy1TildePsi m N epsTilde uBar - m uBar) ^ 2 ≤
      ((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2 := by
    intro uBar
    have h := abs_toy1TildePsi_sub_mean_le m N hN heps uBar
    have hpos : 0 ≤ (1 / (N : ℝ)) / (4 * epsTilde) := by positivity
    nlinarith [abs_le.mp h]
  have hcont : Continuous (fun uBar => (toy1TildePsi m N epsTilde uBar - m uBar) ^ 2) := by
    rw [funext fun uBar => congrArg (fun z => z ^ 2)
      (toy1TildePsi_sub_mean_eq m N hN heps uBar)]
    fun_prop
  refine (integral_mono (integrable_uniformMeasure (hcont.integrableOn_Ioc))
    (integrable_const _) hpt).trans_eq ?_
  simp

/-- Both the constrained deterministic minimizers $\Psi^{(1/N)}$ and the local perturbation
averages $\tilde{\Psi}^{(1/N)}$ collapse to the macro-scale mean $m$ in $L^2(\mathcal{U}([0, 1]))$
as $N \to \infty$, and are asymptotically equivalent in $L^2(\mathcal{U}([0, 1]))$. -/
theorem prop_toy1_det {m : ℝ → ℝ} {Lstar : ℝ≥0} (hm : LipschitzWith Lstar m)
    {epsTilde : ℝ} (heps : 0 < epsTilde)
    (Psi : ℕ → ℝ → ℝ) (hPsi_lip : ∀ N, LipschitzWith Lstar (Psi N))
    (hPsi_min : ∀ N, toy1DetLoss m N (Psi N) ≤ toy1DetLoss m N m) :
    Tendsto (fun N : ℕ => ∫ uBar, (Psi N uBar - toy1TildePsi m N epsTilde uBar) ^ 2
        ∂uniformMeasure 0 1) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ uBar, (Psi N uBar - m uBar) ^ 2 ∂uniformMeasure 0 1)
        atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ => ∫ uBar, (toy1TildePsi m N epsTilde uBar - m uBar) ^ 2
        ∂uniformMeasure 0 1) atTop (𝓝 0) := by
  have hlim_Psi : Tendsto (fun N : ℕ => ∫ uBar, (Psi N uBar - m uBar) ^ 2 ∂uniformMeasure 0 1)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun _ => sq_nonneg _)
      ((eventually_gt_atTop 0).mono fun N hN =>
        prop_toy1_det_bound hm (hPsi_lip N) N hN (hPsi_min N)) ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (4 * (Lstar : ℝ)))
  have hlim_tilde : Tendsto (fun N : ℕ =>
      ∫ uBar, (toy1TildePsi m N epsTilde uBar - m uBar) ^ 2 ∂uniformMeasure 0 1)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun _ => sq_nonneg _)
      ((eventually_gt_atTop 0).mono fun N hN => prop_toy1_tildePsi_bound m N hN heps) ?_
    have h1 : Tendsto (fun N : ℕ => (1 / (N : ℝ)) / (4 * epsTilde)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (4 * epsTilde)
    simpa using h1.pow 2
  refine ⟨?_, hlim_Psi, hlim_tilde⟩
  refine squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun _ => sq_nonneg _)
    ((eventually_gt_atTop 0).mono fun N hN =>
      show ∫ uBar, (Psi N uBar - toy1TildePsi m N epsTilde uBar) ^ 2 ∂uniformMeasure 0 1 ≤
        2 * (4 * (Lstar : ℝ) / (N : ℝ)) + 2 * (((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2) from ?_) ?_
  · have hpt : ∀ uBar, (Psi N uBar - toy1TildePsi m N epsTilde uBar) ^ 2 ≤
        2 * (Psi N uBar - m uBar) ^ 2 + 2 * ((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2 := by
      intro uBar
      have htilde := abs_toy1TildePsi_sub_mean_le m N hN heps uBar
      have hpos : 0 ≤ (1 / (N : ℝ)) / (4 * epsTilde) := by positivity
      have hsq_tilde : (toy1TildePsi m N epsTilde uBar - m uBar) ^ 2 ≤
          ((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2 := by nlinarith [abs_le.mp htilde]
      nlinarith [sq_nonneg ((Psi N uBar - m uBar) + (toy1TildePsi m N epsTilde uBar - m uBar))]
    have hcont_tilde : Continuous (toy1TildePsi m N epsTilde) := by
      have hsub : toy1TildePsi m N epsTilde = fun uBar =>
          m uBar + (toy1TildePsi m N epsTilde uBar - m uBar) := by funext uBar; ring
      rw [hsub]
      simp_rw [toy1TildePsi_sub_mean_eq m N hN heps]
      have hcont_m := hm.continuous
      fun_prop
    have hintL : Integrable (fun uBar => (Psi N uBar - toy1TildePsi m N epsTilde uBar) ^ 2)
        (uniformMeasure 0 1) :=
      integrable_uniformMeasure
        ((((hPsi_lip N).continuous.sub hcont_tilde).pow 2).integrableOn_Ioc)
    have hintR1 : Integrable (fun uBar => 2 * (Psi N uBar - m uBar) ^ 2) (uniformMeasure 0 1) :=
      integrable_uniformMeasure ((continuous_const.mul
        (((hPsi_lip N).continuous.sub hm.continuous).pow 2)).integrableOn_Ioc)
    calc
      ∫ uBar, (Psi N uBar - toy1TildePsi m N epsTilde uBar) ^ 2 ∂uniformMeasure 0 1 ≤
          ∫ uBar, (2 * (Psi N uBar - m uBar) ^ 2 +
            2 * ((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2) ∂uniformMeasure 0 1 :=
        integral_mono hintL (hintR1.add (integrable_const _)) hpt
      _ = 2 * (∫ uBar, (Psi N uBar - m uBar) ^ 2 ∂uniformMeasure 0 1) +
            2 * ((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2 := by
        rw [integral_add hintR1 (integrable_const _), integral_const_mul, integral_const,
          probReal_univ, one_smul]
      _ ≤ 2 * (4 * (Lstar : ℝ) / (N : ℝ)) + 2 * (((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2) := by
        linarith [prop_toy1_det_bound hm (hPsi_lip N) N hN (hPsi_min N)]
  · have h1 : Tendsto (fun N : ℕ => 2 * (4 * (Lstar : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (4 * (Lstar : ℝ))).const_mul 2
    have h2 : Tendsto (fun N : ℕ => 2 * (((1 / (N : ℝ)) / (4 * epsTilde)) ^ 2)) atTop (𝓝 0) := by
      have ha : Tendsto (fun N : ℕ => (1 / (N : ℝ)) / (4 * epsTilde)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (4 * epsTilde)
      simpa using (ha.pow 2).const_mul 2
    simpa using h1.add h2

/-! ### 3. Measure Sandwich Inequality and Perturbed Optimal Denoiser Convergence -/

/-- Pushing forward Lebesgue measure on $m$ consecutive periods $(a, a + m/N]$ by
$x \mapsto \Lambda(Nx)$ yields $(m/N) \cdot \mathcal{U}([-1, 1])$. -/
theorem map_restrict_Ioc_multi_period_hatLambda_mul (N : ℕ) (hN : 0 < N) (a : ℝ) (k : ℕ) :
    (volume.restrict (Set.Ioc a (a + (k : ℝ) / (N : ℝ)))).map
        (fun x : ℝ => hatLambda ((N : ℝ) * x)) =
      ENNReal.ofReal ((k : ℝ) / (N : ℝ)) • uniformMeasure (-1) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : a ≤ a + (k : ℝ) / (N : ℝ) := by linarith [div_nonneg (Nat.cast_nonneg k) hNpos.le]
    have hsplit : Set.Ioc a (a + ((k + 1 : ℕ) : ℝ) / (N : ℝ)) =
        Set.Ioc a (a + (k : ℝ) / (N : ℝ)) ∪
          Set.Ioc (a + (k : ℝ) / (N : ℝ)) (a + (k : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
      rw [show a + ((k + 1 : ℕ) : ℝ) / (N : ℝ) = a + (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) by
        push_cast; ring]
      exact (Set.Ioc_union_Ioc_eq_Ioc hle1 (by linarith [one_div_pos.mpr hNpos])).symm
    rw [hsplit, Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Measure.map_add _ _ (by fun_prop), ih,
      map_restrict_Ioc_period_hatLambda_mul N hN (a + (k : ℝ) / (N : ℝ)),
      ← add_smul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2; push_cast; ring

private theorem smul_measure_mono_right (c : ℝ≥0∞) {μ₁ μ₂ : Measure ℝ} (h : μ₁ ≤ μ₂) :
    c • μ₁ ≤ c • μ₂ :=
  fun s => mul_le_mul_of_nonneg_left (h s) zero_le

private theorem smul_measure_mono_left {c₁ c₂ : ℝ≥0∞} (h : c₁ ≤ c₂) (μ : Measure ℝ) :
    c₁ • μ ≤ c₂ • μ :=
  fun _ => mul_le_mul_of_nonneg_right h zero_le

/-- Measure sandwich inequality for the unshifted perturbed conditional distribution
$\nu_0^\Delta(\cdot \mid \bar{u}) = \mathrm{Law}_{\epsilon \sim \mathcal{U}([-\tilde{\epsilon},
\tilde{\epsilon}])}[\Lambda(N(\bar{u} + \epsilon))]$ relative to $\mu_0 = \mathcal{U}([-1, 1])$:
$(1 - C\Delta)\mu_0 \le \nu_0^\Delta(\cdot \mid \bar{u}) \le (1 + C\Delta)\mu_0$ with
$C = 1 / (2\tilde{\epsilon})$ and $\Delta = 1/N$. -/
theorem lem_sandwich_base (N : ℕ) (hN : 0 < N) {epsTilde : ℝ} (heps : 0 < epsTilde) (uBar : ℝ) :
    ENNReal.ofReal (1 - (1 / (2 * epsTilde)) * (1 / (N : ℝ))) • uniformMeasure (-1) 1 ≤
        toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar ∧
      toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar ≤
        ENNReal.ofReal (1 + (1 / (2 * epsTilde)) * (1 / (N : ℝ))) • uniformMeasure (-1) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hshift : toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar =
      ENNReal.ofReal (2 * epsTilde)⁻¹ •
        (volume.restrict (Set.Ioc (uBar - epsTilde) (uBar + epsTilde))).map
          (fun x : ℝ => hatLambda ((N : ℝ) * x)) := by
    rw [toy1ConditionalPerturbedMeasure, uniformMeasure_eq_smul,
      show epsTilde - -epsTilde = 2 * epsTilde by ring,
      ← ENNReal.ofReal_inv_of_pos (by positivity), Measure.map_smul _ (by fun_prop)]
    congr 1
    have hcomp : (fun xi : ℝ => (0 : ℝ) + toy1OscillatoryS N (uBar + xi)) =
        (fun x : ℝ => hatLambda ((N : ℝ) * x)) ∘ (fun xi : ℝ => 1 * xi + uBar) := by
      funext xi; simp [toy1OscillatoryS, add_comm]
    have hpre : (fun xi : ℝ => 1 * xi + uBar) ⁻¹' Set.Ioc (uBar - epsTilde) (uBar + epsTilde) =
        Set.Ioc (-epsTilde) epsTilde := by
      ext xi; simp only [Set.mem_preimage, Set.mem_Ioc, one_mul]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ioc,
      map_volume_mul_add' one_ne_zero uBar]
    simp
  set K : ℕ := ⌊2 * epsTilde * (N : ℝ)⌋₊
  have hK_le : (K : ℝ) ≤ 2 * epsTilde * (N : ℝ) := Nat.floor_le (by positivity)
  have hlt_K : 2 * epsTilde * (N : ℝ) < ((K + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (2 * epsTilde * (N : ℝ))
  have hdiv_le : (K : ℝ) / (N : ℝ) ≤ 2 * epsTilde := (div_le_iff₀ hNpos).mpr hK_le
  have hlt_div : 2 * epsTilde < ((K + 1 : ℕ) : ℝ) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr hlt_K
  have hsub1 : Set.Ioc (uBar - epsTilde) (uBar - epsTilde + (K : ℝ) / (N : ℝ)) ⊆
      Set.Ioc (uBar - epsTilde) (uBar + epsTilde) :=
    Set.Ioc_subset_Ioc_right (by linarith)
  have hsub2 : Set.Ioc (uBar - epsTilde) (uBar + epsTilde) ⊆
      Set.Ioc (uBar - epsTilde) (uBar - epsTilde + ((K + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    Set.Ioc_subset_Ioc_right (by linarith)
  rw [hshift]
  constructor
  · have h2 := smul_measure_mono_right (ENNReal.ofReal (2 * epsTilde)⁻¹)
      (Measure.map_mono (f := fun x : ℝ => hatLambda ((N : ℝ) * x))
        (Measure.restrict_mono hsub1 (le_refl (volume : Measure ℝ))) (by fun_prop))
    rw [map_restrict_Ioc_multi_period_hatLambda_mul N hN (uBar - epsTilde) K, smul_smul,
      ← ENNReal.ofReal_mul (by positivity)] at h2
    refine le_trans (smul_measure_mono_left (ENNReal.ofReal_le_ofReal ?_) _) h2
    have hK_low : 2 * epsTilde - 1 / (N : ℝ) ≤ (K : ℝ) / (N : ℝ) := by
      have : 2 * epsTilde * (N : ℝ) - 1 ≤ (K : ℝ) := by push_cast at hlt_K; linarith
      have hdiv := div_le_div_of_nonneg_right this hNpos.le
      linarith [show (2 * epsTilde * (N : ℝ) - 1) / (N : ℝ) =
        2 * epsTilde - 1 / (N : ℝ) by field_simp]
    have hstep := div_le_div_of_nonneg_right hK_low (by positivity : (0 : ℝ) ≤ 2 * epsTilde)
    have h1 : 1 - (1 / (2 * epsTilde)) * (1 / (N : ℝ)) =
        (2 * epsTilde - 1 / (N : ℝ)) / (2 * epsTilde) := by field_simp
    linarith [show ((K : ℝ) / (N : ℝ)) / (2 * epsTilde) = (2 * epsTilde)⁻¹ * ((K : ℝ) / (N : ℝ))
      by ring]
  · have h2 := smul_measure_mono_right (ENNReal.ofReal (2 * epsTilde)⁻¹)
      (Measure.map_mono (f := fun x : ℝ => hatLambda ((N : ℝ) * x))
        (Measure.restrict_mono hsub2 (le_refl (volume : Measure ℝ))) (by fun_prop))
    rw [map_restrict_Ioc_multi_period_hatLambda_mul N hN (uBar - epsTilde) (K + 1), smul_smul,
      ← ENNReal.ofReal_mul (by positivity)] at h2
    refine le_trans h2 (smul_measure_mono_left (ENNReal.ofReal_le_ofReal ?_) _)
    have hK_high : ((K + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 2 * epsTilde + 1 / (N : ℝ) := by
      have : ((K + 1 : ℕ) : ℝ) ≤ 2 * epsTilde * (N : ℝ) + 1 := by push_cast; linarith
      have hdiv := div_le_div_of_nonneg_right this hNpos.le
      linarith [show (2 * epsTilde * (N : ℝ) + 1) / (N : ℝ) =
        2 * epsTilde + 1 / (N : ℝ) by field_simp]
    have hstep := div_le_div_of_nonneg_right hK_high (by positivity : (0 : ℝ) ≤ 2 * epsTilde)
    have h1 : (2 * epsTilde + 1 / (N : ℝ)) / (2 * epsTilde) =
        1 + (1 / (2 * epsTilde)) * (1 / (N : ℝ)) := by field_simp
    linarith [show (((K + 1 : ℕ) : ℝ) / (N : ℝ)) / (2 * epsTilde) =
      (2 * epsTilde)⁻¹ * (((K + 1 : ℕ) : ℝ) / (N : ℝ)) by ring]

/-- The perturbed conditional distribution $\nu^\Delta(\cdot \mid \bar{u})$ is the pushforward
of the unshifted perturbed conditional distribution $\nu_0^\Delta(\cdot \mid \bar{u})$ under the
shift $y \mapsto m(\bar{u}) + y$. -/
theorem toy1ConditionalPerturbedMeasure_eq_map (m : ℝ → ℝ) (N : ℕ) (epsTilde uBar : ℝ) :
    toy1ConditionalPerturbedMeasure m N epsTilde uBar =
      (toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar).map (fun y => m uBar + y) := by
  rw [toy1ConditionalPerturbedMeasure, toy1ConditionalPerturbedMeasure,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext xi; simp

/-- Measure sandwich inequality for $\nu^\Delta(\cdot \mid \bar{u})$ and
$\mu(\cdot \mid \bar{u}) = \mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$:
$(1 - C\Delta)\mu(\cdot \mid \bar{u}) \le \nu^\Delta(\cdot \mid \bar{u}) \le
(1 + C\Delta)\mu(\cdot \mid \bar{u})$ with $C = 1 / (2\tilde{\epsilon})$ and $\Delta = 1/N$. -/
theorem lem_sandwich (m : ℝ → ℝ) (N : ℕ) (hN : 0 < N) {epsTilde : ℝ} (heps : 0 < epsTilde)
    (uBar : ℝ) :
    ENNReal.ofReal (1 - (1 / (2 * epsTilde)) * (1 / (N : ℝ))) •
        toy1ConditionalLimitMeasure m uBar ≤
      toy1ConditionalPerturbedMeasure m N epsTilde uBar ∧
    toy1ConditionalPerturbedMeasure m N epsTilde uBar ≤
      ENNReal.ofReal (1 + (1 / (2 * epsTilde)) * (1 / (N : ℝ))) •
        toy1ConditionalLimitMeasure m uBar := by
  obtain ⟨hlow, hhigh⟩ := lem_sandwich_base N hN heps uBar
  rw [toy1ConditionalLimitMeasure_eq_map, toy1ConditionalPerturbedMeasure_eq_map]
  refine ⟨?_, ?_⟩
  · rw [← Measure.map_smul _ (by fun_prop)]
    exact Measure.map_mono hlow (by fun_prop)
  · rw [← Measure.map_smul _ (by fun_prop)]
    exact Measure.map_mono hhigh (by fun_prop)

/-- Unnormalized Gaussian likelihood weight $\exp(-(u - w)^2 / (2\sigma^2))$. -/
def toy1GaussianWeight (w sigma u : ℝ) : ℝ :=
  Real.exp (-((u - w) ^ 2) / (2 * sigma ^ 2))

/-- Definitional unfolding of `toy1GaussianWeight`. -/
theorem toy1GaussianWeight_def (w sigma u : ℝ) :
    toy1GaussianWeight w sigma u = Real.exp (-((u - w) ^ 2) / (2 * sigma ^ 2)) := by
  rfl

/-- The $1$-dimensional optimal denoiser $D^\rho(w; \sigma) =
\frac{\int u \exp(-(u - w)^2 / (2\sigma^2))\, d\rho(u)}{\int \exp(-(u - w)^2 / (2\sigma^2))\,
d\rho(u)}$ associated to a measure $\rho$ on $\mathbb{R}$. -/
def toy1MeasureDenoiser (rho : Measure ℝ) (w sigma : ℝ) : ℝ :=
  (∫ u, u * toy1GaussianWeight w sigma u ∂rho) / (∫ u, toy1GaussianWeight w sigma u ∂rho)

/-- Definitional unfolding of `toy1MeasureDenoiser`. -/
theorem toy1MeasureDenoiser_def (rho : Measure ℝ) (w sigma : ℝ) :
    toy1MeasureDenoiser rho w sigma =
      (∫ u, u * toy1GaussianWeight w sigma u ∂rho) / (∫ u, toy1GaussianWeight w sigma u ∂rho) := by
  rfl

/-- The base optimal denoiser $D_{\mathrm{opt}}^0(z; \sigma)$ for $\mu_0 = \mathcal{U}([-1, 1])$. -/
def toy1BaseOptDenoiser (z sigma : ℝ) : ℝ :=
  toy1MeasureDenoiser (uniformMeasure (-1) 1) z sigma

/-- Definitional unfolding of `toy1BaseOptDenoiser`. -/
theorem toy1BaseOptDenoiser_def (z sigma : ℝ) :
    toy1BaseOptDenoiser z sigma = toy1MeasureDenoiser (uniformMeasure (-1) 1) z sigma := by
  rfl

/-- The limiting conditional optimal denoiser $D_{\mathrm{opt}}(w; \bar{u}, \sigma)$ for
$\mu(\cdot \mid \bar{u}) = \mathcal{U}([m(\bar{u}) - 1, m(\bar{u}) + 1])$. -/
def toy1LimitOptDenoiser (m : ℝ → ℝ) (w uBar sigma : ℝ) : ℝ :=
  toy1MeasureDenoiser (toy1ConditionalLimitMeasure m uBar) w sigma

/-- The perturbed conditional optimal denoiser $\tilde{D}^\Delta(w; \bar{u}, \sigma)$ for
$\nu^\Delta(\cdot \mid \bar{u})$. -/
def toy1PerturbedOptDenoiser (m : ℝ → ℝ) (N : ℕ) (epsTilde w uBar sigma : ℝ) : ℝ :=
  toy1MeasureDenoiser (toy1ConditionalPerturbedMeasure m N epsTilde uBar) w sigma

/-- The Gaussian weight $\exp(-(u - w)^2 / (2\sigma^2))$ is strictly positive. -/
theorem toy1GaussianWeight_pos (w sigma u : ℝ) : 0 < toy1GaussianWeight w sigma u :=
  Real.exp_pos _

/-- The Gaussian weight $\exp(-(u - w)^2 / (2\sigma^2))$ takes values in $[0, 1]$. -/
theorem toy1GaussianWeight_mem_Icc (w sigma u : ℝ) :
    toy1GaussianWeight w sigma u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(toy1GaussianWeight_pos w sigma u).le, ?_⟩
  rw [toy1GaussianWeight, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The Gaussian weight $u \mapsto \exp(-(u - w)^2 / (2\sigma^2))$ is continuous. -/
theorem continuous_toy1GaussianWeight (w sigma : ℝ) :
    Continuous (toy1GaussianWeight w sigma) := by
  unfold toy1GaussianWeight; fun_prop

/-- The weighted identity $u \mapsto u \exp(-(u - w)^2 / (2\sigma^2))$ is continuous. -/
theorem continuous_mul_toy1GaussianWeight (w sigma : ℝ) :
    Continuous (fun u : ℝ => u * toy1GaussianWeight w sigma u) := by
  unfold toy1GaussianWeight; fun_prop

/-- The Gaussian weight is integrable with respect to any finite measure on $\mathbb{R}$. -/
theorem integrable_toy1GaussianWeight (w sigma : ℝ) (rho : Measure ℝ)
    [IsFiniteMeasure rho] : Integrable (toy1GaussianWeight w sigma) rho :=
  Integrable.of_mem_Icc 0 1 (continuous_toy1GaussianWeight w sigma).aemeasurable
    (Eventually.of_forall (toy1GaussianWeight_mem_Icc w sigma))

/-- The weighted identity $y \mapsto y \exp(-(y - w)^2 / (2\sigma^2))$ is integrable with respect
to any finite measure supported a.e. on $[-1, 1]$. -/
theorem integrable_mul_toy1GaussianWeight_of_ae_mem_Icc (w sigma : ℝ) {rho : Measure ℝ}
    [IsFiniteMeasure rho] (hae : ∀ᵐ y ∂rho, y ∈ Set.Icc (-1 : ℝ) 1) :
    Integrable (fun y => y * toy1GaussianWeight w sigma y) rho := by
  refine Integrable.of_mem_Icc (-1) 1
    (continuous_mul_toy1GaussianWeight w sigma).aemeasurable (hae.mono fun y hy => ?_)
  have hw := toy1GaussianWeight_mem_Icc w sigma y
  exact ⟨by nlinarith [hy.1, hy.2, hw.1, hw.2], by nlinarith [hy.1, hy.2, hw.1, hw.2]⟩

/-- The Gaussian partition function $\int \exp(-(y - z)^2 / (2\sigma^2))\, d\rho(y)$ is strictly
positive for any probability measure $\rho$ supported a.e. on $[-1, 1]$. -/
theorem integral_toy1GaussianWeight_pos_of_ae_mem_Icc (z sigma : ℝ) {rho : Measure ℝ}
    [IsProbabilityMeasure rho] (hae : ∀ᵐ y ∂rho, y ∈ Set.Icc (-1 : ℝ) 1) :
    0 < ∫ y, toy1GaussianWeight z sigma y ∂rho := by
  have hmin : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp (-((1 + |z|) ^ 2) / (2 * sigma ^ 2)) ≤ toy1GaussianWeight z sigma y := by
    intro y hy
    apply Real.exp_le_exp.mpr
    have h1 : |y - z| ≤ 1 + |z| := by linarith [abs_le.mpr hy, abs_sub y z]
    have h2 : (y - z) ^ 2 ≤ (1 + |z|) ^ 2 := by nlinarith [sq_abs (y - z), abs_nonneg (y - z)]
    exact div_le_div_of_nonneg_right (neg_le_neg h2) (by positivity)
  have hle : (∫ _y, Real.exp (-((1 + |z|) ^ 2) / (2 * sigma ^ 2)) ∂rho) ≤
      ∫ y, toy1GaussianWeight z sigma y ∂rho :=
    integral_mono_ae (integrable_const _) (integrable_toy1GaussianWeight z sigma rho)
      (hae.mono fun y hy => hmin y hy)
  have hconst : (∫ _y, Real.exp (-((1 + |z|) ^ 2) / (2 * sigma ^ 2)) ∂rho) =
      Real.exp (-((1 + |z|) ^ 2) / (2 * sigma ^ 2)) := by simp
  linarith [Real.exp_pos (-((1 + |z|) ^ 2) / (2 * sigma ^ 2))]

/-- The Gaussian partition function under $\mu_0 = \mathcal{U}([-1, 1])$ is strictly positive. -/
theorem integral_toy1GaussianWeight_uniformMeasure_pos (z sigma : ℝ) :
    0 < ∫ y, toy1GaussianWeight z sigma y ∂uniformMeasure (-1) 1 := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  exact integral_toy1GaussianWeight_pos_of_ae_mem_Icc z sigma
    (ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy)

/-- The unshifted perturbed conditional distribution $\nu_0^\Delta(\cdot \mid \bar{u})$ is
supported almost everywhere on $[-1, 1]$. -/
theorem ae_mem_Icc_toy1ConditionalPerturbedMeasure_zero
    (N : ℕ) (epsTilde uBar : ℝ) :
    ∀ᵐ y ∂toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar,
      y ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold toy1ConditionalPerturbedMeasure
  exact (ae_map_iff (by fun_prop) measurableSet_Icc).mpr (Eventually.of_forall fun xi => by
    simpa [toy1OscillatoryS] using hatLambda_mem_Icc ((N : ℝ) * (uBar + xi)))

/-- Shift equivariance of `toy1MeasureDenoiser` under translation of a probability measure supported
on a bounded interval. -/
private theorem toy1MeasureDenoiser_map_add {rho : Measure ℝ} {w c sigma : ℝ}
    (hc1 : Integrable (fun y => toy1GaussianWeight (w - c) sigma y) rho)
    (hc2 : Integrable (fun y => y * toy1GaussianWeight (w - c) sigma y) rho)
    (hpos : 0 < ∫ y, toy1GaussianWeight (w - c) sigma y ∂rho) :
    toy1MeasureDenoiser (rho.map (fun y => c + y)) w sigma =
      c + toy1MeasureDenoiser rho (w - c) sigma := by
  have hw : ∀ y : ℝ, toy1GaussianWeight w sigma (c + y) = toy1GaussianWeight (w - c) sigma y :=
    fun y => by unfold toy1GaussianWeight; congr 2; ring
  have hden : (∫ u, toy1GaussianWeight w sigma u ∂(rho.map (fun y => c + y))) =
      ∫ y, toy1GaussianWeight (w - c) sigma y ∂rho := by
    rw [integral_map (by fun_prop) (continuous_toy1GaussianWeight w sigma).aestronglyMeasurable]
    simp_rw [hw]
  have hnum : (∫ u, u * toy1GaussianWeight w sigma u ∂(rho.map (fun y => c + y))) =
      c * (∫ y, toy1GaussianWeight (w - c) sigma y ∂rho) +
        (∫ y, y * toy1GaussianWeight (w - c) sigma y ∂rho) := by
    rw [integral_map (by fun_prop)
      (continuous_mul_toy1GaussianWeight w sigma).aestronglyMeasurable,
      show (fun y => (c + y) * toy1GaussianWeight w sigma (c + y)) =
        fun y => c * toy1GaussianWeight (w - c) sigma y + y * toy1GaussianWeight (w - c) sigma y
        from funext fun y => by rw [hw]; ring,
      integral_add (hc1.const_mul c) hc2, integral_const_mul]
  rw [toy1MeasureDenoiser, toy1MeasureDenoiser, hnum, hden, add_div,
    mul_div_cancel_right₀ c hpos.ne']

/-- The limiting conditional optimal denoiser decomposes as
$D_{\mathrm{opt}}(w; \bar{u}, \sigma) = m(\bar{u}) + D_{\mathrm{opt}}^0(w - m(\bar{u}); \sigma)$. -/
theorem toy1LimitOptDenoiser_eq_add_base (m : ℝ → ℝ) (w uBar sigma : ℝ) :
    toy1LimitOptDenoiser m w uBar sigma =
      m uBar + toy1BaseOptDenoiser (w - m uBar) sigma := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  rw [toy1LimitOptDenoiser, toy1ConditionalLimitMeasure_eq_map, toy1BaseOptDenoiser]
  exact toy1MeasureDenoiser_map_add (integrable_toy1GaussianWeight _ _ _)
    (integrable_mul_toy1GaussianWeight_of_ae_mem_Icc _ _
      (ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy))
    (integral_toy1GaussianWeight_uniformMeasure_pos _ _)

/-- The perturbed conditional optimal denoiser decomposes as
$\tilde{D}^\Delta(w; \bar{u}, \sigma) = m(\bar{u}) +
\tilde{D}^{\Delta, 0}(w - m(\bar{u}); \bar{u}, \sigma)$. -/
theorem toy1PerturbedOptDenoiser_eq_add_base (m : ℝ → ℝ) (N : ℕ)
    {epsTilde : ℝ} (heps : 0 < epsTilde) (w uBar sigma : ℝ) :
    toy1PerturbedOptDenoiser m N epsTilde w uBar sigma =
      m uBar + toy1PerturbedOptDenoiser (fun _ => 0) N epsTilde (w - m uBar) uBar sigma := by
  have := isProbabilityMeasure_uniformMeasure (by linarith : -epsTilde < epsTilde)
  let rho := toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar
  have : IsProbabilityMeasure rho := by dsimp [rho, toy1ConditionalPerturbedMeasure]; infer_instance
  have hae := ae_mem_Icc_toy1ConditionalPerturbedMeasure_zero N epsTilde uBar
  rw [toy1PerturbedOptDenoiser, toy1ConditionalPerturbedMeasure_eq_map, toy1PerturbedOptDenoiser]
  exact toy1MeasureDenoiser_map_add (integrable_toy1GaussianWeight _ _ rho)
    (integrable_mul_toy1GaussianWeight_of_ae_mem_Icc _ _ hae)
    (integral_toy1GaussianWeight_pos_of_ae_mem_Icc _ _ hae)

/-- Pointwise uniform convergence of the perturbed optimal denoiser $\tilde{D}^\Delta$ to the
limiting optimal denoiser $D_{\mathrm{opt}}$:
$|\tilde{D}^\Delta(w; \bar{u}, \sigma) - D_{\mathrm{opt}}(w; \bar{u}, \sigma)| \le 2C\Delta =
\frac{1}{\tilde{\epsilon} N}$ for all $w, \bar{u}, \sigma \in \mathbb{R}$. -/
theorem cor_tm1_pointwise (m : ℝ → ℝ) (N : ℕ) (hN : 0 < N) {epsTilde : ℝ} (heps : 0 < epsTilde)
    (w uBar sigma : ℝ) :
    |toy1PerturbedOptDenoiser m N epsTilde w uBar sigma -
      toy1LimitOptDenoiser m w uBar sigma| ≤ 1 / (epsTilde * (N : ℝ)) := by
  rw [toy1PerturbedOptDenoiser_eq_add_base m N heps, toy1LimitOptDenoiser_eq_add_base,
    add_sub_add_left_eq_sub]
  set z : ℝ := w - m uBar
  set δ : ℝ := (1 / (2 * epsTilde)) * (1 / (N : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have h2δ : 2 * δ = 1 / (epsTilde * (N : ℝ)) := by dsimp [δ]; ring
  rw [← h2δ]
  obtain ⟨hlow, hhigh⟩ := lem_sandwich_base N hN heps uBar
  set μ₀ : Measure ℝ := uniformMeasure (-1) 1
  set ν₀ : Measure ℝ := toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde uBar
  have hprob_μ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hprob_ν : IsProbabilityMeasure ν₀ := by
    have := isProbabilityMeasure_uniformMeasure (by linarith : -epsTilde < epsTilde)
    dsimp [ν₀, toy1ConditionalPerturbedMeasure]; infer_instance
  have hae_μ : ∀ᵐ y ∂μ₀, y ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Ioc_uniformMeasure.mono fun _ hy => Set.Ioc_subset_Icc_self hy
  have hae_ν : ∀ᵐ y ∂ν₀, y ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_mem_Icc_toy1ConditionalPerturbedMeasure_zero N epsTilde uBar
  set g_w : ℝ → ℝ := toy1GaussianWeight z sigma
  set g_yw : ℝ → ℝ := fun y => y * toy1GaussianWeight z sigma y
  set h_plus : ℝ → ℝ := fun y => (1 + y) * toy1GaussianWeight z sigma y
  set h_minus : ℝ → ℝ := fun y => (1 - y) * toy1GaussianWeight z sigma y
  have hint_w_μ : Integrable g_w μ₀ := integrable_toy1GaussianWeight z sigma μ₀
  have hint_yw_μ : Integrable g_yw μ₀ :=
    integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae_μ
  have hint_w_ν : Integrable g_w ν₀ := integrable_toy1GaussianWeight z sigma ν₀
  have hint_yw_ν : Integrable g_yw ν₀ :=
    integrable_mul_toy1GaussianWeight_of_ae_mem_Icc z sigma hae_ν
  have h_plus_eq : h_plus = fun y => g_w y + g_yw y := by
    funext y; dsimp [h_plus, g_w, g_yw]; ring
  have h_minus_eq : h_minus = fun y => g_w y - g_yw y := by
    funext y; dsimp [h_minus, g_w, g_yw]; ring
  have h_plus_nn_ν : ∀ᵐ y ∂ν₀, 0 ≤ h_plus y :=
    hae_ν.mono fun y hy => mul_nonneg (by linarith [hy.1]) (toy1GaussianWeight_pos z sigma y).le
  have h_minus_nn_ν : ∀ᵐ y ∂ν₀, 0 ≤ h_minus y :=
    hae_ν.mono fun y hy => mul_nonneg (by linarith [hy.2]) (toy1GaussianWeight_pos z sigma y).le
  have h_plus_nn_μ : ∀ᵐ y ∂μ₀, 0 ≤ h_plus y :=
    hae_μ.mono fun y hy => mul_nonneg (by linarith [hy.1]) (toy1GaussianWeight_pos z sigma y).le
  have h_minus_nn_μ : ∀ᵐ y ∂μ₀, 0 ≤ h_minus y :=
    hae_μ.mono fun y hy => mul_nonneg (by linarith [hy.2]) (toy1GaussianWeight_pos z sigma y).le
  have hsand : ∀ f : ℝ → ℝ, Integrable f μ₀ → Integrable f ν₀ →
      (∀ᵐ y ∂μ₀, 0 ≤ f y) → (∀ᵐ y ∂ν₀, 0 ≤ f y) →
      (1 - δ) * ∫ y, f y ∂μ₀ ≤ ∫ y, f y ∂ν₀ ∧ ∫ y, f y ∂ν₀ ≤ (1 + δ) * ∫ y, f y ∂μ₀ := by
    intro f hfμ hfν hnnμ hnnν
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (1 - δ) 0 with hle | hgt
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hle (integral_nonneg_of_ae hnnμ))
          (integral_nonneg_of_ae hnnν)
      · have hm := integral_mono_measure hlow hnnν hfν
        rwa [integral_smul_measure, ENNReal.toReal_ofReal hgt.le, smul_eq_mul] at hm
    · have hae_high : 0 ≤ᵐ[ENNReal.ofReal (1 + δ) • μ₀] f := by
        change ∀ᵐ y ∂(ENNReal.ofReal (1 + δ) • μ₀), 0 ≤ f y
        rw [ae_iff] at hnnμ ⊢
        simp only [smul_apply, smul_eq_mul, mul_eq_zero, hnnμ, or_true]
      have hm := integral_mono_measure hhigh hae_high (hfμ.smul_measure ENNReal.ofReal_ne_top)
      rwa [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hm
  obtain ⟨h_low_plus, h_up_plus⟩ := hsand h_plus (h_plus_eq ▸ hint_w_μ.add hint_yw_μ)
    (h_plus_eq ▸ hint_w_ν.add hint_yw_ν) h_plus_nn_μ h_plus_nn_ν
  obtain ⟨h_low_minus, h_up_minus⟩ := hsand h_minus (h_minus_eq ▸ hint_w_μ.sub hint_yw_μ)
    (h_minus_eq ▸ hint_w_ν.sub hint_yw_ν) h_minus_nn_μ h_minus_nn_ν
  set A_μ : ℝ := ∫ y, g_yw y ∂μ₀
  set B_μ : ℝ := ∫ y, g_w y ∂μ₀
  set A_ν : ℝ := ∫ y, g_yw y ∂ν₀
  set B_ν : ℝ := ∫ y, g_w y ∂ν₀
  have hB_μ_pos : 0 < B_μ := integral_toy1GaussianWeight_uniformMeasure_pos z sigma
  have hB_ν_pos : 0 < B_ν := integral_toy1GaussianWeight_pos_of_ae_mem_Icc z sigma hae_ν
  rw [show ∫ y, h_plus y ∂μ₀ = B_μ + A_μ from h_plus_eq ▸ integral_add hint_w_μ hint_yw_μ,
    show ∫ y, h_plus y ∂ν₀ = B_ν + A_ν from h_plus_eq ▸ integral_add hint_w_ν hint_yw_ν]
    at h_up_plus h_low_plus
  rw [show ∫ y, h_minus y ∂μ₀ = B_μ - A_μ from h_minus_eq ▸ integral_sub hint_w_μ hint_yw_μ,
    show ∫ y, h_minus y ∂ν₀ = B_ν - A_ν from h_minus_eq ▸ integral_sub hint_w_ν hint_yw_ν]
    at h_up_minus h_low_minus
  have h_plus_ν_nn : 0 ≤ B_ν + A_ν :=
    (h_plus_eq ▸ integral_add hint_w_ν hint_yw_ν) ▸ integral_nonneg_of_ae h_plus_nn_ν
  have h_minus_ν_nn : 0 ≤ B_ν - A_ν :=
    (h_minus_eq ▸ integral_sub hint_w_ν hint_yw_ν) ▸ integral_nonneg_of_ae h_minus_nn_ν
  have hA_diff : |A_ν - A_μ| ≤ δ * B_μ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hB_diff : |B_μ - B_ν| ≤ δ * B_μ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hD_ν_le : |A_ν / B_ν| ≤ 1 := by
    rw [abs_div, abs_of_pos hB_ν_pos, div_le_one hB_ν_pos]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change |A_ν / B_ν - A_μ / B_μ| ≤ 2 * δ
  have hdecomp : A_ν / B_ν - A_μ / B_μ =
      (A_ν - A_μ) / B_μ + (A_ν / B_ν) * ((B_μ - B_ν) / B_μ) := by
    have h1 : B_μ ≠ 0 := hB_μ_pos.ne'; have h2 : B_ν ≠ 0 := hB_ν_pos.ne'; field_simp; ring
  have hterm1 : |(A_ν - A_μ) / B_μ| ≤ δ := by
    rw [abs_div, abs_of_pos hB_μ_pos, div_le_iff₀ hB_μ_pos]; exact hA_diff
  have hterm2 : |(A_ν / B_ν) * ((B_μ - B_ν) / B_μ)| ≤ δ := by
    rw [abs_mul, abs_div (B_μ - B_ν), abs_of_pos hB_μ_pos]
    exact (mul_le_mul hD_ν_le ((div_le_iff₀ hB_μ_pos).mpr hB_diff) (by positivity)
      zero_le_one).trans_eq (one_mul δ)
  rw [hdecomp]; linarith [abs_add_le ((A_ν - A_μ) / B_μ) ((A_ν / B_ν) * ((B_μ - B_ν) / B_μ))]

/-- Joint continuity of $D_{\mathrm{opt}}(\cdot; \cdot, \sigma)$ whenever $m$ is continuous. -/
theorem continuous_toy1LimitOptDenoiser {m : ℝ → ℝ} (hm : Continuous m) (sigma : ℝ) :
    Continuous (fun p : ℝ × ℝ => toy1LimitOptDenoiser m p.1 p.2 sigma) := by
  have hc_int : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun q : ℝ × ℝ => g q.1 q.2) →
      Continuous (fun z : ℝ => ∫ y, g z y ∂uniformMeasure (-1) 1) := fun g hg => by
    simp_rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg (-1) 1)
  have hc_base : Continuous (fun z : ℝ => toy1BaseOptDenoiser z sigma) :=
    (hc_int (fun z y => y * toy1GaussianWeight z sigma y)
        (by unfold toy1GaussianWeight; fun_prop)).div
      (hc_int (fun z y => toy1GaussianWeight z sigma y) (by unfold toy1GaussianWeight; fun_prop))
      fun z => (integral_toy1GaussianWeight_uniformMeasure_pos z sigma).ne'
  rw [show (fun p : ℝ × ℝ => toy1LimitOptDenoiser m p.1 p.2 sigma) =
      fun p => m p.2 + toy1BaseOptDenoiser (p.1 - m p.2) sigma from
    funext fun p => toy1LimitOptDenoiser_eq_add_base m p.1 p.2 sigma]
  exact (hm.comp continuous_snd).add (hc_base.comp (continuous_fst.sub (hm.comp continuous_snd)))

/-- Joint continuity of $\tilde{D}^\Delta(\cdot; \cdot, \sigma)$ whenever $m$ is continuous. -/
theorem continuous_toy1PerturbedOptDenoiser {m : ℝ → ℝ} (hm : Continuous m) (N : ℕ)
    {epsTilde : ℝ} (heps : 0 < epsTilde) (sigma : ℝ) :
    Continuous (fun p : ℝ × ℝ => toy1PerturbedOptDenoiser m N epsTilde p.1 p.2 sigma) := by
  have := isProbabilityMeasure_uniformMeasure (by linarith : -epsTilde < epsTilde)
  have hc_int : ∀ (g : ℝ → ℝ → ℝ), Continuous (fun q : ℝ × ℝ => g q.1 q.2) →
      Continuous (fun p : ℝ × ℝ =>
        ∫ y, g p.1 y ∂toy1ConditionalPerturbedMeasure m N epsTilde p.2) := fun g hg => by
    rw [show (fun p : ℝ × ℝ =>
          ∫ y, g p.1 y ∂toy1ConditionalPerturbedMeasure m N epsTilde p.2) =
        fun p => (epsTilde - -epsTilde)⁻¹ *
          ∫ xi in (-epsTilde)..epsTilde, g p.1 (m p.2 + toy1OscillatoryS N (p.2 + xi)) from
      funext fun p => by
        have hg_m : Continuous (fun y : ℝ => g p.1 y) :=
          hg.comp (continuous_const.prodMk continuous_id)
        rw [toy1ConditionalPerturbedMeasure, integral_map (by fun_prop) hg_m.aestronglyMeasurable,
          integral_uniformMeasure (by linarith : -epsTilde ≤ epsTilde), smul_eq_mul]]
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (xi : ℝ) => g p.1 (m p.2 + toy1OscillatoryS N (p.2 + xi)))
        (hg.comp (continuous_fst.fst.prodMk ((hm.comp continuous_fst.snd).add
          ((continuous_toy1OscillatoryS N).comp (continuous_fst.snd.add continuous_snd)))))
        (-epsTilde) epsTilde)
  refine (hc_int (fun w y => y * toy1GaussianWeight w sigma y)
      (by unfold toy1GaussianWeight; fun_prop)).div
    (hc_int (fun w y => toy1GaussianWeight w sigma y) (by unfold toy1GaussianWeight; fun_prop))
    fun p => ?_
  have : IsProbabilityMeasure (toy1ConditionalPerturbedMeasure (fun _ => 0) N epsTilde p.2) := by
    unfold toy1ConditionalPerturbedMeasure; infer_instance
  have hpos := integral_toy1GaussianWeight_pos_of_ae_mem_Icc (p.1 - m p.2) sigma
    (ae_mem_Icc_toy1ConditionalPerturbedMeasure_zero N epsTilde p.2)
  rw [toy1ConditionalPerturbedMeasure_eq_map, integral_map (by fun_prop)
    (continuous_toy1GaussianWeight _ _).aestronglyMeasurable]
  simpa only [toy1GaussianWeight, show ∀ y : ℝ, m p.2 + y - p.1 = y - (p.1 - m p.2) from
    fun _ => by ring] using hpos.ne'

/-- $L^2$ convergence of $\tilde{D}^\Delta$ to $D_{\mathrm{opt}}$ against $\mu$ and
$\gamma_\sigma$: $\mathbb{E}_{(u, \bar{u}) \sim \mu} \mathbb{E}_{\eta \sim \gamma_\sigma}
[|\tilde{D}^\Delta(u + \eta; \bar{u}, \sigma) - D_{\mathrm{opt}}(u + \eta; \bar{u}, \sigma)|^2] \le
(1 / (\tilde{\epsilon} N))^2$. -/
theorem cor_tm1 {m : ℝ → ℝ} (hm : Continuous m) (N : ℕ) (hN : 0 < N)
    {epsTilde : ℝ} (heps : 0 < epsTilde) (sigma : ℝ)
    (gamma : Measure ℝ) [IsProbabilityMeasure gamma] :
    ∫ z : ℝ × ℝ, (∫ eta : ℝ,
        (toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma -
          toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma)
      ∂toy1LimitMeasure m ≤ (1 / (epsTilde * (N : ℝ))) ^ 2 := by
  have := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hprob_lim : IsProbabilityMeasure (toy1LimitMeasure m) := by
    unfold toy1LimitMeasure; infer_instance
  set C : ℝ := 1 / (epsTilde * (N : ℝ))
  have hf_cont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      (toy1PerturbedOptDenoiser m N epsTilde (p.1.1 + p.2) p.1.2 sigma -
        toy1LimitOptDenoiser m (p.1.1 + p.2) p.1.2 sigma) ^ 2) :=
    (((continuous_toy1PerturbedOptDenoiser hm N heps sigma).comp
        ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd)).sub
      ((continuous_toy1LimitOptDenoiser hm sigma).comp
        ((continuous_fst.fst.add continuous_snd).prodMk continuous_fst.snd))).pow 2
  have hpt : ∀ z : ℝ × ℝ, ∀ eta : ℝ,
      (toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma -
        toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ≤ C ^ 2 := fun z eta => by
    have hpos : 0 ≤ C := by positivity
    nlinarith [abs_le.mp (cor_tm1_pointwise m N hN heps (z.1 + eta) z.2 sigma)]
  have hpt_in : ∀ z : ℝ × ℝ,
      (∫ eta : ℝ, (toy1PerturbedOptDenoiser m N epsTilde (z.1 + eta) z.2 sigma -
          toy1LimitOptDenoiser m (z.1 + eta) z.2 sigma) ^ 2 ∂gamma) ≤ C ^ 2 := fun z =>
    (integral_mono (Integrable.of_mem_Icc 0 (C ^ 2)
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aemeasurable
      (ae_of_all _ fun eta => ⟨sq_nonneg _, hpt z eta⟩))
      (integrable_const (C ^ 2)) (hpt z)).trans_eq (by simp)
  exact (integral_mono (Integrable.of_mem_Icc 0 (C ^ 2)
      hf_cont.stronglyMeasurable.integral_prod_right'.aemeasurable
      (ae_of_all _ fun z => ⟨integral_nonneg fun _ => sq_nonneg _, hpt_in z⟩))
    (integrable_const (C ^ 2)) hpt_in).trans_eq (by simp)

end Papers.arxiv_2409_18359
