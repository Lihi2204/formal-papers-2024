module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Multivariate Convex Decoupling and Gaussian Quadratic-Form Cumulant Bounds

This module formalizes the multivariate convex decoupling inequality for off-diagonal bilinear and
quadratic forms of independent centered random vectors, together with exponential integrability and
cumulant bounds for positive-semidefinite quadratic forms of standard Gaussian random vectors:

1. **Convex conditional-expectation monotonicity**: for independent integrable scalar random
   variables $X, Y$ with $\mathbb{E}[Y] = 0$ and any convex function $G : \mathbb{R} \to \mathbb{R}$
   such that $G(X + Y)$ is integrable, $G(X)$ is automatically integrable and
   $\mathbb{E}[G(X)] \le \mathbb{E}[G(X + Y)]$.
2. **Multivariate convex decoupling**: for mutually independent centered integrable random vectors
   $\zeta_1, \dots, \zeta_K$ in $\mathbb{R}^d$, deterministic matrices $M_{jk} \in
   \mathbb{R}^{d \times d}$, and any convex function $G : \mathbb{R} \to \mathbb{R}$ whose
   decoupled functional $G\bigl(4 \sum_{j \neq k} \zeta_j^\top M_{jk} \zeta'_k\bigr)$ is
   integrable, the coupled functional $G\bigl(\sum_{j \neq k} \zeta_j^\top M_{jk} \zeta_k\bigr)$
   is automatically integrable and bounded in expectation by the decoupled functional, both on the
   product space `(Ω × Ω, P.prod P)` and for an independent identically distributed copy $\zeta'$
   on `(Ω, P)`, with specialization to $G(x) = \exp(c x)$.
3. **Exponential moments of positive-semidefinite Gaussian quadratic forms**: for a positive
   semidefinite matrix $S \in \mathbb{R}^{m \times m}$ under `stdGaussian (EuclideanSpace ℝ m)`,
   $\exp\langle x, S x\rangle$ is integrable whenever $\|S\| < 1 / 2$, satisfies
   $\log \mathbb{E}[\exp\langle x, S x\rangle] \le \mathrm{Tr}(S) +
   \mathrm{Tr}(S^2) / (1 - 2\|S\|)$, and satisfies
   $\log \mathbb{E}[\exp\langle x, S x\rangle] \le 2\,\mathrm{Tr}(S)$ whenever $\|S\| \le 1 / 4$.

## Main declarations

- `ProbabilityTheory.IndepFun.integrable_convex_of_add_of_integral_eq_zero`,
  `ProbabilityTheory.IndepFun.integral_convex_le_add_of_integral_eq_zero`.
- `ProbabilityTheory.integrable_convex_offDiagQuadForm_of_decoupled`,
  `ProbabilityTheory.integral_convex_offDiagQuadForm_le_decoupled`.
- `ProbabilityTheory.integrable_convex_offDiagQuadForm_of_decoupled_of_indep`,
  `ProbabilityTheory.integral_convex_offDiagQuadForm_le_decoupled_of_indep`.
- `ProbabilityTheory.integrable_exp_offDiagQuadForm_of_decoupled`,
  `ProbabilityTheory.integral_exp_offDiagQuadForm_le_decoupled`,
  `ProbabilityTheory.integral_exp_offDiagQuadForm_le_decoupled_of_indep`.
- `ProbabilityTheory.integrable_exp_quadForm_stdGaussian`,
  `ProbabilityTheory.log_integral_exp_quadForm_stdGaussian_le`,
  `ProbabilityTheory.log_integral_exp_quadForm_stdGaussian_le_two_mul_trace`,
  `ProbabilityTheory.integral_exp_quadForm_stdGaussian_le_exp_two_mul_trace`.

## Source correspondence

- Lemma 12 (`\label{lem:decoupling}`, `main_colt.tex` lines 772–796) and Appendix E
  (`\label{sec:lem_decoupling_proof}`, `main_colt.tex` lines 1277–1338), including the cited
  mean-zero convex decoupling inequality of Vershynin (2018, Lemma 6.1.2) on line 1320 and the
  exponential moment bound `\eqref{eq:decoupling}` on lines 789–796.
- Appendix B, Step 4 (`main_colt.tex` lines 860–875), applying Spokoiny (2023, Lemma B.2) to
  positive-semidefinite Gaussian quadratic forms.

## Formalization Notes

In Appendix E (`main_colt.tex` lines 1324–1326), the displayed proof of `\label{lem:decoupling}`
equates $4 \sum_{j \in \mathcal{I}} \sum_{k \in \mathcal{I}^c} \zeta_j^\top M_{jk} \zeta'_k +
4 \sum_{j \in \mathcal{I}^c} \sum_{k \in \mathcal{I}} \zeta_j^\top M_{jk} \zeta'_k$ with
$4 \sum_{j \neq k} \zeta_j^\top M_{jk} \zeta'_k$, omitting the off-diagonal within-block sums over
$\{(j, k) \in \mathcal{I} \times \mathcal{I} : j \neq k\}$ and
$\{(j, k) \in \mathcal{I}^c \times \mathcal{I}^c : j \neq k\}$. Both omitted sums also have
conditional expectation zero, and applying conditional Jensen sequentially along the first and
second coordinates recovers the full off-diagonal sum so `\label{lem:decoupling}` holds as stated.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2402_10032

/-! ### 1. Convex affine support and mean-zero scalar decoupling -/

section ScalarDecoupling

/-- Every convex function $G : \mathbb{R} \to \mathbb{R}$ admits a global affine lower bound at
the origin. -/
private lemma convexOn_univ_exists_affine_le {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G) :
    ∃ m : ℝ, ∀ x : ℝ, G 0 + m * x ≤ G x := by
  let S : Set ℝ := (fun y : ℝ ↦ (G 0 - G y) / (-y)) '' Set.Iio 0
  have hS_ne : S.Nonempty := ⟨(G 0 - G (-1)) / (-(-1)), -1, by norm_num, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨G 1 - G 0, ?_⟩
    rintro _ ⟨y, hy : y < 0, rfl⟩
    have h := hG.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ 1) hy zero_lt_one
    simpa only [zero_sub, sub_zero, div_one] using h
  refine ⟨sSup S, fun x ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hle : (G 0 - G x) / (-x) ≤ sSup S := le_csSup hS_bdd ⟨x, hx, rfl⟩
    have hmul := (div_le_iff₀ (neg_pos.mpr hx)).mp hle
    linarith
  · simp
  · have hle : sSup S ≤ (G x - G 0) / x := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨y, hy : y < 0, rfl⟩
      have h := hG.slope_mono_adjacent (Set.mem_univ y) (Set.mem_univ x) hy hx
      simpa only [zero_sub, sub_zero] using h
    have hmul := (le_div_iff₀ hx).mp hle
    linarith

private lemma norm_le_sub_add_norm_of_le {a b : ℝ} (hab : a ≤ b) : ‖b‖ ≤ b - a + ‖a‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  cases abs_cases a <;> cases abs_cases b <;> linarith

private lemma indepFun_integrable_and_integral_convex_le_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hindep : IndepFun X Y P)
    (hX : Integrable X P) (hY : Integrable Y P) (hY_mean : ∫ ω, Y ω ∂P = 0)
    {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G) (hGXY : Integrable (fun ω ↦ G (X ω + Y ω)) P) :
    Integrable (fun ω ↦ G (X ω)) P ∧ ∫ ω, G (X ω) ∂P ≤ ∫ ω, G (X ω + Y ω) ∂P := by
  have hG_cont : Continuous G := hG.locallyLipschitz.continuous
  let μX : Measure ℝ := P.map X
  let μY : Measure ℝ := P.map Y
  have : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX.aemeasurable .univ, Set.preimage_univ,
          measure_univ]⟩
  have : IsProbabilityMeasure μY :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hY.aemeasurable .univ, Set.preimage_univ,
          measure_univ]⟩
  have hXY_meas : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have hmap_prod : P.map (fun ω ↦ (X ω, Y ω)) = μX.prod μY :=
    hindep.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hcont_add : Continuous (fun p : ℝ × ℝ ↦ G (p.1 + p.2)) :=
    hG_cont.comp (continuous_fst.add continuous_snd)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ G (p.1 + p.2)) (μX.prod μY) := by
    rw [← hmap_prod]
    exact (integrable_map_measure hcont_add.aestronglyMeasurable hXY_meas).mpr hGXY
  have hid_X : Integrable (fun x : ℝ ↦ x) μX :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hid_Y : Integrable (fun y : ℝ ↦ y) μY :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).mpr hY
  have hmean_Y : ∫ y, y ∂μY = 0 := by
    change ∫ y, id y ∂(P.map Y) = 0
    rw [integral_map hY.aemeasurable aestronglyMeasurable_id]
    exact hY_mean
  have hae_le : ∀ᵐ x ∂μX, G x ≤ ∫ y, G (x + y) ∂μY := by
    filter_upwards [hprod_int.prod_right_ae] with x hx_int
    have hxy_int : Integrable (fun y : ℝ ↦ x + y) μY := (integrable_const x).add hid_Y
    have hxy_mean : ∫ y : ℝ, (x + y) ∂μY = x := by
      rw [integral_add (integrable_const x) hid_Y, integral_const, probReal_univ, one_smul,
        hmean_Y, add_zero]
    have hj := hG.map_integral_le hG_cont.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hxy_int hx_int
    simpa only [Function.comp_def, hxy_mean] using hj
  obtain ⟨m, hm⟩ := convexOn_univ_exists_affine_le hG
  let L : ℝ → ℝ := fun x ↦ G 0 + m * x
  have hL_int : Integrable L μX := (integrable_const (G 0)).add (hid_X.const_mul m)
  have hU_int : Integrable (fun x ↦ ∫ y, G (x + y) ∂μY) μX := hprod_int.integral_prod_left
  have hG_μX : Integrable G μX := by
    refine ((hU_int.sub hL_int).add hL_int.norm).mono' hG_cont.aestronglyMeasurable ?_
    filter_upwards [hae_le] with x hx
    simp only [Pi.add_apply, Pi.sub_apply, L]
    exact (norm_le_sub_add_norm_of_le (hm x)).trans (by linarith)
  have hGX : Integrable (fun ω ↦ G (X ω)) P :=
    (integrable_map_measure hG_cont.aestronglyMeasurable hX.aemeasurable).mp hG_μX
  refine ⟨hGX, ?_⟩
  calc ∫ ω, G (X ω) ∂P
      = ∫ x, G x ∂μX :=
        (integral_map hX.aemeasurable hG_cont.aestronglyMeasurable).symm
    _ ≤ ∫ x, (∫ y, G (x + y) ∂μY) ∂μX := integral_mono_ae hG_μX hU_int hae_le
    _ = ∫ p, G (p.1 + p.2) ∂(μX.prod μY) := (integral_prod _ hprod_int).symm
    _ = ∫ p, G (p.1 + p.2) ∂(P.map (fun ω ↦ (X ω, Y ω))) := by rw [hmap_prod]
    _ = ∫ ω, G (X ω + Y ω) ∂P := integral_map hXY_meas hcont_add.aestronglyMeasurable

/-- If $X$ and $Y$ are independent integrable real random variables with $\mathbb{E}[Y] = 0$ and
$G : \mathbb{R} \to \mathbb{R}$ is convex on $\mathbb{R}$ with $G(X + Y)$ integrable, then $G(X)$
is integrable. -/
theorem IndepFun.integrable_convex_of_add_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hindep : IndepFun X Y P)
    (hX : Integrable X P) (hY : Integrable Y P) (hY_mean : ∫ ω, Y ω ∂P = 0)
    {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G) (hGXY : Integrable (fun ω ↦ G (X ω + Y ω)) P) :
    Integrable (fun ω ↦ G (X ω)) P :=
  (indepFun_integrable_and_integral_convex_le_add hindep hX hY hY_mean hG hGXY).1

/-- For independent integrable real random variables $X, Y$ with $\mathbb{E}[Y] = 0$ and any convex
function $G : \mathbb{R} \to \mathbb{R}$ such that $G(X + Y)$ is integrable,
$\mathbb{E}[G(X)] \le \mathbb{E}[G(X + Y)]$. -/
theorem IndepFun.integral_convex_le_add_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hindep : IndepFun X Y P)
    (hX : Integrable X P) (hY : Integrable Y P) (hY_mean : ∫ ω, Y ω ∂P = 0)
    {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G) (hGXY : Integrable (fun ω ↦ G (X ω + Y ω)) P) :
    ∫ ω, G (X ω) ∂P ≤ ∫ ω, G (X ω + Y ω) ∂P :=
  (indepFun_integrable_and_integral_convex_le_add hindep hX hY hY_mean hG hGXY).2

end ScalarDecoupling

/-! ### 2. Multivariate convex decoupling for off-diagonal quadratic forms -/

section MultivariateDecoupling

/-- Fiberwise lifting of `indepFun_integrable_and_integral_convex_le_add` along the second factor
of `(Ω × Ω, P.prod P)`. -/
private lemma fiber_snd_convex_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω × Ω → ℝ} (hU_meas : Measurable U)
    (hU_int : Integrable U (P.prod P)) (hV_int : Integrable V (P.prod P))
    (hindep : ∀ ω₁, IndepFun (fun ω₂ ↦ U (ω₁, ω₂)) (fun ω₂ ↦ V (ω₁, ω₂)) P)
    (hV_mean : ∀ ω₁, ∫ ω₂, V (ω₁, ω₂) ∂P = 0) {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G)
    (hGUV_int : Integrable (fun p ↦ G (U p + V p)) (P.prod P)) :
    Integrable (fun p ↦ G (U p)) (P.prod P) ∧
      ∫ p, G (U p) ∂(P.prod P) ≤ ∫ p, G (U p + V p) ∂(P.prod P) := by
  have hG_cont : Continuous G := hG.locallyLipschitz.continuous
  obtain ⟨m, hm⟩ := convexOn_univ_exists_affine_le hG
  let L : Ω × Ω → ℝ := fun p ↦ G 0 + m * U p
  have hL_int : Integrable L (P.prod P) := (integrable_const (G 0)).add (hU_int.const_mul m)
  have hae : ∀ᵐ ω₁ ∂P, Integrable (fun ω₂ ↦ G (U (ω₁, ω₂))) P ∧
      ∫ ω₂, G (U (ω₁, ω₂)) ∂P ≤ ∫ ω₂, G (U (ω₁, ω₂) + V (ω₁, ω₂)) ∂P := by
    filter_upwards [hU_int.prod_right_ae, hV_int.prod_right_ae, hGUV_int.prod_right_ae] with
      ω₁ hU₁ hV₁ hGUV₁
    exact indepFun_integrable_and_integral_convex_le_add
      (hindep ω₁) hU₁ hV₁ (hV_mean ω₁) hG hGUV₁
  have hGU_meas : Measurable (fun p ↦ G (U p)) := hG_cont.measurable.comp hU_meas
  have hGU_int : Integrable (fun p ↦ G (U p)) (P.prod P) := by
    refine (integrable_prod_iff hGU_meas.aestronglyMeasurable).mpr ⟨hae.mono fun _ h ↦ h.1, ?_⟩
    refine ((hGUV_int.integral_prod_left.sub hL_int.integral_prod_left).add
      hL_int.integral_norm_prod_left).mono'
      hGU_meas.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [hae, hL_int.prod_right_ae] with ω₁ hω₁ hL₁
    have hnn : 0 ≤ ∫ ω₂, ‖G (U (ω₁, ω₂))‖ ∂P := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hpt : ∀ ω₂, ‖G (U (ω₁, ω₂))‖ ≤
        G (U (ω₁, ω₂)) - L (ω₁, ω₂) + ‖L (ω₁, ω₂)‖ := fun ω₂ ↦
      norm_le_sub_add_norm_of_le (hm (U (ω₁, ω₂)))
    have hsub_int : Integrable (fun ω₂ ↦ G (U (ω₁, ω₂)) - L (ω₁, ω₂)) P := hω₁.1.sub hL₁
    have hnorm_int : Integrable (fun ω₂ ↦ ‖L (ω₁, ω₂)‖) P := hL₁.norm
    have hint_rhs : Integrable (fun ω₂ ↦ G (U (ω₁, ω₂)) - L (ω₁, ω₂) + ‖L (ω₁, ω₂)‖) P :=
      hsub_int.add hnorm_int
    have hle_int := integral_mono hω₁.1.norm hint_rhs hpt
    rw [integral_add hsub_int hnorm_int, integral_sub hω₁.1 hL₁] at hle_int
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith [hω₁.2]
  refine ⟨hGU_int, ?_⟩
  rw [integral_prod _ hGU_int, integral_prod _ hGUV_int]
  exact integral_mono_ae hGU_int.integral_prod_left hGUV_int.integral_prod_left
    (hae.mono fun _ h ↦ h.2)

/-- Fiberwise lifting of `indepFun_integrable_and_integral_convex_le_add` along the first factor
of `(Ω × Ω, P.prod P)`. -/
private lemma fiber_fst_convex_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω × Ω → ℝ} (hU_meas : Measurable U)
    (hU_int : Integrable U (P.prod P)) (hV_int : Integrable V (P.prod P))
    (hindep : ∀ ω₂, IndepFun (fun ω₁ ↦ U (ω₁, ω₂)) (fun ω₁ ↦ V (ω₁, ω₂)) P)
    (hV_mean : ∀ ω₂, ∫ ω₁, V (ω₁, ω₂) ∂P = 0) {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G)
    (hGUV_int : Integrable (fun p ↦ G (U p + V p)) (P.prod P)) :
    Integrable (fun p ↦ G (U p)) (P.prod P) ∧
      ∫ p, G (U p) ∂(P.prod P) ≤ ∫ p, G (U p + V p) ∂(P.prod P) := by
  have h := fiber_snd_convex_le (U := U ∘ Prod.swap) (V := V ∘ Prod.swap)
    (hU_meas.comp measurable_swap) hU_int.swap hV_int.swap hindep hV_mean hG
    (by simpa only [Function.comp_def] using hGUV_int.swap)
  refine ⟨integrable_swap_iff.mp h.1, ?_⟩
  simpa only [Function.comp_def, integral_prod_swap (fun p ↦ G (U p)),
    integral_prod_swap (fun p ↦ G (U p + V p))] using h.2

private lemma offDiag_sum_eq_avg_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ι → ℝ) :
    ∑ j : ι, ∑ k ∈ Finset.univ.erase j, a j k =
      ∑ Λ : Finset ι, (Fintype.card (Finset ι) : ℝ)⁻¹ * (4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, a j k) := by
  have hcount : ∀ j : ι, ∀ k ∈ Finset.univ.erase j,
      (4 : ℝ) * ((Finset.univ.filter fun Λ : Finset ι ↦ j ∈ Λ ∧ k ∈ Λᶜ).card : ℝ) =
        (Fintype.card (Finset ι) : ℝ) := fun j k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    let U : Finset ι := (Finset.univ.erase j).erase k
    have hbij : (Finset.univ.filter fun Λ : Finset ι ↦ j ∈ Λ ∧ k ∈ Λᶜ).card = U.powerset.card := by
      refine Finset.card_bij (fun Λ _ ↦ Λ.erase j) ?_ ?_ ?_
      · intro Λ hΛ
        rcases (Finset.mem_filter.mp hΛ).2 with ⟨hjΛ, hkΛ⟩
        rw [Finset.mem_powerset]
        intro x hx
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxΛ : x ∈ Λ := (Finset.mem_erase.mp hx).2
        have hxk : x ≠ k := fun h ↦ Finset.mem_compl.mp hkΛ (h ▸ hxΛ)
        exact Finset.mem_erase.mpr ⟨hxk, Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ x⟩⟩
      · intro Λ₁ hΛ₁ Λ₂ hΛ₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hΛ₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hΛ₂).2.1, heq]
      · intro S hS
        have hSU := Finset.mem_powerset.mp hS
        have hjS : j ∉ S := fun hj ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hSU hj)).2).1 rfl
        have hkS : k ∉ S := fun hk' ↦ (Finset.mem_erase.mp (hSU hk')).1 rfl
        refine ⟨insert j S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_insert_self j S, ?_⟩, Finset.erase_insert hjS⟩
        rw [Finset.mem_compl, Finset.mem_insert, not_or]; exact ⟨hkj, hkS⟩
    have hU_card : U.card + 2 = Fintype.card ι := by
      have hc1 : (Finset.univ.erase j).card + 1 = Fintype.card ι :=
        Finset.card_erase_add_one (Finset.mem_univ j)
      have hc2 : U.card + 1 = (Finset.univ.erase j).card := Finset.card_erase_add_one hk
      omega
    rw [hbij, Finset.card_powerset, Fintype.card_finset]
    have hpow : 4 * 2 ^ U.card = 2 ^ Fintype.card ι := by rw [← hU_card, pow_add]; ring
    exact_mod_cast hpow
  have hsum4 : ∑ Λ : Finset ι, 4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, a j k =
      (Fintype.card (Finset ι) : ℝ) * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, a j k := by
    have step1 : ∀ Λ : Finset ι, 4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, a j k =
        ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
          if j ∈ Λ ∧ k ∈ Λᶜ then 4 * a j k else 0 := fun Λ ↦ by
      simp_rw [Finset.mul_sum]
      calc ∑ j ∈ Λ, ∑ k ∈ Λᶜ, 4 * a j k
          = ∑ j ∈ Λ, ∑ k ∈ Finset.univ.erase j, if k ∈ Λᶜ then 4 * a j k else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k
            simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
            exact ⟨fun hk ↦ ⟨⟨fun h ↦ hk (h ▸ hj), trivial⟩, hk⟩, fun h ↦ h.2⟩
        _ = ∑ j : ι, if j ∈ Λ then
              ∑ k ∈ Finset.univ.erase j, if k ∈ Λᶜ then 4 * a j k else 0 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_univ_mem]
        _ = ∑ j : ι, ∑ k ∈ Finset.univ.erase j,
              if j ∈ Λ ∧ k ∈ Λᶜ then 4 * a j k else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j ∈ Λ <;> simp [hj]
    simp_rw [step1]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (4 : ℝ),
      hcount j k hk]
  have hcard_ne : (Fintype.card (Finset ι) : ℝ) ≠ 0 := by rw [Fintype.card_finset]; positivity
  rw [← Finset.mul_sum, hsum4, inv_mul_cancel_left₀ hcard_ne]

private lemma sum_coe_sort_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ x : s, f x = ∑ x ∈ s, f x := by
  rw [Finset.univ_eq_attach, Finset.sum_attach]

private lemma sum_erase_eq_sum_coe_sort {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι)
    (f : ι → ℝ) :
    ∑ k ∈ s.erase j, f k = ∑ k : s, if (k : ι) ≠ j then f k else 0 := by
  rw [sum_coe_sort_eq (s := s) (f := fun k ↦ if k ≠ j then f k else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [Finset.mem_erase, and_comm]

private lemma dotProduct_mulVec_eq_sum {d : Type*} [Fintype d] (M : Matrix d d ℝ)
    (x y : d → ℝ) :
    x ⬝ᵥ M *ᵥ y = ∑ a : d, ∑ c : d, x a * M a c * y c := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

section BilinearHelpers

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] {P : Measure Ω}

private lemma integral_coord_eq_zero {v : Ω → d → ℝ} (hv_int : Integrable v P)
    (hv_mean : ∫ ω, v ω ∂P = 0) (a : d) :
    Integrable (fun ω ↦ v ω a) P ∧ ∫ ω, v ω a ∂P = 0 := by
  let proj : (d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
  refine ⟨proj.integrable_comp hv_int, ?_⟩
  simpa only [proj, Function.comp_def, ContinuousLinearMap.proj_apply, hv_mean, Pi.zero_apply]
    using proj.integral_comp_comm hv_int

private lemma integrable_bilinear_prod {u v : Ω → d → ℝ}
    (hu : Integrable u P) (hv : Integrable v P) (M : Matrix d d ℝ) :
    Integrable (fun p : Ω × Ω ↦ u p.1 ⬝ᵥ M *ᵥ v p.2) (P.prod P) := by
  simp_rw [dotProduct_mulVec_eq_sum]
  refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) a).integrable_comp hu).mul_const (M a c)).mul_prod
    ((ContinuousLinearMap.proj (R := ℝ) c).integrable_comp hv)

private lemma integrable_bilinear_indep {u v : Ω → d → ℝ}
    (hindep : IndepFun u v P) (hu : Integrable u P) (hv : Integrable v P) (M : Matrix d d ℝ) :
    Integrable (fun ω ↦ u ω ⬝ᵥ M *ᵥ v ω) P := by
  simp_rw [dotProduct_mulVec_eq_sum]
  refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ ?_
  have hφ : Measurable (fun x : d → ℝ ↦ x a * M a c) := by fun_prop
  have hψ : Measurable (fun y : d → ℝ ↦ y c) := by fun_prop
  have hind_ac : IndepFun (fun ω ↦ u ω a * M a c) (fun ω ↦ v ω c) P := by
    simpa only [Function.comp_def] using hindep.comp hφ hψ
  exact hind_ac.integrable_mul
    (((ContinuousLinearMap.proj (R := ℝ) a).integrable_comp hu).mul_const (M a c))
    ((ContinuousLinearMap.proj (R := ℝ) c).integrable_comp hv)

private lemma integrable_bilinear_const_left (x : d → ℝ) (M : Matrix d d ℝ) {v : Ω → d → ℝ}
    (hv : Integrable v P) : Integrable (fun ω ↦ x ⬝ᵥ M *ᵥ v ω) P := by
  simp_rw [dotProduct_mulVec_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) c).integrable_comp hv).const_mul (x a * M a c)

private lemma integrable_bilinear_const_right {u : Ω → d → ℝ} (hu : Integrable u P)
    (M : Matrix d d ℝ) (y : d → ℝ) : Integrable (fun ω ↦ u ω ⬝ᵥ M *ᵥ y) P := by
  simp_rw [dotProduct_mulVec_eq_sum]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) a).integrable_comp hu).mul_const (M a c)).mul_const (y c)

private lemma integral_bilinear_right_eq_zero (x : d → ℝ) (M : Matrix d d ℝ) {v : Ω → d → ℝ}
    (hv_int : Integrable v P) (hv_mean : ∫ ω, v ω ∂P = 0) :
    ∫ ω, x ⬝ᵥ M *ᵥ v ω ∂P = 0 := by
  simp_rw [dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦
    ((integral_coord_eq_zero hv_int hv_mean c).1).const_mul (x a * M a c)]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦
    ((integral_coord_eq_zero hv_int hv_mean c).1).const_mul (x a * M a c)]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [integral_const_mul, (integral_coord_eq_zero hv_int hv_mean c).2, mul_zero]

private lemma integral_bilinear_left_eq_zero {u : Ω → d → ℝ} (hu_int : Integrable u P)
    (hu_mean : ∫ ω, u ω ∂P = 0) (M : Matrix d d ℝ) (y : d → ℝ) :
    ∫ ω, u ω ⬝ᵥ M *ᵥ y ∂P = 0 := by
  simp_rw [dotProduct_mulVec_eq_sum]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦
    (((integral_coord_eq_zero hu_int hu_mean a).1).mul_const (M a c)).mul_const (y c)]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦
    (((integral_coord_eq_zero hu_int hu_mean a).1).mul_const (M a c)).mul_const (y c)]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [integral_mul_const, integral_mul_const, (integral_coord_eq_zero hu_int hu_mean a).2,
    zero_mul, zero_mul]

end BilinearHelpers

/-- Fixed-subset `Λ : Finset ι` decoupling: bounds the coupled `(Λ, Λᶜ)` block expectation by the
full decoupled off-diagonal expectation on `(Ω × Ω, P.prod P)`. -/
private lemma block_convex_offDiagQuadForm_le_decoupled_of_measurable
    {Ω ι d : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype d]
    {P : Measure Ω} [IsProbabilityMeasure P] {ζ : ι → Ω → d → ℝ}
    (hζ_meas : ∀ j, Measurable (ζ j)) (hζ_indep : iIndepFun ζ P)
    (hζ_int : ∀ j, Integrable (ζ j) P) (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0)
    (M : ι → ι → Matrix d d ℝ) {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun p : Ω × Ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P))
    (Λ : Finset ι) :
    Integrable (fun ω ↦ G (4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) P ∧
      ∫ ω, G (4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
        ∫ p : Ω × Ω,
          G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2) ∂(P.prod P) := by
  have hG_cont : Continuous G := hG.locallyLipschitz.continuous
  let Φ₁ : Ω → (Λ → d → ℝ) := fun ω j ↦ ζ j ω
  let Φ₂ : Ω → ((Λᶜ : Finset ι) → d → ℝ) := fun ω k ↦ ζ k ω
  have hΦ₁_meas : Measurable Φ₁ := Measurable.of_eval fun j ↦ hζ_meas j
  have hΦ₂_meas : Measurable Φ₂ := Measurable.of_eval fun k ↦ hζ_meas k
  have hind_Λ : IndepFun Φ₁ Φ₂ P :=
    hζ_indep.indepFun_finset Λ Λᶜ disjoint_compl_right hζ_meas
  let S_full : Ω × Ω → ℝ :=
    fun p ↦ 4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2
  let S₀ : Ω × Ω → ℝ := fun p ↦ 4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2
  let R₁ : Ω × Ω → ℝ := fun p ↦ 4 * ∑ j ∈ Λᶜ, ∑ k ∈ Λᶜ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2
  let S₁ : Ω × Ω → ℝ := fun p ↦ 4 * ∑ j : ι, ∑ k ∈ Λᶜ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2
  let R₂ : Ω × Ω → ℝ := fun p ↦ 4 * ∑ j : ι, ∑ k ∈ Λ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2
  have hS₀_add_R₁ : ∀ p, S₀ p + R₁ p = S₁ p := fun p ↦ by
    have hS₀_eq : S₀ p = 4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2 := by
      dsimp only [S₀]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [Finset.erase_eq_of_notMem (by simp [hj])]
    rw [hS₀_eq]; dsimp only [R₁, S₁]; rw [← mul_add, Finset.sum_add_sum_compl]
  have hS₁_add_R₂ : ∀ p, S₁ p + R₂ p = S_full p := fun p ↦ by
    dsimp only [S₁, R₂, S_full]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdisj : Disjoint (Λᶜ.erase j) (Λ.erase j) :=
      disjoint_compl_left.mono (Finset.erase_subset j Λᶜ) (Finset.erase_subset j Λ)
    have hunion : Λᶜ.erase j ∪ Λ.erase j = Finset.univ.erase j := by
      ext k; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hS₀_meas : Measurable S₀ := by dsimp only [S₀]; fun_prop
  have hS₁_meas : Measurable S₁ := by dsimp only [S₁]; fun_prop
  have hS₀_int : Integrable S₀ (P.prod P) :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_bilinear_prod (hζ_int j) (hζ_int k) (M j k)).const_mul 4
  have hR₁_int : Integrable R₁ (P.prod P) :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_bilinear_prod (hζ_int j) (hζ_int k) (M j k)).const_mul 4
  have hS₁_int : Integrable S₁ (P.prod P) :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_bilinear_prod (hζ_int j) (hζ_int k) (M j k)).const_mul 4
  have hR₂_int : Integrable R₂ (P.prod P) :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_bilinear_prod (hζ_int j) (hζ_int k) (M j k)).const_mul 4
  have hstep2 : Integrable (fun p ↦ G (S₁ p)) (P.prod P) ∧
      ∫ p, G (S₁ p) ∂(P.prod P) ≤ ∫ p, G (S_full p) ∂(P.prod P) := by
    have hind2 : ∀ ω₁, IndepFun (fun ω₂ ↦ S₁ (ω₁, ω₂)) (fun ω₂ ↦ R₂ (ω₁, ω₂)) P := fun ω₁ ↦ by
      let g₁ : ((Λᶜ : Finset ι) → d → ℝ) → ℝ := fun v ↦
        4 * ∑ j : ι, ∑ k : (Λᶜ : Finset ι), if (k : ι) ≠ j then ζ j ω₁ ⬝ᵥ M j k *ᵥ v k else 0
      let g₂ : (Λ → d → ℝ) → ℝ := fun u ↦
        4 * ∑ j : ι, ∑ k : Λ, if (k : ι) ≠ j then ζ j ω₁ ⬝ᵥ M j k *ᵥ u k else 0
      have hg₁_meas : Measurable g₁ := by dsimp only [g₁]; fun_prop
      have hg₂_meas : Measurable g₂ := by dsimp only [g₂]; fun_prop
      have heq₁ : (fun ω₂ ↦ S₁ (ω₁, ω₂)) = g₁ ∘ Φ₂ := by
        ext ω₂; dsimp only [S₁, g₁, Φ₂, Function.comp_apply]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ sum_erase_eq_sum_coe_sort Λᶜ j _
      have heq₂ : (fun ω₂ ↦ R₂ (ω₁, ω₂)) = g₂ ∘ Φ₁ := by
        ext ω₂; dsimp only [R₂, g₂, Φ₁, Function.comp_apply]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ sum_erase_eq_sum_coe_sort Λ j _
      rw [heq₁, heq₂]; exact hind_Λ.symm.comp hg₁_meas hg₂_meas
    have hmean2 : ∀ ω₁, ∫ ω₂, R₂ (ω₁, ω₂) ∂P = 0 := fun ω₁ ↦ by
      dsimp only [R₂]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_bilinear_const_left (ζ j ω₁) (M j k) (hζ_int k)]
      have hsum0 : ∑ j : ι, ∫ ω₂, ∑ k ∈ Λ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂ ∂P = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦
          integrable_bilinear_const_left (ζ j ω₁) (M j k) (hζ_int k)]
        exact Finset.sum_eq_zero fun k _ ↦
          integral_bilinear_right_eq_zero (ζ j ω₁) (M j k) (hζ_int k) (hζ_mean k)
      rw [hsum0, mul_zero]
    have hGUV2 : Integrable (fun p ↦ G (S₁ p + R₂ p)) (P.prod P) := by
      simpa only [hS₁_add_R₂] using hint
    simpa only [hS₁_add_R₂] using fiber_snd_convex_le hS₁_meas hS₁_int hR₂_int hind2 hmean2 hG hGUV2
  have hstep1 : Integrable (fun p ↦ G (S₀ p)) (P.prod P) ∧
      ∫ p, G (S₀ p) ∂(P.prod P) ≤ ∫ p, G (S₁ p) ∂(P.prod P) := by
    have hind1 : ∀ ω₂, IndepFun (fun ω₁ ↦ S₀ (ω₁, ω₂)) (fun ω₁ ↦ R₁ (ω₁, ω₂)) P := fun ω₂ ↦ by
      let h₁ : (Λ → d → ℝ) → ℝ := fun u ↦ 4 * ∑ j : Λ, ∑ k ∈ Λᶜ, u j ⬝ᵥ M j k *ᵥ ζ k ω₂
      let h₂ : ((Λᶜ : Finset ι) → d → ℝ) → ℝ := fun v ↦
        4 * ∑ j : (Λᶜ : Finset ι), ∑ k ∈ Λᶜ.erase (j : ι), v j ⬝ᵥ M j k *ᵥ ζ k ω₂
      have hh₁_meas : Measurable h₁ := by dsimp only [h₁]; fun_prop
      have hh₂_meas : Measurable h₂ := by dsimp only [h₂]; fun_prop
      have heq₁ : (fun ω₁ ↦ S₀ (ω₁, ω₂)) = h₁ ∘ Φ₁ := by
        ext ω₁; dsimp only [S₀, h₁, Φ₁, Function.comp_apply]
        rw [sum_coe_sort_eq (s := Λ) (f := fun j ↦ ∑ k ∈ Λᶜ, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂)]
      have heq₂ : (fun ω₁ ↦ R₁ (ω₁, ω₂)) = h₂ ∘ Φ₂ := by
        ext ω₁; dsimp only [R₁, h₂, Φ₂, Function.comp_apply]
        rw [sum_coe_sort_eq (s := Λᶜ)
          (f := fun j ↦ ∑ k ∈ Λᶜ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂)]
      rw [heq₁, heq₂]; exact hind_Λ.comp hh₁_meas hh₂_meas
    have hmean1 : ∀ ω₂, ∫ ω₁, R₁ (ω₁, ω₂) ∂P = 0 := fun ω₂ ↦ by
      dsimp only [R₁]
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
        integrable_bilinear_const_right (hζ_int j) (M j k) (ζ k ω₂)]
      have hsum0 : ∑ j ∈ (Λᶜ : Finset ι),
          ∫ ω₁, ∑ k ∈ Λᶜ.erase j, ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂ ∂P = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [integral_finsetSum _ fun k _ ↦
          integrable_bilinear_const_right (hζ_int j) (M j k) (ζ k ω₂)]
        exact Finset.sum_eq_zero fun k _ ↦
          integral_bilinear_left_eq_zero (hζ_int j) (hζ_mean j) (M j k) (ζ k ω₂)
      rw [hsum0, mul_zero]
    have hGUV1 : Integrable (fun p ↦ G (S₀ p + R₁ p)) (P.prod P) := by
      simpa only [hS₀_add_R₁] using hstep2.1
    simpa only [hS₀_add_R₁] using fiber_fst_convex_le hS₀_meas hS₀_int hR₁_int hind1 hmean1 hG hGUV1
  let H : ((Λ → d → ℝ) × ((Λᶜ : Finset ι) → d → ℝ)) → ℝ :=
    fun uv ↦ G (4 * ∑ j : Λ, ∑ k : (Λᶜ : Finset ι), uv.1 j ⬝ᵥ M j k *ᵥ uv.2 k)
  have hH_cont : Continuous H := by
    dsimp only [H]
    simp_rw [dotProduct_mulVec_eq_sum]
    fun_prop
  have hident_block : IdentDistrib (fun ω ↦ (Φ₁ ω, Φ₂ ω)) (Prod.map Φ₁ Φ₂) P (P.prod P) :=
    { aemeasurable_fst := (hΦ₁_meas.prodMk hΦ₂_meas).aemeasurable
      aemeasurable_snd := (hΦ₁_meas.prodMap hΦ₂_meas).aemeasurable
      map_eq := by
        rw [hind_Λ.map_prod_eq_prod_map_map hΦ₁_meas.aemeasurable hΦ₂_meas.aemeasurable,
          Measure.map_prod_map P P hΦ₁_meas hΦ₂_meas] }
  have hident_H : IdentDistrib (H ∘ fun ω ↦ (Φ₁ ω, Φ₂ ω)) (H ∘ Prod.map Φ₁ Φ₂) P (P.prod P) :=
    hident_block.comp hH_cont.measurable
  have hf_eq : (fun ω ↦ G (4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) =
      H ∘ fun ω ↦ (Φ₁ ω, Φ₂ ω) := by
    ext ω; dsimp only [H, Φ₁, Φ₂, Function.comp_apply]; congr 2
    rw [sum_coe_sort_eq (s := Λ) (f := fun j ↦ ∑ k : (Λᶜ : Finset ι), ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)]
    exact Finset.sum_congr rfl fun j _ ↦
      (sum_coe_sort_eq (s := Λᶜ) (f := fun k ↦ ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)).symm
  have hg_eq : (fun p ↦ G (S₀ p)) = H ∘ Prod.map Φ₁ Φ₂ := by
    ext ⟨ω₁, ω₂⟩; dsimp only [S₀, H, Function.comp_apply, Prod.map, Φ₁, Φ₂]; congr 2
    rw [sum_coe_sort_eq (s := Λ) (f := fun j ↦ ∑ k : (Λᶜ : Finset ι), ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂)]
    exact Finset.sum_congr rfl fun j _ ↦
      (sum_coe_sort_eq (s := Λᶜ) (f := fun k ↦ ζ j ω₁ ⬝ᵥ M j k *ᵥ ζ k ω₂)).symm
  rw [hf_eq]
  have hGS₀_int : Integrable (H ∘ Prod.map Φ₁ Φ₂) (P.prod P) := hg_eq ▸ hstep1.1
  refine ⟨hident_H.integrable_iff.mpr hGS₀_int, ?_⟩
  rw [hident_H.integral_eq, ← hg_eq]
  exact hstep1.2.trans hstep2.2

/-- Core measurable version of multivariate convex decoupling on `(Ω × Ω, P.prod P)`. -/
private lemma integrable_and_integral_convex_offDiagQuadForm_le_decoupled_of_measurable
    {Ω ι d : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype d]
    {P : Measure Ω} {ζ : ι → Ω → d → ℝ} (hζ_meas : ∀ j, Measurable (ζ j))
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) (M : ι → ι → Matrix d d ℝ) {G : ℝ → ℝ}
    (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun p : Ω × Ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P)) :
    Integrable (fun ω ↦ G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) P ∧
      ∫ ω, G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
        ∫ p : Ω × Ω,
          G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2) ∂(P.prod P) := by
  have : IsProbabilityMeasure P := hζ_indep.isProbabilityMeasure
  have hG_cont : Continuous G := hG.locallyLipschitz.continuous
  let S_full : Ω × Ω → ℝ :=
    fun p ↦ 4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2
  let f_block : Finset ι → Ω → ℝ :=
    fun Λ ω ↦ G (4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)
  have hblock : ∀ Λ : Finset ι,
      Integrable (f_block Λ) P ∧ ∫ ω, f_block Λ ω ∂P ≤ ∫ p, G (S_full p) ∂(P.prod P) :=
    block_convex_offDiagQuadForm_le_decoupled_of_measurable
      hζ_meas hζ_indep hζ_int hζ_mean M hG hint
  let Q : Ω → ℝ := fun ω ↦ ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω
  have hQ_meas : Measurable Q := by dsimp only [Q]; fun_prop
  have hQ_int : Integrable Q P :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k hk ↦
      integrable_bilinear_indep (hζ_indep.indepFun (Finset.mem_erase.mp hk).1.symm)
        (hζ_int j) (hζ_int k) (M j k)
  let w : ℝ := (Fintype.card (Finset ι) : ℝ)⁻¹
  have hw_nn : 0 ≤ w := by dsimp only [w]; positivity
  have hw_sum : ∑ _ : Finset ι, w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (Finset ι) : ℝ) ≠ 0 := by rw [Fintype.card_finset]; positivity
    exact mul_inv_cancel₀ hne
  have hpt_jensen : ∀ ω, G (Q ω) ≤ ∑ Λ : Finset ι, w * f_block Λ ω := fun ω ↦ by
    have hsel := offDiag_sum_eq_avg_finset (fun j k ↦ ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)
    change G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ≤ _
    rw [hsel]
    have hj := hG.map_sum_le (t := Finset.univ) (w := fun _ : Finset ι ↦ w)
      (p := fun Λ : Finset ι ↦ 4 * ∑ j ∈ Λ, ∑ k ∈ Λᶜ, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)
      (fun _ _ ↦ hw_nn) hw_sum (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul, f_block, w] using hj
  obtain ⟨m, hm⟩ := convexOn_univ_exists_affine_le hG
  let L_Q : Ω → ℝ := fun ω ↦ G 0 + m * Q ω
  have hLQ_int : Integrable L_Q P := (integrable_const (G 0)).add (hQ_int.const_mul m)
  have havg_int : Integrable (fun ω ↦ ∑ Λ : Finset ι, w * f_block Λ ω) P :=
    integrable_finsetSum _ fun Λ _ ↦ (hblock Λ).1.const_mul w
  have hGQ_int : Integrable (fun ω ↦ G (Q ω)) P := by
    refine (((havg_int.sub hLQ_int).add hLQ_int.norm)).mono'
      (hG_cont.measurable.comp hQ_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, L_Q]
    exact (norm_le_sub_add_norm_of_le (hm (Q ω))).trans (by linarith [hpt_jensen ω])
  refine ⟨hGQ_int, ?_⟩
  calc ∫ ω, G (Q ω) ∂P
      ≤ ∫ ω, (∑ Λ : Finset ι, w * f_block Λ ω) ∂P :=
        integral_mono hGQ_int havg_int hpt_jensen
    _ = ∑ Λ : Finset ι, w * ∫ ω, f_block Λ ω ∂P := by
        rw [integral_finsetSum _ fun Λ _ ↦ (hblock Λ).1.const_mul w]
        exact Finset.sum_congr rfl fun Λ _ ↦ integral_const_mul w _
    _ ≤ ∑ _ : Finset ι, w * ∫ p, G (S_full p) ∂(P.prod P) :=
        Finset.sum_le_sum fun Λ _ ↦ mul_le_mul_of_nonneg_left (hblock Λ).2 hw_nn
    _ = (∑ _ : Finset ι, w) * ∫ p, G (S_full p) ∂(P.prod P) :=
        (Finset.sum_mul _ _ _).symm
    _ = ∫ p, G (S_full p) ∂(P.prod P) := by rw [hw_sum, one_mul]

private lemma convexOn_exp_const_mul (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (c * x)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa only [smul_eq_mul, mul_add, mul_left_comm c] using
      convexOn_exp.2 (Set.mem_univ (c * x)) (Set.mem_univ (c * y)) ha hb hab⟩

section OffDiagTheorems

variable {Ω ι d : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype d]
  {P : Measure Ω}

/-- Reduction from `Integrable` (hence `AEMeasurable`) random vectors to `Measurable`
modifications for off-diagonal convex decoupling. -/
private lemma integrable_and_integral_convex_offDiagQuadForm_le_decoupled
    {ζ : ι → Ω → d → ℝ} (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) (M : ι → ι → Matrix d d ℝ) {G : ℝ → ℝ}
    (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun p : Ω × Ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P)) :
    Integrable (fun ω ↦ G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) P ∧
      ∫ ω, G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
        ∫ p : Ω × Ω,
          G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2) ∂(P.prod P) := by
  have : IsProbabilityMeasure P := hζ_indep.isProbabilityMeasure
  let ζ₀ : ι → Ω → d → ℝ := fun j ↦ (hζ_int j).aemeasurable.mk (ζ j)
  have hζ₀_meas : ∀ j, Measurable (ζ₀ j) := fun j ↦ (hζ_int j).aemeasurable.measurable_mk
  have hζ_ae : ∀ j, ζ j =ᵐ[P] ζ₀ j := fun j ↦ (hζ_int j).aemeasurable.ae_eq_mk
  have hζ₀_indep : iIndepFun ζ₀ P := iIndepFun_congr hζ_ae |>.mp hζ_indep
  have hζ₀_int : ∀ j, Integrable (ζ₀ j) P := fun j ↦ (hζ_int j).congr (hζ_ae j)
  have hζ₀_mean : ∀ j, ∫ ω, ζ₀ j ω ∂P = 0 := fun j ↦
    (integral_congr_ae (hζ_ae j).symm).trans (hζ_mean j)
  have hall_P : ∀ᵐ ω ∂P, ∀ j, ζ j ω = ζ₀ j ω := ae_all_iff.mpr hζ_ae
  have hdec_ae :
      (fun p : Ω × Ω ↦
        G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2)) =ᵐ[P.prod P]
      (fun p : Ω × Ω ↦
        G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ₀ j p.1 ⬝ᵥ M j k *ᵥ ζ₀ k p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hall_P,
      Measure.quasiMeasurePreserving_snd.ae hall_P] with p hp1 hp2
    simp only [hp1, hp2]
  have hcoup_ae :
      (fun ω ↦ G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ₀ j ω ⬝ᵥ M j k *ᵥ ζ₀ k ω)) =ᵐ[P]
      (fun ω ↦ G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) := by
    filter_upwards [hall_P] with ω hω; simp only [hω]
  have hmain := integrable_and_integral_convex_offDiagQuadForm_le_decoupled_of_measurable
    hζ₀_meas hζ₀_indep hζ₀_int hζ₀_mean M hG (hint.congr hdec_ae)
  refine ⟨hmain.1.congr hcoup_ae, ?_⟩
  rw [integral_congr_ae hcoup_ae.symm, integral_congr_ae hdec_ae]
  exact hmain.2

/-- If $\zeta_j$ are mutually independent centered integrable random vectors in $\mathbb{R}^d$,
$M_{jk} \in \mathbb{R}^{d \times d}$ are deterministic matrices, and $G : \mathbb{R} \to \mathbb{R}$
is convex with $G\bigl(4 \sum_{j \neq k} \zeta_j(p_1)^\top M_{jk} \zeta_k(p_2)\bigr)$ integrable on
`(Ω × Ω, P.prod P)`, then the coupled functional
$G\bigl(\sum_{j \neq k} \zeta_j(\omega)^\top M_{jk} \zeta_k(\omega)\bigr)$ is integrable on
`(Ω, P)`. -/
theorem integrable_convex_offDiagQuadForm_of_decoupled {ζ : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) {M : ι → ι → Matrix d d ℝ} {G : ℝ → ℝ}
    (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun p : Ω × Ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P)) :
    Integrable (fun ω ↦ G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) P :=
  (integrable_and_integral_convex_offDiagQuadForm_le_decoupled
    hζ_indep hζ_int hζ_mean M hG hint).1

/-- **Multivariate Convex Decoupling**: for mutually independent centered integrable random vectors
$\zeta_j : \Omega \to \mathbb{R}^d$, deterministic matrices $M_{jk} \in \mathbb{R}^{d \times d}$,
and any convex function $G : \mathbb{R} \to \mathbb{R}$ whose decoupled functional is integrable on
`(Ω × Ω, P.prod P)`,
$$\int G\!\left(\sum_{j} \sum_{k \neq j} \zeta_j(\omega)^\top M_{jk} \zeta_k(\omega)\right) dP
  \le \int G\!\left(4 \sum_{j} \sum_{k \neq j} \zeta_j(p_1)^\top M_{jk} \zeta_k(p_2)\right)
    d(P \times P)(p).$$ -/
theorem integral_convex_offDiagQuadForm_le_decoupled {ζ : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) {M : ι → ι → Matrix d d ℝ} {G : ℝ → ℝ}
    (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun p : Ω × Ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P)) :
    ∫ ω, G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
      ∫ p : Ω × Ω,
        G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2) ∂(P.prod P) :=
  (integrable_and_integral_convex_offDiagQuadForm_le_decoupled
    hζ_indep hζ_int hζ_mean M hG hint).2

/-- Equivalence of distribution between a single-space independent copy $(\zeta, \zeta')$ on
`(Ω, P)` and the product-space pair on `(Ω × Ω, P.prod P)`. -/
private lemma identDistrib_decoupled_of_indep [IsProbabilityMeasure P] {ζ ζ' : ι → Ω → d → ℝ}
    (hindep' : IndepFun (fun ω j ↦ ζ j ω) (fun ω j ↦ ζ' j ω) P)
    (hident : IdentDistrib (fun ω j ↦ ζ' j ω) (fun ω j ↦ ζ j ω) P P)
    (M : ι → ι → Matrix d d ℝ) {G : ℝ → ℝ} (hG_cont : Continuous G) :
    IdentDistrib
      (fun ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω))
      (fun p : Ω × Ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      P (P.prod P) := by
  let Z : Ω → ι → d → ℝ := fun ω j ↦ ζ j ω
  let Z' : Ω → ι → d → ℝ := fun ω j ↦ ζ' j ω
  have hpair : IdentDistrib (fun ω ↦ (Z ω, Z' ω)) (Prod.map Z Z) P (P.prod P) :=
    { aemeasurable_fst := hident.aemeasurable_snd.prodMk hident.aemeasurable_fst
      aemeasurable_snd := hident.aemeasurable_snd.prodMap hident.aemeasurable_snd
      map_eq := by
        rw [hindep'.map_prod_eq_prod_map_map hident.aemeasurable_snd hident.aemeasurable_fst,
          hident.map_eq,
          Measure.map_prod_map_of_aemeasurable P P hident.aemeasurable_snd
            hident.aemeasurable_snd] }
  let H : ((ι → d → ℝ) × (ι → d → ℝ)) → ℝ :=
    fun uv ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, uv.1 j ⬝ᵥ M j k *ᵥ uv.2 k)
  have hH_cont : Continuous H := by
    dsimp only [H]; simp_rw [dotProduct_mulVec_eq_sum]; fun_prop
  exact hpair.comp hH_cont.measurable

/-- Coupled integrability from single-space decoupled integrability with an independent copy
$\zeta'$. -/
theorem integrable_convex_offDiagQuadForm_of_decoupled_of_indep {ζ ζ' : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0)
    (hindep' : IndepFun (fun ω j ↦ ζ j ω) (fun ω j ↦ ζ' j ω) P)
    (hident : IdentDistrib (fun ω j ↦ ζ' j ω) (fun ω j ↦ ζ j ω) P P)
    {M : ι → ι → Matrix d d ℝ} {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω)) P) :
    Integrable (fun ω ↦ G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) P := by
  have : IsProbabilityMeasure P := hζ_indep.isProbabilityMeasure
  have hid := identDistrib_decoupled_of_indep hindep' hident M hG.locallyLipschitz.continuous
  exact integrable_convex_offDiagQuadForm_of_decoupled hζ_indep hζ_int hζ_mean hG
    (hid.integrable_iff.mp hint)

/-- **Multivariate Convex Decoupling (Independent-Copy Form)**: on a single probability space
`(Ω, P)` with an independent identically distributed copy $\zeta'$ of $\zeta$,
$$\int G\!\left(\sum_{j} \sum_{k \neq j} \zeta_j(\omega)^\top M_{jk} \zeta_k(\omega)\right) dP
  \le \int G\!\left(4 \sum_{j} \sum_{k \neq j} \zeta_j(\omega)^\top M_{jk} \zeta'_k(\omega)\right)
    dP(\omega).$$ -/
theorem integral_convex_offDiagQuadForm_le_decoupled_of_indep {ζ ζ' : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0)
    (hindep' : IndepFun (fun ω j ↦ ζ j ω) (fun ω j ↦ ζ' j ω) P)
    (hident : IdentDistrib (fun ω j ↦ ζ' j ω) (fun ω j ↦ ζ j ω) P P)
    {M : ι → ι → Matrix d d ℝ} {G : ℝ → ℝ} (hG : ConvexOn ℝ Set.univ G)
    (hint : Integrable
      (fun ω ↦ G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω)) P) :
    ∫ ω, G (∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
      ∫ ω, G (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω) ∂P := by
  have : IsProbabilityMeasure P := hζ_indep.isProbabilityMeasure
  have hid := identDistrib_decoupled_of_indep hindep' hident M hG.locallyLipschitz.continuous
  rw [hid.integral_eq]
  exact integral_convex_offDiagQuadForm_le_decoupled hζ_indep hζ_int hζ_mean hG
    (hid.integrable_iff.mp hint)

/-- Exponential integrability of a coupled off-diagonal bilinear form from integrability of its
`4 * c`-scaled decoupled counterpart on `(Ω × Ω, P.prod P)`. -/
theorem integrable_exp_offDiagQuadForm_of_decoupled {ζ : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) {M : ι → ι → Matrix d d ℝ} {c : ℝ}
    (hint : Integrable (fun p : Ω × Ω ↦
      Real.exp (4 * c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P)) :
    Integrable (fun ω ↦
      Real.exp (c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω)) P := by
  refine integrable_convex_offDiagQuadForm_of_decoupled hζ_indep hζ_int hζ_mean
    (convexOn_exp_const_mul c) ?_
  exact hint.congr (Filter.Eventually.of_forall fun _ ↦ by ring_nf)

/-- Exponential moment decoupling for off-diagonal bilinear forms on `(Ω × Ω, P.prod P)`:
for any $c \in \mathbb{R}$,
$$\int \exp\!\left(c \sum_{j} \sum_{k \neq j} \zeta_j(\omega)^\top M_{jk} \zeta_k(\omega)\right)
    dP(\omega)
  \le \int \exp\!\left(4 c \sum_{j} \sum_{k \neq j} \zeta_j(p_1)^\top M_{jk} \zeta_k(p_2)\right)
    d(P \times P)(p).$$ -/
theorem integral_exp_offDiagQuadForm_le_decoupled {ζ : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0) {M : ι → ι → Matrix d d ℝ} {c : ℝ}
    (hint : Integrable (fun p : Ω × Ω ↦
      Real.exp (4 * c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2))
      (P.prod P)) :
    ∫ ω, Real.exp (c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
      ∫ p : Ω × Ω,
        Real.exp (4 * c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2)
          ∂(P.prod P) := by
  have hint' : Integrable (fun p : Ω × Ω ↦
      Real.exp (c * (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j p.1 ⬝ᵥ M j k *ᵥ ζ k p.2)))
      (P.prod P) :=
    hint.congr (Filter.Eventually.of_forall fun _ ↦ by ring_nf)
  have hle := integral_convex_offDiagQuadForm_le_decoupled hζ_indep hζ_int hζ_mean
    (convexOn_exp_const_mul c) hint'
  exact hle.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring_nf))

/-- Single-space exponential moment decoupling with an independent identically distributed copy
$\zeta'$. -/
theorem integral_exp_offDiagQuadForm_le_decoupled_of_indep {ζ ζ' : ι → Ω → d → ℝ}
    (hζ_indep : iIndepFun ζ P) (hζ_int : ∀ j, Integrable (ζ j) P)
    (hζ_mean : ∀ j, ∫ ω, ζ j ω ∂P = 0)
    (hindep' : IndepFun (fun ω j ↦ ζ j ω) (fun ω j ↦ ζ' j ω) P)
    (hident : IdentDistrib (fun ω j ↦ ζ' j ω) (fun ω j ↦ ζ j ω) P P)
    {M : ι → ι → Matrix d d ℝ} {c : ℝ}
    (hint : Integrable (fun ω ↦
      Real.exp (4 * c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω)) P) :
    ∫ ω, Real.exp (c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ k ω) ∂P ≤
      ∫ ω, Real.exp (4 * c * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω) ∂P := by
  have hint' : Integrable (fun ω ↦
      Real.exp (c * (4 * ∑ j : ι, ∑ k ∈ Finset.univ.erase j, ζ j ω ⬝ᵥ M j k *ᵥ ζ' k ω))) P :=
    hint.congr (Filter.Eventually.of_forall fun _ ↦ by ring_nf)
  have hle := integral_convex_offDiagQuadForm_le_decoupled_of_indep
    hζ_indep hζ_int hζ_mean hindep' hident (convexOn_exp_const_mul c) hint'
  exact hle.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring_nf))

end OffDiagTheorems

end MultivariateDecoupling

/-! ### 3. Exponential moments of positive-semidefinite Gaussian quadratic forms -/

section GaussianQuadraticForm

variable {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℝ}

private lemma eigenvalues_le_l2_opNorm (hS : S.PosSemidef) (j : m) :
    hS.isHermitian.eigenvalues j ≤ ‖S‖ := by
  let v : EuclideanSpace ℝ m := hS.isHermitian.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hS.isHermitian.eigenvectorBasis.orthonormal.1 j
  have hmul : (EuclideanSpace.equiv m ℝ).symm (S *ᵥ v) = hS.isHermitian.eigenvalues j • v := by
    ext i; simpa [v] using congrFun (hS.isHermitian.mulVec_eigenvectorBasis j) i
  have hle := S.l2_opNorm_mulVec v
  rw [hmul, norm_smul, hv_norm, mul_one, mul_one, Real.norm_of_nonneg (hS.eigenvalues_nonneg j)]
    at hle
  exact hle

private lemma trace_eq_sum_eigenvalues_real (hS : S.PosSemidef) :
    S.trace = ∑ j, hS.isHermitian.eigenvalues j := by
  simpa only [pow_one, RCLike.ofReal_real_eq_id, id_eq] using
    hS.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1

private lemma trace_mul_self_eq_sum_sq_eigenvalues_real (hS : S.PosSemidef) :
    (S * S).trace = ∑ j, hS.isHermitian.eigenvalues j ^ 2 := by
  simpa only [sq, RCLike.ofReal_real_eq_id, id_eq] using
    hS.isHermitian.trace_pow_eq_sum_eigenvalues_pow 2

/-- Exponential integrability of a positive-semidefinite quadratic form $\langle x, S x\rangle$
under `stdGaussian (EuclideanSpace ℝ m)` whenever $\|S\| < 1 / 2$. -/
theorem integrable_exp_quadForm_stdGaussian (hS : S.PosSemidef) (hS_norm : ‖S‖ < 1 / 2) :
    Integrable (fun x : EuclideanSpace ℝ m ↦ Real.exp (⟪x, S.toEuclideanLin x⟫_ℝ))
      (stdGaussian (EuclideanSpace ℝ m)) := by
  have ht : ∀ j, 2 * (1 : ℝ) * hS.isHermitian.eigenvalues j < 1 := fun j ↦ by
    linarith [eigenvalues_le_l2_opNorm hS j]
  have hmem := (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff
    hS.isHermitian 1).mpr ht
  simpa only [integrableExpSet, Set.mem_ofPred_eq, one_mul] using hmem

/-- Cumulant bound for a positive-semidefinite quadratic form under the standard multivariate
Gaussian measure: if $S \succeq 0$ and $\|S\| < 1 / 2$, then
$$\log \int \exp\langle x, S x\rangle\,d\gamma(x) \le
  \mathrm{Tr}(S) + \frac{\mathrm{Tr}(S^2)}{1 - 2\|S\|}.$$ -/
theorem log_integral_exp_quadForm_stdGaussian_le (hS : S.PosSemidef) (hS_norm : ‖S‖ < 1 / 2) :
    Real.log (∫ x : EuclideanSpace ℝ m, Real.exp (⟪x, S.toEuclideanLin x⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ m))) ≤
      S.trace + (S * S).trace / (1 - 2 * ‖S‖) := by
  let lam := hS.isHermitian.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := hS.eigenvalues_nonneg
  have hlam_le : ∀ j, lam j ≤ ‖S‖ := eigenvalues_le_l2_opNorm hS
  have ht : ∀ j, 2 * (1 : ℝ) * lam j < 1 := fun j ↦ by linarith [hlam_le j]
  have hden : 0 < 1 - 2 * ‖S‖ := by linarith
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hS.isHermitian ht
  have hmgf_eq : (∫ x : EuclideanSpace ℝ m, Real.exp (⟪x, S.toEuclideanLin x⟫_ℝ)
      ∂(stdGaussian (EuclideanSpace ℝ m))) =
      mgf (fun x : EuclideanSpace ℝ m ↦ ⟪x, S.toEuclideanLin x⟫_ℝ)
        (stdGaussian (EuclideanSpace ℝ m)) 1 := by
    simp [mgf]
  rw [hmgf_eq, hmgf, Real.log_prod fun j _ ↦
    (Real.rpow_pos_of_pos (by linarith [ht j]) _).ne']
  have hterm_log : ∀ j,
      Real.log ((1 - 2 * 1 * hS.isHermitian.eigenvalues j) ^ (-1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) * Real.log (1 - 2 * lam j) := fun j ↦ by
    change Real.log ((1 - 2 * 1 * lam j) ^ (-1 / 2 : ℝ)) = _
    rw [mul_one, Real.log_rpow (by linarith [ht j])]
    ring_nf
  simp_rw [hterm_log]
  calc ∑ j, -(1 / 2 : ℝ) * Real.log (1 - 2 * lam j)
      ≤ ∑ j, (lam j + lam j ^ 2 / (1 - 2 * ‖S‖)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hlog := Real.neg_log_one_sub_sub_le (x := 2 * lam j)
          (by linarith [hlam_nn j]) (by linarith [ht j])
        have hden_j : 0 < 1 - 2 * lam j := by linarith [ht j]
        have hrew : (2 * lam j) ^ 2 / (2 * (1 - 2 * lam j)) =
            2 * (lam j ^ 2 / (1 - 2 * lam j)) := by field_simp [hden_j.ne']
        have hdiv : lam j ^ 2 / (1 - 2 * lam j) ≤ lam j ^ 2 / (1 - 2 * ‖S‖) :=
          div_le_div_of_nonneg_left (sq_nonneg (lam j)) hden (by linarith [hlam_le j])
        linarith
    _ = ∑ j, lam j + (∑ j, lam j ^ 2) / (1 - 2 * ‖S‖) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div]
    _ = S.trace + (S * S).trace / (1 - 2 * ‖S‖) := by
        rw [trace_eq_sum_eigenvalues_real hS, trace_mul_self_eq_sum_sq_eigenvalues_real hS]

/-- Simplified cumulant bound for a positive-semidefinite Gaussian quadratic form: if $S \succeq 0$
and $\|S\| \le 1 / 4$, then
$$\log \int \exp\langle x, S x\rangle\,d\gamma(x) \le 2\,\mathrm{Tr}(S).$$ -/
theorem log_integral_exp_quadForm_stdGaussian_le_two_mul_trace (hS : S.PosSemidef)
    (hS_norm : ‖S‖ ≤ 1 / 4) :
    Real.log (∫ x : EuclideanSpace ℝ m, Real.exp (⟪x, S.toEuclideanLin x⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ m))) ≤
      2 * S.trace := by
  have hbase := log_integral_exp_quadForm_stdGaussian_le hS (by linarith)
  have htr_nn : 0 ≤ S.trace := by
    rw [trace_eq_sum_eigenvalues_real hS]
    exact Finset.sum_nonneg fun j _ ↦ hS.eigenvalues_nonneg j
  have htr2_le : (S * S).trace ≤ ‖S‖ * S.trace := by
    rw [trace_mul_self_eq_sum_sq_eigenvalues_real hS, trace_eq_sum_eigenvalues_real hS,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (eigenvalues_le_l2_opNorm hS j) (hS.eigenvalues_nonneg j)
  have hdiv : (S * S).trace / (1 - 2 * ‖S‖) ≤ S.trace := by
    calc (S * S).trace / (1 - 2 * ‖S‖)
        ≤ (‖S‖ * S.trace) / (1 / 2) :=
          div_le_div₀ (mul_nonneg (norm_nonneg S) htr_nn) htr2_le (by norm_num) (by linarith)
      _ = 2 * ‖S‖ * S.trace := by ring
      _ ≤ 2 * (1 / 4) * S.trace := mul_le_mul_of_nonneg_right (by linarith) htr_nn
      _ ≤ S.trace := by linarith
  linarith

/-- Moment-generating bound for a positive-semidefinite Gaussian quadratic form: if $S \succeq 0$
and $\|S\| \le 1 / 4$, then
$$\int \exp\langle x, S x\rangle\,d\gamma(x) \le \exp(2\,\mathrm{Tr}(S)).$$ -/
theorem integral_exp_quadForm_stdGaussian_le_exp_two_mul_trace (hS : S.PosSemidef)
    (hS_norm : ‖S‖ ≤ 1 / 4) :
    ∫ x : EuclideanSpace ℝ m, Real.exp (⟪x, S.toEuclideanLin x⟫_ℝ)
        ∂(stdGaussian (EuclideanSpace ℝ m)) ≤
      Real.exp (2 * S.trace) := by
  have hint := integrable_exp_quadForm_stdGaussian hS (by linarith)
  have hpos : 0 < ∫ x : EuclideanSpace ℝ m, Real.exp (⟪x, S.toEuclideanLin x⟫_ℝ)
      ∂(stdGaussian (EuclideanSpace ℝ m)) := by
    have hm : 0 < mgf (fun x : EuclideanSpace ℝ m ↦ ⟪x, S.toEuclideanLin x⟫_ℝ)
        (stdGaussian (EuclideanSpace ℝ m)) 1 :=
      mgf_pos (by simpa only [one_mul] using hint)
    simpa only [mgf, one_mul] using hm
  exact (Real.exp_log hpos).symm.trans_le
    (Real.exp_le_exp.mpr (log_integral_exp_quadForm_stdGaussian_le_two_mul_trace hS hS_norm))

end GaussianQuadraticForm

end Papers.arxiv_2402_10032
