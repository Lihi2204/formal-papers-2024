module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2407_21425.LaplaceExponent

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multivariate Lévy Martingales, Affine Generating Models, and Spherical Decompositions

Formalization of Section 2 (`\label{section Formulation of the problem}`) and the spherical
decomposition setup of Section 3 (`\label{sec Reducibility of equations with multivariate noise}`)
of `arXiv:2407.21425v1`:
1. Multivariate Lévy martingale measures `IsLevyMartingaleMeasure ν`
   (`\label{Levy measure for a martingale}`), compensated jump Laplace exponent
   `jumpLaplaceExponent ν z` (`\label{Jdef}`), and full Laplace exponent
   `levyMartingaleLaplaceExponent Q ν z` (`\label{LaplaceZ}`).
2. Pushforward jump measures `projectedJumpMeasure ν (G x)`, Markovian affine generating model
   conditions `IsAffineGeneratingModel` (`\label{linear drift}`–`\label{rozklad nu G(x)}`),
   Laplace exponent decomposition (`\label{rem o rownaniu dla Laplasuf}`,
   `\label{wqrunek z Laplacami}`), and the multivariate `α`-stable characterization
   (`\label{ex1}`, `\label{war na G alfa stabilny}`).
3. Spherical decomposition `HasSphericalDecomposition ν lam γ` (`\label{spherical 2}`), general
   `lintegral` and Bochner `integral` disintegration formulas, the infinite-variation direction
   set `infiniteVariationDirections` (`\label{warunek na miare radialna b}`), and deduction of
   `G(0) = 0` (`\label{G0 znowu zero}`) and `span(supp(λ)) = ℝ^d`
   (`\label{spherical part non-degenerated}`).

## Main declarations

* `Papers.«arxiv-2407.21425».IsLevyMartingaleMeasure`
* `Papers.«arxiv-2407.21425».jumpLaplaceExponent`
* `Papers.«arxiv-2407.21425».levyMartingaleLaplaceExponent`
* `Papers.«arxiv-2407.21425».projectedJumpMeasure`
* `Papers.«arxiv-2407.21425».IsAffineGeneratingModel`
* `Papers.«arxiv-2407.21425».jumpLaplaceExponent_smul_G_eq`
* `Papers.«arxiv-2407.21425».levyMartingaleLaplaceExponent_smul_G_eq`
* `Papers.«arxiv-2407.21425».alphaStable_affineGenerating_iff`
* `Papers.«arxiv-2407.21425».HasSphericalDecomposition`
* `Papers.«arxiv-2407.21425».infiniteVariationDirections`
* `Papers.«arxiv-2407.21425».G_zero_eq_zero_of_infiniteVariation`
* `Papers.«arxiv-2407.21425».span_support_eq_top_of_infiniteVariation`

## Source correspondence

* `arXiv:2407.21425v1`, Section 2.1 (`\label{Levy measure for a martingale}`, `\label{Jdef}`,
  `\label{LaplaceZ}`), Section 2.2 (`\label{linear drift}`–`\label{rozklad nu G(x)}`,
  `\label{rem o rownaniu dla Laplasuf}`, `\label{rem o charakterystykach dla alfa stab. 1 dim}`,
  `\label{ex1}`), and Section 3 (`\label{spherical 2}`–`\label{spherical part non-degenerated}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2407_21425

/-! ### Multivariate Lévy martingale measures and Laplace exponents -/

section LevyMartingale

/-- A Borel measure `ν` on `EuclideanSpace ℝ (Fin d)` is a **Lévy martingale measure** if it
assigns zero mass to `{0}` and integrates `min(‖y‖², ‖y‖)`
(`\label{Levy measure for a martingale}`). -/
def IsLevyMartingaleMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ν {0} = 0 ∧ Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ min (‖y‖ ^ 2) ‖y‖) ν

theorem isLevyMartingaleMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsLevyMartingaleMeasure ν ↔
      ν {0} = 0 ∧ Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ min (‖y‖ ^ 2) ‖y‖) ν := Iff.rfl

/-- The compensated jump Laplace exponent
`J_X(z) = ∫_{ℝ^d} (e^{-⟨z, y⟩} - 1 + ⟨z, y⟩) ν(dy)` (`\label{Jdef}`). -/
def jumpLaplaceExponent {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, laplaceJumpKernel ⟪z, y⟫ ∂ν

theorem jumpLaplaceExponent_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    jumpLaplaceExponent ν z = ∫ y, laplaceJumpKernel ⟪z, y⟫ ∂ν := rfl

@[simp]
theorem jumpLaplaceExponent_zero {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    jumpLaplaceExponent ν 0 = 0 := by
  simp [jumpLaplaceExponent]

/-- The full Laplace exponent
`J_Z(z) = (1/2) ⟨Q z, z⟩ + J_X(z)` of a Lévy martingale with covariance matrix `Q` and Lévy
measure `ν` (`\label{LaplaceZ}`). -/
def levyMartingaleLaplaceExponent {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, z i * Q i j * z j) + jumpLaplaceExponent ν z

theorem levyMartingaleLaplaceExponent_def {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)) :
    levyMartingaleLaplaceExponent Q ν z =
      (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, z i * Q i j * z j) + jumpLaplaceExponent ν z := rfl

/-- Integrability of `y ↦ laplaceJumpKernel ⟪z, y⟫` under `IsLevyMartingaleMeasure ν` whenever
`⟪z, y⟫ ≥ 0` `ν`-almost everywhere. -/
theorem integrable_laplaceJumpKernel_inner {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMartingaleMeasure ν)
    {z : EuclideanSpace ℝ (Fin d)} (hpos : ∀ᵐ y ∂ν, 0 ≤ ⟪z, y⟫) :
    Integrable (fun y ↦ laplaceJumpKernel ⟪z, y⟫) ν := by
  refine (hν.2.const_mul (max 1 (‖z‖ ^ 2))).mono' (by fun_prop) ?_
  filter_upwards [hpos] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (laplaceJumpKernel_nonneg _)]
  have hcs : ⟪z, y⟫ ≤ ‖z‖ * ‖y‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm z y)
  have h1 : laplaceJumpKernel ⟪z, y⟫ ≤ laplaceJumpKernel (‖z‖ * ‖y‖) :=
    monotoneOn_laplaceJumpKernel (Set.mem_Ici.mpr hy)
      (Set.mem_Ici.mpr (mul_nonneg (norm_nonneg z) (norm_nonneg y))) hcs
  have h2 : laplaceJumpKernel (‖z‖ * ‖y‖) ≤ max 1 (‖z‖ ^ 2) * laplaceJumpKernel ‖y‖ := by
    rcases (norm_nonneg z).eq_or_lt with hz0 | hz_pos
    · rw [← hz0, zero_mul, laplaceJumpKernel_zero]
      exact mul_nonneg (by positivity) (laplaceJumpKernel_nonneg _)
    · exact (laplaceJumpKernel_mul_bounds (norm_nonneg y) hz_pos).2
  refine (h1.trans h2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [min_comm]; exact laplaceJumpKernel_le_min_sq_self (norm_nonneg y)

/-- `jumpLaplaceExponent ν z ≥ 0` whenever `⟪z, y⟫ ≥ 0` `ν`-almost everywhere. -/
theorem jumpLaplaceExponent_nonneg {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)} : 0 ≤ jumpLaplaceExponent ν z :=
  integral_nonneg fun _ ↦ laplaceJumpKernel_nonneg _

end LevyMartingale

/-! ### Pushforward measures `ν_{G(x)}` and affine generating model conditions -/

section AffineGenerating

/-- The projected jump measure `ν_u(A) = ν {y ∈ ℝ^d : ⟨u, y⟩ ∈ A}` on `ℝ`. -/
def projectedJumpMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : Measure ℝ :=
  ν.map (fun y ↦ ⟪u, y⟫)

theorem projectedJumpMeasure_def {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure ν u = ν.map (fun y ↦ ⟪u, y⟫) := rfl

/-- Markovian characterization of a generating short-rate equation
`dR(t) = F(R(t)) dt + ⟨G(R(t-)), dZ(t)⟩` (`\label{linear drift}`–`\label{rozklad nu G(x)}`). -/
def IsAffineGeneratingModel {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (F : ℝ → ℝ)
    (G : ℝ → EuclideanSpace ℝ (Fin d)) (a b c : ℝ) (μ : Measure ℝ) : Prop :=
  (∀ x ≥ 0, F x = a * x + b) ∧
  IntegrableOn (fun v : ℝ ↦ v - 1) (Set.Ioi 1) (projectedJumpMeasure ν (G 0)) ∧
  (∫ v in Set.Ioi (1 : ℝ), (v - 1) ∂projectedJumpMeasure ν (G 0)) ≤ b ∧
  0 ≤ c ∧
  (∀ x ≥ 0, (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, G x i * Q i j * G x j) = c * x) ∧
  (∀ x ≥ 0, ν {y : EuclideanSpace ℝ (Fin d) | ⟪G x, y⟫ < 0} = 0) ∧
  IntegrableOn (fun v : ℝ ↦ v) (Set.Ioi 0) (projectedJumpMeasure ν (G 0)) ∧
  IsRadialLevyMeasure μ ∧
  (∀ x ≥ 0, (projectedJumpMeasure ν (G x)).restrict (Set.Ioi 0) =
    (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) +
      ENNReal.ofReal x • μ.restrict (Set.Ioi 0))

/-- For `x ≥ 0` in an affine generating model, `projectedJumpMeasure ν (G x)` has zero mass on
`(-∞, 0)` and is a radial Lévy measure on `(0, ∞)`. -/
theorem isRadialLevyMeasure_projectedJumpMeasure {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν) {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b c : ℝ} {μ : Measure ℝ} (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {x : ℝ} (hx : 0 ≤ x) :
    IsRadialLevyMeasure ((projectedJumpMeasure ν (G x)).restrict (Set.Ioi 0)) := by
  refine ⟨by rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi,
    Set.Ioc_eq_empty (lt_irrefl 0), measure_empty], ?_⟩
  have hmeas_inner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪G x, y⟫) := by fun_prop
  have hpos_ae : ∀ᵐ y ∂ν, 0 ≤ ⟪G x, y⟫ := by
    rw [ae_iff]; simpa [not_le] using hgen.2.2.2.2.2.1 x hx
  have hint_unres : Integrable (fun v : ℝ ↦ min (v ^ 2) v) (projectedJumpMeasure ν (G x)) := by
    have hcont : Continuous (fun v : ℝ ↦ min (v ^ 2) v) := by fun_prop
    rw [projectedJumpMeasure_def,
      integrable_map_measure hcont.aestronglyMeasurable hmeas_inner.aemeasurable]
    refine (hν.2.const_mul (max 1 (‖G x‖ ^ 2))).mono' (by fun_prop) ?_
    filter_upwards [hpos_ae] with y hy
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hy)]
    have hcs : ⟪G x, y⟫ ≤ ‖G x‖ * ‖y‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm (G x) y)
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 (‖G x‖ ^ 2))]
    refine min_le_min ?_ ?_
    · have hsq : ⟪G x, y⟫ ^ 2 ≤ ‖G x‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith
      exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (‖G x‖ ^ 2)) (sq_nonneg _))
    · have hnorm_le : ‖G x‖ ≤ max 1 (‖G x‖ ^ 2) := by
        nlinarith [le_max_left (1 : ℝ) (‖G x‖ ^ 2), le_max_right (1 : ℝ) (‖G x‖ ^ 2),
          norm_nonneg (G x)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg y))
  rw [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl]
  exact hint_unres.integrableOn

/-- **Remark 2.1 (Jump Laplace identity `\label{warrr1}`)**: under `IsAffineGeneratingModel`, for
all `x ≥ 0` and `b' ≥ 0`,
`J_X(b' G(x)) = J_{ν_{G(0)}}(b') + x J_μ(b')`. -/
theorem jumpLaplaceExponent_smul_G_eq {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν) {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b c : ℝ} {μ : Measure ℝ} (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {x b' : ℝ} (hx : 0 ≤ x) (hb' : 0 ≤ b') :
    jumpLaplaceExponent ν (b' • G x) =
      radialLaplaceExponent ((projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0)) b' +
        x * radialLaplaceExponent μ b' := by
  have hmeas_inner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪G x, y⟫) := by fun_prop
  have hpos_ae : ∀ᵐ y ∂ν, 0 ≤ ⟪G x, y⟫ := by
    rw [ae_iff]; simpa [not_le] using hgen.2.2.2.2.2.1 x hx
  have hrad_x := isRadialLevyMeasure_projectedJumpMeasure hν hgen hx
  have hmap_int : Integrable (fun v : ℝ ↦ laplaceJumpKernel (b' * v))
      (projectedJumpMeasure ν (G x)) := by
    rw [projectedJumpMeasure_def,
      integrable_map_measure (by fun_prop) hmeas_inner.aemeasurable]
    have h1 := integrable_laplaceJumpKernel_inner hν (z := b' • G x) ?_
    · refine h1.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]; rw [real_inner_smul_left]
    · filter_upwards [hpos_ae] with y hy
      rw [real_inner_smul_left]; exact mul_nonneg hb' hy
  have hnull_neg : projectedJumpMeasure ν (G x) (Set.Iio 0) = 0 := by
    rw [projectedJumpMeasure_def, Measure.map_apply hmeas_inner measurableSet_Iio]
    exact hgen.2.2.2.2.2.1 x hx
  have hjump_eq : jumpLaplaceExponent ν (b' • G x) =
      radialLaplaceExponent ((projectedJumpMeasure ν (G x)).restrict (Set.Ioi 0)) b' := by
    rw [jumpLaplaceExponent_def, radialLaplaceExponent_def,
      Measure.restrict_restrict_of_subset Subset.rfl]
    have hmap : ∫ v, laplaceJumpKernel (b' * v) ∂projectedJumpMeasure ν (G x) =
        ∫ y, laplaceJumpKernel ⟪b' • G x, y⟫ ∂ν := by
      rw [projectedJumpMeasure_def, integral_map hmeas_inner.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Function.comp_apply]; rw [real_inner_smul_left]
    have hadd := (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hmap_int).symm
    rw [← hmap, hadd]
    have hcompl_zero : ∫ v in (Set.Ioi (0 : ℝ))ᶜ, laplaceJumpKernel (b' * v)
        ∂projectedJumpMeasure ν (G x) = 0 := by
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) {(0 : ℝ)} :=
        Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : _ = 0) ↦ by linarith
      rw [Set.compl_Ioi, ← Set.Iio_union_right,
        setIntegral_union hdisj (measurableSet_singleton (0 : ℝ))
          hmap_int.integrableOn hmap_int.integrableOn,
        Measure.restrict_eq_zero.mpr hnull_neg, integral_zero_measure, zero_add,
        integral_singleton]
      simp
    rw [hcompl_zero, add_zero]
  rw [hjump_eq, hgen.2.2.2.2.2.2.2.2 x hx, radialLaplaceExponent_def]
  have hrad_0 := isRadialLevyMeasure_projectedJumpMeasure hν hgen le_rfl
  have hrad_μ := hgen.2.2.2.2.2.2.2.1
  have hint_0 := integrableOn_laplaceJumpKernel_Ioi hrad_0 hb'
  have hint_μ : IntegrableOn (fun v : ℝ ↦ laplaceJumpKernel (b' * v)) (Set.Ioi 0)
      (ENNReal.ofReal x • μ.restrict (Set.Ioi 0)) := by
    rw [IntegrableOn, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
    exact (integrableOn_laplaceJumpKernel_Ioi hrad_μ hb').smul_measure ENNReal.ofReal_ne_top
  rw [Measure.restrict_add, integral_add_measure hint_0 hint_μ, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal hx, smul_eq_mul,
    radialLaplaceExponent_def, radialLaplaceExponent_def]
  simp only [Measure.restrict_restrict_of_subset Subset.rfl]

/-- **Remark 2.1 (Full Lévy martingale Laplace identity `\label{wqrunek z Laplacami}`)**:
`J_Z(b' G(x)) = c x b'^2 + J_{ν_{G(0)}}(b') + x J_μ(b')`. -/
theorem levyMartingaleLaplaceExponent_smul_G_eq {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMartingaleMeasure ν) {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b c : ℝ} {μ : Measure ℝ} (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {x b' : ℝ} (hx : 0 ≤ x) (hb' : 0 ≤ b') :
    levyMartingaleLaplaceExponent Q ν (b' • G x) =
      c * x * b' ^ 2 +
        radialLaplaceExponent ((projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0)) b' +
        x * radialLaplaceExponent μ b' := by
  rw [levyMartingaleLaplaceExponent_def, jumpLaplaceExponent_smul_G_eq hν hgen hx hb']
  have hquad : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (b' • G x) i * Q i j * (b' • G x) j) =
      c * x * b' ^ 2 := by
    have hsum : (∑ i : Fin d, ∑ j : Fin d, (b' • G x) i * Q i j * (b' • G x) j) =
        b' ^ 2 * (∑ i : Fin d, ∑ j : Fin d, G x i * Q i j * G x j) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum]
    have hc := hgen.2.2.2.2.1 x hx
    calc (1 / 2 : ℝ) * (b' ^ 2 * ∑ i : Fin d, ∑ j : Fin d, G x i * Q i j * G x j)
        = b' ^ 2 * ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, G x i * Q i j * G x j) := by ring
      _ = b' ^ 2 * (c * x) := by rw [hc]
      _ = c * x * b' ^ 2 := by ring
  linarith

/-- **Example 2.3 (`\label{ex1}`, `\label{war na G alfa stabilny}`)**: when `Q = 0`, `G 0 = 0`,
`G(x) ∈ [0, ∞)^d`, and `Z` is a multivariate `α`-stable martingale (`α ∈ (1, 2)`) concentrated
on `[0, ∞)^d` with jump Laplace exponent `J_X(z) = c_α ∫_{𝕊^{d-1}} ⟨z, ξ⟩^α λ(dξ)`, the
equation generates an affine model with `α`-stable measure `μ` iff
`∫_{𝕊^{d-1}} ⟨G(x), ξ⟩^α λ(dξ) = (C / c_α) x` for some `C ≥ 0`. -/
theorem alphaStable_affineGenerating_iff {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMartingaleMeasure ν)
    (hν_nn : ∀ᵐ y ∂ν, ∀ i : Fin d, 0 ≤ y i)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hlam_nn : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      ∀ i : Fin d, 0 ≤ (ξ : EuclideanSpace ℝ (Fin d)) i)
    {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hG0 : G 0 = 0)
    (hG_nn : ∀ x ≥ 0, ∀ i : Fin d, 0 ≤ G x i)
    (hJ_stable : ∀ z : EuclideanSpace ℝ (Fin d),
      (∀ i : Fin d, 0 ≤ z i) →
      jumpLaplaceExponent ν z =
        (Real.Gamma (2 - α) / (α * (α - 1))) *
          ∫ ξ, ⟪z, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ α ∂lam)
    {a b : ℝ} (hb : 0 ≤ b) :
    (∃ C : ℝ, 0 ≤ C ∧ ∃ σ : ℝ, 0 ≤ σ ∧ IsAffineGeneratingModel (0 : Matrix (Fin d) (Fin d) ℝ) ν
      (fun x ↦ a * x + b) G a b 0
      (if σ = 0 then 0 else ProbabilityTheory.alphaStableLevyMeasure α σ)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 0,
      ∫ ξ, ⟪G x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ α ∂lam =
        (C / (Real.Gamma (2 - α) / (α * (α - 1)))) * x) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hΓ2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hcα_pos : 0 < Real.Gamma (2 - α) / (α * (α - 1)) := by
    have : 0 < α * (α - 1) := mul_pos hα0 (sub_pos.mpr hα1)
    positivity
  have hcos_neg : Real.cos (Real.pi * α / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hkappa_pos : 0 < -(Real.cos (Real.pi * α / 2))⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hcos_neg)
  have hsin_pos : 0 < Real.sin (Real.pi * α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hΓ1 : 0 < Real.Gamma (1 + α) := Real.Gamma_pos_of_pos (by linarith)
  let c₀ := Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hG0_Ioi : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 0) = 0 := by
    rw [hG0, projectedJumpMeasure_def]
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply (by fun_prop) (hA.inter measurableSet_Ioi)]
    have hemp : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪(0 : EuclideanSpace ℝ (Fin d)), y⟫) ⁻¹'
        (A ∩ Set.Ioi 0) = ∅ := by
      ext y; simp [inner_zero_left]
    rw [hemp, measure_empty]; simp
  constructor
  · rintro ⟨_, _, σ, hσ_nn, hgen⟩
    rcases hσ_nn.eq_or_lt with rfl | hσ_pos
    · refine ⟨0, le_rfl, fun x hx ↦ ?_⟩
      simp only [zero_div, zero_mul]
      have hJ1 := jumpLaplaceExponent_smul_G_eq hν hgen hx zero_le_one
      rw [one_smul, hG0_Ioi, radialLaplaceExponent_def, Measure.restrict_zero,
        integral_zero_measure] at hJ1
      simp only [↓reduceIte, radialLaplaceExponent_def, Measure.restrict_zero,
        integral_zero_measure, mul_zero, add_zero] at hJ1
      rw [hJ_stable (G x) (hG_nn x hx)] at hJ1
      exact (mul_eq_zero.mp hJ1).resolve_left hcα_pos.ne'
    · let κ := -(Real.cos (Real.pi * α / 2))⁻¹ * (σ * c₀)
      have hκ_pos : 0 < κ := mul_pos hkappa_pos (mul_pos hσ_pos hc₀_pos)
      refine ⟨κ, hκ_pos.le, fun x hx ↦ ?_⟩
      have hJ1 := jumpLaplaceExponent_smul_G_eq hν hgen hx zero_le_one
      rw [one_smul, hG0_Ioi, radialLaplaceExponent_def, Measure.restrict_zero,
        integral_zero_measure, zero_add] at hJ1
      simp only [hσ_pos.ne', ↓reduceIte] at hJ1
      have hsmul := ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure
        hα0 hα2 hσ_pos
      rw [hsmul, radialLaplaceExponent_def, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← radialLaplaceExponent_def,
        radialLaplaceExponent_stableLevyMeasure_one hα1 hα2 zero_le_one, Real.one_rpow,
        mul_one] at hJ1
      rw [hJ_stable (G x) (hG_nn x hx)] at hJ1
      have hκ_eq : σ * Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2)) *
          -(Real.cos (Real.pi * α / 2))⁻¹ = κ := by dsimp [κ, c₀]; ring
      rw [hκ_eq] at hJ1
      rw [div_mul_eq_mul_div, eq_div_iff hcα_pos.ne', mul_comm]
      linarith
  · rintro ⟨C, hC_nn, hG_int⟩
    let σ := C / (c₀ * -(Real.cos (Real.pi * α / 2))⁻¹)
    have hσ_nn : 0 ≤ σ := by positivity
    let μ := if σ = 0 then (0 : Measure ℝ) else ProbabilityTheory.alphaStableLevyMeasure α σ
    have hμ_rad : IsRadialLevyMeasure μ := by
      dsimp [μ]
      split_ifs with hσ0
      · exact ⟨by simp, by rw [IntegrableOn, Measure.restrict_zero]; exact integrable_zero_measure⟩
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
        rw [ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure hα0 hα2 hσ_pos]
        refine ⟨by simp [(isRadialLevyMeasure_stableLevyMeasure_one hα1 hα2).1], ?_⟩
        rw [IntegrableOn, Measure.restrict_smul]
        exact (isRadialLevyMeasure_stableLevyMeasure_one hα1 hα2).2.smul_measure
          ENNReal.ofReal_ne_top
    have hμ_exp : ∀ b' ≥ 0, radialLaplaceExponent μ b' = C * b' ^ α := by
      intro b' hb'
      dsimp [μ]
      split_ifs with hσ0
      · have hC0 : C = 0 := by
          have : C / (c₀ * -(Real.cos (Real.pi * α / 2))⁻¹) = 0 := hσ0
          exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
        simp [hC0, radialLaplaceExponent_def]
      · have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
        rw [ProbabilityTheory.alphaStableLevyMeasure_eq_smul_stableLevyMeasure hα0 hα2 hσ_pos,
          radialLaplaceExponent_def, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← radialLaplaceExponent_def,
          radialLaplaceExponent_stableLevyMeasure_one hα1 hα2 hb']
        have hC_eq : σ * c₀ * -(Real.cos (Real.pi * α / 2))⁻¹ = C := by
          dsimp [σ]
          rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hc₀_pos.ne' hkappa_pos.ne')]
        calc σ * Real.pi / (2 * Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2)) *
              (-(Real.cos (Real.pi * α / 2))⁻¹ * b' ^ α)
            = (σ * c₀ * -(Real.cos (Real.pi * α / 2))⁻¹) * b' ^ α := by dsimp [c₀]; ring
          _ = C * b' ^ α := by rw [hC_eq]
    have hG0_Ioi1 : (projectedJumpMeasure ν (G 0)).restrict (Set.Ioi 1) = 0 := by
      rw [← Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ioi zero_le_one), hG0_Ioi,
        Measure.restrict_zero]
    have hpos_jumps : ∀ x ≥ 0, ν {y : EuclideanSpace ℝ (Fin d) | ⟪G x, y⟫ < 0} = 0 := by
      intro x hx
      have hae : ∀ᵐ y ∂ν, 0 ≤ ⟪G x, y⟫ := by
        filter_upwards [hν_nn] with y hy
        rw [PiLp.inner_apply]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hG_nn x hx i)
      rw [ae_iff] at hae
      simpa [not_le] using hae
    refine ⟨C, hC_nn, σ, hσ_nn, fun _ _ ↦ rfl, ?_, ?_, le_rfl, fun _ _ ↦ by simp, hpos_jumps,
      ?_, hμ_rad, ?_⟩
    · rw [IntegrableOn, hG0_Ioi1]; exact integrable_zero_measure
    · rw [hG0_Ioi1, integral_zero_measure]; exact hb
    · rw [IntegrableOn, hG0_Ioi]; exact integrable_zero_measure
    · intro x hx
      rw [hG0_Ioi, zero_add]
      let ρ₁ := (projectedJumpMeasure ν (G x)).restrict (Set.Ioi 0)
      let ρ₂ := ENNReal.ofReal x • μ.restrict (Set.Ioi 0)
      have hmeas_inner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪G x, y⟫) := by fun_prop
      have hpos_ae : ∀ᵐ y ∂ν, 0 ≤ ⟪G x, y⟫ := by
        rw [ae_iff]; simpa [not_le] using hpos_jumps x hx
      have hρ₁_rad : IsRadialLevyMeasure ρ₁ := by
        refine ⟨by rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi,
          Set.Ioc_eq_empty (lt_irrefl 0), measure_empty], ?_⟩
        have hint_unres :
            Integrable (fun v : ℝ ↦ min (v ^ 2) v) (projectedJumpMeasure ν (G x)) := by
          have hcont : Continuous (fun v : ℝ ↦ min (v ^ 2) v) := by fun_prop
          rw [projectedJumpMeasure_def,
            integrable_map_measure hcont.aestronglyMeasurable hmeas_inner.aemeasurable]
          refine (hν.2.const_mul (max 1 (‖G x‖ ^ 2))).mono' (by fun_prop) ?_
          filter_upwards [hpos_ae] with y hy
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) hy)]
          have hcs : ⟪G x, y⟫ ≤ ‖G x‖ * ‖y‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm (G x) y)
          rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ max 1 (‖G x‖ ^ 2))]
          refine min_le_min ?_ ?_
          · have hsq : ⟪G x, y⟫ ^ 2 ≤ ‖G x‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith
            exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (‖G x‖ ^ 2)) (sq_nonneg _))
          · have hnorm_le : ‖G x‖ ≤ max 1 (‖G x‖ ^ 2) := by
              nlinarith [le_max_left (1 : ℝ) (‖G x‖ ^ 2), le_max_right (1 : ℝ) (‖G x‖ ^ 2),
                norm_nonneg (G x)]
            exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg y))
        dsimp [ρ₁]
        rw [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl]
        exact hint_unres.integrableOn
      have hρ₂_rad : IsRadialLevyMeasure ρ₂ := by
        refine ⟨?_, ?_⟩
        · dsimp [ρ₂]
          rw [smul_apply, Measure.restrict_apply measurableSet_Iic,
            Set.Iic_inter_Ioi, Set.Ioc_eq_empty (lt_irrefl 0), measure_empty, smul_zero]
        · dsimp [ρ₂]
          rw [IntegrableOn, Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
          exact hμ_rad.2.smul_measure ENNReal.ofReal_ne_top
      refine eq_of_radialLaplaceExponent_eq hρ₁_rad hρ₂_rad fun b' hb' ↦ ?_
      have hnull_neg : projectedJumpMeasure ν (G x) (Set.Iio 0) = 0 := by
        rw [projectedJumpMeasure_def, Measure.map_apply hmeas_inner measurableSet_Iio]
        exact hpos_jumps x hx
      have hmap_int : Integrable (fun v : ℝ ↦ laplaceJumpKernel (b' * v))
          (projectedJumpMeasure ν (G x)) := by
        rw [projectedJumpMeasure_def,
          integrable_map_measure (by fun_prop) hmeas_inner.aemeasurable]
        have h1 := integrable_laplaceJumpKernel_inner hν (z := b' • G x) ?_
        · refine h1.congr (Eventually.of_forall fun y ↦ ?_)
          dsimp only [Function.comp_apply]; rw [real_inner_smul_left]
        · filter_upwards [hpos_ae] with y hy
          rw [real_inner_smul_left]; exact mul_nonneg hb' hy
      have hρ₁_exp : radialLaplaceExponent ρ₁ b' = jumpLaplaceExponent ν (b' • G x) := by
        dsimp [ρ₁]
        rw [radialLaplaceExponent_def, Measure.restrict_restrict_of_subset Subset.rfl,
          jumpLaplaceExponent_def]
        have hmap : ∫ v, laplaceJumpKernel (b' * v) ∂projectedJumpMeasure ν (G x) =
            ∫ y, laplaceJumpKernel ⟪b' • G x, y⟫ ∂ν := by
          rw [projectedJumpMeasure_def, integral_map hmeas_inner.aemeasurable (by fun_prop)]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only [Function.comp_apply]; rw [real_inner_smul_left]
        have hadd := (integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hmap_int).symm
        rw [← hmap, hadd]
        have hcompl_zero : ∫ v in (Set.Ioi (0 : ℝ))ᶜ, laplaceJumpKernel (b' * v)
            ∂projectedJumpMeasure ν (G x) = 0 := by
          have hdisj : Disjoint (Set.Iio (0 : ℝ)) {(0 : ℝ)} :=
            Set.disjoint_left.mpr fun _ (h1 : _ < 0) (h2 : _ = 0) ↦ by linarith
          rw [Set.compl_Ioi, ← Set.Iio_union_right,
            setIntegral_union hdisj (measurableSet_singleton (0 : ℝ))
              hmap_int.integrableOn hmap_int.integrableOn,
            Measure.restrict_eq_zero.mpr hnull_neg, integral_zero_measure, zero_add,
            integral_singleton]
          simp
        rw [hcompl_zero, add_zero]
      have hρ₂_exp : radialLaplaceExponent ρ₂ b' = x * (C * b' ^ α) := by
        dsimp [ρ₂]
        rw [radialLaplaceExponent_def, Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal hx, smul_eq_mul, Measure.restrict_restrict_of_subset Subset.rfl,
          ← radialLaplaceExponent_def, hμ_exp b' hb']
      rw [hρ₁_exp, hρ₂_exp, hJ_stable (b' • G x) (fun i ↦ mul_nonneg hb' (hG_nn x hx i))]
      have hint_sc : ∫ ξ, ⟪b' • G x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ α ∂lam =
          b' ^ α * ∫ ξ, ⟪G x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ α ∂lam := by
        rw [← integral_const_mul (b' ^ α)]
        refine integral_congr_ae ?_
        filter_upwards [hlam_nn] with ξ hξ_nn
        have hinner_nn : 0 ≤ ⟪G x, (ξ : EuclideanSpace ℝ (Fin d))⟫ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hξ_nn i) (hG_nn x hx i)
        rw [real_inner_smul_left, Real.mul_rpow hb' hinner_nn]
      rw [hint_sc, hG_int x hx]
      have hcancel : (Real.Gamma (2 - α) / (α * (α - 1))) *
          (b' ^ α * (C / (Real.Gamma (2 - α) / (α * (α - 1))) * x)) = x * (C * b' ^ α) := by
        field_simp [hcα_pos.ne']
      exact hcancel

end AffineGenerating

/-! ### Spherical decomposition and infinite-variation directions -/

section SphericalDecomposition

/-- Spherical decomposition `\label{spherical 2}` with radial non-degeneracy
`\label{non-degeneracy radial measures}` of a Lévy measure `ν` on `ℝ^d` into a finite spherical
measure `λ` on `𝕊^{d-1}` and radial measures `{γ_ξ : ξ ∈ 𝕊^{d-1}}` concentrated on `(0, ∞)`
satisfying `ξ ∈ supp(λ) ⟹ γ_ξ((0, ∞)) ≠ 0`. -/
def HasSphericalDecomposition {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ) : Prop :=
  IsFiniteMeasure lam ∧
  (∀ ξ, γ ξ (Set.Iic 0) = 0) ∧
  (∀ ξ ∈ lam.support, γ ξ (Set.Ioi 0) ≠ 0) ∧
  (∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
    Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ)) ∧
  (∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
    ∫⁻ y, f y ∂ν =
      ∫⁻ ξ, ∫⁻ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) ∂lam)

/-- Finiteness of the spherical measure `λ` under `HasSphericalDecomposition`. -/
theorem HasSphericalDecomposition.isFiniteMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ) : IsFiniteMeasure lam := hsph.1

/-- Concentration of every radial measure `γ_ξ` on `(0, ∞)` under `HasSphericalDecomposition`. -/
theorem HasSphericalDecomposition.radial_Iic_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : γ ξ (Set.Iic 0) = 0 := hsph.2.1 ξ

/-- Radial non-degeneracy `\label{non-degeneracy radial measures}`: `γ_ξ((0, ∞)) ≠ 0` for every
`ξ ∈ supp(λ)`. -/
theorem HasSphericalDecomposition.radial_Ioi_ne_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hξ : ξ ∈ lam.support) :
    γ ξ (Set.Ioi 0) ≠ 0 := hsph.2.2.1 ξ hξ

/-- Measurability of ray integrals under `HasSphericalDecomposition`. -/
theorem HasSphericalDecomposition.measurable_lintegral {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) :=
  hsph.2.2.2.1 f hf

/-- Lower Lebesgue spherical disintegration identity `\label{spherical 2}`. -/
theorem HasSphericalDecomposition.lintegral_eq {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂ν =
      ∫⁻ ξ, ∫⁻ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) ∂lam :=
  hsph.2.2.2.2 f hf

/-- Set-level disintegration formula `\label{spherical 2}`:
`ν(A) = ∫_{𝕊^{d-1}} ∫_0^∞ 1_A(r ξ) γ_ξ(dr) λ(dξ)` for every measurable `A ⊆ ℝ^d`. -/
theorem HasSphericalDecomposition.measure_apply {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    ν A = ∫⁻ ξ, ∫⁻ r in Set.Ioi (0 : ℝ),
      A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) ∂lam := by
  have h := hsph.lintegral_eq (A.indicator 1) (measurable_const.indicator hA)
  simpa [lintegral_indicator_one hA] using h

/-- If `ν {y | ⟨v, y⟩ < 0} = 0` under a spherical decomposition `(λ, γ)`, then for `λ`-almost
every `ξ ∈ 𝕊^{d-1}`, either `⟨v, ξ⟩ ≥ 0` or `γ_ξ(0, ∞) = 0`. -/
theorem HasSphericalDecomposition.ae_nonneg_inner_or_radial_zero {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ν {y : EuclideanSpace ℝ (Fin d) | ⟪v, y⟫ < 0} = 0) :
    ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      0 ≤ ⟪v, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∨ γ ξ (Set.Ioi 0) = 0 := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {y | ⟪v, y⟫ < 0}
  have hA_meas : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have h0 : ν A = 0 := hv
  rw [hsph.measure_apply hA_meas] at h0
  have hmeas_ind : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) :=
    hsph.measurable_lintegral _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA_meas)
  filter_upwards [(lintegral_eq_zero_iff hmeas_ind).mp h0] with
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hξ0
  by_cases hge : 0 ≤ ⟪v, (ξ : EuclideanSpace ℝ (Fin d))⟫
  · exact Or.inl hge
  · push Not at hge
    right
    have hle : γ ξ (Set.Ioi 0) ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) := by
      calc γ ξ (Set.Ioi 0) = ∫⁻ _ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) ∂(γ ξ) := by simp
        _ ≤ _ := setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ by
          rw [Set.indicator_of_mem, Pi.one_apply]
          change ⟪v, r • (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0
          rw [inner_smul_right]; exact mul_neg_of_pos_of_neg hr hge
    rw [hξ0] at hle
    exact le_antisymm hle bot_le

/-- **Equation `\label{levy measure condition martingale spherical}`**: if `ν` is a Lévy
martingale measure admitting a spherical decomposition `(λ, γ)`, then `γ_ξ` is a radial Lévy
martingale measure (`∫_0^∞ (r² ∧ r) γ_ξ(dr) < ∞`) for `λ`-almost every `ξ ∈ 𝕊^{d-1}`. -/
theorem HasSphericalDecomposition.ae_isRadialLevyMeasure {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMartingaleMeasure ν)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ) :
    ∀ᵐ ξ ∂lam, IsRadialLevyMeasure (γ ξ) := by
  have hfin_ν : ∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) ‖y‖) ∂ν < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
      le_min (sq_nonneg _) (norm_nonneg y))).mp hν.2.hasFiniteIntegral
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (min (‖y‖ ^ 2) ‖y‖)) := by fun_prop
  rw [hsph.lintegral_eq _ hmeas] at hfin_ν
  have hae_lt := ae_lt_top (hsph.measurable_lintegral _ hmeas) hfin_ν.ne
  filter_upwards [hae_lt] with ξ hξ_lt
  refine ⟨hsph.radial_Iic_zero ξ, ?_⟩
  have hnorm_eq :
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (min (r ^ 2) r) ∂(γ ξ) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (min (‖r • (ξ : EuclideanSpace ℝ (Fin d))‖ ^ 2)
          ‖r • (ξ : EuclideanSpace ℝ (Fin d))‖) ∂(γ ξ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
  rw [← hnorm_eq] at hξ_lt
  refine ⟨(by fun_prop : Continuous fun r : ℝ ↦ min (r ^ 2) r).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
    fun r (hr : 0 < r) ↦ le_min (sq_nonneg r) hr.le)).mpr hξ_lt

/-- The set `Γ_λ` of directions `ξ ∈ supp(λ)` along which the jump component has infinite
variation near the origin (`\label{warunek na miare radialna b}`):
`Γ_λ = {ξ ∈ supp(λ) : ∫_{(0, 1]} r γ_ξ(dr) = ∞}`. -/
def infiniteVariationDirections {d : ℕ}
    (lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {ξ ∈ lam.support | ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) = ⊤}

theorem infiniteVariationDirections_def {d : ℕ}
    (lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ) :
    infiniteVariationDirections lam γ =
      {ξ ∈ lam.support | ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) = ⊤} := rfl

@[simp, grind =]
theorem mem_infiniteVariationDirections {d : ℕ}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} :
    ξ ∈ infiniteVariationDirections lam γ ↔
      ξ ∈ lam.support ∧ ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) = ⊤ := Iff.rfl

/-- **Equation `\label{G0 znowu zero}`**: if the infinite-variation direction set `Γ_λ` spans `ℝ^d`
and every point of `Γ_λ` lies in the support of `λ|_{Γ_λ}`, then `G(0) = 0`. -/
theorem G_zero_eq_zero_of_infiniteVariation {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {a b c : ℝ} {μ : Measure ℝ}
    (hgen : IsAffineGeneratingModel Q ν F G a b c μ)
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hsph : HasSphericalDecomposition ν lam γ)
    (hsupp_sub : infiniteVariationDirections lam γ ⊆
      (lam.restrict (infiniteVariationDirections lam γ)).support)
    (hspan : Submodule.span ℝ
      ((↑) '' infiniteVariationDirections lam γ : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    G 0 = 0 := by
  by_contra hG0
  have hex_dir : ∃ ξ₀ ∈ infiniteVariationDirections lam γ,
      ⟪G 0, (ξ₀ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0 := by
    by_contra hall
    push Not at hall
    let orth : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      { carrier := {y : EuclideanSpace ℝ (Fin d) | ⟪G 0, y⟫ = 0}
        zero_mem' := inner_zero_right _
        add_mem' := fun {u v} (hu : ⟪G 0, u⟫ = 0) (hv : ⟪G 0, v⟫ = 0) ↦ by
          change ⟪G 0, u + v⟫ = 0; rw [inner_add_right, hu, hv, add_zero]
        smul_mem' := fun r {u} (hu : ⟪G 0, u⟫ = 0) ↦ by
          change ⟪G 0, r • u⟫ = 0; rw [inner_smul_right, hu, mul_zero] }
    have hsub : Submodule.span ℝ
        ((↑) '' infiniteVariationDirections lam γ : Set (EuclideanSpace ℝ (Fin d))) ≤ orth := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hall ξ hξ
    rw [hspan, top_le_iff] at hsub
    have hmem : G 0 ∈ orth := by rw [hsub]; trivial
    exact hG0 (inner_self_eq_zero.mp hmem)
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ := hex_dir
  have hA_meas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ⟪G 0, y⟫ < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hae_nonneg_or_zero :
      ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
        0 ≤ ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ ∨ γ ξ (Set.Ioi 0) = 0 := by
    have hν_neg : ν {y : EuclideanSpace ℝ (Fin d) | ⟪G 0, y⟫ < 0} = 0 :=
      hgen.2.2.2.2.2.1 0 le_rfl
    rw [hsph.measure_apply hA_meas] at hν_neg
    have hmeas_ind : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ({y : EuclideanSpace ℝ (Fin d) | ⟪G 0, y⟫ < 0}).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) :=
      hsph.measurable_lintegral _ (measurable_const.indicator hA_meas)
    have hae0 := (lintegral_eq_zero_iff hmeas_ind).mp hν_neg
    filter_upwards [hae0] with (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hξ0
    by_cases hge : 0 ≤ ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫
    · exact Or.inl hge
    · push Not at hge
      right
      have hsub_ind : ∀ r ∈ Set.Ioi (0 : ℝ),
          (1 : ℝ≥0∞) ≤ ({y : EuclideanSpace ℝ (Fin d) | ⟪G 0, y⟫ < 0}).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (r • (ξ : EuclideanSpace ℝ (Fin d))) := by
        intro r (hr : 0 < r)
        rw [Set.indicator_of_mem, Pi.one_apply]
        change ⟪G 0, r • (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0
        rw [inner_smul_right]
        exact mul_neg_of_pos_of_neg hr hge
      have hle : γ ξ (Set.Ioi 0) ≤ ∫⁻ r in Set.Ioi (0 : ℝ),
          ({y : EuclideanSpace ℝ (Fin d) | ⟪G 0, y⟫ < 0}).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
            (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) := by
        calc γ ξ (Set.Ioi 0) = ∫⁻ _ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) ∂(γ ξ) := by simp
          _ ≤ _ := setLIntegral_mono' measurableSet_Ioi hsub_ind
      rw [hξ0] at hle
      exact le_antisymm hle (by simp)
  let U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ | ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne.preimage (continuous_const.inner continuous_subtype_val)
  have hU_pos : (lam.restrict (infiniteVariationDirections lam γ)) U ≠ 0 := by
    intro hU0
    exact (MeasureTheory.Measure.mem_support_iff.mp (hsupp_sub hξ₀_mem))
      (Filter.eventually_smallSets.mpr
        ⟨U, hU_open.mem_nhds hξ₀_ne, fun u hu ↦
          not_lt_of_ge (le_of_eq (measure_mono_null hu hU0))⟩)
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {ξ ∈ infiniteVariationDirections lam γ | 0 < ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫}
  have hS_meas : MeasurableSet S := by
    have hΓ_meas : MeasurableSet (infiniteVariationDirections lam γ) := by
      change MeasurableSet
        (lam.support ∩ {ξ | ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) = ⊤})
      refine (Measure.isClosed_support.measurableSet).inter ?_
      have hfun_meas : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ∫⁻ r in Set.Ioi (0 : ℝ),
            (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ENNReal.ofReal r) r ∂(γ ξ) := by
        let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          fun y ↦ (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ENNReal.ofReal r) ‖y‖
        have hg_meas : Measurable g :=
          (ENNReal.measurable_ofReal.indicator measurableSet_Ioc).comp measurable_norm
        have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ∫⁻ r in Set.Ioi (0 : ℝ),
              (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ENNReal.ofReal r) r ∂(γ ξ)) =
            fun ξ ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
              g (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) := by
          ext ξ
          refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
          dsimp [g]
          rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp ξ.2, mul_one]
        rw [heq]; exact hsph.measurable_lintegral g hg_meas
      have heq2 : {ξ | ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) = ⊤} =
          {ξ | (∫⁻ r in Set.Ioi (0 : ℝ),
            (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ENNReal.ofReal r) r ∂(γ ξ)) = ⊤} := by
        ext ξ
        have hset : (∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ)) =
            (∫⁻ r in Set.Ioi (0 : ℝ),
              (Set.Ioc (0 : ℝ) 1).indicator (fun r : ℝ ↦ ENNReal.ofReal r) r ∂(γ ξ)) := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
          congr 1; ext r
          by_cases hr1 : r ∈ Set.Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hr1, Set.indicator_of_mem (Set.Ioc_subset_Ioi_self hr1),
              Set.indicator_of_mem hr1]
          · rw [Set.indicator_of_notMem hr1]
            by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
            · rw [Set.indicator_of_mem hr0, Set.indicator_of_notMem hr1]
            · rw [Set.indicator_of_notMem hr0]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hset]
      rw [heq2]; exact measurableSet_eq_fun hfun_meas measurable_const
    change MeasurableSet
      (infiniteVariationDirections lam γ ∩ {ξ | 0 < ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫})
    exact hΓ_meas.inter
      (measurableSet_lt measurable_const (continuous_const.inner continuous_subtype_val).measurable)
  have hS_pos : lam S ≠ 0 := by
    intro hS0
    apply hU_pos
    rw [Measure.restrict_apply hU_open.measurableSet]
    refine measure_mono_null ?_ (measure_union_null hS0 hae_nonneg_or_zero)
    rintro ξ ⟨hξ_ne, hξ_Γ⟩
    by_cases hpos : 0 < ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫
    · exact Or.inl ⟨hξ_Γ, hpos⟩
    · right
      push Not at hpos
      have hlt : ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ < 0 := lt_of_le_of_ne hpos hξ_ne
      intro hor
      rcases hor with hge | hγ0
      · exact not_le_of_gt hlt hge
      · have htop := hξ_Γ.2
        have hle : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) ≤
            ∫⁻ _ in Set.Ioi (0 : ℝ), (1 : ℝ≥0∞) ∂(γ ξ) := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_mono fun r ↦ ?_
          by_cases hr : r ∈ Set.Ioc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (Set.Ioc_subset_Ioi_self hr)]
            exact ENNReal.ofReal_le_one.mpr hr.2
          · rw [Set.indicator_of_notMem hr]; exact bot_le
        rw [setLIntegral_const, hγ0, mul_zero, htop] at hle
        exact absurd hle (by simp)
  let posG : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ ({y : EuclideanSpace ℝ (Fin d) | 0 < ⟪G 0, y⟫}).indicator
      (fun y ↦ ENNReal.ofReal ⟪G 0, y⟫) y
  have hposG_meas : Measurable posG :=
    (ENNReal.measurable_ofReal.comp (continuous_const.inner continuous_id).measurable).indicator
      (measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable)
  have hlint_top : ∫⁻ y, posG y ∂ν = ⊤ := by
    rw [hsph.lintegral_eq posG hposG_meas, ← top_le_iff]
    have hmono : ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂lam ≤
        ∫⁻ ξ, ∫⁻ r in Set.Ioi (0 : ℝ), posG (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) ∂lam := by
      calc ∫⁻ _ in S, (⊤ : ℝ≥0∞) ∂lam
          ≤ ∫⁻ ξ in S, ∫⁻ r in Set.Ioi (0 : ℝ),
              posG (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) ∂lam := by
            refine setLIntegral_mono' hS_meas fun ξ hξ ↦ ?_
            have hc : 0 < ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ := hξ.2
            have hle_Ioc : ∫⁻ r in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal (⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ * r) ∂(γ ξ) ≤
                ∫⁻ r in Set.Ioi (0 : ℝ),
                  posG (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂(γ ξ) := by
              rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
              refine lintegral_mono fun r ↦ ?_
              by_cases hr : r ∈ Set.Ioc (0 : ℝ) 1
              · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (Set.Ioc_subset_Ioi_self hr)]
                dsimp [posG]
                rw [Set.indicator_of_mem, inner_smul_right, mul_comm]
                change 0 < ⟪G 0, r • (ξ : EuclideanSpace ℝ (Fin d))⟫
                rw [inner_smul_right]; exact mul_pos hr.1 hc
              · rw [Set.indicator_of_notMem hr]; exact bot_le
            have hpull : ∫⁻ r in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal (⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ * r) ∂(γ ξ) =
                ENNReal.ofReal ⟪G 0, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
                  ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂(γ ξ) := by
              simp_rw [ENNReal.ofReal_mul hc.le]
              exact lintegral_const_mul _ ENNReal.measurable_ofReal
            rw [hpull, hξ.1.2, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hle_Ioc
            exact hle_Ioc
        _ ≤ _ := setLIntegral_le_lintegral S _
    rwa [setLIntegral_const, ENNReal.top_mul hS_pos] at hmono
  have hfin_int : ∫⁻ y, posG y ∂ν < ⊤ := by
    have hmeas_inner : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪G 0, y⟫) := by fun_prop
    have hint1 : IntegrableOn id (Set.Ioi 0) (projectedJumpMeasure ν (G 0)) :=
      hgen.2.2.2.2.2.2.1
    rw [projectedJumpMeasure_def, IntegrableOn,
      Measure.restrict_map hmeas_inner measurableSet_Ioi,
      integrable_map_measure continuous_id.aestronglyMeasurable hmeas_inner.aemeasurable] at hint1
    have hfin1 := (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem
      (measurableSet_lt measurable_const hmeas_inner) fun y (hy : 0 < ⟪G 0, y⟫) ↦ hy.le)).mp
      hint1.hasFiniteIntegral
    rw [← lintegral_indicator (measurableSet_lt measurable_const hmeas_inner)] at hfin1
    exact hfin1
  exact absurd hlint_top hfin_int.ne

/-- **Equation `\label{spherical part non-degenerated}`**: if `span(Γ_λ) = ℝ^d`, then
`span(supp(λ)) = ℝ^d`. -/
theorem span_support_eq_top_of_infiniteVariation {d : ℕ}
    {lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Measure ℝ}
    (hspan : Submodule.span ℝ
      ((↑) '' infiniteVariationDirections lam γ : Set (EuclideanSpace ℝ (Fin d))) = ⊤) :
    Submodule.span ℝ ((↑) '' lam.support : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← hspan]
  exact Submodule.span_mono (Set.image_mono fun _ hξ ↦ hξ.1)

end SphericalDecomposition

end Papers.arxiv_2407_21425
