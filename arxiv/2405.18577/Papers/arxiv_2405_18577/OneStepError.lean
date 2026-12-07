module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanqi Hu, Qi Qi, Zhaosong Lu, Tianbao
   Yang, "Single-Loop Stochastic Algorithms for Difference of Max-Structured Weakly Convex
   Functions", arXiv:2405.18577, https://arxiv.org/abs/2405.18577. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18577.SionSaddle

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Deterministic One-Step Conditional Error Bounds for Single-Loop SMAG

One-step conditional second-moment contraction bounds for the primal proximal estimator `x_ϕ`
and dual estimator `y` over all step-size regimes `q = η₁ * μ_ϕ > 0` (`q ≤ 1/2`, `1/2 < q ≤ 1`,
and `1 < q`), together with reusable second-moment shift helpers.

## Main declarations

- `oneStep_branch_error_bound`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Proof of Lemma 2 (`\label{lem:2}`, `SLDC_arxiv_v3.tex` L878--964):
  `oneStep_branch_error_bound`.

## Formalization Notes

None in this module; all `q = η₁ * μ_ϕ > 0` regimes are verified unconditionally via the dual
diameter bound `norm_sub_argmax_le_div_of_strongConcaveOn` when `1 < q`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Deterministic One-Step Conditional Recursion -/

section OneStepBranchError

private lemma young_sq_add_le {E : Type*} [NormedAddCommGroup E] (a b : E) {α : ℝ}
    (hα : 0 < α) :
    ‖a + b‖ ^ 2 ≤ (1 + α) * ‖a‖ ^ 2 + (1 + α⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  have hsq : 0 ≤ α * (‖a‖ - α⁻¹ * ‖b‖) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  have hexp : α * (‖a‖ - α⁻¹ * ‖b‖) ^ 2 = α * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + α⁻¹ * ‖b‖ ^ 2 := by
    field_simp [hα.ne']
    ring
  nlinarith

private lemma integral_sub_const_sq_step {Ξ E : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {u : Ξ → E} {w : E} {η : ℝ} (hu_meas : AEMeasurable u ν)
    (hu_int : Integrable u ν) (hu_sq : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) ν) :
    Integrable (fun ξ ↦ ‖w - η • u ξ‖ ^ 2) ν ∧
      ∫ ξ, ‖w - η • u ξ‖ ^ 2 ∂ν =
        ‖w‖ ^ 2 + 2 * η * ⟪∫ ξ, u ξ ∂ν, -w⟫ + η ^ 2 * ∫ ξ, ‖u ξ‖ ^ 2 ∂ν := by
  have hint_const : Integrable (fun _ : Ξ ↦ ‖w‖ ^ 2) ν := integrable_const _
  have hint_inn : Integrable (fun ξ ↦ ⟪u ξ, w⟫) ν := by
    have hbd : ∀ ξ, ‖⟪u ξ, w⟫‖ ≤ ‖w‖ * ‖u ξ‖ := fun ξ ↦ by
      rw [Real.norm_eq_abs, mul_comm]
      exact abs_real_inner_le_norm (u ξ) w
    refine (hu_int.norm.const_mul ‖w‖).mono' ?_ (Eventually.of_forall hbd)
    exact ((continuous_id.inner continuous_const).measurable.comp_aemeasurable
      hu_meas).aestronglyMeasurable
  have hint_mid : Integrable (fun ξ ↦ 2 * η * ⟪u ξ, w⟫) ν := hint_inn.const_mul _
  have hint_last : Integrable (fun ξ ↦ η ^ 2 * ‖u ξ‖ ^ 2) ν := hu_sq.const_mul _
  have hpt : ∀ ξ, ‖w - η • u ξ‖ ^ 2 = ‖w‖ ^ 2 - 2 * η * ⟪u ξ, w⟫ + η ^ 2 * ‖u ξ‖ ^ 2 := by
    intro ξ
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hsub_int : Integrable (fun ξ ↦ ‖w‖ ^ 2 - 2 * η * ⟪u ξ, w⟫) ν := hint_const.sub hint_mid
  have hint : Integrable (fun ξ ↦ ‖w - η • u ξ‖ ^ 2) ν :=
    (hsub_int.add hint_last).congr (Eventually.of_forall fun ξ ↦ (hpt ξ).symm)
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add hsub_int hint_last, integral_sub hint_const hint_mid,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul]
  have h_comm : (fun a ↦ ⟪u a, w⟫) = fun a ↦ ⟪w, u a⟫ := funext fun a ↦ real_inner_comm _ _
  have hswap : ⟪w, ∫ x, u x ∂ν⟫ = ⟪∫ x, u x ∂ν, w⟫ := real_inner_comm _ _
  rw [h_comm, integral_inner hu_int w, hswap, inner_neg_right]
  ring

private lemma integral_add_const_sq_step {Ξ E : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {u : Ξ → E} {w : E} {η : ℝ} (hu_meas : AEMeasurable u ν)
    (hu_int : Integrable u ν) (hu_sq : Integrable (fun ξ ↦ ‖u ξ‖ ^ 2) ν) :
    Integrable (fun ξ ↦ ‖w + η • u ξ‖ ^ 2) ν ∧
      ∫ ξ, ‖w + η • u ξ‖ ^ 2 ∂ν =
        ‖w‖ ^ 2 + 2 * η * ⟪∫ ξ, u ξ ∂ν, w⟫ + η ^ 2 * ∫ ξ, ‖u ξ‖ ^ 2 ∂ν := by
  have h := integral_sub_const_sq_step (u := u) (w := w) (η := -η) hu_meas hu_int hu_sq
  have hpt : ∀ ξ, w + η • u ξ = w - (-η) • u ξ := fun ξ ↦ by rw [neg_smul, sub_neg_eq_add]
  refine ⟨h.1.congr (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hpt ξ]), ?_⟩
  rw [show (fun ξ ↦ ‖w + η • u ξ‖ ^ 2) = fun ξ ↦ ‖w - (-η) • u ξ‖ ^ 2 from
    funext fun ξ ↦ by rw [hpt ξ], h.2, inner_neg_right]
  ring

private lemma oneStep_x_branch_bound {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {gX : Hₓ → Hᵧ → Ξ → Hₓ}
    {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ M η₁ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hμ_ϕ : 0 < μ_ϕ) (hM : 0 ≤ M)
    (hη₁_nn : 0 ≤ η₁) (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x))
    (hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradY x y) y)
    (h_meas_gX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gX p.1.1 p.1.2 p.2))
    (h_unbiased_gX : ∀ x, ∀ y ∈ Y, (∫ η, gX x y η ∂ν) ∈ frechetSubgradSet (fun u ↦ ϕ u y) x)
    (h_int_gX : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gX x y η‖ ^ 2) ν)
    (h_bd_gX : ∀ x, ∀ y ∈ Y, ∫ η, ‖gX x y η‖ ^ 2 ∂ν ≤ M ^ 2)
    (y₀ : Hᵧ) (xCurr xPhiCurr : Hₓ) {yCurr : Hᵧ} (hyCurr : yCurr ∈ Y) :
    let xStarCurr := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ xCurr
    let yStarCurr := uniqueArgmax Y (ϕ xStarCurr) y₀
    let xPhiNext : Ξ → Hₓ := fun η ↦
      xPhiCurr - η₁ • (gX xPhiCurr yCurr η + (γ : ℝ)⁻¹ • (xPhiCurr - xCurr))
    Integrable (fun η ↦ ‖xPhiNext η - xStarCurr‖ ^ 2) ν ∧
      ∫ η, ‖xPhiNext η - xStarCurr‖ ^ 2 ∂ν ≤
        (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ)) * ‖xPhiCurr - xStarCurr‖ ^ 2 +
          2 * η₁ *
            ((ϕ xStarCurr yCurr + (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xCurr‖ ^ 2 -
              (ϕ xPhiCurr yCurr + (2 * (γ : ℝ))⁻¹ * ‖xPhiCurr - xCurr‖ ^ 2)) +
              (ϕ xPhiCurr yStarCurr + (2 * (γ : ℝ))⁻¹ * ‖xPhiCurr - xCurr‖ ^ 2 -
                (ϕ xStarCurr yStarCurr + (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xCurr‖ ^ 2))) +
          8 * M ^ 2 * η₁ ^ 2 := by
  dsimp only
  set xStarCurr := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ xCurr
  set yStarCurr := uniqueArgmax Y (ϕ xStarCurr) y₀
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hc_pos : 0 < (γ : ℝ)⁻¹ - δ_ϕ := by
    have hinv : (γ : ℝ)⁻¹ - δ_ϕ = (1 - δ_ϕ * (γ : ℝ)) / (γ : ℝ) := by field_simp [hγ'.ne']
    rw [hinv]
    exact div_pos hγϕ hγ'
  have hvStar_bd : ‖(γ : ℝ)⁻¹ • (xCurr - xStarCurr)‖ ≤ M :=
    norm_proximal_subgradient_le_M hY_ne hY_comp hγ hγϕ hμ_ϕ hM hϕ_wc hϕ_sc hϕ_derivY
      h_meas_gX h_unbiased_gX h_int_gX h_bd_gX xCurr
  set vStar : Hₓ := (γ : ℝ)⁻¹ • (xCurr - xStarCurr)
  let uX : Ξ → Hₓ := fun η ↦ gX xPhiCurr yCurr η + (γ : ℝ)⁻¹ • (xPhiCurr - xCurr)
  have hg_meas : Measurable (fun η ↦ gX xPhiCurr yCurr η) :=
    h_meas_gX.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hu_meas : Measurable uX := hg_meas.add measurable_const
  have hg_int_bd := norm_integral_le_of_integral_sq_le hM hg_meas.aemeasurable
    (h_int_gX xPhiCurr yCurr hyCurr) (h_bd_gX xPhiCurr yCurr hyCurr)
  have hu_int : Integrable uX ν := hg_int_bd.1.add (integrable_const _)
  have hu_sq_pt : ∀ η, ‖uX η‖ ^ 2 ≤
      4 * ‖gX xPhiCurr yCurr η‖ ^ 2 + 4 * ‖vStar‖ ^ 2 +
        2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2 := fun η ↦ by
    have hsplit : uX η = (gX xPhiCurr yCurr η - vStar) + (γ : ℝ)⁻¹ • (xPhiCurr - xStarCurr) := by
      simp only [uX, vStar, smul_sub]
      abel
    have h1 : ‖uX η‖ ^ 2 ≤
        2 * ‖gX xPhiCurr yCurr η - vStar‖ ^ 2 +
          2 * ‖(γ : ℝ)⁻¹ • (xPhiCurr - xStarCurr)‖ ^ 2 := by
      rw [hsplit]
      have htri := norm_add_le (gX xPhiCurr yCurr η - vStar) ((γ : ℝ)⁻¹ • (xPhiCurr - xStarCurr))
      nlinarith [sq_nonneg (‖gX xPhiCurr yCurr η - vStar‖ -
        ‖(γ : ℝ)⁻¹ • (xPhiCurr - xStarCurr)‖), norm_nonneg (gX xPhiCurr yCurr η - vStar +
        (γ : ℝ)⁻¹ • (xPhiCurr - xStarCurr))]
    have h2 : ‖gX xPhiCurr yCurr η - vStar‖ ^ 2 ≤
        2 * ‖gX xPhiCurr yCurr η‖ ^ 2 + 2 * ‖vStar‖ ^ 2 := by
      have htri := norm_sub_le (gX xPhiCurr yCurr η) vStar
      nlinarith [sq_nonneg (‖gX xPhiCurr yCurr η‖ - ‖vStar‖),
        norm_nonneg (gX xPhiCurr yCurr η - vStar)]
    have h3 : ‖(γ : ℝ)⁻¹ • (xPhiCurr - xStarCurr)‖ ^ 2 =
        (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ'.le), mul_pow]
    linarith only [h1, h2, h3]
  have hu_sq_rhs_int : Integrable (fun η ↦
      4 * ‖gX xPhiCurr yCurr η‖ ^ 2 + 4 * ‖vStar‖ ^ 2 +
        2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2) ν :=
    (((h_int_gX xPhiCurr yCurr hyCurr).const_mul 4).add (integrable_const _)).add
      (integrable_const _)
  have hu_sq_int : Integrable (fun η ↦ ‖uX η‖ ^ 2) ν :=
    hu_sq_rhs_int.mono'
      ((continuous_norm.pow 2).measurable.comp_aemeasurable
        hu_meas.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hu_sq_pt η)
  have hu_sq_E : ∫ η, ‖uX η‖ ^ 2 ∂ν ≤
      8 * M ^ 2 + 2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2 := by
    have hmono := integral_mono hu_sq_int hu_sq_rhs_int hu_sq_pt
    have hsplit : ∫ η, (4 * ‖gX xPhiCurr yCurr η‖ ^ 2 + 4 * ‖vStar‖ ^ 2 +
        2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2) ∂ν =
        4 * ∫ η, ‖gX xPhiCurr yCurr η‖ ^ 2 ∂ν +
          (4 * ‖vStar‖ ^ 2 + 2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2) := by
      rw [show (fun η ↦ 4 * ‖gX xPhiCurr yCurr η‖ ^ 2 + 4 * ‖vStar‖ ^ 2 +
          2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2) = fun η ↦
          4 * ‖gX xPhiCurr yCurr η‖ ^ 2 + (4 * ‖vStar‖ ^ 2 +
          2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2) from funext fun _ ↦ by ring]
      rw [integral_add ((h_int_gX xPhiCurr yCurr hyCurr).const_mul 4) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hv_sq : ‖vStar‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvStar_bd 2
    have hg_sq := h_bd_gX xPhiCurr yCurr hyCurr
    linarith only [hmono, hsplit, hv_sq, hg_sq]
  have hstep := integral_sub_const_sq_step (w := xPhiCurr - xStarCurr) (η := η₁)
    hu_meas.aemeasurable hu_int hu_sq_int
  have hxNext_eq : ∀ η, (xPhiCurr - η₁ • uX η) - xStarCurr =
      (xPhiCurr - xStarCurr) - η₁ • uX η := fun η ↦ by abel
  have hint_out : Integrable (fun η ↦
      ‖(xPhiCurr - η₁ • (gX xPhiCurr yCurr η + (γ : ℝ)⁻¹ • (xPhiCurr - xCurr))) - xStarCurr‖ ^ 2)
      ν := hstep.1.congr (Eventually.of_forall fun η ↦ by dsimp only; rw [← hxNext_eq η])
  refine ⟨hint_out, ?_⟩
  have hEu : ∫ η, uX η ∂ν =
      (∫ η, gX xPhiCurr yCurr η ∂ν) + (γ : ℝ)⁻¹ • (xPhiCurr - xCurr) := by
    simp only [uX]
    rw [integral_add hg_int_bd.1 (integrable_const _), integral_const, probReal_univ, one_smul]
  have hsub := subgradient_le_of_mem_frechetSubgradSet (hϕ_wc yCurr hyCurr)
    (h_unbiased_gX xPhiCurr yCurr hyCurr) xStarCurr
  have hquad_id : (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xCurr‖ ^ 2 -
      (2 * (γ : ℝ))⁻¹ * ‖xPhiCurr - xCurr‖ ^ 2 =
      ⟪(γ : ℝ)⁻¹ • (xPhiCurr - xCurr), xStarCurr - xPhiCurr⟫ +
        (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xPhiCurr‖ ^ 2 := by
    have hsplit : xStarCurr - xCurr = (xPhiCurr - xCurr) + (xStarCurr - xPhiCurr) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_smul_left]
    ring
  have hA : ⟪∫ η, uX η ∂ν, -(xPhiCurr - xStarCurr)⟫ ≤
      (ϕ xStarCurr yCurr + (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xCurr‖ ^ 2 -
        (ϕ xPhiCurr yCurr + (2 * (γ : ℝ))⁻¹ * ‖xPhiCurr - xCurr‖ ^ 2)) -
        (((γ : ℝ)⁻¹ - δ_ϕ) / 2) * ‖xPhiCurr - xStarCurr‖ ^ 2 := by
    rw [show -(xPhiCurr - xStarCurr) = xStarCurr - xPhiCurr by abel, hEu, inner_add_left,
      norm_sub_rev xPhiCurr xStarCurr]
    have hq_id : (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xPhiCurr‖ ^ 2 -
        (δ_ϕ / 2) * ‖xStarCurr - xPhiCurr‖ ^ 2 =
        (((γ : ℝ)⁻¹ - δ_ϕ) / 2) * ‖xStarCurr - xPhiCurr‖ ^ 2 := by ring
    linarith only [hsub, hquad_id, hq_id]
  have hmin_slice := isMinOn_dmaxPhi_slice_of_proximalMap (gradPhiY := gradY) hY_ne hY_comp
    hY_conv hγ hγϕ hμ_ϕ hϕ_wc hϕ_sc hϕ_derivY y₀ xCurr
  have hyStarCurr_ex := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne
    hY_comp.isClosed hμ_ϕ hϕ_sc hϕ_derivY xStarCurr
  have hsc_slice : StrongConvexOn Set.univ ((γ : ℝ)⁻¹ - δ_ϕ)
      (fun u ↦ ϕ u yStarCurr + (2 * (γ : ℝ))⁻¹ * ‖u - xCurr‖ ^ 2) := by
    have hsc := strongConvexOn_add_mul_norm_sub_sq_of_isWeaklyConvex
      (hϕ_wc yStarCurr (uniqueArgmax_mem hyStarCurr_ex)) xCurr (μ := (2 * (γ : ℝ))⁻¹)
    simpa only [show 2 * (2 * (γ : ℝ))⁻¹ - δ_ϕ = (γ : ℝ)⁻¹ - δ_ϕ by ring] using hsc
  have hquad_star := hsc_slice.half_mul_norm_sub_sq_le_of_isMin hmin_slice xPhiCurr
  have h_eq_E : ∫ η, ‖(xPhiCurr - η₁ • uX η) - xStarCurr‖ ^ 2 ∂ν =
      ‖xPhiCurr - xStarCurr‖ ^ 2 + 2 * η₁ * ⟪∫ η, uX η ∂ν, -(xPhiCurr - xStarCurr)⟫ +
        η₁ ^ 2 * ∫ η, ‖uX η‖ ^ 2 ∂ν := by
    simpa only [← hxNext_eq] using hstep.2
  have hη₁_sq : 2 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2 ≤ η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) := by
    have hmul : η₁ * (γ : ℝ)⁻¹ ^ 2 ≤ ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := by
      have hdiv : η₁ / (γ : ℝ) ^ 2 ≤ ((γ : ℝ)⁻¹ - δ_ϕ) / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hγ')]
        linarith only [hη₁_bd]
      rwa [div_eq_mul_inv, ← inv_pow] at hdiv
    nlinarith [mul_le_mul_of_nonneg_left hmul hη₁_nn]
  have hnorm_coeff : (1 - 2 * η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) + 2 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2) *
      ‖xPhiCurr - xStarCurr‖ ^ 2 ≤
      (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ)) * ‖xPhiCurr - xStarCurr‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith only [hη₁_sq]) (sq_nonneg _)
  have hE_mul := mul_le_mul_of_nonneg_left hu_sq_E (sq_nonneg η₁)
  have hA_mul := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * η₁)
  have hstar_mul := mul_le_mul_of_nonneg_left hquad_star (by positivity : 0 ≤ 2 * η₁)
  have h_alg : (1 - 2 * η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) + 2 * η₁ ^ 2 * (γ : ℝ)⁻¹ ^ 2) *
      ‖xPhiCurr - xStarCurr‖ ^ 2 =
      ‖xPhiCurr - xStarCurr‖ ^ 2 + 2 * η₁ * (-(((γ : ℝ)⁻¹ - δ_ϕ) / 2) * ‖xPhiCurr - xStarCurr‖ ^ 2 -
        (((γ : ℝ)⁻¹ - δ_ϕ) / 2) * ‖xPhiCurr - xStarCurr‖ ^ 2) +
        η₁ ^ 2 * (2 * (γ : ℝ)⁻¹ ^ 2 * ‖xPhiCurr - xStarCurr‖ ^ 2) := by ring
  linarith only [h_eq_E, hE_mul, hA_mul, hstar_mul, hnorm_coeff, h_alg]

private lemma young_coeff_half_le (x : ℝ) : (1 - x) * (1 + x / 2) ≤ 1 - x / 2 := by
  nlinarith [sq_nonneg x]

private lemma young_coeff_half_inv_le {x : ℝ} (hx : 0 < x) :
    (1 - x) * (1 + (x / 2)⁻¹) ≤ 2 / x := by
  have hid : (1 - x) * (1 + (x / 2)⁻¹) = 2 / x - 1 - x := by
    field_simp [hx.ne']
    ring
  linarith only [hid, hx]

private lemma young_coeff_q_le (q : ℝ) : (1 - 2 * q) * (1 + q) ≤ 1 - q := by
  nlinarith [sq_nonneg q]

private lemma young_coeff_q_inv_le {q : ℝ} (hq : 0 < q) :
    (1 - 2 * q) * (1 + q⁻¹) ≤ q⁻¹ := by
  have hid : (1 - 2 * q) * (1 + q⁻¹) = q⁻¹ - 1 - 2 * q := by
    field_simp [hq.ne']
    ring
  linarith only [hid, hq]

private lemma one_sub_prod_nonneg {δ γ η c : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ)
    (hγδ : 0 < 1 - δ * γ) (hc_eq : c = γ⁻¹ - δ) (hη : η ≤ γ ^ 2 * c / 2) :
    0 ≤ 1 - η * c := by
  have hc : 0 < c := by
    have hinv : γ⁻¹ - δ = (1 - δ * γ) / γ := by field_simp [hγ.ne']
    rw [hc_eq, hinv]
    exact div_pos hγδ hγ
  have hmul := mul_le_mul_of_nonneg_right hη hc.le
  have hid : γ ^ 2 * c / 2 * c = (1 - δ * γ) ^ 2 / 2 := by
    rw [hc_eq]
    field_simp [hγ.ne']
  have hle1 : 1 - δ * γ ≤ 1 := by nlinarith [hδ, hγ.le]
  have hsq1 : (1 - δ * γ) ^ 2 ≤ 1 := by nlinarith [hγδ.le]
  linarith only [hmul, hid, hsq1]

private lemma div_mu_sq_le_mul_eta_sq {q M η₁ μ_ϕ : ℝ} (hq : 1 < q) (hq_eq : q = η₁ * μ_ϕ)
    (hη₁ : 0 < η₁) (hμ : 0 < μ_ϕ) :
    (M / μ_ϕ) ^ 2 ≤ M ^ 2 * η₁ ^ 2 := by
  have hq_pos : 0 < q := by linarith only [hq]
  have hid : (M / μ_ϕ) ^ 2 = M ^ 2 * η₁ ^ 2 / q ^ 2 := by
    rw [hq_eq]
    field_simp [hμ.ne', hη₁.ne']
  rw [hid, div_le_iff₀ (sq_pos_of_pos hq_pos)]
  have h1q : 1 ≤ q ^ 2 := by nlinarith
  calc M ^ 2 * η₁ ^ 2
      = M ^ 2 * η₁ ^ 2 * 1 := (mul_one _).symm
    _ ≤ M ^ 2 * η₁ ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_left h1q (by positivity)

private lemma oneStep_deltaPhi_large_q_bound {q M η₁ μ_ϕ d ΔΦ : ℝ}
    (hq : 1 < q) (hq_eq : q = η₁ * μ_ϕ) (hη₁ : 0 < η₁) (hμ : 0 < μ_ϕ)
    (hΔ : ΔΦ ≤ M * d - μ_ϕ * d ^ 2) :
    2 * η₁ * ΔΦ ≤ (1 / 2) * M ^ 2 * η₁ ^ 2 := by
  have hq_pos : 0 < q := by linarith only [hq]
  have hquad : M * d - μ_ϕ * d ^ 2 ≤ M ^ 2 / (4 * μ_ϕ) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * μ_ϕ)]
    nlinarith [sq_nonneg (M - 2 * μ_ϕ * d)]
  have hmul := mul_le_mul_of_nonneg_left (hΔ.trans hquad) (by positivity : 0 ≤ 2 * η₁)
  have hid : 2 * η₁ * (M ^ 2 / (4 * μ_ϕ)) = (1 / 2) * M ^ 2 * η₁ ^ 2 / q := by
    rw [hq_eq]
    field_simp [hμ.ne', hη₁.ne']
    ring
  have hfin : 2 * η₁ * (M ^ 2 / (4 * μ_ϕ)) ≤ (1 / 2) * M ^ 2 * η₁ ^ 2 := by
    rw [hid, div_le_iff₀ hq_pos]
    calc 1 / 2 * M ^ 2 * η₁ ^ 2
        = (1 / 2 * M ^ 2 * η₁ ^ 2) * 1 := (mul_one _).symm
      _ ≤ (1 / 2 * M ^ 2 * η₁ ^ 2) * q := mul_le_mul_of_nonneg_left hq.le (by positivity)
  exact hmul.trans hfin

private lemma oneStep_y_large_q_bound {q M η₁ μ_ϕ dsq : ℝ} (hq : 1 < q) (hq_eq : q = η₁ * μ_ϕ)
    (hη₁ : 0 < η₁) (hμ : 0 < μ_ϕ) (hsq : dsq ≤ (M / μ_ϕ) ^ 2) :
    0 ≤ (1 - q) * dsq + (1 / 4) * M ^ 2 * η₁ ^ 2 := by
  have hq_pos : 0 < q := by linarith only [hq]
  have hmul : (q - 1) * dsq ≤ (q - 1) * (M / μ_ϕ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by linarith only [hq])
  have hid : (q - 1) * (M / μ_ϕ) ^ 2 = (q - 1) / q ^ 2 * M ^ 2 * η₁ ^ 2 := by
    rw [hq_eq]
    field_simp [hμ.ne', hη₁.ne']
  have hfrac : (q - 1) / q ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hq_pos) (by norm_num)]
    nlinarith [sq_nonneg (q - 2)]
  have hq4 : (q - 1) * (M / μ_ϕ) ^ 2 ≤ (1 / 4) * M ^ 2 * η₁ ^ 2 := by
    rw [hid]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac (sq_nonneg M))
      (sq_nonneg η₁)
  have hq1_eq : (1 - q) * dsq = -((q - 1) * dsq) := by ring
  linarith only [hmul, hq4, hq1_eq]

/-- **Deterministic one-step branch recursion** (`SLDC_arxiv_v3.tex` L878--964): handles all
parameter regimes `q = η₁ * μ_ϕ > 0` (`q ≤ 1/2`, `1/2 < q ≤ 1`, and `1 < q`). -/
theorem oneStep_branch_error_bound {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {gX : Hₓ → Hᵧ → Ξ → Hₓ} {gY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ L_yx M η₀ η₁ : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hδ_ϕ : 0 ≤ δ_ϕ) (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hμ_ϕ : 0 < μ_ϕ)
    (hM : 0 ≤ M) (hη₁_pos : 0 < η₁)
    (hη₁_bd : η₁ ≤ (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) / 2)
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x))
    (hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradY x y) y)
    (hϕ_lipY : ∀ y ∈ Y, ∀ x₁ x₂, ‖gradY x₁ y - gradY x₂ y‖ ≤ L_yx * ‖x₁ - x₂‖)
    (h_meas_gX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gX p.1.1 p.1.2 p.2))
    (h_meas_gY : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gY p.1.1 p.1.2 p.2))
    (h_unbiased_gX : ∀ x, ∀ y ∈ Y, (∫ η, gX x y η ∂ν) ∈ frechetSubgradSet (fun u ↦ ϕ u y) x)
    (h_unbiased_gY : ∀ x, ∀ y ∈ Y, ∫ η, gY x y η ∂ν = gradY x y)
    (h_int_gX : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gX x y η‖ ^ 2) ν)
    (h_int_gY : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gY x y η‖ ^ 2) ν)
    (h_bd_gX : ∀ x, ∀ y ∈ Y, ∫ η, ‖gX x y η‖ ^ 2 ∂ν ≤ M ^ 2)
    (h_bd_gY : ∀ x, ∀ y ∈ Y, ∫ η, ‖gY x y η‖ ^ 2 ∂ν ≤ M ^ 2)
    (y₀ : Hᵧ) {xPrev xCurr GCurr xPhiCurr : Hₓ} {yCurr : Hᵧ}
    (hx_step : xCurr = xPrev - η₀ • GCurr) (hyCurr : yCurr ∈ Y) :
    let xStarPrev := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ xPrev
    let xStarCurr := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ xCurr
    let yStarPrev := uniqueArgmax Y (ϕ xStarPrev) y₀
    let yStarCurr := uniqueArgmax Y (ϕ xStarCurr) y₀
    let xPhiNext : Ξ → Hₓ := fun η ↦
      xPhiCurr - η₁ • (gX xPhiCurr yCurr η + (γ : ℝ)⁻¹ • (xPhiCurr - xCurr))
    let yNext : Ξ → Hᵧ := fun η ↦ Optimization.metricProj Y (yCurr + η₁ • gY xPhiCurr yCurr η)
    Integrable (fun η ↦ ‖xPhiNext η - xStarCurr‖ ^ 2) ν ∧
      Integrable (fun η ↦ ‖yNext η - yStarCurr‖ ^ 2) ν ∧
      (∫ η, ‖xPhiNext η - xStarCurr‖ ^ 2 ∂ν) + (∫ η, ‖yNext η - yStarCurr‖ ^ 2 ∂ν) ≤
        (1 - η₁ * ((γ : ℝ)⁻¹ - δ_ϕ) / 2) * ‖xPhiCurr - xStarPrev‖ ^ 2 +
          (1 - η₁ * μ_ϕ) * ‖yCurr - yStarPrev‖ ^ 2 +
          (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 3) +
            L_yx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * ((γ : ℝ)⁻¹ - δ_ϕ) ^ 2)) *
            ‖GCurr‖ ^ 2 +
          12 * M ^ 2 * η₁ ^ 2 := by
  dsimp only
  set Φ := dmaxPhi ϕ Y
  set xStarPrev := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ xPrev
  set xStarCurr := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ xCurr
  set yStarPrev := uniqueArgmax Y (ϕ xStarPrev) y₀
  set yStarCurr := uniqueArgmax Y (ϕ xStarCurr) y₀
  let xPhiNext : Ξ → Hₓ := fun η ↦
    xPhiCurr - η₁ • (gX xPhiCurr yCurr η + (γ : ℝ)⁻¹ • (xPhiCurr - xCurr))
  let yNext : Ξ → Hᵧ := fun η ↦ Optimization.metricProj Y (yCurr + η₁ • gY xPhiCurr yCurr η)
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hc_pos : 0 < (γ : ℝ)⁻¹ - δ_ϕ := by
    have hinv : (γ : ℝ)⁻¹ - δ_ϕ = (1 - δ_ϕ * (γ : ℝ)) / (γ : ℝ) := by field_simp [hγ'.ne']
    rw [hinv]
    exact div_pos hγϕ hγ'
  set c : ℝ := (γ : ℝ)⁻¹ - δ_ϕ
  have hΦ_contY : ∀ u, ContinuousOn (ϕ u) Y := fun u y hy ↦
    (hϕ_derivY u y hy).continuousAt.continuousWithinAt
  have hΦ_wc := isWeaklyConvex_dmaxPhi hY_ne hY_comp hϕ_wc hΦ_contY
  have hΦ_cont := continuous_of_isWeaklyConvex hΦ_wc
  have hx_bound := oneStep_x_branch_bound hY_ne hY_comp hY_conv hγ hγϕ hμ_ϕ hM hη₁_pos.le hη₁_bd
    hϕ_wc hϕ_sc hϕ_derivY h_meas_gX h_unbiased_gX h_int_gX h_bd_gX y₀ xCurr xPhiCurr hyCurr
  have hprox_lip : ‖xStarPrev - xStarCurr‖ ≤ (1 - δ_ϕ * (γ : ℝ))⁻¹ * ‖xPrev - xCurr‖ :=
    norm_proximalMap_sub_le_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ xPrev xCurr
  have hy_lip : ‖yStarPrev - yStarCurr‖ ≤ (L_yx / μ_ϕ) * ‖xStarPrev - xStarCurr‖ :=
    norm_uniqueArgmax_sub_le hY_ne hY_comp.isClosed hμ_ϕ hϕ_sc hϕ_derivY hϕ_lipY y₀
      xStarPrev xStarCurr
  have hprox_G : ‖xStarPrev - xStarCurr‖ ^ 2 ≤ η₀ ^ 2 / ((γ : ℝ) ^ 2 * c ^ 2) * ‖GCurr‖ ^ 2 := by
    have hdiff : xPrev - xCurr = η₀ • GCurr := by rw [hx_step]; abel
    have hnorm_diff : ‖xPrev - xCurr‖ = |η₀| * ‖GCurr‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs]
    have hinv_eq : (1 - δ_ϕ * (γ : ℝ))⁻¹ = ((γ : ℝ) * c)⁻¹ := by
      congr 1
      simp only [c]
      field_simp [hγ'.ne']
    rw [hnorm_diff, hinv_eq] at hprox_lip
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hprox_lip 2
    rw [mul_pow, mul_pow, inv_pow, mul_pow, sq_abs, ← div_eq_inv_mul] at hsq
    simpa only [div_mul_eq_mul_div] using hsq
  have hy_G : ‖yStarPrev - yStarCurr‖ ^ 2 ≤
      (L_yx ^ 2 * η₀ ^ 2 / (μ_ϕ ^ 2 * (γ : ℝ) ^ 2 * c ^ 2)) * ‖GCurr‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hy_lip 2
    rw [mul_pow, div_pow] at hsq
    calc ‖yStarPrev - yStarCurr‖ ^ 2
        ≤ L_yx ^ 2 / μ_ϕ ^ 2 * ‖xStarPrev - xStarCurr‖ ^ 2 := hsq
      _ ≤ L_yx ^ 2 / μ_ϕ ^ 2 * (η₀ ^ 2 / ((γ : ℝ) ^ 2 * c ^ 2) * ‖GCurr‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hprox_G (by positivity)
      _ = L_yx ^ 2 * η₀ ^ 2 / (μ_ϕ ^ 2 * (γ : ℝ) ^ 2 * c ^ 2) * ‖GCurr‖ ^ 2 := by
          rw [← mul_assoc, div_mul_div_comm, mul_assoc (μ_ϕ ^ 2)]
  have h1c_nn : 0 ≤ 1 - η₁ * c :=
    one_sub_prod_nonneg hδ_ϕ hγ' hγϕ rfl hη₁_bd
  have hx_young : (1 - η₁ * c) * ‖xPhiCurr - xStarCurr‖ ^ 2 ≤
      (1 - η₁ * c / 2) * ‖xPhiCurr - xStarPrev‖ ^ 2 +
        (2 / (η₁ * c)) * ‖xStarPrev - xStarCurr‖ ^ 2 := by
    have hy := young_sq_add_le (xPhiCurr - xStarPrev) (xStarPrev - xStarCurr)
      (α := η₁ * c / 2) (by positivity)
    rw [show (xPhiCurr - xStarPrev) + (xStarPrev - xStarCurr) = xPhiCurr - xStarCurr by abel] at hy
    have hmul := mul_le_mul_of_nonneg_left hy h1c_nn
    have hc1 : (1 - η₁ * c) * (1 + η₁ * c / 2) ≤ 1 - η₁ * c / 2 := young_coeff_half_le _
    have hc2 : (1 - η₁ * c) * (1 + (η₁ * c / 2)⁻¹) ≤ 2 / (η₁ * c) :=
      young_coeff_half_inv_le (mul_pos hη₁_pos hc_pos)
    have hterm1 : (1 - η₁ * c) * ((1 + η₁ * c / 2) * ‖xPhiCurr - xStarPrev‖ ^ 2) ≤
        (1 - η₁ * c / 2) * ‖xPhiCurr - xStarPrev‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
    have hterm2 : (1 - η₁ * c) * ((1 + (η₁ * c / 2)⁻¹) * ‖xStarPrev - xStarCurr‖ ^ 2) ≤
        (2 / (η₁ * c)) * ‖xStarPrev - xStarCurr‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
    linarith only [hmul, hterm1, hterm2]
  have hx_G : (2 / (η₁ * c)) * ‖xStarPrev - xStarCurr‖ ^ 2 ≤
      (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c ^ 3)) * ‖GCurr‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hprox_G (by positivity : 0 ≤ 2 / (η₁ * c))
    calc (2 / (η₁ * c)) * ‖xStarPrev - xStarCurr‖ ^ 2
        ≤ (2 / (η₁ * c)) * (η₀ ^ 2 / ((γ : ℝ) ^ 2 * c ^ 2) * ‖GCurr‖ ^ 2) := hmul
      _ = 2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c ^ 3) * ‖GCurr‖ ^ 2 := by
          rw [← mul_assoc, div_mul_div_comm]
          congr 1
          ring_nf
  have hyStarCurr_ex := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne hY_comp.isClosed
    hμ_ϕ hϕ_sc hϕ_derivY xStarCurr
  have hyStarCurr_mem : yStarCurr ∈ Y := uniqueArgmax_mem hyStarCurr_ex
  have hyStarCurr_max : IsMaxOn (ϕ xStarCurr) Y yStarCurr := isMaxOn_uniqueArgmax hyStarCurr_ex
  have hyStarPrev_ex := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne hY_comp.isClosed
    hμ_ϕ hϕ_sc hϕ_derivY xStarPrev
  have hyStarPrev_mem : yStarPrev ∈ Y := uniqueArgmax_mem hyStarPrev_ex
  have hyStarPrev_max : IsMaxOn (ϕ xStarPrev) Y yStarPrev := isMaxOn_uniqueArgmax hyStarPrev_ex
  set gyCurr := gradY xPhiCurr yCurr
  set gyStar := gradY xStarCurr yStarCurr
  have hgyCurr_bd : ‖gyCurr‖ ≤ M :=
    norm_gradY_le_M hM h_meas_gY h_unbiased_gY h_int_gY h_bd_gY xPhiCurr hyCurr
  have hgyStar_bd : ‖gyStar‖ ≤ M :=
    norm_gradY_le_M hM h_meas_gY h_unbiased_gY h_int_gY h_bd_gY xStarCurr hyStarCurr_mem
  have hgY_meas : Measurable (fun η ↦ gY xPhiCurr yCurr η) :=
    h_meas_gY.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hgY_int_bd := norm_integral_le_of_integral_sq_le hM hgY_meas.aemeasurable
    (h_int_gY xPhiCurr yCurr hyCurr) (h_bd_gY xPhiCurr yCurr hyCurr)
  have huY_meas : Measurable (fun η ↦ gY xPhiCurr yCurr η - gyStar) := hgY_meas.sub measurable_const
  have huY_int : Integrable (fun η ↦ gY xPhiCurr yCurr η - gyStar) ν :=
    hgY_int_bd.1.sub (integrable_const _)
  have huY_sq_pt : ∀ η, ‖gY xPhiCurr yCurr η - gyStar‖ ^ 2 ≤
      2 * ‖gY xPhiCurr yCurr η‖ ^ 2 + 2 * ‖gyStar‖ ^ 2 := fun η ↦ by
    have htri := norm_sub_le (gY xPhiCurr yCurr η) gyStar
    have hsq : 0 ≤ (‖gY xPhiCurr yCurr η‖ - ‖gyStar‖) ^ 2 := sq_nonneg _
    have hnn : 0 ≤ ‖gY xPhiCurr yCurr η - gyStar‖ := norm_nonneg _
    nlinarith only [htri, hsq, hnn]
  have huY_sq_rhs_int : Integrable (fun η ↦ 2 * ‖gY xPhiCurr yCurr η‖ ^ 2 + 2 * ‖gyStar‖ ^ 2) ν :=
    ((h_int_gY xPhiCurr yCurr hyCurr).const_mul 2).add (integrable_const _)
  have huY_sq_int : Integrable (fun η ↦ ‖gY xPhiCurr yCurr η - gyStar‖ ^ 2) ν := by
    have hnorm_meas : AEStronglyMeasurable (fun η ↦ ‖gY xPhiCurr yCurr η - gyStar‖ ^ 2) ν :=
      ((continuous_norm.pow 2).measurable.comp huY_meas).aestronglyMeasurable
    refine huY_sq_rhs_int.mono' hnorm_meas (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact huY_sq_pt η
  have huY_sq_E : ∫ η, ‖gY xPhiCurr yCurr η - gyStar‖ ^ 2 ∂ν ≤ 4 * M ^ 2 := by
    have hmono := integral_mono huY_sq_int huY_sq_rhs_int huY_sq_pt
    have hsplit : ∫ η, (2 * ‖gY xPhiCurr yCurr η‖ ^ 2 + 2 * ‖gyStar‖ ^ 2) ∂ν =
        2 * ∫ η, ‖gY xPhiCurr yCurr η‖ ^ 2 ∂ν + 2 * ‖gyStar‖ ^ 2 := by
      rw [integral_add ((h_int_gY xPhiCurr yCurr hyCurr).const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1 := h_bd_gY xPhiCurr yCurr hyCurr
    have h2 : ‖gyStar‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgyStar_bd 2
    linarith only [hmono, hsplit, h1, h2]
  have hyStar_proj : yStarCurr = Optimization.metricProj Y (yStarCurr + η₁ • gyStar) :=
    metricProj_argmax_add_smul hY_ne hY_comp.isClosed hY_conv hμ_ϕ hη₁_pos.le hϕ_sc hϕ_derivY
      y₀ xStarCurr
  have hyNext_lip : ∀ η, ‖yNext η - yStarCurr‖ ^ 2 ≤
      ‖(yCurr - yStarCurr) + η₁ • (gY xPhiCurr yCurr η - gyStar)‖ ^ 2 := fun η ↦ by
    have h1 := (Optimization.lipschitzWith_one_metricProj Y).dist_le_mul
      (yCurr + η₁ • gY xPhiCurr yCurr η) (yStarCurr + η₁ • gyStar)
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← hyStar_proj] at h1
    have hid : (yCurr + η₁ • gY xPhiCurr yCurr η) - (yStarCurr + η₁ • gyStar) =
        (yCurr - yStarCurr) + η₁ • (gY xPhiCurr yCurr η - gyStar) := by
      rw [smul_sub]
      abel
    rw [hid] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hy_step := integral_add_const_sq_step (w := yCurr - yStarCurr) (η := η₁)
    huY_meas.aemeasurable huY_int huY_sq_int
  have hyNext_meas : Measurable yNext :=
    (Optimization.continuous_metricProj Y).measurable.comp
      (measurable_const.add (measurable_const.smul hgY_meas))
  have hyNext_int : Integrable (fun η ↦ ‖yNext η - yStarCurr‖ ^ 2) ν := by
    have hm : Measurable (fun η ↦ ‖yNext η - yStarCurr‖ ^ 2) :=
      (hyNext_meas.sub measurable_const).norm.pow_const 2
    refine hy_step.1.mono' hm.aestronglyMeasurable (Eventually.of_forall fun η ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hyNext_lip η
  refine ⟨hx_bound.1, hyNext_int, ?_⟩
  set ΔΦ := (ϕ xStarCurr yCurr + (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xCurr‖ ^ 2 -
      (ϕ xPhiCurr yCurr + (2 * (γ : ℝ))⁻¹ * ‖xPhiCurr - xCurr‖ ^ 2)) +
      (ϕ xPhiCurr yStarCurr + (2 * (γ : ℝ))⁻¹ * ‖xPhiCurr - xCurr‖ ^ 2 -
        (ϕ xStarCurr yStarCurr + (2 * (γ : ℝ))⁻¹ * ‖xStarCurr - xCurr‖ ^ 2))
  have hΔΦ_simp : ΔΦ = (ϕ xStarCurr yCurr - ϕ xStarCurr yStarCurr) +
      (ϕ xPhiCurr yStarCurr - ϕ xPhiCurr yCurr) := by
    simp only [ΔΦ]
    ring
  have hx_le : ∫ η, ‖xPhiNext η - xStarCurr‖ ^ 2 ∂ν ≤
      (1 - η₁ * c) * ‖xPhiCurr - xStarCurr‖ ^ 2 + 2 * η₁ * ΔΦ + 8 * M ^ 2 * η₁ ^ 2 :=
    hx_bound.2
  have hsc1 : ϕ xPhiCurr yStarCurr - ϕ xPhiCurr yCurr ≤
      ⟪gyCurr, yStarCurr - yCurr⟫ - (μ_ϕ / 2) * ‖yCurr - yStarCurr‖ ^ 2 := by
    have h := Optimization.le_add_inner_sub_half_of_strongConcaveOn (hϕ_sc xPhiCurr) hyCurr
      hyStarCurr_mem (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
        (hϕ_derivY xPhiCurr yCurr hyCurr))
    rw [norm_sub_rev yStarCurr yCurr] at h
    linarith only [h]
  have hsc2 : ϕ xStarCurr yCurr - ϕ xStarCurr yStarCurr ≤
      ⟪gyStar, yCurr - yStarCurr⟫ - (μ_ϕ / 2) * ‖yCurr - yStarCurr‖ ^ 2 := by
    have h := Optimization.le_add_inner_sub_half_of_strongConcaveOn (hϕ_sc xStarCurr)
      hyStarCurr_mem hyCurr (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
        (hϕ_derivY xStarCurr yStarCurr hyStarCurr_mem))
    linarith only [h]
  have hsc2_df : ϕ xStarCurr yCurr - ϕ xStarCurr yStarCurr ≤
      -(μ_ϕ / 2) * ‖yCurr - yStarCurr‖ ^ 2 := by
    have h := Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hϕ_sc xStarCurr) hyStarCurr_max hyStarCurr_mem hyCurr
    linarith only [h]
  set q : ℝ := η₁ * μ_ϕ
  have hy_G_div : q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2 ≤
      (L_yx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c ^ 2)) * ‖GCurr‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hy_G (by positivity : 0 ≤ q⁻¹)
    calc q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2
        ≤ q⁻¹ * (L_yx ^ 2 * η₀ ^ 2 / (μ_ϕ ^ 2 * (γ : ℝ) ^ 2 * c ^ 2) * ‖GCurr‖ ^ 2) :=
          hmul
      _ = L_yx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c ^ 2) * ‖GCurr‖ ^ 2 := by
          simp only [q]
          field_simp [hη₁_pos.ne', hμ_ϕ.ne', hγ'.ne', hc_pos.ne']
  have hq_pos : 0 < q := mul_pos hη₁_pos hμ_ϕ
  change (∫ η, ‖xPhiNext η - xStarCurr‖ ^ 2 ∂ν) + (∫ η, ‖yNext η - yStarCurr‖ ^ 2 ∂ν) ≤
      (1 - η₁ * c / 2) * ‖xPhiCurr - xStarPrev‖ ^ 2 + (1 - q) * ‖yCurr - yStarPrev‖ ^ 2 +
        (2 * η₀ ^ 2 / (η₁ * (γ : ℝ) ^ 2 * c ^ 3) +
          L_yx ^ 2 * η₀ ^ 2 / (η₁ * μ_ϕ ^ 3 * (γ : ℝ) ^ 2 * c ^ 2)) * ‖GCurr‖ ^ 2 +
        12 * M ^ 2 * η₁ ^ 2
  by_cases hq_le1 : q ≤ 1
  · have hy_E_le : ∫ η, ‖yNext η - yStarCurr‖ ^ 2 ∂ν ≤
        (1 - 2 * q) * ‖yCurr - yStarCurr‖ ^ 2 - 2 * η₁ * ΔΦ + 4 * M ^ 2 * η₁ ^ 2 := by
      have hmono := integral_mono hyNext_int hy_step.1 hyNext_lip
      rw [hy_step.2] at hmono
      have hE_diff : ∫ η, (gY xPhiCurr yCurr η - gyStar) ∂ν = gyCurr - gyStar := by
        rw [integral_sub hgY_int_bd.1 (integrable_const _), h_unbiased_gY xPhiCurr yCurr hyCurr,
          integral_const, probReal_univ, one_smul]
      rw [hE_diff] at hmono
      have hB : ⟪gyCurr - gyStar, yCurr - yStarCurr⟫ ≤ -ΔΦ - μ_ϕ * ‖yCurr - yStarCurr‖ ^ 2 := by
        rw [hΔΦ_simp, inner_sub_left]
        rw [show yStarCurr - yCurr = -(yCurr - yStarCurr) by abel, inner_neg_right] at hsc1
        linarith only [hsc1, hsc2]
      have h2B := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 2 * η₁)
      have hsq_E := mul_le_mul_of_nonneg_left huY_sq_E (sq_nonneg η₁)
      have hq_alg : ‖yCurr - yStarCurr‖ ^ 2 + 2 * η₁ * (-ΔΦ - μ_ϕ * ‖yCurr - yStarCurr‖ ^ 2) +
          η₁ ^ 2 * (4 * M ^ 2) =
          (1 - 2 * q) * ‖yCurr - yStarCurr‖ ^ 2 - 2 * η₁ * ΔΦ + 4 * M ^ 2 * η₁ ^ 2 := by
        simp only [q]
        ring
      linarith only [hmono, h2B, hsq_E, hq_alg]
    have hy_term : (1 - 2 * q) * ‖yCurr - yStarCurr‖ ^ 2 ≤
        (1 - q) * ‖yCurr - yStarPrev‖ ^ 2 + q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2 := by
      by_cases hq_half : q ≤ 1 / 2
      · have h12q : 0 ≤ 1 - 2 * q := by linarith only [hq_half]
        have hy := young_sq_add_le (yCurr - yStarPrev) (yStarPrev - yStarCurr) (α := q) hq_pos
        rw [show (yCurr - yStarPrev) + (yStarPrev - yStarCurr) = yCurr - yStarCurr by abel] at hy
        have hmul := mul_le_mul_of_nonneg_left hy h12q
        have ht1 : (1 - 2 * q) * ((1 + q) * ‖yCurr - yStarPrev‖ ^ 2) ≤
            (1 - q) * ‖yCurr - yStarPrev‖ ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (young_coeff_q_le q) (sq_nonneg _)
        have ht2 : (1 - 2 * q) * ((1 + q⁻¹) * ‖yStarPrev - yStarCurr‖ ^ 2) ≤
            q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (young_coeff_q_inv_le hq_pos) (sq_nonneg _)
        linarith only [hmul, ht1, ht2]
      · have h12q_neg : 1 - 2 * q ≤ 0 := by linarith only [hq_half]
        have h1 : (1 - 2 * q) * ‖yCurr - yStarCurr‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h12q_neg (sq_nonneg _)
        have h2 : 0 ≤ (1 - q) * ‖yCurr - yStarPrev‖ ^ 2 + q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2 :=
          add_nonneg (mul_nonneg (by linarith only [hq_le1]) (sq_nonneg _))
            (mul_nonneg (inv_nonneg.2 hq_pos.le) (sq_nonneg _))
        linarith only [h1, h2]
    linarith only [hx_le, hx_young, hx_G, hy_E_le, hy_term, hy_G_div]
  · have hq_gt1 : 1 < q := lt_of_not_ge hq_le1
    have hyNext_E : ∫ η, ‖yNext η - yStarCurr‖ ^ 2 ∂ν ≤ M ^ 2 * η₁ ^ 2 := by
      have hpt : ∀ η, ‖yNext η - yStarCurr‖ ^ 2 ≤ (M / μ_ϕ) ^ 2 := fun η ↦ by
        have hy_mem : yNext η ∈ Y :=
          Optimization.metricProj_mem hY_ne hY_comp.isClosed hY_conv _
        have hdiv := norm_sub_argmax_le_div_of_strongConcaveOn (hϕ_sc xStarCurr) hμ_ϕ
          hyStarCurr_mem hyStarCurr_max hy_mem (hϕ_derivY xStarCurr (yNext η) hy_mem)
          (norm_gradY_le_M hM h_meas_gY h_unbiased_gY h_int_gY h_bd_gY xStarCurr hy_mem)
        exact pow_le_pow_left₀ (norm_nonneg _) hdiv 2
      have hbd_M : (M / μ_ϕ) ^ 2 ≤ M ^ 2 * η₁ ^ 2 :=
        div_mu_sq_le_mul_eta_sq hq_gt1 rfl hη₁_pos hμ_ϕ
      have hmono := integral_mono hyNext_int (integrable_const _) hpt
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
      exact hmono.trans hbd_M
    have hΔΦ_bd : 2 * η₁ * ΔΦ ≤ (1 / 2) * M ^ 2 * η₁ ^ 2 := by
      have hcs : ⟪gyCurr, yStarCurr - yCurr⟫ ≤ M * ‖yCurr - yStarCurr‖ := by
        calc ⟪gyCurr, yStarCurr - yCurr⟫ ≤ ‖gyCurr‖ * ‖yStarCurr - yCurr‖ := real_inner_le_norm _ _
          _ = ‖gyCurr‖ * ‖yCurr - yStarCurr‖ := by rw [norm_sub_rev]
          _ ≤ M * ‖yCurr - yStarCurr‖ := mul_le_mul_of_nonneg_right hgyCurr_bd (norm_nonneg _)
      have hΔ : ΔΦ ≤ M * ‖yCurr - yStarCurr‖ - μ_ϕ * ‖yCurr - yStarCurr‖ ^ 2 := by
        linarith only [hsc2_df, hΔΦ_simp, hsc1, hcs]
      exact oneStep_deltaPhi_large_q_bound hq_gt1 rfl hη₁_pos hμ_ϕ hΔ
    have hyPrev_bd : 0 ≤ (1 - q) * ‖yCurr - yStarPrev‖ ^ 2 + q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2 +
        (1 / 4) * M ^ 2 * η₁ ^ 2 := by
      have hdiv := norm_sub_argmax_le_div_of_strongConcaveOn (hϕ_sc xStarPrev) hμ_ϕ
        hyStarPrev_mem hyStarPrev_max hyCurr (hϕ_derivY xStarPrev yCurr hyCurr)
        (norm_gradY_le_M hM h_meas_gY h_unbiased_gY h_int_gY h_bd_gY xStarPrev hyCurr)
      have hsq : ‖yCurr - yStarPrev‖ ^ 2 ≤ (M / μ_ϕ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiv 2
      have hmain := oneStep_y_large_q_bound hq_gt1 rfl hη₁_pos hμ_ϕ hsq
      have hqinv : 0 ≤ q⁻¹ * ‖yStarPrev - yStarCurr‖ ^ 2 :=
        mul_nonneg (inv_nonneg.2 hq_pos.le) (sq_nonneg _)
      linarith only [hmain, hqinv]
    have h_sum_M : 8 * M ^ 2 * η₁ ^ 2 + M ^ 2 * η₁ ^ 2 + (1 / 2) * M ^ 2 * η₁ ^ 2 +
        (1 / 4) * M ^ 2 * η₁ ^ 2 ≤ 12 * M ^ 2 * η₁ ^ 2 := by
      have hnn : 0 ≤ M ^ 2 * η₁ ^ 2 := mul_nonneg (sq_nonneg M) (sq_nonneg η₁)
      linarith only [hnn]
    linarith only [hx_le, hx_young, hx_G, hyNext_E, hΔΦ_bd, hyPrev_bd, hy_G_div, h_sum_M]

end OneStepBranchError

end Papers.arxiv_2405_18577

end
