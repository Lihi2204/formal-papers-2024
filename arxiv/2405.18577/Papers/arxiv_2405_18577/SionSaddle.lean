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

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2405_18577.MoreauBounds

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sion Minimax Saddle-Point Optimality and Optimal Subgradient Bounds

Sion minimax saddle-point optimality for `x^* = prox_{γ Φ}(x)` and `y^* = argmax_Y ϕ(x^*, ·)`,
boundedness of the exact partial gradients `‖∇_y ϕ(x, y)‖ ≤ M` and optimal proximal subgradient
`‖γ⁻¹ • (x - x^*)‖ ≤ M`, and fixed-point projected-ascent optimality `y^* = P_Y(y^* + η₁ ∇_y ϕ)`.

## Main declarations

- `isProbabilityMeasure_of_hasLaw`, `norm_integral_le_of_integral_sq_le`
- `strongConvexOn_add_mul_norm_sub_sq_of_isWeaklyConvex`
- `isMinOn_dmaxPhi_proximalMap`, `isMinOn_dmaxPhi_slice_of_proximalMap`
- `norm_gradY_le_M`, `norm_gradPhiY_le_M`, `norm_gradPsiZ_le_M`
- `norm_proximal_subgradient_le_M`, `metricProj_argmax_add_smul`

## Source correspondence

From `SLDC_arxiv_v3.tex` (`arXiv:2405.18577v4`):
- Sion saddle optimality and optimal subgradient norm bound (`SLDC_arxiv_v3.tex` L869--922):
  `isMinOn_dmaxPhi_slice_of_proximalMap`, `norm_proximal_subgradient_le_M`,
  `metricProj_argmax_add_smul`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2405_18577

/-! ### Probability Law Helper and Second-Moment Integral Bound -/

section ProbabilityHelpers

/-- Pushforward probability measure under `HasLaw X ν P`. -/
theorem isProbabilityMeasure_of_hasLaw {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Ξ}
    {ν : Measure Ξ} (h : HasLaw X ν P) : IsProbabilityMeasure ν := by
  rw [← h.map_eq]
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 ‹_›

/-- Bochner integrability and `‖∫ f ∂ν‖ ≤ M` from `∫ ‖f‖^2 ∂ν ≤ M^2` (`0 ≤ M`) on a
probability space. -/
theorem norm_integral_le_of_integral_sq_le {Ξ E : Type*} [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {f : Ξ → E} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : AEMeasurable f ν) (hf_int_sq : Integrable (fun η ↦ ‖f η‖ ^ 2) ν)
    (hf_bd : ∫ η, ‖f η‖ ^ 2 ∂ν ≤ M ^ 2) :
    Integrable f ν ∧ ‖∫ η, f η ∂ν‖ ≤ M := by
  obtain ⟨hint_norm, hE_norm⟩ := integrable_and_integral_le_of_integral_sq_le ν hM
    hf_meas.norm hf_int_sq hf_bd
  have hint : Integrable f ν := (integrable_norm_iff hf_meas.aestronglyMeasurable).mp hint_norm
  exact ⟨hint, (norm_integral_le_integral_norm f).trans hE_norm⟩

end ProbabilityHelpers

/-! ### Sion Saddle-Point Optimality and Optimal Subgradient Bounds -/

section SionSaddleAndNormBounds

/-- Adding `μ * ‖u - x‖^2` to a globally `ρ`-weakly convex function yields a
`(2 * μ - ρ)`-strongly convex function on `Set.univ`. -/
theorem strongConvexOn_add_mul_norm_sub_sq_of_isWeaklyConvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ μ : ℝ} {f : E → ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ f) (x : E) :
    StrongConvexOn Set.univ (2 * μ - ρ) (fun u ↦ f u + μ * ‖u - x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hconv : ConvexOn ℝ Set.univ (fun u ↦ f u + (ρ / 2) * ‖u‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.1 hf
  let L : E →ₗ[ℝ] ℝ := (innerSL ℝ ((-2 * μ) • x)).toLinearMap
  have hlin : ConvexOn ℝ Set.univ (fun u ↦ L u + μ * ‖x‖ ^ 2) :=
    (L.convexOn convex_univ).add (convexOn_const _ convex_univ)
  have heq : (fun u ↦ f u + μ * ‖u - x‖ ^ 2 - (2 * μ - ρ) / 2 * ‖u‖ ^ 2) =
      fun u ↦ (f u + (ρ / 2) * ‖u‖ ^ 2) + (L u + μ * ‖x‖ ^ 2) := by
    ext u
    have hLu : L u = (-2 * μ) * ⟪x, u⟫ := by
      change (innerSL ℝ ((-2 * μ) • x)) u = (-2 * μ) * ⟪x, u⟫
      rw [innerSL_apply_apply, real_inner_smul_left]
    rw [hLu, norm_sub_sq_real, real_inner_comm x u]
    ring
  rw [heq]
  exact hconv.add hlin

/-- The proximal subproblem `u ↦ dmaxPhi ϕ Y u + (2 * γ)⁻¹ * ‖u - x‖^2` attains its global
minimum at `TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x`. -/
theorem isMinOn_dmaxPhi_proximalMap {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {ϕ : Hₓ → Hᵧ → ℝ} {gradPhiY : Hₓ → Hᵧ → Hᵧ} {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ : ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ))
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradPhiY x y) y)
    (x : Hₓ) :
    IsMinOn
      (fun u ↦ dmaxPhi ϕ Y u + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2)
      Set.univ
      (TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x) := by
  have hϕ_contY : ∀ u, ContinuousOn (ϕ u) Y := fun u y hy ↦
    (hϕ_derivY u y hy).continuousAt.continuousWithinAt
  have hΦ_wc := isWeaklyConvex_dmaxPhi hY_ne hY_comp hϕ_wc hϕ_contY
  have hΦ_cont := continuous_of_isWeaklyConvex hΦ_wc
  intro u _
  change dmaxPhi ϕ Y (TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x) +
      (2 * (γ : ℝ))⁻¹ * ‖TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x - x‖ ^ 2 ≤
    dmaxPhi ϕ Y u + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2
  have heq := NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ x
  have hle := NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex hΦ_wc hΦ_cont hγ hγϕ x u
  rw [heq, norm_sub_rev x, norm_sub_rev x u, div_eq_inv_mul, div_eq_inv_mul] at hle
  exact hle

/-- **Sion saddle-point optimality** (`SLDC_arxiv_v3.tex` L898): for `xStar = prox_{γ Φ}(x)` and
`yStar = argmax_{y ∈ Y} ϕ(xStar, y)`, `xStar` minimizes `u ↦ ϕ u yStar + (2 * γ)⁻¹ * ‖u - x‖^2`
over `Set.univ`. -/
theorem isMinOn_dmaxPhi_slice_of_proximalMap {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {ϕ : Hₓ → Hᵧ → ℝ} {gradPhiY : Hₓ → Hᵧ → Hᵧ} {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ : ℝ}
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) (hY_conv : Convex ℝ Y)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hμ_ϕ : 0 < μ_ϕ)
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x))
    (hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradPhiY x y) y)
    (y₀ : Hᵧ) (x : Hₓ) :
    let xStar := TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x
    let yStar := uniqueArgmax Y (ϕ xStar) y₀
    IsMinOn (fun u ↦ ϕ u yStar + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2) Set.univ xStar := by
  dsimp only
  set Φ := dmaxPhi ϕ Y
  set xStar := TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x
  set yStar := uniqueArgmax Y (ϕ xStar) y₀
  let L : Hₓ → Hᵧ → ℝ := fun u y ↦ ϕ u y + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.2 hγ
  have hc_pos : 0 < 2 * (2 * (γ : ℝ))⁻¹ - δ_ϕ := by
    have hinv : 2 * (2 * (γ : ℝ))⁻¹ - δ_ϕ = (1 - δ_ϕ * (γ : ℝ)) / (γ : ℝ) := by
      field_simp [hγ'.ne']
    rw [hinv]
    exact div_pos hγϕ hγ'
  have hϕ_contY : ∀ u, ContinuousOn (ϕ u) Y := fun u y hy ↦
    (hϕ_derivY u y hy).continuousAt.continuousWithinAt
  have hcont_x : ∀ y ∈ Y, ContinuousOn (fun u ↦ L u y) Set.univ := fun y hy ↦
    ((continuous_of_isWeaklyConvex (hϕ_wc y hy)).add
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).continuousOn
  have hconv_x : ∀ y ∈ Y, ConvexOn ℝ Set.univ (fun u ↦ L u y) := fun y hy ↦
    (strongConvexOn_add_mul_norm_sub_sq_of_isWeaklyConvex (hϕ_wc y hy) x).convexOn fun r ↦ by
      dsimp only
      exact mul_nonneg (div_nonneg hc_pos.le (by norm_num)) (sq_nonneg r)
  have hcont_y : ∀ u ∈ Set.univ, ContinuousOn (fun y ↦ L u y) Y := fun u _ ↦
    (hϕ_contY u).add continuousOn_const
  have hconc_y : ∀ u ∈ Set.univ, ConcaveOn ℝ Y (fun y ↦ L u y) := fun u _ ↦
    ((hϕ_sc u).concaveOn fun r ↦ mul_nonneg (div_nonneg hμ_ϕ.le (by norm_num))
      (sq_nonneg r)).add (concaveOn_const _ hY_conv)
  obtain ⟨y', hy', hy'_eq⟩ := Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hY_ne hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y
  have hu_ex : ∀ u, ∃! y, y ∈ Y ∧ IsMaxOn (ϕ u) Y y := fun u ↦
    existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne hY_comp.isClosed hμ_ϕ hϕ_sc
      hϕ_derivY u
  have hyStar_mem : yStar ∈ Y := uniqueArgmax_mem (hu_ex xStar)
  have hyStar_max : IsMaxOn (ϕ xStar) Y yStar := isMaxOn_uniqueArgmax (hu_ex xStar)
  have hΦ_eq_sup : ∀ u, (⨆ y ∈ Y, (L u y : EReal)) =
      ((Φ u + (2 * (γ : ℝ))⁻¹ * ‖u - x‖ ^ 2 : ℝ) : EReal) := fun u ↦ by
    set yu := uniqueArgmax Y (ϕ u) y₀
    have hyu_mem : yu ∈ Y := uniqueArgmax_mem (hu_ex u)
    have hyu_max : IsMaxOn (ϕ u) Y yu := isMaxOn_uniqueArgmax (hu_ex u)
    have hΦu : Φ u = ϕ u yu := dmaxPhi_eq_of_isMaxOn hyu_mem hyu_max
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.2 ?_
      dsimp only [L]
      rw [hΦu]
      have hle : ϕ u y ≤ ϕ u yu := hyu_max hy
      linarith
    · refine le_iSup₂_of_le yu hyu_mem (EReal.coe_le_coe_iff.2 ?_)
      dsimp only [L]
      rw [hΦu]
  have hmin_xStar := isMinOn_dmaxPhi_proximalMap (gradPhiY := gradPhiY) hY_ne hY_comp hγ hγϕ
    hϕ_wc hϕ_derivY x
  have hm_eq : (⨅ u ∈ Set.univ, ⨆ y ∈ Y, (L u y : EReal)) = (L xStar yStar : EReal) := by
    have hΦx : Φ xStar = ϕ xStar yStar := dmaxPhi_eq_of_isMaxOn hyStar_mem hyStar_max
    refine le_antisymm ?_ ?_
    · refine iInf₂_le_of_le xStar (mem_univ xStar) ?_
      rw [hΦ_eq_sup xStar, hΦx]
    · refine le_iInf₂ fun u _ ↦ ?_
      rw [hΦ_eq_sup u]
      have hmin_u := hmin_xStar (mem_univ u)
      dsimp only [Set.mem_ofPred_eq] at hmin_u
      dsimp only [L]
      rw [← hΦx]
      exact EReal.coe_le_coe_iff.2 hmin_u
  have hy'_le : (L xStar y' : EReal) ≤ (L xStar yStar : EReal) := by
    refine EReal.coe_le_coe_iff.2 ?_
    dsimp only [L]
    have hle : ϕ xStar y' ≤ ϕ xStar yStar := hyStar_max hy'
    linarith
  have hy'_ge : (L xStar yStar : EReal) ≤ (L xStar y' : EReal) := by
    rw [← hm_eq, ← hy'_eq]
    exact iInf₂_le xStar (mem_univ xStar)
  have hL_eq : L xStar y' = L xStar yStar := EReal.coe_eq_coe_iff.1 (le_antisymm hy'_le hy'_ge)
  have hϕ_eq : ϕ xStar y' = ϕ xStar yStar := by
    linarith [show L xStar y' = ϕ xStar y' + (2 * (γ : ℝ))⁻¹ * ‖xStar - x‖ ^ 2 from rfl,
      show L xStar yStar = ϕ xStar yStar + (2 * (γ : ℝ))⁻¹ * ‖xStar - x‖ ^ 2 from rfl]
  have hy'_max : IsMaxOn (ϕ xStar) Y y' := fun y hy ↦ hϕ_eq.symm ▸ hyStar_max hy
  have hy'_eq_star : y' = yStar := eq_uniqueArgmax_of_isMaxOn (hu_ex xStar) hy' hy'_max
  intro u _
  change L xStar yStar ≤ L u yStar
  rw [← EReal.coe_le_coe_iff]
  calc (L xStar yStar : EReal) = ⨅ w ∈ Set.univ, ⨆ y ∈ Y, (L w y : EReal) := hm_eq.symm
    _ = ⨅ w ∈ Set.univ, (L w y' : EReal) := hy'_eq.symm
    _ = ⨅ w ∈ Set.univ, (L w yStar : EReal) := by rw [hy'_eq_star]
    _ ≤ (L u yStar : EReal) := iInf₂_le u (mem_univ u)

/-- Boundedness of the exact partial gradient `‖gradY x y‖ ≤ M` for `y ∈ Y`, deduced from
unbiasedness and the second-moment bound `E‖gY x y‖^2 ≤ M^2`. -/
theorem norm_gradY_le_M {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [MeasurableSpace Hₓ] [MeasurableSpace Hᵧ] [BorelSpace Hᵧ] [MeasurableSpace Ξ]
    {Y : Set Hᵧ} {M : ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {gY : Hₓ → Hᵧ → Ξ → Hᵧ} {ν : Measure Ξ}
    [IsProbabilityMeasure ν] (hM : 0 ≤ M)
    (h_meas_gY : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gY p.1.1 p.1.2 p.2))
    (h_unbiased_gY : ∀ x, ∀ y ∈ Y, ∫ η, gY x y η ∂ν = gradY x y)
    (h_int_gY : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gY x y η‖ ^ 2) ν)
    (h_bd_gY : ∀ x, ∀ y ∈ Y, ∫ η, ‖gY x y η‖ ^ 2 ∂ν ≤ M ^ 2)
    (x : Hₓ) {y : Hᵧ} (hy : y ∈ Y) :
    ‖gradY x y‖ ≤ M := by
  have hmeas : Measurable (fun η ↦ gY x y η) :=
    h_meas_gY.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  rw [← h_unbiased_gY x y hy]
  exact (norm_integral_le_of_integral_sq_le hM hmeas.aemeasurable
    (h_int_gY x y hy) (h_bd_gY x y hy)).2

/-- Boundedness of `‖gradPhiY x y‖ ≤ M` under `DMaxAssumptions`. -/
theorem norm_gradPhiY_le_M {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (x : Hₓ) {y : Hᵧ} (hy : y ∈ Y) :
    ‖gradPhiY x y‖ ≤ M := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  exact norm_gradY_le_M hAss.hM_nn hAss.h_meas_gPhiY hAss.h_unbiased_gPhiY hAss.h_int_gPhiY
    hAss.h_bd_gPhiY x hy

/-- Boundedness of `‖gradPsiZ x z‖ ≤ M` under `DMaxAssumptions`. -/
theorem norm_gradPsiZ_le_M {Hₓ Hᵧ H_z Ω Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ] [FiniteDimensional ℝ Hᵧ]
    [NormedAddCommGroup H_z] [InnerProductSpace ℝ H_z] [CompleteSpace H_z] [FiniteDimensional ℝ H_z]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [BorelSpace Hᵧ]
    [MeasurableSpace H_z] [BorelSpace H_z]
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {ψ : Hₓ → H_z → ℝ} {Y : Set Hᵧ} {Z : Set H_z} {γ : ℝ≥0}
    {δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M : ℝ}
    {gradPhiY : Hₓ → Hᵧ → Hᵧ} {gradPsiZ : Hₓ → H_z → H_z}
    {gPhiX : Hₓ → Hᵧ → Ξ → Hₓ} {gPhiY : Hₓ → Hᵧ → Ξ → Hᵧ}
    {gPsiX : Hₓ → H_z → Ξ → Hₓ} {gPsiZ : Hₓ → H_z → Ξ → H_z}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} {ν : Measure Ξ}
    (hAss : DMaxAssumptions ϕ ψ Y Z γ δ_ϕ δ_ψ μ_ϕ μ_ψ L_ϕyx L_ψzx F_star M
      gradPhiY gradPsiZ gPhiX gPhiY gPsiX gPsiZ P ξ ν)
    (x : Hₓ) {z : H_z} (hz : z ∈ Z) :
    ‖gradPsiZ x z‖ ≤ M := by
  have : IsProbabilityMeasure ν := isProbabilityMeasure_of_hasLaw (hAss.hξ_law 0)
  exact norm_gradY_le_M hAss.hM_nn hAss.h_meas_gPsiZ hAss.h_unbiased_gPsiZ hAss.h_int_gPsiZ
    hAss.h_bd_gPsiZ x hz

/-- Boundedness of the optimal proximal subgradient `‖γ⁻¹ • (x - prox_{γ Φ}(x))‖ ≤ M`
(`SLDC_arxiv_v3.tex` L891). -/
theorem norm_proximal_subgradient_le_M {Hₓ Hᵧ Ξ : Type*}
    [NormedAddCommGroup Hₓ] [InnerProductSpace ℝ Hₓ] [CompleteSpace Hₓ] [FiniteDimensional ℝ Hₓ]
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    [MeasurableSpace Hₓ] [BorelSpace Hₓ]
    [MeasurableSpace Hᵧ] [MeasurableSpace Ξ]
    {ϕ : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {gX : Hₓ → Hᵧ → Ξ → Hₓ}
    {Y : Set Hᵧ} {γ : ℝ≥0} {δ_ϕ μ_ϕ M : ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hγ : 0 < γ) (hγϕ : 0 < 1 - δ_ϕ * (γ : ℝ)) (hμ_ϕ : 0 < μ_ϕ) (hM : 0 ≤ M)
    (hϕ_wc : ∀ y ∈ Y, NonsmoothOptimization.IsWeaklyConvex δ_ϕ (fun x ↦ ϕ x y))
    (hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x))
    (hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradY x y) y)
    (h_meas_gX : Measurable (fun p : (Hₓ × Hᵧ) × Ξ ↦ gX p.1.1 p.1.2 p.2))
    (h_unbiased_gX : ∀ x, ∀ y ∈ Y, (∫ η, gX x y η ∂ν) ∈ frechetSubgradSet (fun u ↦ ϕ u y) x)
    (h_int_gX : ∀ x, ∀ y ∈ Y, Integrable (fun η ↦ ‖gX x y η‖ ^ 2) ν)
    (h_bd_gX : ∀ x, ∀ y ∈ Y, ∫ η, ‖gX x y η‖ ^ 2 ∂ν ≤ M ^ 2)
    (x : Hₓ) :
    ‖(γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (dmaxPhi ϕ Y z : EReal)) γ x)‖ ≤ M := by
  have hϕ_contY : ∀ u, ContinuousOn (ϕ u) Y := fun u y hy ↦
    (hϕ_derivY u y hy).continuousAt.continuousWithinAt
  have hΦ_wc := isWeaklyConvex_dmaxPhi hY_ne hY_comp hϕ_wc hϕ_contY
  have hmin := isMinOn_dmaxPhi_proximalMap (gradPhiY := gradY) hY_ne hY_comp hγ hγϕ hϕ_wc
    hϕ_derivY x
  obtain ⟨y₀, hy₀⟩ := hY_ne
  have hY_ne' : Y.Nonempty := ⟨y₀, hy₀⟩
  refine norm_proximal_subgradient_le_of_isWeaklyConvex hγ hΦ_wc hmin hM fun u ↦ ?_
  have hu_ex := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne' hY_comp.isClosed hμ_ϕ
    hϕ_sc hϕ_derivY u
  set yu := uniqueArgmax Y (ϕ u) y₀
  have hyu_mem : yu ∈ Y := uniqueArgmax_mem hu_ex
  have hyu_max : IsMaxOn (ϕ u) Y yu := isMaxOn_uniqueArgmax hu_ex
  have hΦu : dmaxPhi ϕ Y u = ϕ u yu := dmaxPhi_eq_of_isMaxOn hyu_mem hyu_max
  have hΦ_ge : ∀ w : Hₓ, ϕ w yu ≤ dmaxPhi ϕ Y w := fun w ↦ by
    have hw_ex := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne' hY_comp.isClosed
      hμ_ϕ hϕ_sc hϕ_derivY w
    rw [dmaxPhi_eq_of_isMaxOn (uniqueArgmax_mem (y₀ := y₀) hw_ex)
      (isMaxOn_uniqueArgmax (y₀ := y₀) hw_ex)]
    exact (isMaxOn_uniqueArgmax (y₀ := y₀) hw_ex) hyu_mem
  set g := ∫ η, gX u yu η ∂ν
  have hg_mem : g ∈ frechetSubgradSet (dmaxPhi ϕ Y) u := by
    rw [mem_frechetSubgradSet_iff]
    intro ε hε
    obtain ⟨δ, hδ, hfre⟩ := mem_frechetSubgradSet_iff.1 (h_unbiased_gX u yu hyu_mem) ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    rw [hΦu]
    exact (hfre w hw).trans (hΦ_ge w)
  have hmeas : Measurable (fun η ↦ gX u yu η) :=
    h_meas_gX.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  have hg_bd : ‖g‖ ≤ M := (norm_integral_le_of_integral_sq_le hM hmeas.aemeasurable
    (h_int_gX u yu hyu_mem) (h_bd_gX u yu hyu_mem)).2
  exact ⟨g, hg_mem, hg_bd⟩

/-- Fixed-point characterization `yStar = P_Y(yStar + η₁ • gradY x yStar)` for `0 ≤ η₁`
(`SLDC_arxiv_v3.tex` L920). -/
theorem metricProj_argmax_add_smul {Hₓ Hᵧ : Type*}
    [NormedAddCommGroup Hᵧ] [InnerProductSpace ℝ Hᵧ] [CompleteSpace Hᵧ]
    {ϕ : Hₓ → Hᵧ → ℝ} {gradY : Hₓ → Hᵧ → Hᵧ} {Y : Set Hᵧ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    {μ_ϕ η₁ : ℝ} (hμ_ϕ : 0 < μ_ϕ) (hη₁ : 0 ≤ η₁)
    (hϕ_sc : ∀ x, StrongConcaveOn Y μ_ϕ (ϕ x))
    (hϕ_derivY : ∀ x, ∀ y ∈ Y, HasGradientAt (ϕ x) (gradY x y) y)
    (y₀ : Hᵧ) (x : Hₓ) :
    let yStar := uniqueArgmax Y (ϕ x) y₀
    yStar = Optimization.metricProj Y (yStar + η₁ • gradY x yStar) := by
  dsimp only
  set yStar := uniqueArgmax Y (ϕ x) y₀
  have hu_ex := existsUnique_isMaxOn_of_hasGradientAt_strongConcaveOn hY_ne hY_closed hμ_ϕ hϕ_sc
    hϕ_derivY x
  have hyStar_mem : yStar ∈ Y := uniqueArgmax_mem hu_ex
  have hyStar_max : IsMaxOn (ϕ x) Y yStar := isMaxOn_uniqueArgmax hu_ex
  have hd := Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.1
    (hϕ_derivY x yStar hyStar_mem)
  have hvi := Optimization.inner_sub_nonpos_of_isMaxOn hY_conv hyStar_max hyStar_mem hd
  refine (Optimization.eq_metricProj_iff hY_ne hY_closed hY_conv).2 ⟨hyStar_mem, fun y hy ↦ ?_⟩
  rw [add_sub_cancel_left, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hη₁ (hvi y hy)

end SionSaddleAndNormBounds

end Papers.arxiv_2405_18577

end
