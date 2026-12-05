module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2406_08938.BregmanL2
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Probability.Moments.Variance
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Variational Duality, Fenchel Differentiability, and Supercoercivity

Real Fenchel conjugates on complete real Hilbert spaces (covering $L^2(\mu)$), Gâteaux
differentiability of $\phi^*$ (`lemma:fenchel_transform_invertible`), $(\nabla\phi)^{-1} =
\nabla\phi^*$, Bregman duality (`lemma:link_bregman_div_grad`), dual relative convexity/smoothness
(`prop:relative_cvx_legendre`), minimizing-sequence convergence
(`lem:inversion_cv_iterees_gradient`), and supercoercivity on $L^2(\mu)$.

## Main declarations
* `fenchelConjReal`, `subdifferential_coe_eq_singleton_gateauxGrad`
* `gateauxDifferentiableAt_fenchelConjReal`, `gateauxGrad_bijective`
* `gateauxBregmanDiv_fenchelConjReal_gateauxGrad`, `relSmooth_fenchelConjReal_iff`,
  `relConvex_fenchelConjReal_iff`
* `tendsto_of_tendsto_isMin_of_isCompact_sublevel`, `isSupercoercive_integral_potential`,
  `interactionEnergy_half_ge_variance`, `isSupercoercive_integral_interaction_centered`

## Source correspondence
`arXiv:2406.08938`: `main.tex` (L157),
`appendix/relative_convexity.tex` (L1–134).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

private lemma concaveOn_inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H) : ConcaveOn ℝ Set.univ (fun x : H ↦ ⟪x, g⟫_ℝ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [inner_add_left, real_inner_smul_left]⟩

private lemma isClosed_toWeakSpace_sublevel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) (a : EReal) :
    IsClosed (toWeakSpace ℝ H '' {z : H | f z ≤ a}) := by
  have hcl : IsClosed {z : H | f z ≤ a} :=
    (lowerSemicontinuous_iff_isClosed_preimage.1 hf.lowerSemicontinuous) a
  have hconv : Convex ℝ {z : H | f z ≤ a} := by
    induction a with
    | top => convert convex_univ using 1; ext z; simp
    | bot =>
      convert convex_empty using 1; ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le_of_gt (bot_lt_iff_ne_bot.2 (hf.ne_bot z))
    | coe r =>
      intro z₁ hz₁ z₂ hz₂ u v hu hv huv
      have h := hf.convex_epigraph (x := (z₁, r)) (y := (z₂, r)) hz₁ hz₂ hu hv huv
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h ⊢
      rwa [show u * r + v * r = r by linear_combination r * huv] at h
  rw [← closure_eq_iff_isClosed, ← hconv.toWeakSpace_closure ℝ, hcl.closure_eq]

private lemma mul_norm_le_quadratic {a b η M r : ℝ} (hη : 0 < η)
    (hr : max 1 ((2 / η) * (M + |a| + b)) ≤ r) : M * r ≤ a - b * r + (η / 2) * r ^ 2 := by
  have h1 : 1 ≤ r := (le_max_left 1 _).trans hr
  have hm :=
    mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hr) (div_nonneg hη.le zero_le_two)
  rw [show (η / 2) * ((2 / η) * (M + |a| + b)) = M + |a| + b by field_simp [hη.ne']] at hm
  have hmulr := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ r)
  have hab : -a ≤ |a| * r := (neg_le_abs a).trans <|
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  nlinarith

/-! ### Real Fenchel Conjugate and Subdifferential Bridge -/

section RealFenchelConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real-valued Fenchel conjugate of `φ : H → ℝ` via `TauCeti.fenchelConjugate`. -/
def fenchelConjReal (φ : H → ℝ) (y : H) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y).toReal

/-- Definitional formula for `fenchelConjReal`. -/
theorem fenchelConjReal_def (φ : H → ℝ) (y : H) : fenchelConjReal φ y =
    (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y).toReal := rfl

/-- Lifting a lower semicontinuous convex function `φ : H → ℝ` to `EReal` lies in `InGamma0`. -/
theorem inGamma0_coe_of_convexOn {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hlsc : LowerSemicontinuous φ) : VariationalAnalysis.InGamma0 (fun x ↦ (φ x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    continuous_coe_real_ereal.comp_lowerSemicontinuous hlsc EReal.coe_strictMono.monotone,
    fun ⟨x₁, _⟩ hx₁ ⟨x₂, _⟩ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  have hc := hconv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hc; nlinarith

section CoerciveConj
variable {φ : H → ℝ} (hγ : VariationalAnalysis.InGamma0 (fun x ↦ (φ x : EReal)))
  (hsc : VariationalAnalysis.IsSupercoercive (fun x ↦ (φ x : EReal)))
include hγ hsc

/-- For supercoercive $\Gamma_0$ `φ : H → ℝ`, `fenchelConjReal φ y` equals `fenchelConjugate`. -/
theorem fenchelConjReal_coe_eq (y : H) :
    (fenchelConjReal φ y : EReal) =
      TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y :=
  EReal.coe_toReal (hγ.fenchelConjugate_ne_top_of_isSupercoercive hsc y)
    (TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (φ 0)) y)

/-- `fenchelConjReal φ` is lower semicontinuous for supercoercive $\Gamma_0$ potentials. -/
theorem lowerSemicontinuous_fenchelConjReal : LowerSemicontinuous (fenchelConjReal φ) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_
  rw [show fenchelConjReal φ ⁻¹' Iic r = (TauCeti.fenchelConjugate (innerₗ H)
      (fun x ↦ (φ x : EReal))) ⁻¹' Iic (r : EReal) from Set.ext fun y ↦ by
    simp only [mem_preimage, mem_Iic, ← fenchelConjReal_coe_eq hγ hsc y, EReal.coe_le_coe_iff]]
  exact (lowerSemicontinuous_iff_isClosed_preimage.1
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun x ↦ (φ x : EReal)))) (r : EReal)

/-- `fenchelConjReal φ` is convex on `Set.univ` for supercoercive $\Gamma_0$ potentials. -/
theorem convexOn_fenchelConjReal : ConvexOn ℝ Set.univ (fenchelConjReal φ) := by
  have hdom : {y : H | TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y ≠ ⊤} =
      Set.univ := eq_univ_of_forall (hγ.fenchelConjugate_ne_top_of_isSupercoercive hsc)
  have hconv := TauCeti.convexOn_toReal
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)))
    (fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (φ 0)) y)
  rwa [hdom] at hconv

/-- Real Fenchel–Young inequality for `fenchelConjReal`. -/
theorem le_add_fenchelConjReal (x y : H) : ⟪x, y⟫_ℝ ≤ φ x + fenchelConjReal φ y := by
  have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ H)
    (EReal.coe_ne_top (φ x)) (hγ.fenchelConjugate_ne_top_of_isSupercoercive hsc y)
  rw [fenchelConjReal_def]; simpa only [innerₗ_apply_apply, EReal.toReal_coe] using h

end CoerciveConj
end RealFenchelConjugate

section CompleteSubdiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For convex `φ : H → ℝ` Gâteaux differentiable at `x`, `gateauxGrad φ x ∈ ∂φ(x)`. -/
theorem mem_subdifferential_coe_gateauxGrad {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {x : H} (hx : GateauxDifferentiableAt ℝ φ x) :
    gateauxGrad φ x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]; intro z; rw [innerₗ_apply_apply, real_inner_comm]
  let g : ℝ → ℝ := fun t ↦ φ (x + t • (z - x))
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ by
    have hcomb : x + (u • a + v • b) • (z - x) =
        u • (x + a • (z - x)) + v • (x + b • (z - x)) := by
      calc x + (u • a + v • b) • (z - x)
          = (u + v) • x + (u * a + v * b) • (z - x) := by rw [huv, one_smul]; rfl
        _ = u • (x + a • (z - x)) + v • (x + b • (z - x)) := by module
    dsimp only [g]; rw [hcomb]; exact hconv.2 (mem_univ _) (mem_univ _) hu hv huv⟩
  have hslope := hg_conv.le_slope_of_hasDerivWithinAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one (by simpa only [g, innerSL_apply_apply] using
      (hasGateauxDerivAt_innerSL_gateauxGrad hx (z - x)).hasDerivWithinAt (s := Set.univ))
  simp only [slope_def_field, g, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero,
    div_one] at hslope; linarith

/-- Any subgradient of `φ : H → ℝ` at a Gâteaux-differentiable point `x` equals
`gateauxGrad φ x`. -/
theorem eq_gateauxGrad_of_mem_subdifferential_coe {φ : H → ℝ} {x y : H}
    (hx : GateauxDifferentiableAt ℝ φ x)
    (hy : y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x) :
    y = gateauxGrad φ x := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hy
  have hle : ∀ v : H, ⟪v, y⟫_ℝ ≤ ⟪gateauxGrad φ x, v⟫_ℝ := fun v ↦ ge_of_tendsto
    (by simpa only [smul_eq_mul, innerSL_apply_apply] using
      (hasGateauxDerivAt_innerSL_gateauxGrad hx v).tendsto_slope_zero_right)
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      have hz := hy (x + t • v)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hz
      rw [← div_eq_inv_mul, le_div_iff₀' ht]; linarith)
  have heq : ⟪y - gateauxGrad φ x, y - gateauxGrad φ x⟫_ℝ = 0 := by
    have h1 := hle (y - gateauxGrad φ x); have h2 := hle (-(y - gateauxGrad φ x))
    rw [inner_neg_left, inner_neg_right] at h2; rw [inner_sub_left]
    linarith [real_inner_comm y (y - gateauxGrad φ x)]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 heq)

/-- For a convex `φ : H → ℝ` Gâteaux differentiable at `x`, `∂φ(x) = {gateauxGrad φ x}`. -/
theorem subdifferential_coe_eq_singleton_gateauxGrad {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {x : H} (hx : GateauxDifferentiableAt ℝ φ x) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x = {gateauxGrad φ x} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨mem_subdifferential_coe_gateauxGrad hconv hx,
    fun _ hy ↦ eq_gateauxGrad_of_mem_subdifferential_coe hx hy⟩

/-- Fenchel–Young equality `φ^*(∇ φ T) = ⟪T, ∇ φ T⟫ - φ T` for Gâteaux-differentiable `φ`. -/
theorem fenchelConjReal_gateauxGrad {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {T : H} (hT : GateauxDifferentiableAt ℝ φ T) :
    fenchelConjReal φ (gateauxGrad φ T) = ⟪T, gateauxGrad φ T⟫_ℝ - φ T := by
  have heq := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H)
    (mem_subdifferential_coe_gateauxGrad hconv hT)
  rw [EReal.toReal_coe, innerₗ_apply_apply] at heq
  change φ T + fenchelConjReal φ (gateauxGrad φ T) = ⟪T, gateauxGrad φ T⟫_ℝ at heq; linarith

end CompleteSubdiff

/-! ### Gâteaux Differentiability of the Fenchel Conjugate and Gradient Inversion -/

section Coercivity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_norm_le_of_sub_inner_le {φ : H → ℝ}
    (hsuper : VariationalAnalysis.IsSupercoercive (fun x ↦ (φ x : EReal))) (R₀ C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x h : H, ‖h‖ ≤ R₀ → φ x - ⟪x, h⟫_ℝ ≤ C → ‖x‖ ≤ B := by
  obtain ⟨R, hR⟩ := hsuper (max R₀ 0 + 1)
  refine ⟨max R (max C 0) + 1, by positivity, fun x h hh hle ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hfx := EReal.coe_le_coe_iff.1 (hR x (by linarith [le_max_left R (max C 0)]))
  have hcs := (le_abs_self ⟪x, h⟫_ℝ).trans (abs_real_inner_le_norm x h)
  have hhr := mul_le_mul_of_nonneg_left (hh.trans (le_max_left R₀ 0)) (norm_nonneg x)
  linarith [le_max_right R (max C 0), le_max_left C 0]

private lemma inGamma0_sub_inner {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hlsc : LowerSemicontinuous φ) (g : H) :
    VariationalAnalysis.InGamma0 (fun x : H ↦ ((φ x - ⟪x, g⟫_ℝ : ℝ) : EReal)) := by
  refine inGamma0_coe_of_convexOn (hconv.sub (concaveOn_inner_right g)) fun x y (hy : _ < _) ↦ ?_
  let ε : ℝ := (φ x - ⟪x, g⟫_ℝ - y) / 2
  have h1 : ∀ᶠ z in 𝓝 x, φ x - ε < φ z := hlsc x (φ x - ε) (by dsimp only [ε]; linarith)
  have hcont : Continuous (fun z : H ↦ ⟪z, g⟫_ℝ) := continuous_id.inner continuous_const
  have h2 : ∀ᶠ z in 𝓝 x, ⟪z, g⟫_ℝ < ⟪x, g⟫_ℝ + ε :=
    hcont.tendsto x (Iio_mem_nhds (by dsimp only [ε]; linarith))
  filter_upwards [h1, h2] with z hz1 hz2; dsimp only [ε] at *; linarith

/-- If `φ : H → ℝ` is supercoercive, then `x ↦ φ x - ⟪x, g⟫_ℝ` is coercive for every `g : H`. -/
theorem isCoercive_sub_inner {φ : H → ℝ}
    (hsuper : VariationalAnalysis.IsSupercoercive (fun x ↦ (φ x : EReal))) (g : H) :
    VariationalAnalysis.IsCoercive (fun x : H ↦ ((φ x - ⟪x, g⟫_ℝ : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]; intro M
  obtain ⟨B, _, hB⟩ := exists_norm_le_of_sub_inner_le hsuper ‖g‖ M
  refine ⟨B + 1, fun x hx ↦ EReal.coe_le_coe_iff.2 ?_⟩
  by_contra hlt; push Not at hlt; linarith [hB x g le_rfl hlt.le]

end Coercivity

section Differentiability
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `x₀` minimizes `x ↦ φ x - ⟪x, g⟫_ℝ`, then $\partial \phi^*(g) = \{x_0\}$. -/
theorem subdifferential_fenchelConjugate_eq_singleton_of_isMinOn {φ : H → ℝ}
    (hsc : StrictConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ) {g x₀ : H}
    (hmin : IsMinOn (fun x ↦ φ x - ⟪x, g⟫_ℝ) Set.univ x₀) :
    TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (φ z : EReal))) g = {x₀} := by
  have hγ := inGamma0_coe_of_convexOn hsc.convexOn hlsc
  have hx₀ : x₀ ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (φ z : EReal))) g := by
    rw [hγ.mem_subdifferential_fenchelConjugate_iff,
      TauCeti.mem_subdifferential_coe_iff_isMinOn_sub]
    simpa only [innerₗ_apply_apply] using hmin
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hx₀, fun x₁ hx₁ ↦ ?_⟩
  rw [hγ.mem_subdifferential_fenchelConjugate_iff] at hx₁ hx₀
  exact hsc.eq_of_mem_subdifferential (innerₗ H) (mem_univ x₁) (mem_univ x₀) hx₁ hx₀

section StrictLscSuper
variable {φ : H → ℝ} (hsc : StrictConvexOn ℝ Set.univ φ) (hlsc : LowerSemicontinuous φ)
  (hsuper : VariationalAnalysis.IsSupercoercive (fun x ↦ (φ x : EReal)))
include hsc hlsc hsuper

/-- For a strictly convex, lower semicontinuous, supercoercive potential `φ : H → ℝ`,
`x ↦ φ x - ⟪x, g⟫_ℝ` admits a unique global minimizer for every `g : H`. -/
theorem existsUnique_isMinOn_sub_inner (g : H) :
    ∃! x₀ : H, IsMinOn (fun x ↦ φ x - ⟪x, g⟫_ℝ) Set.univ x₀ := by
  obtain ⟨x₀, hx₀⟩ := (inGamma0_sub_inner hsc.convexOn hlsc g).exists_isMinOn_of_isCoercive
    (isCoercive_sub_inner hsuper g)
  exact ⟨x₀, fun x hx ↦ EReal.coe_le_coe_iff.1 (hx₀ hx), fun x₁ hx₁ ↦
    (hsc.sub_concaveOn (concaveOn_inner_right g)).eq_of_isMinOn
      hx₁ (fun x hx ↦ EReal.coe_le_coe_iff.1 (hx₀ hx)) (mem_univ x₁) (mem_univ x₀)⟩

/-- For strictly convex lsc supercoercive `φ : H → ℝ`, $\partial \phi^*(g)$ is a singleton. -/
theorem existsUnique_mem_subdifferential_fenchelConjugate (g : H) :
    ∃! x₀ : H, x₀ ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (φ z : EReal))) g :=
  let ⟨x₀, hmin, _⟩ := existsUnique_isMinOn_sub_inner hsc hlsc hsuper g
  let hsub := subdifferential_fenchelConjugate_eq_singleton_of_isMinOn hsc hlsc hmin
  ⟨x₀, hsub ▸ mem_singleton x₀, fun _ hx₁ ↦ mem_singleton_iff.1 (hsub ▸ hx₁)⟩

/-- Explicit Gâteaux derivative of `fenchelConjReal φ` at `g` via minimizer `x₀`. -/
theorem hasGateauxDerivAt_fenchelConjReal_of_isMinOn {g x₀ : H}
    (hmin : IsMinOn (fun x ↦ φ x - ⟪x, g⟫_ℝ) Set.univ x₀) :
    HasGateauxDerivAt (fenchelConjReal φ) (innerSL ℝ x₀) g := by
  have hγ := inGamma0_coe_of_convexOn hsc.convexOn hlsc
  let φs := TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (φ z : EReal))
  have hsub₀ : x₀ ∈ TauCeti.subdifferential (innerₗ H) φs g :=
    subdifferential_fenchelConjugate_eq_singleton_of_isMinOn hsc hlsc hmin ▸ mem_singleton _
  intro v
  let x : ℝ → H := fun t ↦ (existsUnique_isMinOn_sub_inner hsc hlsc hsuper (g + t • v)).choose
  have hx_min : ∀ t : ℝ, IsMinOn (fun z ↦ φ z - ⟪z, g + t • v⟫_ℝ) Set.univ (x t) :=
    fun t ↦ (existsUnique_isMinOn_sub_inner hsc hlsc hsuper (g + t • v)).choose_spec.1
  have hx_sub : ∀ t : ℝ, x t ∈ TauCeti.subdifferential (innerₗ H) φs (g + t • v) := fun t ↦
    subdifferential_fenchelConjugate_eq_singleton_of_isMinOn hsc hlsc (hx_min t) ▸ mem_singleton _
  obtain ⟨B, _, hB⟩ := exists_norm_le_of_sub_inner_le hsuper (‖g‖ + ‖v‖) (φ 0)
  have hx_bound : ∀ t : ℝ, |t| ≤ 1 → ‖x t‖ ≤ B := fun t ht ↦ by
    have h0 : φ (x t) - ⟪x t, g + t • v⟫_ℝ ≤ φ 0 - ⟪0, g + t • v⟫_ℝ := hx_min t (mem_univ 0)
    rw [inner_zero_left, sub_zero] at h0
    refine hB (x t) (g + t • v) ((norm_add_le g _).trans ?_) h0
    rw [norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg v]
  let e := toWeakSpace ℝ H
  have hK : IsCompact (e '' Metric.closedBall (0 : H) B) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 B
  have hmemK : ∀ᶠ t in 𝓝[≠] (0 : ℝ), e (x t) ∈ e '' Metric.closedBall (0 : H) B := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)]
      with t ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    exact ⟨x t, by rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bound t ht, rfl⟩
  have hweak_tendsto : Tendsto (fun t ↦ e (x t)) (𝓝[≠] 0) (𝓝 (e x₀)) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt hmemK fun u₀ _ hu₀ ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : H, e y = u₀ := ⟨e.symm u₀, e.apply_symm_apply u₀⟩
    have hle_eps : ∀ ε > (0 : ℝ), φ y - ⟪y, g⟫_ℝ ≤ φ x₀ - ⟪x₀, g⟫_ℝ + ε := fun ε hε ↦ by
      let M : ℝ := (B + ‖x₀‖) * ‖v‖ + 1; have hM : 0 < M := by positivity
      let c : ℝ := φ x₀ - ⟪x₀, g⟫_ℝ + ε
      let S : Set H := {z : H | ((φ z - ⟪z, g⟫_ℝ : ℝ) : EReal) ≤ (c : EReal)}
      have hfreq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), e (x t) ∈ e '' S := by
        filter_upwards [nhdsWithin_le_nhds
          (Metric.closedBall_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hε hM)))] with t ht
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
        have hx0 : φ (x t) - ⟪x t, g + t • v⟫_ℝ ≤ φ x₀ - ⟪x₀, g + t • v⟫_ℝ :=
          hx_min t (mem_univ x₀)
        have hdiff : φ (x t) - ⟪x t, g⟫_ℝ ≤ φ x₀ - ⟪x₀, g⟫_ℝ + t * ⟪x t - x₀, v⟫_ℝ := by
          simp only [inner_add_right, real_inner_smul_right] at hx0; rw [inner_sub_left]; linarith
        have hcs : |⟪x t - x₀, v⟫_ℝ| ≤ M := by
          have := (abs_real_inner_le_norm (x t - x₀) v).trans <| mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (add_le_add (hx_bound t (ht.trans (min_le_left 1 _)))
            le_rfl)) (norm_nonneg v)
          linarith
        have hnd : |t * ⟪x t - x₀, v⟫_ℝ| ≤ ε := (abs_mul _ _).trans_le <|
          (mul_le_mul (ht.trans (min_le_right 1 _)) hcs (abs_nonneg _)
            (div_pos hε hM).le).trans_eq (div_mul_cancel₀ ε hM.ne')
        refine mem_image_of_mem e ?_
        dsimp only [S, mem_ofPred_eq]; rw [EReal.coe_le_coe_iff]; linarith [(abs_le.1 hnd).2]
      have hu₀' : ClusterPt (e y) (map (fun t ↦ e (x t)) (𝓝[≠] 0)) := hu₀
      have hcl : e y ∈ closure (e '' S) := mem_closure_iff_clusterPt.2
        (hu₀'.mono (le_principal_iff.2 (show e '' S ∈ map (fun t ↦ e (x t)) (𝓝[≠] 0) from hfreq)))
      rw [(isClosed_toWeakSpace_sublevel (inGamma0_sub_inner hsc.convexOn hlsc g)
        (c : EReal)).closure_eq] at hcl
      rcases hcl with ⟨z, hz, hze⟩; rw [← e.injective hze]
      dsimp only [S, mem_ofPred_eq] at hz; rwa [EReal.coe_le_coe_iff] at hz
    exact congrArg e ((hsc.sub_concaveOn (concaveOn_inner_right g)).eq_of_isMinOn
      (fun z hz ↦ (le_of_forall_pos_le_add hle_eps).trans (hmin hz))
      hmin (mem_univ y) (mem_univ x₀))
  have hinner_tendsto : Tendsto (fun t ↦ ⟪x t, v⟫_ℝ) (𝓝[≠] 0) (𝓝 ⟪x₀, v⟫_ℝ) := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak_tendsto) (innerSL ℝ v)
  have hbound_slope : ∀ t : ℝ, t ≠ 0 →
      |t⁻¹ * (fenchelConjReal φ (g + t • v) - fenchelConjReal φ g) - ⟪x₀, v⟫_ℝ| ≤
        |⟪x t, v⟫_ℝ - ⟪x₀, v⟫_ℝ| := fun t ht0 ↦ by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub₀
      (hγ.fenchelConjugate_ne_top_of_isSupercoercive hsuper (g + t • v))
    have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hx_sub t)
      (hγ.fenchelConjugate_ne_top_of_isSupercoercive hsuper g)
    rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_smul_left, real_inner_comm] at h1
    rw [innerₗ_apply_apply, sub_add_cancel_left, inner_neg_left, real_inner_smul_left,
      real_inner_comm] at h2
    change fenchelConjReal φ g + t * ⟪x₀, v⟫_ℝ ≤ fenchelConjReal φ (g + t • v) at h1
    change fenchelConjReal φ (g + t • v) + -(t * ⟪x t, v⟫_ℝ) ≤ fenchelConjReal φ g at h2
    let q := t⁻¹ * (fenchelConjReal φ (g + t • v) - fenchelConjReal φ g)
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · have hlo : ⟪x t, v⟫_ℝ ≤ q := by
        dsimp [q]; rw [← div_eq_inv_mul, le_div_iff_of_neg ht]; linarith
      have hhi : q ≤ ⟪x₀, v⟫_ℝ := by
        dsimp [q]; rw [← div_eq_inv_mul, div_le_iff_of_neg ht]; linarith
      rw [abs_of_nonpos (sub_nonpos.2 hhi), abs_of_nonpos (sub_nonpos.2 (hlo.trans hhi))]
      linarith
    · have hlo : ⟪x₀, v⟫_ℝ ≤ q := by dsimp [q]; rw [← div_eq_inv_mul, le_div_iff₀ ht]; linarith
      have hhi : q ≤ ⟪x t, v⟫_ℝ := by dsimp [q]; rw [← div_eq_inv_mul, div_le_iff₀ ht]; linarith
      rw [abs_of_nonneg (sub_nonneg.2 hlo), abs_of_nonneg (sub_nonneg.2 (hlo.trans hhi))]
      linarith
  rw [hasLineDerivAt_iff_tendsto_slope_zero]
  have hdiff_tendsto : Tendsto
      (fun t : ℝ ↦ t⁻¹ * (fenchelConjReal φ (g + t • v) - fenchelConjReal φ g) - ⟪x₀, v⟫_ℝ)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_nhdsWithin_of_forall hbound_slope)
      (by simpa only [sub_self, abs_zero] using (hinner_tendsto.sub_const ⟪x₀, v⟫_ℝ).abs)
  simpa only [smul_eq_mul, innerSL_apply_apply, sub_add_cancel, zero_add] using
    hdiff_tendsto.add_const ⟪x₀, v⟫_ℝ

/-- **Lemma (`lemma:fenchel_transform_invertible`)**: If `φ : H → ℝ` is strictly convex, lower
semicontinuous, and supercoercive on a complete real Hilbert space `H`, then `fenchelConjReal φ`
is everywhere Gâteaux differentiable. -/
theorem gateauxDifferentiableAt_fenchelConjReal (g : H) :
    GateauxDifferentiableAt ℝ (fenchelConjReal φ) g :=
  let ⟨_, hmin, _⟩ := existsUnique_isMinOn_sub_inner hsc hlsc hsuper g
  (hasGateauxDerivAt_fenchelConjReal_of_isMinOn hsc hlsc hsuper hmin).gateauxDifferentiableAt

/-- `gateauxGrad (fenchelConjReal φ) g` is the unique minimizer of `x ↦ φ x - ⟪x, g⟫_ℝ`. -/
theorem gateauxGrad_fenchelConjReal_eq_of_isMinOn {g x₀ : H}
    (hmin : IsMinOn (fun x ↦ φ x - ⟪x, g⟫_ℝ) Set.univ x₀) :
    gateauxGrad (fenchelConjReal φ) g = x₀ :=
  gateauxGrad_eq_of_hasGateauxDerivAt
    (hasGateauxDerivAt_fenchelConjReal_of_isMinOn hsc hlsc hsuper hmin)

/-- `gateauxGrad (fenchelConjReal φ) g` belongs to $\partial \phi^*(g)$. -/
theorem gateauxGrad_fenchelConjReal_mem_subdifferential (g : H) :
    gateauxGrad (fenchelConjReal φ) g ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (φ z : EReal))) g := by
  obtain ⟨x₀, hmin, -⟩ := existsUnique_isMinOn_sub_inner hsc hlsc hsuper g
  rw [gateauxGrad_fenchelConjReal_eq_of_isMinOn hsc hlsc hsuper hmin,
    subdifferential_fenchelConjugate_eq_singleton_of_isMinOn hsc hlsc hmin]
  exact mem_singleton x₀

end StrictLscSuper

section GateauxInversion
variable {φ : H → ℝ} (hsc : StrictConvexOn ℝ Set.univ φ)
  (hsuper : VariationalAnalysis.IsSupercoercive (fun x ↦ (φ x : EReal)))
  (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
include hsc hsuper hφ

/-- `gateauxDifferentiableAt_fenchelConjReal` for everywhere Gâteaux-differentiable potentials. -/
theorem gateauxDifferentiableAt_fenchelConjReal_of_gateaux (g : H) :
    GateauxDifferentiableAt ℝ (fenchelConjReal φ) g :=
  gateauxDifferentiableAt_fenchelConjReal hsc
    (lowerSemicontinuous_of_convexOn_gateaux hsc.convexOn hφ) hsuper g

/-- Left inverse identity $\nabla \phi^* (\nabla \phi (T)) = T$. -/
theorem gateauxGrad_fenchelConjReal_comp (T : H) :
    gateauxGrad (fenchelConjReal φ) (gateauxGrad φ T) = T := by
  have hmem := mem_subdifferential_coe_gateauxGrad hsc.convexOn (hφ T)
  rw [TauCeti.mem_subdifferential_coe_iff_isMinOn_sub] at hmem
  exact gateauxGrad_fenchelConjReal_eq_of_isMinOn hsc
    (lowerSemicontinuous_of_convexOn_gateaux hsc.convexOn hφ) hsuper
    (by simpa only [innerₗ_apply_apply] using hmem)

/-- Right inverse identity $\nabla \phi (\nabla \phi^* (g)) = g$. -/
theorem gateauxGrad_comp_fenchelConjReal (g : H) :
    gateauxGrad φ (gateauxGrad (fenchelConjReal φ) g) = g := by
  have hlsc := lowerSemicontinuous_of_convexOn_gateaux hsc.convexOn hφ
  have hmem := gateauxGrad_fenchelConjReal_mem_subdifferential hsc hlsc hsuper g
  rw [(inGamma0_coe_of_convexOn hsc.convexOn hlsc).mem_subdifferential_fenchelConjugate_iff,
    subdifferential_coe_eq_singleton_gateauxGrad hsc.convexOn
      (hφ (gateauxGrad (fenchelConjReal φ) g)), mem_singleton_iff] at hmem
  exact hmem.symm

/-- `gateauxGrad φ : H → H` is bijective with inverse `gateauxGrad (fenchelConjReal φ)`. -/
theorem gateauxGrad_bijective : Function.Bijective (gateauxGrad φ) :=
  Function.bijective_iff_has_inverse.2 ⟨gateauxGrad (fenchelConjReal φ),
    gateauxGrad_fenchelConjReal_comp hsc hsuper hφ,
    gateauxGrad_comp_fenchelConjReal hsc hsuper hφ⟩

end GateauxInversion
end Differentiability

section StrongConvexConjugate

/-- An `η`-strongly convex function with `0 < η` on `Set.univ` is strictly convex. -/
theorem strictConvexOn_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V : H → ℝ} {η : ℝ} (hη : 0 < η)
    (hV : StrongConvexOn Set.univ η V) : StrictConvexOn ℝ Set.univ V :=
  hV.strictConvexOn hη

/-- An `η`-strongly convex function (`0 < η`) differentiable at `0` is supercoercive. -/
theorem isSupercoercive_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V : H → ℝ} {η : ℝ} (hη : 0 < η)
    (hV : StrongConvexOn Set.univ η V) (hV0 : DifferentiableAt ℝ V 0) :
    VariationalAnalysis.IsSupercoercive (fun x : H ↦ (V x : EReal)) := fun M ↦ by
  refine ⟨max 1 ((2 / η) * (M + |V 0| + ‖fderiv ℝ V 0‖)), fun x hx ↦ ?_⟩
  have hpt : V 0 + fderiv ℝ V 0 x + η / 2 * ‖x‖ ^ 2 ≤ V x := by
    have h := hV.add_add_le_of_hasFDerivWithinAt (mem_univ (0 : H)) (mem_univ x)
      hV0.hasFDerivAt.hasFDerivWithinAt
    rwa [sub_zero] at h
  have hle : |fderiv ℝ V 0 x| ≤ ‖fderiv ℝ V 0‖ * ‖x‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ V 0).le_opNorm x
  have hop : -(‖fderiv ℝ V 0‖ * ‖x‖) ≤ fderiv ℝ V 0 x := (abs_le.1 hle).1
  exact EReal.coe_le_coe_iff.2 (by linarith [mul_norm_le_quadratic hη hx])

/-- Differentiable `η`-strongly convex `V` satisfies
`η * ‖x₁ - x₂‖ ^ 2 ≤ ⟪∇V x₁ - ∇V x₂, x₁ - x₂⟫_ℝ`. -/
theorem strongMonotone_gradient_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V : H → ℝ} {η : ℝ}
    (hV : StrongConvexOn Set.univ η V) (hV_diff : Differentiable ℝ V) (x₁ x₂ : H) :
    η * ‖x₁ - x₂‖ ^ 2 ≤ ⟪gradient V x₁ - gradient V x₂, x₁ - x₂⟫_ℝ := by
  have hsecant : ∀ a b : H, V a + ⟪gradient V a, b - a⟫_ℝ + η / 2 * ‖b - a‖ ^ 2 ≤ V b :=
    fun a b ↦ by
      have h := hV.add_add_le_of_hasFDerivWithinAt (mem_univ a) (mem_univ b)
        (hV_diff a).hasFDerivAt.hasFDerivWithinAt
      rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at h
  have h1 := hsecant x₁ x₂
  have h2 := hsecant x₂ x₁
  have h1_neg : ⟪gradient V x₁, x₂ - x₁⟫_ℝ = -⟪gradient V x₁, x₁ - x₂⟫_ℝ := by
    rw [← neg_sub x₁ x₂, inner_neg_right]
  rw [norm_sub_rev x₂ x₁, h1_neg] at h1
  rw [inner_sub_left]
  linarith

/-- For a differentiable `η`-strongly convex potential `V` (`0 < η`) on a complete real inner
product space, `fenchelConjReal V` is everywhere Fréchet differentiable with
`gradient (fenchelConjReal V) = gateauxGrad (fenchelConjReal V)`, globally inverse to
`gradient V`, `η⁻¹`-Lipschitz, and continuous. -/
theorem hasGradientAt_fenchelConjReal_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {V : H → ℝ} {η : ℝ} (hη : 0 < η)
    (hV : StrongConvexOn Set.univ η V) (hV_diff : Differentiable ℝ V) :
    (∀ y : H, HasGradientAt (fenchelConjReal V) (gateauxGrad (fenchelConjReal V) y) y) ∧
    (∀ y : H, gradient (fenchelConjReal V) y = gateauxGrad (fenchelConjReal V) y) ∧
    (∀ x : H, gradient (fenchelConjReal V) (gradient V x) = x) ∧
    (∀ y : H, gradient V (gradient (fenchelConjReal V) y) = y) ∧
    (∀ y₁ y₂ : H, ‖gradient (fenchelConjReal V) y₁ - gradient (fenchelConjReal V) y₂‖ ≤
      η⁻¹ * ‖y₁ - y₂‖) ∧
    Continuous (gradient (fenchelConjReal V)) := by
  have hV_strict : StrictConvexOn ℝ Set.univ V := hV.strictConvexOn hη
  have hV_conv : ConvexOn ℝ Set.univ V := hV_strict.convexOn
  have hV_sup : VariationalAnalysis.IsSupercoercive (fun x : H ↦ (V x : EReal)) :=
    isSupercoercive_of_strongConvexOn hη hV (hV_diff 0)
  have hV_gd : ∀ x : H, GateauxDifferentiableAt ℝ V x :=
    fun x ↦ (hV_diff x).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt
  have hV_γ : VariationalAnalysis.InGamma0 (fun x : H ↦ (V x : EReal)) :=
    inGamma0_coe_of_convexOn hV_conv hV_diff.continuous.lowerSemicontinuous
  let g : H → H := gateauxGrad (fenchelConjReal V)
  have hleft : ∀ x : H, g (gradient V x) = x := fun x ↦ by
    dsimp only [g]
    rw [← gateauxGrad_eq_gradient (hV_diff x)]
    exact gateauxGrad_fenchelConjReal_comp hV_strict hV_sup hV_gd x
  have hright : ∀ y : H, gradient V (g y) = y := fun y ↦ by
    dsimp only [g]
    rw [← gateauxGrad_eq_gradient (hV_diff (gateauxGrad (fenchelConjReal V) y))]
    exact gateauxGrad_comp_fenchelConjReal hV_strict hV_sup hV_gd y
  have hlip : ∀ y₁ y₂ : H, ‖g y₁ - g y₂‖ ≤ η⁻¹ * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    by_cases hd : ‖g y₁ - g y₂‖ = 0
    · rw [hd]; exact mul_nonneg (inv_nonneg.2 hη.le) (norm_nonneg _)
    · have hd_pos : 0 < ‖g y₁ - g y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      have hm := strongMonotone_gradient_of_strongConvexOn hV hV_diff (g y₁) (g y₂)
      rw [hright y₁, hright y₂] at hm
      have hcs : η * ‖g y₁ - g y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖g y₁ - g y₂‖ :=
        hm.trans (real_inner_le_norm (y₁ - y₂) (g y₁ - g y₂))
      have hmul : η * ‖g y₁ - g y₂‖ * ‖g y₁ - g y₂‖ ≤ ‖y₁ - y₂‖ * ‖g y₁ - g y₂‖ := by
        linarith [show η * ‖g y₁ - g y₂‖ ^ 2 = η * ‖g y₁ - g y₂‖ * ‖g y₁ - g y₂‖ by ring]
      have hηd : η * ‖g y₁ - g y₂‖ ≤ ‖y₁ - y₂‖ := (mul_le_mul_iff_left₀ hd_pos).1 hmul
      rw [← div_eq_inv_mul, le_div_iff₀' hη]
      exact hηd
  have hval : ∀ y : H, fenchelConjReal V y = ⟪g y, y⟫_ℝ - V (g y) := fun y ↦ by
    have h1 := fenchelConjReal_gateauxGrad hV_conv (hV_gd (g y))
    rw [gateauxGrad_eq_gradient (hV_diff (g y)), hright y] at h1
    exact h1
  have hgrad : ∀ y : H, HasGradientAt (fenchelConjReal V) (g y) y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : H) (mul_pos hc hη)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hlo0 := le_add_fenchelConjReal hV_γ hV_sup (g y) (y + h)
    have hhi0 := le_add_fenchelConjReal hV_γ hV_sup (g (y + h)) y
    have hvy := hval y
    have hvyh := hval (y + h)
    have hinner1 : ⟪g y, y + h⟫_ℝ = ⟪g y, y⟫_ℝ + ⟪g y, h⟫_ℝ := inner_add_right _ _ _
    have hinner2 : ⟪g (y + h), y + h⟫_ℝ = ⟪g (y + h), y⟫_ℝ + ⟪g (y + h), h⟫_ℝ :=
      inner_add_right _ _ _
    have hdiff_ge : 0 ≤ fenchelConjReal V (y + h) - fenchelConjReal V y -
        (InnerProductSpace.toDual ℝ H (g y)) h := by
      rw [InnerProductSpace.toDual_apply_apply]
      linarith
    have hdiff_le : fenchelConjReal V (y + h) - fenchelConjReal V y -
        (InnerProductSpace.toDual ℝ H (g y)) h ≤ ⟪g (y + h) - g y, h⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, inner_sub_left]
      linarith
    have hlip_h : ‖g (y + h) - g y‖ ≤ η⁻¹ * ‖h‖ := by
      simpa only [add_sub_cancel_left] using hlip (y + h) y
    have hcs_h : ⟪g (y + h) - g y, h⟫_ℝ ≤ (η⁻¹ * ‖h‖) * ‖h‖ :=
      (real_inner_le_norm (g (y + h) - g y) h).trans
        (mul_le_mul_of_nonneg_right hlip_h (norm_nonneg h))
    have hc_h : η⁻¹ * ‖h‖ ≤ c := by
      rw [← div_eq_inv_mul, div_le_iff₀' hη]
      linarith
    have hbound : fenchelConjReal V (y + h) - fenchelConjReal V y -
        (InnerProductSpace.toDual ℝ H (g y)) h ≤ c * ‖h‖ :=
      hdiff_le.trans (hcs_h.trans (mul_le_mul_of_nonneg_right hc_h (norm_nonneg h)))
    rw [Real.norm_eq_abs, abs_of_nonneg hdiff_ge]
    exact hbound
  have hgrad_eq : ∀ y : H, gradient (fenchelConjReal V) y = g y :=
    fun y ↦ (hgrad y).gradient
  have hcont : Continuous (gradient (fenchelConjReal V)) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε * η, mul_pos hε hη, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    rw [hgrad_eq z, hgrad_eq y]
    calc ‖g z - g y‖ ≤ η⁻¹ * ‖z - y‖ := hlip z y
      _ < η⁻¹ * (ε * η) := mul_lt_mul_of_pos_left hz (inv_pos.2 hη)
      _ = ε := by field_simp [hη.ne']
  refine ⟨hgrad, hgrad_eq, ?_, ?_, ?_, hcont⟩
  · intro x; rw [hgrad_eq]; exact hleft x
  · intro y; rw [hgrad_eq]; exact hright y
  · intro y₁ y₂; rw [hgrad_eq y₁, hgrad_eq y₂]; exact hlip y₁ y₂

/-- On a finite-dimensional real inner product space, if `V` is `η`-strongly convex (`0 < η`),
differentiable, and `gradient V` is everywhere differentiable, then `gradient (fenchelConjReal V)`
is everywhere differentiable with strictly positive definite Jacobian (`HasFDerivAt` via the
inverse function theorem `HasFDerivAt.of_local_left_inverse`). -/
theorem hasFDerivAt_gradient_fenchelConjReal_of_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → ℝ} {η : ℝ} (hη : 0 < η) (hV : StrongConvexOn Set.univ η V)
    (hV_diff : Differentiable ℝ V)
    (hV_grad_diff : ∀ x : E, DifferentiableAt ℝ (gradient V) x) (y : E) :
    DifferentiableAt ℝ (gradient (fenchelConjReal V)) y ∧
      (∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient (fenchelConjReal V)) y v, v⟫_ℝ) := by
  obtain ⟨-, -, -, hright, -, hcont⟩ :=
    hasGradientAt_fenchelConjReal_of_strongConvexOn hη hV hV_diff
  let g : E → E := gradient (fenchelConjReal V)
  let x₀ : E := g y
  have hcoer : ∀ v : E, η * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient V) x₀ v, v⟫_ℝ := fun v ↦ by
    have hderiv_line : HasDerivAt (fun t : ℝ ↦ ⟪gradient V (x₀ + t • v), v⟫_ℝ)
        ⟪fderiv ℝ (gradient V) x₀ v, v⟫_ℝ 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
      have hcomp : HasDerivAt (fun t : ℝ ↦ gradient V (x₀ + t • v))
          (fderiv ℝ (gradient V) x₀ v) 0 :=
        (hV_grad_diff x₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      refine (HasDerivAt.inner ℝ hcomp (hasDerivAt_const 0 v)).congr_deriv ?_
      simp
    have hslope_ge : ∀ t : ℝ, 0 < t →
        η * ‖v‖ ^ 2 ≤ t⁻¹ * (⟪gradient V (x₀ + t • v), v⟫_ℝ - ⟪gradient V x₀, v⟫_ℝ) :=
      fun t ht ↦ by
        have hm := strongMonotone_gradient_of_strongConvexOn hV hV_diff (x₀ + t • v) x₀
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
          real_inner_smul_right, inner_sub_left] at hm
        have hbound :
            η * (t * ‖v‖ ^ 2) ≤ ⟪gradient V (x₀ + t • v), v⟫_ℝ - ⟪gradient V x₀, v⟫_ℝ :=
          le_of_mul_le_mul_left (by nlinarith) ht
        rw [← div_eq_inv_mul, le_div_iff₀ ht]
        linarith
    exact ge_of_tendsto hderiv_line.tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa only [slope_def_field, sub_zero, zero_add, zero_smul, add_zero, div_eq_inv_mul,
          smul_eq_mul] using hslope_ge t ht)
  let A : E →L[ℝ] E := fderiv ℝ (gradient V) x₀
  have hinj : Function.Injective (A : E →ₗ[ℝ] E) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos : 0 < η * ‖v‖ ^ 2 := mul_pos hη (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hne))
    have hle := hcoer v
    change A v = 0 at hv
    change η * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ at hle
    rw [hv, inner_zero_left] at hle
    exact (not_le_of_gt hpos) hle
  let e : E ≃L[ℝ] E :=
    (LinearMap.linearEquivOfInjective (A : E →ₗ[ℝ] E) hinj rfl).toContinuousLinearEquiv
  have he_coe : (e : E →L[ℝ] E) = A := ContinuousLinearMap.ext fun _ ↦ rfl
  have hf : HasFDerivAt (gradient V) (e : E →L[ℝ] E) (g y) := by
    rw [he_coe]; exact (hV_grad_diff x₀).hasFDerivAt
  have hg_fd : HasFDerivAt g (e.symm : E →L[ℝ] E) y :=
    HasFDerivAt.of_local_left_inverse hcont.continuousAt hf (.of_forall hright)
  refine ⟨hg_fd.differentiableAt, fun v hv ↦ ?_⟩
  rw [hg_fd.fderiv]
  let w : E := e.symm v
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    calc v = e (e.symm v) := (e.apply_symm_apply v).symm
      _ = e w := rfl
      _ = 0 := by rw [hw0, map_zero]
  have hew : fderiv ℝ (gradient V) x₀ w = v := by
    change A w = v
    rw [← he_coe]
    exact e.apply_symm_apply v
  have hpos_w : 0 < η * ‖w‖ ^ 2 := mul_pos hη (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hw))
  have hle_w := hcoer w
  rw [hew] at hle_w
  change 0 < ⟪w, v⟫_ℝ
  rw [real_inner_comm]
  exact hpos_w.trans_le hle_w

end StrongConvexConjugate

/-! ### Bregman Divergence Duality and Dual Relative Convexity/Smoothness -/

section BregmanDuality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma (`lemma:link_bregman_div_grad`)**: $D_{\phi^*}(\nabla \phi T, \nabla \phi S) =
D_\phi(S, T)$. -/
theorem gateauxBregmanDiv_fenchelConjReal_gateauxGrad {φ : H → ℝ}
    (hsc : StrictConvexOn ℝ Set.univ φ)
    (hsuper : VariationalAnalysis.IsSupercoercive (fun x ↦ (φ x : EReal)))
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T) (T S : H) :
    gateauxBregmanDiv (fenchelConjReal φ) (gateauxGrad φ T) (gateauxGrad φ S) =
      gateauxBregmanDiv φ S T := by
  rw [gateauxBregmanDiv_def, gateauxBregmanDiv_def, fenchelConjReal_gateauxGrad hsc.convexOn
    (hφ T), fenchelConjReal_gateauxGrad hsc.convexOn (hφ S),
    gateauxGrad_fenchelConjReal_comp hsc hsuper hφ S]
  simp only [inner_sub_right, real_inner_comm S (gateauxGrad φ T),
    real_inner_comm T (gateauxGrad φ T)]; ring

section RelativeConj
variable {ψ : H → ℝ} (hψ_sc : StrictConvexOn ℝ Set.univ ψ)
  (hψ_sup : VariationalAnalysis.IsSupercoercive (fun x ↦ (ψ x : EReal)))
  (hψ_diff : ∀ T : H, GateauxDifferentiableAt ℝ ψ T) (φ : H → ℝ)
include hψ_sc hψ_sup hψ_diff φ

private lemma forall_bregman_fenchelConjReal_iff (P : ℝ → ℝ → Prop) :
    (∀ U V : H, P (gateauxBregmanDiv φ U V) (gateauxBregmanDiv (fenchelConjReal ψ) U V)) ↔
      ∀ T S : H, P (gateauxBregmanDiv φ (gateauxGrad ψ T) (gateauxGrad ψ S))
        (gateauxBregmanDiv ψ S T) := by
  have hsurj := (gateauxGrad_bijective hψ_sc hψ_sup hψ_diff).2
  refine ⟨fun h T S ↦ ?_, fun h U V ↦ ?_⟩
  · simpa only [gateauxBregmanDiv_fenchelConjReal_gateauxGrad hψ_sc hψ_sup hψ_diff T S] using
      h (gateauxGrad ψ T) (gateauxGrad ψ S)
  · obtain ⟨T, rfl⟩ := hsurj U; obtain ⟨S, rfl⟩ := hsurj V
    rw [gateauxBregmanDiv_fenchelConjReal_gateauxGrad hψ_sc hψ_sup hψ_diff T S]; exact h T S

/-- **Proposition (`prop:relative_cvx_legendre`, smoothness part)**: `φ` is `β`-smooth relative to
`ψ*` on `Set.univ` iff `D_φ(∇ ψ T, ∇ ψ S) ≤ β * D_ψ(S, T)` for all `T, S ∈ H`. -/
theorem relSmooth_fenchelConjReal_iff (β : ℝ) :
    IsRelSmoothOn Set.univ β (fenchelConjReal ψ) φ ↔
      ∀ T S : H, gateauxBregmanDiv φ (gateauxGrad ψ T) (gateauxGrad ψ S) ≤
        β * gateauxBregmanDiv ψ S T :=
  by simpa only [isRelSmoothOn_iff, mem_univ, true_implies] using
    forall_bregman_fenchelConjReal_iff hψ_sc hψ_sup hψ_diff φ (fun a b ↦ a ≤ β * b)

/-- **Proposition (`prop:relative_cvx_legendre`, convexity part)**: `φ` is `α`-convex relative to
`ψ*` on `Set.univ` iff `α * D_ψ(S, T) ≤ D_φ(∇ ψ T, ∇ ψ S)` for all `T, S ∈ H`. -/
theorem relConvex_fenchelConjReal_iff (α : ℝ) :
    IsRelConvexOn Set.univ α (fenchelConjReal ψ) φ ↔
      ∀ T S : H, α * gateauxBregmanDiv ψ S T ≤
        gateauxBregmanDiv φ (gateauxGrad ψ T) (gateauxGrad ψ S) :=
  by simpa only [isRelConvexOn_iff, mem_univ, true_implies] using
    forall_bregman_fenchelConjReal_iff hψ_sc hψ_sup hψ_diff φ (fun a b ↦ α * b ≤ a)

end RelativeConj
end BregmanDuality

/-! ### Convergence of Minimizing Sequences via Compact Sublevels -/
section MinimizerConvergence

/-- **Lemma (`lem:inversion_cv_iterees_gradient`, general form)**: if `f : X → EReal` on a
topological space `X` is lsc, has strict global minimum `x₀`, and has a compact sublevel
`{y | f y ≤ c}` with `f x₀ < c`, then `f (x n) → f x₀` implies `x n → x₀`. -/
theorem tendsto_of_tendsto_isMin_of_isCompact_sublevel {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hlsc : LowerSemicontinuous f) {x₀ : X}
    (hmin : ∀ y : X, y ≠ x₀ → f x₀ < f y) {c : EReal} (hc : f x₀ < c)
    (hK : IsCompact {y : X | f y ≤ c}) {x : ℕ → X}
    (htend : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) : Tendsto x atTop (𝓝 x₀) := by
  have hmemK : ∀ᶠ n in atTop, x n ∈ {y : X | f y ≤ c} := by
    filter_upwards [htend (Iio_mem_nhds hc)] with n hn; exact le_of_lt hn
  refine hK.tendsto_nhds_of_unique_mapClusterPt hmemK fun y _ hy ↦ ?_
  by_contra hne; obtain ⟨a, ha₁, ha₂⟩ := exists_between (hmin y hne)
  obtain ⟨_, hza₁, hza₂⟩ := hy.neBot.nonempty_of_mem (inter_mem_inf
    ((lowerSemicontinuous_iff_isOpen_preimage.1 hlsc a).mem_nhds ha₂)
    (show f ⁻¹' Iio a ∈ map x atTop from htend (Iio_mem_nhds ha₁)))
  exact absurd (hza₁.trans hza₂) (lt_irrefl a)

/-- Weak-topology specialization of `lem:inversion_cv_iterees_gradient` for `f : H → EReal` in
$\Gamma_0(H)$ on a complete real Hilbert space `H`. -/
theorem tendsto_toWeakSpace_of_tendsto_isMin_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f)
    (hsc : StrictConvexOn ℝ {z : H | f z ≠ ⊤} (fun z ↦ (f z).toReal))
    (hcoer : VariationalAnalysis.IsCoercive f) {x₀ : H} (hmin : IsMinOn f Set.univ x₀)
    {x : ℕ → H} (htend : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) := by
  obtain ⟨x₁, hx₁⟩ := hf.exists_ne_top
  have hx₀_top : f x₀ ≠ ⊤ := ne_top_of_le_ne_top hx₁ (hmin (mem_univ x₁))
  have hx₀_coe : f x₀ = ((f x₀).toReal : EReal) :=
    (EReal.coe_toReal hx₀_top (hf.ne_bot x₀)).symm
  let c : ℝ := (f x₀).toReal + 1; let e := toWeakSpace ℝ H
  let g : WeakSpace ℝ H → EReal := fun u ↦ f (e.symm u)
  have hc : f x₀ < (c : EReal) := by rw [hx₀_coe, EReal.coe_lt_coe_iff]; linarith
  have hpre_eq : ∀ a : EReal, g ⁻¹' Iic a = e '' {z : H | f z ≤ a} := fun a ↦ Set.ext fun u ↦ by
    simp only [mem_preimage, mem_Iic, mem_image, mem_ofPred_eq, g]
    exact ⟨fun h ↦ ⟨e.symm u, h, e.apply_symm_apply u⟩,
      fun ⟨z, hz, hzu⟩ ↦ by rwa [← hzu, e.symm_apply_apply]⟩
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦
    hpre_eq a ▸ isClosed_toWeakSpace_sublevel hf a
  have hsub_compact : IsCompact {u : WeakSpace ℝ H | g u ≤ (c : EReal)} := by
    obtain ⟨R, hR⟩ := VariationalAnalysis.isCoercive_iff_forall_exists.1 hcoer (c + 1)
    have hsub : {z : H | f z ≤ (c : EReal)} ⊆ Metric.closedBall (0 : H) R := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
      have hle := (hR z hgt.le).trans hz; rw [EReal.coe_le_coe_iff] at hle; linarith
    rw [show {u : WeakSpace ℝ H | g u ≤ (c : EReal)} = e '' {z : H | f z ≤ (c : EReal)} from
      hpre_eq (c : EReal)]
    exact (TauCeti.isCompact_toWeakSpace_closedBall (𝕜 := ℝ) (E := H)
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R).of_isClosed_subset
      (isClosed_toWeakSpace_sublevel hf (c : EReal)) (image_mono hsub)
  have hg_min : ∀ u : WeakSpace ℝ H, u ≠ e x₀ → g (e x₀) < g u := fun u hu ↦ by
    have hyne : e.symm u ≠ x₀ := fun heq ↦ hu (by rw [← heq, e.apply_symm_apply])
    change f x₀ < f (e.symm u)
    rcases eq_or_ne (f (e.symm u)) ⊤ with hy_top | hy_ntop
    · rw [hy_top]; exact lt_top_iff_ne_top.2 hx₀_top
    · have hlt := hsc.2 hx₀_top hy_ntop hyne.symm (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hm_top : f ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • e.symm u) ≠ ⊤ :=
        (TauCeti.convex_setOf_ne_top hf.convex_epigraph)
          hx₀_top hy_ntop (by norm_num) (by norm_num) (by norm_num)
      have hmx₀ := EReal.toReal_le_toReal (hmin (mem_univ _)) (hf.ne_bot x₀) hm_top
      rw [hx₀_coe, ← EReal.coe_toReal hy_ntop (hf.ne_bot _), EReal.coe_lt_coe_iff]
      simp only [smul_eq_mul] at hlt; linarith
  exact tendsto_of_tendsto_isMin_of_isCompact_sublevel hg_lsc hg_min
    (by simpa only [g, e, LinearEquiv.symm_apply_apply] using hc) hsub_compact
    (by simpa only [g, e, LinearEquiv.symm_apply_apply] using htend)

/-- Weak-topology specialization of `lem:inversion_cv_iterees_gradient` for strictly convex,
lower semicontinuous, coercive functionals `f : H → ℝ`. -/
theorem tendsto_toWeakSpace_of_tendsto_isMin_of_strictConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hsc : StrictConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hcoer : VariationalAnalysis.IsCoercive (fun z ↦ (f z : EReal))) {x₀ : H}
    (hmin : IsMinOn f Set.univ x₀) {x : ℕ → H}
    (htend : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x₀)) := by
  have hdom : {z : H | (f z : EReal) ≠ ⊤} = Set.univ :=
    eq_univ_of_forall fun _ ↦ EReal.coe_ne_top _
  exact tendsto_toWeakSpace_of_tendsto_isMin_ereal (inGamma0_coe_of_convexOn hsc.convexOn hlsc)
    (by simpa only [hdom, EReal.toReal_coe] using hsc) hcoer
    (fun z hz ↦ EReal.coe_le_coe_iff.2 (hmin hz))
    (continuous_coe_real_ereal.continuousAt.tendsto.comp htend)

end MinimizerConvergence

/-! ### Supercoercivity of Potential Energies and Centered Interaction Energies on $L^2(\mu)$ -/
section L2Identities
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

private lemma l2_norm_sq_eq_integral (μ : Measure E) (T : Lp E 2 μ) :
    ‖T‖ ^ 2 = ∫ x, ‖T x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]; simp

/-- On a probability measure space, `‖∫ x, T x ∂μ‖ ≤ ‖T‖` for `T : Lp E 2 μ`. -/
theorem norm_integral_le_l2_norm [CompleteSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (T : Lp E 2 μ) : ‖∫ x, T x ∂μ‖ ≤ ‖T‖ := by
  have hnn : 0 ≤ ∫ z, ‖T z.1 - T z.2‖ ^ 2 ∂μ.prod μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [TauCeti.integral_norm_sub_sq_prod (Lp.memLp T), probReal_univ, one_mul,
    ← l2_norm_sq_eq_integral μ T] at hnn
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

end L2Identities

section PotentialEnergySupercoercive
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Supercoercivity of `TauCeti.potentialEnergy (fun x ↦ V (T x)) μ` on `Lp E 2 μ`. -/
theorem isSupercoercive_potentialEnergy {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ}
    {η : ℝ} (hη : 0 < η) (hV : StrongConvexOn Set.univ η V) (hV0 : DifferentiableAt ℝ V 0) :
    VariationalAnalysis.IsSupercoercive
      (fun T : Lp E 2 μ ↦ TauCeti.potentialEnergy (fun x ↦ V (T x)) μ) := fun M ↦ by
  let g₀ : E := gradient V 0
  refine ⟨max 1 ((2 / η) * (M + |V 0| + ‖g₀‖)), fun T hT ↦ ?_⟩
  have hpt : ∀ x : E, V 0 + ⟪g₀, x⟫_ℝ + η / 2 * ‖x‖ ^ 2 ≤ V x := fun x ↦ by
    have h := hV.add_add_le_of_hasFDerivWithinAt (mem_univ (0 : E)) (mem_univ x)
      hV0.hasFDerivAt.hasFDerivWithinAt
    rwa [sub_zero, ← toDual_gradient, InnerProductSpace.toDual_apply_apply] at h
  have hT_int := (Lp.memLp T).integrable one_le_two
  have hT_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable T)).1 (Lp.memLp T)
  have h1 : Integrable (fun x ↦ V 0 + ⟪g₀, T x⟫_ℝ) μ :=
    (integrable_const (V 0)).add (hT_int.const_inner g₀)
  have hint : Integrable (fun x ↦ V 0 + ⟪g₀, T x⟫_ℝ + η / 2 * ‖T x‖ ^ 2) μ :=
    h1.add (hT_sq.const_mul (η / 2))
  have hmono := TauCeti.potentialEnergy_mono (μ := μ) (.of_forall fun x ↦ hpt (T x))
  rw [TauCeti.potentialEnergy_of_integrable hint, integral_add h1 (hT_sq.const_mul (η / 2)),
    integral_add (integrable_const (V 0)) (hT_int.const_inner g₀), integral_const,
    probReal_univ, one_smul, integral_inner hT_int g₀, integral_const_mul,
    ← l2_norm_sq_eq_integral μ T] at hmono
  have h1cs := (abs_le.1 (abs_real_inner_le_norm g₀ (∫ x, T x ∂μ))).1
  have h2cs := mul_le_mul_of_nonneg_left (norm_integral_le_l2_norm μ T) (norm_nonneg g₀)
  exact (EReal.coe_le_coe_iff.2 (by linarith [mul_norm_le_quadratic hη hT])).trans hmono

/-- Supercoercivity of `T ↦ ∫ V (T x) ∂μ` on `Lp E 2 μ` for strongly convex `V`. -/
theorem isSupercoercive_integral_potential {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ}
    {η C : ℝ} (hη : 0 < η) (hV : StrongConvexOn Set.univ η V) (hV_diff : Differentiable ℝ V)
    (hV_grad : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) :
    VariationalAnalysis.IsSupercoercive
      (fun T : Lp E 2 μ ↦ ((∫ x, V (T x) ∂μ : ℝ) : EReal)) := fun M ↦ by
  obtain ⟨R, hR⟩ := isSupercoercive_potentialEnergy (μ := μ) hη hV (hV_diff 0) M
  refine ⟨R, fun T hT ↦ (hR T hT).trans_eq (TauCeti.potentialEnergy_of_integrable
    (TauCeti.integrable_comp_of_norm_gradient_le hV_diff hV_grad (Lp.memLp T)))⟩

end PotentialEnergySupercoercive

/-- An even `η`-strongly convex function `W : E → ℝ` satisfies `W 0 + (η / 2) * ‖x‖ ^ 2 ≤ W x`. -/
theorem strongConvexOn_even_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : E → ℝ} {η : ℝ} (hW : StrongConvexOn Set.univ η W) (hW_even : ∀ x, W (-x) = W x)
    (x : E) : W 0 + (η / 2) * ‖x‖ ^ 2 ≤ W x := by
  have hmid := hW.2 (mem_univ x) (mem_univ (-x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsub : ‖x - (-x)‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [show x - (-x) = (2 : ℝ) • x by module, norm_smul, Real.norm_of_nonneg zero_le_two]; ring
  simp only [smul_eq_mul, show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by module, hW_even x,
    hsub] at hmid; linarith

private lemma integral_lp_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (T₁ T₂ : Lp E 2 μ) :
    ∫ x, (T₁ + T₂ : Lp E 2 μ) x ∂μ = ∫ x, T₁ x ∂μ + ∫ x, T₂ x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_add T₁ T₂)]; simp only [Pi.add_apply]
  exact integral_add ((Lp.memLp T₁).integrable one_le_two) ((Lp.memLp T₂).integrable one_le_two)

private lemma integral_lp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (c : ℝ) (T : Lp E 2 μ) :
    ∫ x, (c • T : Lp E 2 μ) x ∂μ = c • ∫ x, T x ∂μ :=
  (integral_congr_ae (Lp.coeFn_smul c T)).trans (by simp only [Pi.smul_apply, integral_smul])

/-- The closed submodule of centered $L^2(\mu; E)$ maps `{T : Lp E 2 μ | ∫ x, T x ∂μ = 0}`. -/
def centeredLpSubmodule (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    Submodule ℝ (Lp E 2 μ) where
  carrier := {T : Lp E 2 μ | ∫ x, T x ∂μ = 0}
  zero_mem' := by simp only [mem_ofPred_eq]; rw [integral_congr_ae (Lp.coeFn_zero E 2 μ)]; simp
  add_mem' := fun {T₁ T₂} h₁ h₂ ↦ by
    simp only [mem_ofPred_eq] at h₁ h₂ ⊢; rw [integral_lp_add, h₁, h₂, add_zero]
  smul_mem' := fun c {T} hT ↦ by
    simp only [mem_ofPred_eq] at hT ⊢; rw [integral_lp_smul, hT, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

omit [CompleteSpace E] in
/-- Membership characterization for `centeredLpSubmodule`. -/
@[simp, grind =]
theorem mem_centeredLpSubmodule_iff {μ : Measure E} [IsProbabilityMeasure μ] (T : Lp E 2 μ) :
    T ∈ centeredLpSubmodule E μ ↔ ∫ x, T x ∂μ = 0 := Iff.rfl

/-- `centeredLpSubmodule E μ` is a closed subspace of `Lp E 2 μ`. -/
theorem isClosed_centeredLpSubmodule (μ : Measure E) [IsProbabilityMeasure μ] :
    IsClosed (centeredLpSubmodule E μ : Set (Lp E 2 μ)) := by
  let meanLM : Lp E 2 μ →L[ℝ] E := LinearMap.mkContinuous
    { toFun := fun T ↦ ∫ x, T x ∂μ
      map_add' := integral_lp_add μ
      map_smul' := integral_lp_smul μ } 1 fun T ↦ by
    change ‖∫ x, T x ∂μ‖ ≤ 1 * ‖T‖; rw [one_mul]; exact norm_integral_le_l2_norm μ T
  exact isClosed_eq meanLM.continuous continuous_const

section InteractionCore
variable {μ : Measure E} [IsProbabilityMeasure μ] {W : E → ℝ} {η : ℝ}
  (hW : StrongConvexOn Set.univ η W) (hW_even : ∀ x, W (-x) = W x)
include hW hW_even

/-- Variance lower bound for `TauCeti.interactionEnergy` of a strongly convex even kernel `W`. -/
theorem interactionEnergy_half_ge_variance_ereal (T : Lp E 2 μ) :
    (((1 / 2 : ℝ) * W 0 + (η / 2) * (‖T‖ ^ 2 - ‖∫ x, T x ∂μ‖ ^ 2) : ℝ) : EReal) ≤
      TauCeti.interactionEnergy (fun z : E × E ↦ W (T z.1 - T z.2)) μ := by
  rw [TauCeti.interactionEnergy_def]
  have hsq := MeasureTheory.MemLp.integrable_norm_sub_sq_prod (Lp.memLp T)
  have hlow : Integrable (fun z : E × E ↦ (W 0 + (η / 2) * ‖T z.1 - T z.2‖ ^ 2) / 2)
      (μ.prod μ) := ((integrable_const (W 0)).add (hsq.const_mul (η / 2))).div_const 2
  have hmono := TauCeti.potentialEnergy_mono (μ := μ.prod μ) (.of_forall fun z ↦
    div_le_div_of_nonneg_right (strongConvexOn_even_ge hW hW_even (T z.1 - T z.2)) zero_le_two)
  rw [TauCeti.potentialEnergy_of_integrable hlow, integral_div,
    integral_add (integrable_const (W 0)) (hsq.const_mul (η / 2)), integral_const,
    probReal_univ (μ := μ.prod μ), one_smul, integral_const_mul,
    TauCeti.integral_norm_sub_sq_prod (Lp.memLp T), probReal_univ, one_mul,
    ← l2_norm_sq_eq_integral μ T] at hmono
  convert hmono using 2; ring

/-- Variance lower bound for `(1 / 2) * ∫∫ W (T x - T y) dμ dμ` when integrable. -/
theorem interactionEnergy_half_ge_variance_of_integrable {T : Lp E 2 μ}
    (hInt : Integrable (fun z : E × E ↦ W (T z.1 - T z.2)) (μ.prod μ)) :
    (1 / 2 : ℝ) * W 0 + (η / 2) * (‖T‖ ^ 2 - ‖∫ x, T x ∂μ‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∫ z, W (T z.1 - T z.2) ∂(μ.prod μ) := by
  have h := interactionEnergy_half_ge_variance_ereal hW hW_even T
  rw [TauCeti.interactionEnergy_of_integrable hInt, EReal.coe_le_coe_iff] at h; linarith

/-- Variance lower bound for `(1 / 2) * ∫∫ W (T x - T y) dμ dμ` for strongly convex even `W`. -/
theorem interactionEnergy_half_ge_variance {C : ℝ} (hW_diff : Differentiable ℝ W)
    (hW_grad : ∀ x, ‖gradient W x‖ ≤ C * (1 + ‖x‖)) (T : Lp E 2 μ) :
    (1 / 2 : ℝ) * W 0 + (η / 2) * (‖T‖ ^ 2 - ‖∫ x, T x ∂μ‖ ^ 2) ≤
      (1 / 2 : ℝ) * ∫ z, W (T z.1 - T z.2) ∂(μ.prod μ) :=
  interactionEnergy_half_ge_variance_of_integrable hW hW_even
    (TauCeti.integrable_comp_of_norm_gradient_le hW_diff hW_grad
      (((Lp.memLp T).comp_fst μ).sub ((Lp.memLp T).comp_snd μ)))

/-- Supercoercivity of `TauCeti.interactionEnergy` on `centeredLpSubmodule E μ`. -/
theorem isSupercoercive_interactionEnergy_centered (hη : 0 < η) :
    VariationalAnalysis.IsSupercoercive (fun T : centeredLpSubmodule E μ ↦
      TauCeti.interactionEnergy (fun z : E × E ↦ W (T.1 z.1 - T.1 z.2)) μ) := fun M ↦ by
  refine ⟨max 1 ((2 / η) * (M + |(1 / 2 : ℝ) * W 0| + 0)), fun T hT ↦ ?_⟩
  have hvar := interactionEnergy_half_ge_variance_ereal hW hW_even T.1
  have hmean : ∫ x, T.1 x ∂μ = 0 := T.2
  simp only [hmean, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at hvar
  have hcoe : (‖T‖ : ℝ) = ‖T.1‖ := rfl
  exact (EReal.coe_le_coe_iff.2 (by rw [← hcoe]; linarith [mul_norm_le_quadratic hη hT])).trans
    hvar

/-- Supercoercivity of `(1 / 2) * ∫∫ W (T x - T y) dμ dμ` restricted to `centeredLpSubmodule`. -/
theorem isSupercoercive_integral_interaction_centered {C : ℝ} (hη : 0 < η)
    (hW_diff : Differentiable ℝ W) (hW_grad : ∀ x, ‖gradient W x‖ ≤ C * (1 + ‖x‖)) :
    VariationalAnalysis.IsSupercoercive (fun T : centeredLpSubmodule E μ ↦
      (((1 / 2 : ℝ) * ∫ z, W (T.1 z.1 - T.1 z.2) ∂(μ.prod μ) : ℝ) : EReal)) := fun M ↦ by
  obtain ⟨R, hR⟩ := isSupercoercive_interactionEnergy_centered (μ := μ) hW hW_even hη M
  refine ⟨R, fun T hT ↦ (hR T hT).trans_eq ?_⟩
  have hmem : MemLp (fun z : E × E ↦ T.1 z.1 - T.1 z.2) 2 (μ.prod μ) :=
    ((Lp.memLp T.1).comp_fst μ).sub ((Lp.memLp T.1).comp_snd μ)
  dsimp only; rw [TauCeti.interactionEnergy_of_integrable
    (TauCeti.integrable_comp_of_norm_gradient_le hW_diff hW_grad hmem), one_div, inv_mul_eq_div]

end InteractionCore
end Papers.arxiv_2406_08938
