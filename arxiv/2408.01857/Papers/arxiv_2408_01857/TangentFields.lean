/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01857.OptimalTransportBackground
public import PaperLib.MeasureTheory.OptimalTransport.DisplacementDifferentiability
public import PaperLib.MeasureTheory.OptimalTransport.TangentVelocityCharacterization
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Unique
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Tangent Fields and Linearized Optimal Transport (Section 2.2 of `arXiv:2408.01857`)

This module formalizes Section 2.2 (`L305–381`) of Karris, Nikitopoulos, Kevrekidis, Lee, and
Cloninger, *Using Linearized Optimal Transport to Predict the Evolution of Stochastic Particle
Systems*, `arXiv:2408.01857` (2025-11-16):

1. **Wasserstein tangent space (`defn:wp-tangent-space`, L312–314)**:
   `wassersteinTangentSpace`, `mem_wassersteinTangentSpace_iff_closure_gradients`, and bridges to
   `MeasureTheory.MemWassersteinTangentSpace`.
2. **Tangent vector fields of absolutely continuous Wasserstein curves (`thm:vectorfields`,
   L316–343)**:
   `eLpNorm_two_eq_ofReal_sqrt_integral`,
   `continuityEquation_spaceTime_integral_eq_zero_of_isOpen_convex`,
   `tangentField_exists_unique` (part (i), including the space-time weak form `eqn:conteqndists`),
   `tangentField_unique`, `tangentField_iff_memTangentSpace` (part (ii)),
   `tangentField_firstOrder_pushforward` (`eqn:otprojs-firstorder`),
   `tangentField_firstOrder_brenier` (`eqn:otderivs-firstorder`), and
   `tangentField_firstOrder_brenier_ae`.
3. **McCann geodesics, `wassLogFun`, and `wassExp` (L350–380)**:
   `mccannGeodesic`, `isGeodesicSegment_mccannGeodesic`, `exists_tangentField_mccannGeodesic`,
   `isTangentField_mccannGeodesic_of_comp_eq`, `wassLogFun`, `wassLog`, `wassExp`,
   `wassExp_wassLogFun`, and linearized optimal transport embedding estimates.

## Main declarations

* `Papers.arxiv_2408_01857.wassersteinTangentSpace`,
  `Papers.arxiv_2408_01857.mem_wassersteinTangentSpace_iff_closure_gradients`,
  `Papers.arxiv_2408_01857.mem_wassersteinTangentSpace_iff_topologicalClosure_span`
* `Papers.arxiv_2408_01857.tangentField_exists_unique`,
  `Papers.arxiv_2408_01857.tangentField_unique`,
  `Papers.arxiv_2408_01857.tangentField_iff_memTangentSpace`,
  `Papers.arxiv_2408_01857.tangentField_firstOrder_pushforward`,
  `Papers.arxiv_2408_01857.tangentField_firstOrder_brenier`
* `Papers.arxiv_2408_01857.mccannGeodesic`,
  `Papers.arxiv_2408_01857.isGeodesicSegment_mccannGeodesic`,
  `Papers.arxiv_2408_01857.wassLogFun`, `Papers.arxiv_2408_01857.wassLog`,
  `Papers.arxiv_2408_01857.wassExp`, `Papers.arxiv_2408_01857.wassExp_wassLogFun`,
  `Papers.arxiv_2408_01857.dist_eq_norm_wassLog`,
  `Papers.arxiv_2408_01857.wassLog_injective`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L305–381`):
  `defn:wp-tangent-space`, `thm:vectorfields`, `eqn:vfmin`, `eqn:conteqn`, `eqn:conteqndists`,
  `eqn:otprojs-firstorder`, `eqn:otderivs-firstorder`, McCann geodesics, and LOT maps.

## Formalization Notes

* `tangentField_exists_unique` (`thm:vectorfields` (i), `L317`): adds `hμm : Measurable μ` on `ℝ`
  for Lean's total-function encoding `ℝ → P₂(E)` (required by `TauCeti.IsContinuityEquation`,
  automatic on `I` from local absolute continuity, and satisfied by constant extension outside
  `I`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01857

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Gradient NNReal RealInnerProductSpace

section TangentSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- **Wasserstein tangent space** (`defn:wp-tangent-space`, L312–314): the tangent space
`T_σ W₂` at `σ ∈ P₂(E)`, defined as the closure in `L²(σ; E)` of gradients of smooth compactly
supported functions. -/
@[nolint defsWithUnderscore]
def wassersteinTangentSpace (σ : TauCeti.WassersteinSpace 2 E) :
    Submodule ℝ (Lp E 2 ((σ : ProbabilityMeasure E) : Measure E)) :=
  TauCeti.wassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E)

/-- Definitional unfolding of `wassersteinTangentSpace`. -/
theorem wassersteinTangentSpace_def (σ : TauCeti.WassersteinSpace 2 E) :
    wassersteinTangentSpace σ =
      TauCeti.wassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E) := by
  rfl

/-- Membership in `wassersteinTangentSpace σ` coincides with membership in
`TauCeti.wassersteinTangentSpace`. -/
@[simp]
theorem mem_wassersteinTangentSpace_iff (σ : TauCeti.WassersteinSpace 2 E)
    (f : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    f ∈ wassersteinTangentSpace σ ↔
      f ∈ TauCeti.wassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E) := by
  rfl

/-- `wassersteinTangentSpace σ` is a closed subspace of `L²(σ; E)`. -/
theorem isClosed_wassersteinTangentSpace (σ : TauCeti.WassersteinSpace 2 E) :
    IsClosed (wassersteinTangentSpace σ :
      Set (Lp E 2 ((σ : ProbabilityMeasure E) : Measure E))) :=
  TauCeti.isClosed_wassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E)

/-- **Closure-of-gradients characterization (`defn:wp-tangent-space`, L312–314)**:
`f ∈ wassersteinTangentSpace σ` if and only if `f` lies in the `L²(σ)` closure of
`{∇φ : φ ∈ C_c^∞(E)}` (without taking an explicit linear span, since `φ ↦ ∇φ` is linear). -/
theorem mem_wassersteinTangentSpace_iff_closure_gradients
    (σ : TauCeti.WassersteinSpace 2 E)
    (f : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    f ∈ wassersteinTangentSpace σ ↔
      f ∈ closure {g : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E) |
        ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
          (g : E → E) =ᵐ[((σ : ProbabilityMeasure E) : Measure E)] ∇ φ} := by
  let μ : Measure E := ((σ : ProbabilityMeasure E) : Measure E)
  let S : Set (Lp E 2 μ) :=
    {g : Lp E 2 μ | ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (g : E → E) =ᵐ[μ] ∇ φ}
  let K : Submodule ℝ (Lp E 2 μ) :=
    { carrier := S
      zero_mem' := ⟨0, contDiff_zero_fun, HasCompactSupport.zero, by
        filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
        rw [hx, Pi.zero_apply]
        simp⟩
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        obtain ⟨φ₁, hφ₁, hφ₁c, hg₁⟩ := h₁
        obtain ⟨φ₂, hφ₂, hφ₂c, hg₂⟩ := h₂
        refine ⟨φ₁ + φ₂, hφ₁.add hφ₂, hφ₁c.add hφ₂c, ?_⟩
        filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with x hx hx₁ hx₂
        have hd₁ : DifferentiableAt ℝ φ₁ x := (hφ₁.differentiable (by simp)) x
        have hd₂ : DifferentiableAt ℝ φ₂ x := (hφ₂.differentiable (by simp)) x
        rw [hx, Pi.add_apply, hx₁, hx₂, TauCeti.gradient_add hd₁ hd₂]
      smul_mem' := fun c {g} h ↦ by
        obtain ⟨φ, hφ, hφc, hg⟩ := h
        refine ⟨c • φ, contDiff_const.smul hφ, hφc.smul_left, ?_⟩
        filter_upwards [Lp.coeFn_smul c g, hg] with x hx hgx
        rw [hx, Pi.smul_apply, hgx, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial] }
  rw [mem_wassersteinTangentSpace_iff]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hle : TauCeti.wassersteinTangentSpace μ ≤ K.topologicalClosure :=
      (TauCeti.wassersteinTangentSpace_le_iff K.isClosed_topologicalClosure).2
        fun φ hφ hφc g hg ↦ Submodule.le_topologicalClosure K ⟨φ, hφ, hφc, hg⟩
    exact hle hf
  · refine closure_minimal (fun g hg ↦ by
        obtain ⟨φ, hφ, hφc, h⟩ := hg
        exact TauCeti.mem_wassersteinTangentSpace_of_ae_eq_gradient hφ hφc h)
      (TauCeti.isClosed_wassersteinTangentSpace μ) hf

/-- Characterization of `wassersteinTangentSpace σ` as the topological closure of the linear
span of smooth compactly supported gradients. -/
theorem mem_wassersteinTangentSpace_iff_topologicalClosure_span
    (σ : TauCeti.WassersteinSpace 2 E)
    (f : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    f ∈ wassersteinTangentSpace σ ↔
      f ∈ (Submodule.span ℝ {g : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E) |
        ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
          (g : E → E) =ᵐ[((σ : ProbabilityMeasure E) : Measure E)] ∇ φ}).topologicalClosure := by
  let K := Submodule.span ℝ {g : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E) |
    ∃ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      (g : E → E) =ᵐ[((σ : ProbabilityMeasure E) : Measure E)] ∇ φ}
  rw [mem_wassersteinTangentSpace_iff]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · exact (TauCeti.wassersteinTangentSpace_le_iff K.isClosed_topologicalClosure).2
      (fun φ hφ hφc g hg ↦ Submodule.le_topologicalClosure K (Submodule.subset_span
        ⟨φ, hφ, hφc, hg⟩)) hf
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (TauCeti.isClosed_wassersteinTangentSpace _) hf
    rintro g ⟨φ, hφ, hφc, hg⟩
    exact TauCeti.mem_wassersteinTangentSpace_of_ae_eq_gradient hφ hφc hg

/-- Bridge between `MeasureTheory.MemWassersteinTangentSpace` and `wassersteinTangentSpace`. -/
theorem memWassersteinTangentSpace_iff_mem_wassersteinTangentSpace
    (σ : TauCeti.WassersteinSpace 2 E) (w : E → E) :
    MemWassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E) w ↔
      ∃ hw : MemLp w 2 ((σ : ProbabilityMeasure E) : Measure E),
        hw.toLp w ∈ wassersteinTangentSpace σ :=
  memWassersteinTangentSpace_def

/-- Given `MemLp w 2 σ`, `MemWassersteinTangentSpace` reduces to `wassersteinTangentSpace`. -/
theorem memWassersteinTangentSpace_toLp_iff
    (σ : TauCeti.WassersteinSpace 2 E) {w : E → E}
    (hw : MemLp w 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    MemWassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E) w ↔
      hw.toLp w ∈ wassersteinTangentSpace σ :=
  memWassersteinTangentSpace_iff hw

/-- For `f : Lp E 2 σ`, `MemWassersteinTangentSpace` agrees with `f ∈ wassersteinTangentSpace σ`. -/
theorem memWassersteinTangentSpace_coeFn_iff
    (σ : TauCeti.WassersteinSpace 2 E)
    (f : Lp E 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    MemWassersteinTangentSpace ((σ : ProbabilityMeasure E) : Measure E) f ↔
      f ∈ wassersteinTangentSpace σ :=
  memWassersteinTangentSpace_coeFn f

end TangentSpace

section VectorFields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bridge between `eLpNorm w 2 ν` and `ENNReal.ofReal (Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂ν))` for
`w ∈ L²(ν)`. -/
theorem eLpNorm_two_eq_ofReal_sqrt_integral {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {w : α → F} (hw : MemLp w 2 ν) :
    eLpNorm w 2 ν = ENNReal.ofReal (Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂ν)) := by
  rw [hw.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

/-- Real `L²` norm identity `Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂ν) = (eLpNorm w 2 ν).toReal` for
`w ∈ L²(ν)`. -/
private lemma sqrt_integral_sq_norm_eq_toReal_eLpNorm {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {w : α → F} (hw : MemLp w 2 ν) :
    Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂ν) = (eLpNorm w 2 ν).toReal := by
  rw [eLpNorm_two_eq_ofReal_sqrt_integral hw, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_Ioo_subset_of_compact_subset_isOpen_convex
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {K : Set ℝ} (hKc : IsCompact K) (hKI : K ⊆ I) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ I ∧ K ⊆ Ioo a b := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · obtain ⟨t₀, ht₀⟩ := hI_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hI_open t₀ ht₀
    refine ⟨t₀ - δ / 2, t₀ + δ / 2, by linarith, fun t ht ↦ hball ?_, empty_subset _⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  · obtain ⟨m, hmK, hm_le⟩ := hKc.exists_isLeast hKne
    obtain ⟨M, hMK, hM_ge⟩ := hKc.exists_isGreatest hKne
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hI_open m (hKI hmK)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.1 hI_open M (hKI hMK)
    let a : ℝ := m - δ₁ / 2
    let b : ℝ := M + δ₂ / 2
    have hmM : m ≤ M := hm_le hMK
    have haI : a ∈ I := hball₁ (by
      simpa [a, Metric.mem_ball, Real.dist_eq, abs_of_pos hδ₁] using half_lt_self hδ₁)
    have hbI : b ∈ I := hball₂ (by
      simpa [b, Metric.mem_ball, Real.dist_eq, abs_of_pos hδ₂] using half_lt_self hδ₂)
    refine ⟨a, b, by dsimp only [a, b]; linarith, hI_conv.ordConnected.out haI hbI, fun t htK ↦ ?_⟩
    exact ⟨by dsimp only [a]; linarith [hm_le htK], by dsimp only [b]; linarith [hM_ge htK]⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_swap_eq_deriv_add_inner_gradient
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) (x : E) (u : E) :
    fderiv ℝ (fun p : ℝ × E ↦ φ (p.2, p.1)) (t, x) (1, u) =
      deriv (fun s ↦ φ (x, s)) t + ⟪u, ∇ (fun y ↦ φ (y, t)) x⟫ := by
  have hdiff : DifferentiableAt ℝ φ (x, t) := (hφ.differentiable (by simp)) (x, t)
  have hswap : HasFDerivAt (fun p : ℝ × E ↦ φ (p.2, p.1))
      ((fderiv ℝ φ (x, t)).comp (ContinuousLinearEquiv.prodComm ℝ ℝ E : ℝ × E →L[ℝ] E × ℝ))
      (t, x) :=
    hdiff.hasFDerivAt.comp (t, x)
      (ContinuousLinearEquiv.prodComm ℝ ℝ E : ℝ × E →L[ℝ] E × ℝ).hasFDerivAt
  have ht_deriv : HasDerivAt (fun s ↦ φ (x, s)) (fderiv ℝ φ (x, t) (0, 1)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hs
  have hx_fderiv : HasFDerivAt (fun y ↦ φ (y, t))
      ((fderiv ℝ φ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
    hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))
  have h1 : fderiv ℝ (fun p : ℝ × E ↦ φ (p.2, p.1)) (t, x) (1, u) =
      fderiv ℝ φ (x, t) (u, 1) := by
    rw [hswap.fderiv]
    rfl
  have h2 : fderiv ℝ φ (x, t) (u, 1) =
      fderiv ℝ φ (x, t) (0, 1) + fderiv ℝ φ (x, t) (u, 0) := by
    have hsplit : (u, (1 : ℝ)) = (0, (1 : ℝ)) + (u, (0 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add]
  have h3 : fderiv ℝ φ (x, t) (0, 1) = deriv (fun s ↦ φ (x, s)) t :=
    ht_deriv.deriv.symm
  have h4 : fderiv ℝ φ (x, t) (u, 0) = ⟪u, ∇ (fun y ↦ φ (y, t)) x⟫ := by
    rw [real_inner_comm, inner_gradient_left, hx_fderiv.fderiv]
    rfl
  rw [h1, h2, h3, h4]

/-- **Distributional continuity equation on an open interval (`eqn:conteqndists`, L329)**:
if `(μ, v)` solves `TauCeti.IsContinuityEquation` on every compact subinterval `[a, b] ⊆ I`, then
the space-time weak form `∫_I ∫_E (∂_t φ(x, t) + ⟨v_t(x), ∇_x φ(x, t)⟩) dμ_t(x) dt = 0` holds
for every `φ ∈ C_c^∞(E × ℝ)` with `tsupport φ ⊆ univ ×ˢ I`. -/
theorem continuityEquation_spaceTime_integral_eq_zero_of_isOpen_convex
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    {φ : E × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (univ : Set E) ×ˢ I) :
    ∫ t in I, ∫ x, (deriv (fun s ↦ φ (x, s)) t +
        ⟪v t x, ∇ (fun y ↦ φ (y, t)) x⟫)
      ∂((μ t : ProbabilityMeasure E) : Measure E) = 0 := by
  let K : Set ℝ := Prod.snd '' tsupport φ
  have hKc : IsCompact K := hφc.isCompact.image continuous_snd
  have hKI : K ⊆ I := by
    rintro t ⟨⟨x, t⟩, hxt, rfl⟩
    exact (hφs hxt).2
  obtain ⟨a, b, hab, hIcc, hKIoo⟩ :=
    exists_Ioo_subset_of_compact_subset_isOpen_convex hI_open hI_conv hI_ne hKc hKI
  let ψ : ℝ × E → ℝ := fun p ↦ φ (p.2, p.1)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_snd.prodMk contDiff_fst)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.prodComm ℝ E)
  have hψs : tsupport ψ ⊆ Ioo a b ×ˢ univ := by
    intro ⟨t, x⟩ htx
    have hsub : tsupport ψ ⊆ Prod.swap ⁻¹' tsupport φ :=
      closure_minimal (fun p hp ↦ subset_tsupport φ hp)
        ((isClosed_tsupport φ).preimage continuous_swap)
    have hxt : (x, t) ∈ tsupport φ := hsub htx
    exact ⟨hKIoo ⟨(x, t), hxt, rfl⟩, mem_univ x⟩
  have heq_fderiv : (fun t ↦ ∫ x, (deriv (fun s ↦ φ (x, s)) t +
        ⟪v t x, ∇ (fun y ↦ φ (y, t)) x⟫) ∂((μ t : ProbabilityMeasure E) : Measure E)) =
      fun t ↦ ∫ x, fderiv ℝ ψ (t, x) (1, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E) := by
    funext t
    congr 1 with x
    exact (fderiv_swap_eq_deriv_add_inner_gradient hφ t x (v t x)).symm
  rw [heq_fderiv]
  have hsub : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hIcc
  have hzero_outside : ∀ t ∈ I \ Ioo a b,
      ∫ x, fderiv ℝ ψ (t, x) (1, v t x) ∂((μ t : ProbabilityMeasure E) : Measure E) = 0 := by
    intro t ht
    have h0 : ∀ x, fderiv ℝ ψ (t, x) (1, v t x) = 0 := fun x ↦ by
      have hnot : (t, x) ∉ tsupport ψ := fun hmem ↦ ht.2 (hψs hmem).1
      rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
    simp [h0]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hI_open.measurableSet hsub hzero_outside]
  exact (hc a b hab hIcc).integral_integral_fderiv_eq_zero hψ hψc hψs

/-- **Existence and uniqueness of the tangent velocity field (`thm:vectorfields` (i), L319–331)**:
for any measurable, locally absolutely continuous curve `μ` in `P₂(E)` on a nonempty open interval
`I`, there exists a Borel vector field `v` solving the continuity equation on every `[a, b] ⊆ I`
and in the distributional space-time sense `eqn:conteqndists` on `I`, satisfying
`‖v_t‖_{L²(μ_t)} ≤ |μ'|(t)` almost everywhere on `I`, and `v` is `L¹`-a.e. uniquely determined by
these two conditions. -/
theorem tangentField_exists_unique
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} (hμm : Measurable μ)
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b) :
    ∃ v : ℝ → E → E,
      Measurable (Function.uncurry v) ∧
      (∀ a b : ℝ, a < b → Icc a b ⊆ I →
        TauCeti.IsContinuityEquation
          (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b) ∧
      (∀ᵐ t ∂volume.restrict I,
        MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ∧
        ENNReal.ofReal (Real.sqrt (∫ x, ‖v t x‖ ^ 2
          ∂((μ t : ProbabilityMeasure E) : Measure E))) ≤ TauCeti.metricDerivative μ t ∧
        eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
          TauCeti.metricDerivative μ t) ∧
      (∀ φ : E × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (univ : Set E) ×ˢ I →
        ∫ t in I, ∫ x, (deriv (fun s ↦ φ (x, s)) t +
            ⟪v t x, ∇ (fun y ↦ φ (y, t)) x⟫)
          ∂((μ t : ProbabilityMeasure E) : Measure E) = 0) ∧
      (∀ w : ℝ → E → E,
        (∀ a b : ℝ, a < b → Icc a b ⊆ I →
          TauCeti.IsContinuityEquation
            (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) w a b) →
        (∀ᵐ t ∂volume.restrict I,
          eLpNorm (w t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
            TauCeti.metricDerivative μ t) →
        ∀ᵐ t ∂volume.restrict I,
          w t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] v t) := by
  obtain ⟨v, hc, hspeed, htan⟩ :=
    exists_tangentVelocity_of_isOpen_convex hI_open hI_conv hI_ne hμm hμ
  have ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hI_open t₀ ht₀
  have hIcc₀ : Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ I := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  have hv_meas : Measurable (Function.uncurry v) :=
    (hc (t₀ - δ / 2) (t₀ + δ / 2) (by linarith) hIcc₀).measurable_velocity
  refine ⟨v, hv_meas, hc, ?_, fun φ hφ hφc hφs ↦
      continuityEquation_spaceTime_integral_eq_zero_of_isOpen_convex
        hI_open hI_conv hI_ne hc hφ hφc hφs,
      fun w hcw hw_sp ↦
        ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative_of_isOpen_convex
          hI_open hI_conv hI_ne hμ hcw hc hw_sp (hspeed.mono fun _ h ↦ h.le)⟩
  filter_upwards [hspeed, htan] with t hsp htt
  have hv_mem : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) := htt.memLp
  refine ⟨hv_mem, ?_, hsp.le⟩
  rw [← eLpNorm_two_eq_ofReal_sqrt_integral hv_mem]
  exact hsp.le

/-- **Uniqueness of the tangent velocity field (`thm:vectorfields` (i), L331)**:
any two continuity-equation velocity fields with `L²(μ_t)` norm bounded by `|μ'|(t)` agree
`μ_t`-a.e. for `L¹`-a.e. `t ∈ I`. -/
theorem tangentField_unique
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v₁ v₂ : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc₁ : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₁ a b)
    (hc₂ : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v₂ a b)
    (hv₁ : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v₁ t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t)
    (hv₂ : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v₂ t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t) :
    ∀ᵐ t ∂volume.restrict I,
      v₁ t =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] v₂ t :=
  ae_eq_of_isContinuityEquation_of_eLpNorm_le_metricDerivative_of_isOpen_convex
    hI_open hI_conv hI_ne hμ hc₁ hc₂ hv₁ hv₂

/-- **Tangent-space characterization (`thm:vectorfields` (ii), L332)**:
for a Borel velocity field `v` solving the continuity equation with `μ`, `‖v_t‖_{L²(μ_t)} ≤ |μ'|(t)`
a.e. on `I` if and only if `v_t ∈ wassersteinTangentSpace (μ_t)` a.e. on `I`. -/
theorem tangentField_iff_memTangentSpace
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b) :
    (∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t) ↔
    (∀ᵐ t ∂volume.restrict I,
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈ wassersteinTangentSpace (μ t)) := by
  rw [ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace_of_isOpen_convex
    hI_open hI_conv hI_ne hμ hc]
  exact Filter.eventually_congr (ae_of_all _ fun t ↦
    (memWassersteinTangentSpace_iff_mem_wassersteinTangentSpace (μ t) (v t)))

/-- `MemWassersteinTangentSpace` formulation of `tangentField_iff_memTangentSpace`. -/
theorem tangentField_iff_memWassersteinTangentSpace
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b) :
    (∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t) ↔
    (∀ᵐ t ∂volume.restrict I,
      MemWassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) (v t)) :=
  ae_eLpNorm_le_metricDerivative_iff_ae_memWassersteinTangentSpace_of_isOpen_convex
    hI_open hI_conv hI_ne hμ hc

/-- **First-order pushforward expansion (`thm:vectorfields` (iii), `eqn:otprojs-firstorder`,
L335)**: if `v` is the tangent field of `μ` on an open interval `I`, then for a.e. `t ∈ I`,
`W₂(μ(t + h), (id + h • v_t)_# μ_t) / |h| → 0` as `h → 0` (`h ≠ 0`). -/
theorem tangentField_firstOrder_pushforward
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t) :
    ∀ᵐ t ∂volume.restrict I,
      Tendsto (fun h ↦ dist (μ (t + h)) (MeasureTheory.tangentPushforward (μ t) (v t) h) / |h|)
        (𝓝[≠] 0) (𝓝 0) := by
  have htan : ∀ᵐ t ∂volume.restrict I,
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) := by
    have hmem := (tangentField_iff_memTangentSpace hI_open hI_conv hI_ne hμ hc).1 hspeed
    exact hmem.mono fun _ ⟨hv, h⟩ ↦ ⟨hv, (mem_wassersteinTangentSpace_iff _ _).1 h⟩
  exact ae_tendsto_dist_pushforward_div_of_isOpen hI_open hμ hc hspeed htan

/-- **First-order displacement differentiability of Brenier maps (`thm:vectorfields` (iii),
`eqn:otderivs-firstorder`, L337–341)**: if `μ_t ≪ ρ` for all `t ∈ I`, then for a.e. `t ∈ I`,
`‖h⁻¹ • (brenierMap (μ_t) (μ_{t+h}) - id) - v_t‖_{L²(μ_t)} → 0` as `h → 0` (`h ≠ 0`), both in
`eLpNorm` and in the `Lp` topology. -/
theorem tangentField_firstOrder_brenier
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t)
    (hac : ∀ t ∈ I, ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict I,
      Tendsto (fun h ↦ eLpNorm
          (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x) - v t x) 2
          ((μ t : ProbabilityMeasure E) : Measure E))
        (𝓝[≠] 0) (𝓝 0) := by
  have htan : ∀ᵐ t ∂volume.restrict I,
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) := by
    have hmem := (tangentField_iff_memTangentSpace hI_open hI_conv hI_ne hμ hc).1 hspeed
    exact hmem.mono fun _ ⟨hv, h⟩ ↦ ⟨hv, (mem_wassersteinTangentSpace_iff _ _).1 h⟩
  filter_upwards [ae_tendsto_eLpNorm_brenier_sub_div_of_isOpen hI_open hμ hc hspeed htan,
    ae_restrict_mem hI_open.measurableSet] with t ht htI
  exact ht (fun h ↦ brenierMap (μ t) (μ (t + h)))
    (Eventually.of_forall fun h ↦ brenierMap_isKantorovichOptimal_of_ac (μ t) (μ (t + h))
      (hac t htI))

/-- **`L²` space convergence form of `eqn:otderivs-firstorder`** (L339): under `μ_t ≪ ρ` for
all `t ∈ I`, `h⁻¹ • (T_{μ_t}^{μ_{t+h}} - id) → v_t` in `Lp E 2 μ_t` for a.e. `t ∈ I`. -/
theorem tangentField_firstOrder_brenier_Lp
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t)
    (hac : ∀ t ∈ I, ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict I,
      ∃ (hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E))
        (htI : t ∈ I),
        Tendsto (fun h ↦
          (((brenierMap_memLp_of_ac (μ t) (μ (t + h)) (hac t htI)).sub
            (μ t).hasFiniteMoment.memLp_id).const_smul h⁻¹).toLp
              (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x)))
          (𝓝[≠] 0) (𝓝 (hv.toLp (v t))) := by
  have hmem := (tangentField_iff_memTangentSpace hI_open hI_conv hI_ne hμ hc).1 hspeed
  filter_upwards [tangentField_firstOrder_brenier hI_open hI_conv hI_ne hμ hc hspeed hac,
    hmem, ae_restrict_mem hI_open.measurableSet] with t ht ⟨hv, _⟩ htI
  refine ⟨hv, htI, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ h : ℝ,
      ‖(((brenierMap_memLp_of_ac (μ t) (μ (t + h)) (hac t htI)).sub
        (μ t).hasFiniteMoment.memLp_id).const_smul h⁻¹).toLp
          (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x)) - hv.toLp (v t)‖ =
      (eLpNorm (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x) - v t x) 2
        ((μ t : ProbabilityMeasure E) : Measure E)).toReal := by
    intro h
    let hm_diff : MemLp (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x)) 2
        ((μ t : ProbabilityMeasure E) : Measure E) :=
      ((brenierMap_memLp_of_ac (μ t) (μ (t + h)) (hac t htI)).sub
        (μ t).hasFiniteMoment.memLp_id).const_smul h⁻¹
    have hsub : hm_diff.toLp (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x)) -
        hv.toLp (v t) = (hm_diff.sub hv).toLp
          (fun x ↦ h⁻¹ • (brenierMap (μ t) (μ (t + h)) x - x) - v t x) :=
      (MemLp.toLp_sub hm_diff hv).symm
    rw [hsub, Lp.norm_toLp]
  simp_rw [hnorm]
  have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
  exact htoReal.comp ht

/-- **A.e.-absolutely-continuous Brenier derivative on bounded subintervals**:
using `ae_exists_brenier_tendsto_eLpNorm_sub_div` on `[a, b] ⊆ I`, when `μ_t ≪ ρ` a.e. on
`(a, b)`, unique Kantorovich optimal maps `T h` from `μ_t` to `μ_{t+h}` satisfy
`‖h⁻¹ • (T h - id) - v_t‖_{L²(μ_t)} → 0` for a.e. `t ∈ (a, b)`. -/
theorem tangentField_firstOrder_brenier_ae_on_Icc
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hI_ne : I.Nonempty)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E} {v : ℝ → E → E}
    (hμ : ∀ a b : ℝ, a < b → Icc a b ⊆ I → AbsolutelyContinuousOnInterval μ a b)
    (hc : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      TauCeti.IsContinuityEquation
        (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E)) v a b)
    (hspeed : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E) ≤
        TauCeti.metricDerivative μ t)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I)
    (hac : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((μ t : ProbabilityMeasure E) : Measure E) ≪ ρ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ T : ℝ → E → E,
        (∀ h : ℝ, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) (T h)) ∧
        (∀ h : ℝ, ∀ S : E → E, TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          ((μ t : ProbabilityMeasure E) : Measure E)
          ((μ (t + h) : ProbabilityMeasure E) : Measure E) S →
          S =ᵐ[((μ t : ProbabilityMeasure E) : Measure E)] T h) ∧
        Tendsto (fun h ↦ eLpNorm (fun x ↦ h⁻¹ • (T h x - x) - v t x) 2
            ((μ t : ProbabilityMeasure E) : Measure E))
          (𝓝[≠] 0) (𝓝 0) := by
  have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans hsub
  have htan : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∃ hv : MemLp (v t) 2 ((μ t : ProbabilityMeasure E) : Measure E),
        hv.toLp (v t) ∈
          TauCeti.wassersteinTangentSpace ((μ t : ProbabilityMeasure E) : Measure E) := by
    have hmem := (tangentField_iff_memTangentSpace hI_open hI_conv hI_ne hμ hc).1 hspeed
    exact (ae_restrict_of_ae_restrict_of_subset hIoo hmem).mono
      fun _ ⟨hv, h⟩ ↦ ⟨hv, (mem_wassersteinTangentSpace_iff _ _).1 h⟩
  exact ae_exists_brenier_tendsto_eLpNorm_sub_div (hμ a b hab hsub) (hc a b hab hsub)
    (ae_restrict_of_ae_restrict_of_subset hIoo hspeed) htan hac

end VectorFields

section WassLogFun

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **Wasserstein logarithm map** (`log_σ^{W₂}(μ) = T_σ^μ - id`, L364, L377–379):
the vector field `x ↦ brenierMap σ μ x - x` on `E`. -/
@[nolint defsWithUnderscore]
def wassLogFun (σ μ : TauCeti.WassersteinSpace 2 E) : E → E :=
  fun x ↦ brenierMap σ μ x - x

/-- Definitional unfolding of `wassLogFun`. -/
theorem wassLogFun_def (σ μ : TauCeti.WassersteinSpace 2 E) :
    wassLogFun σ μ = fun x ↦ brenierMap σ μ x - x := by
  rfl

/-- Evaluation of `wassLogFun` at `x : E`. -/
@[simp]
theorem wassLogFun_apply (σ μ : TauCeti.WassersteinSpace 2 E) (x : E) :
    wassLogFun σ μ x = brenierMap σ μ x - x := by
  rfl

end WassLogFun

section GeodesicsAndLOT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- **McCann's displacement interpolation** (L352–355): given `σ ∈ P₂(E)` and `T ∈ L²(σ; E)`,
the curve `t ↦ ((1 - t) • id + t • T)_# σ` in `TauCeti.WassersteinSpace 2 E`. -/
@[nolint defsWithUnderscore]
def mccannGeodesic (σ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((σ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    TauCeti.WassersteinSpace 2 E :=
  (TauCeti.exists_coe_eq_map_of_memLp
    ((σ.hasFiniteMoment.memLp_id.const_smul (1 - t)).add (hT.const_smul t))).choose

/-- Definitional unfolding of `mccannGeodesic`. -/
theorem mccannGeodesic_def (σ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((σ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    mccannGeodesic σ T hT t =
      (TauCeti.exists_coe_eq_map_of_memLp
        ((σ.hasFiniteMoment.memLp_id.const_smul (1 - t)).add (hT.const_smul t))).choose := by
  rfl

/-- Underlying Borel measure of `mccannGeodesic σ T hT t`. -/
@[simp]
theorem coe_mccannGeodesic (σ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((σ : ProbabilityMeasure E) : Measure E)) (t : ℝ) :
    ((mccannGeodesic σ T hT t : ProbabilityMeasure E) : Measure E) =
      ((σ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (1 - t) • x + t • T x) :=
  (TauCeti.exists_coe_eq_map_of_memLp
    ((σ.hasFiniteMoment.memLp_id.const_smul (1 - t)).add (hT.const_smul t))).choose_spec

/-- At `t = 0`, `mccannGeodesic σ T hT 0 = σ`. -/
@[simp]
theorem mccannGeodesic_zero (σ : TauCeti.WassersteinSpace 2 E) (T : E → E)
    (hT : MemLp T 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    mccannGeodesic σ T hT 0 = σ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [coe_mccannGeodesic]

/-- At `t = 1`, if `T` pushes `σ` forward to `μ`, then `mccannGeodesic σ T hT 1 = μ`. -/
theorem mccannGeodesic_one {σ μ : TauCeti.WassersteinSpace 2 E} {T : E → E}
    (hT : MemLp T 2 ((σ : ProbabilityMeasure E) : Measure E))
    (hlaw : HasLaw T ((μ : ProbabilityMeasure E) : Measure E)
      ((σ : ProbabilityMeasure E) : Measure E)) :
    mccannGeodesic σ T hT 1 = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_mccannGeodesic, sub_self, zero_smul, one_smul, zero_add]
  exact hlaw.map_eq

/-- **McCann's interpolation of any Kantorovich optimal map is a Wasserstein geodesic segment**
(L351–355) when `σ ≪ ρ`. -/
theorem isGeodesicSegment_mccannGeodesic_of_isKantorovichOptimal
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    {σ μ : TauCeti.WassersteinSpace 2 F}
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ)
    {T : F → F} (hT : MemLp T 2 ((σ : ProbabilityMeasure F) : Measure F))
    (hT_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : F × F ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((σ : ProbabilityMeasure F) : Measure F) ((μ : ProbabilityMeasure F) : Measure F) T) :
    TauCeti.IsGeodesicSegment (mccannGeodesic σ T hT) σ μ :=
  (TauCeti.WassersteinSpace.isGeodesicSegment_iff_coe_eq_map_smul_add_smul_of_absolutelyContinuous
    hσ hT_opt).2 fun t _ ↦ coe_mccannGeodesic σ T hT t

/-- **McCann's interpolation of `brenierMap σ μ` is a constant-speed Wasserstein geodesic segment**
(L351–355) from `σ` to `μ` when `σ ≪ ρ`. -/
theorem isGeodesicSegment_mccannGeodesic
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    TauCeti.IsGeodesicSegment
      (mccannGeodesic σ (brenierMap σ μ) (brenierMap_memLp_of_ac σ μ hσ)) σ μ :=
  isGeodesicSegment_mccannGeodesic_of_isKantorovichOptimal hσ
    (brenierMap_memLp_of_ac σ μ hσ) (brenierMap_isKantorovichOptimal_of_ac σ μ hσ)

/-- Constant-speed distance along `mccannGeodesic` between `σ` and `μ`. -/
theorem dist_mccannGeodesic_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (mccannGeodesic σ (brenierMap σ μ) (brenierMap_memLp_of_ac σ μ hσ) s)
        (mccannGeodesic σ (brenierMap σ μ) (brenierMap_memLp_of_ac σ μ hσ) t) =
      |s - t| * dist σ μ :=
  (isGeodesicSegment_mccannGeodesic σ μ hσ).dist_eq s hs t ht

/-- **Existence of the tangent field of McCann's geodesic on `(0, 1)`** (L356–360):
the geodesic `γ(t) = mccannGeodesic σ (brenierMap σ μ) _ t` admits a Borel tangent velocity field
`v` on `(0, 1)` solving `IsContinuityEquation` with `‖v_t‖_{L²(γ_t)} = dist σ μ = |γ'|(t)`
almost everywhere on `(0, 1)`. -/
theorem exists_tangentField_mccannGeodesic
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    let γ := mccannGeodesic σ (brenierMap σ μ) (brenierMap_memLp_of_ac σ μ hσ)
    ∃ v : ℝ → F → F,
      TauCeti.IsContinuityEquation (fun t ↦ ((γ t : ProbabilityMeasure F) : Measure F)) v 0 1 ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 1),
        eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) =
          TauCeti.metricDerivative γ t ∧
        eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) =
          ENNReal.ofReal (dist σ μ)) := by
  classical
  intro γ
  let σ₀ : Measure F := ((σ : ProbabilityMeasure F) : Measure F)
  let hT : MemLp (brenierMap σ μ) 2 σ₀ := brenierMap_memLp_of_ac σ μ hσ
  let T' : F → F := hT.aemeasurable.mk (brenierMap σ μ)
  have hT'_meas : Measurable T' := hT.aemeasurable.measurable_mk
  have hTT' : brenierMap σ μ =ᵐ[σ₀] T' := hT.aemeasurable.ae_eq_mk
  let path : F → ℝ → F := fun x t ↦ (1 - t) • x + t • T' x
  let V : F → ℝ → F := fun x _ ↦ T' x - x
  have hpath_meas : Measurable (Function.uncurry path) :=
    ((continuous_const.sub continuous_snd).measurable.smul measurable_fst).add
      (continuous_snd.measurable.smul (hT'_meas.comp measurable_fst))
  have hV_meas : Measurable (Function.uncurry V) :=
    (hT'_meas.comp measurable_fst).sub measurable_fst
  have hpath_ac : ∀ᵐ x ∂σ₀, AbsolutelyContinuousOnInterval (path x) 0 1 :=
    ae_of_all _ fun x ↦
      ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
        (contDiff_id.smul contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
  have hpath_deriv : ∀ᵐ x ∂σ₀, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (path x) (V x t) t := by
    refine ae_of_all _ fun x ↦ ae_of_all _ fun t _ ↦ ?_
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
    have hd2 : HasDerivAt (fun s : ℝ ↦ s • T' x) ((1 : ℝ) • T' x) t :=
      (hasDerivAt_id t).smul_const (T' x)
    convert hd1.add hd2 using 1
    simp [V, sub_eq_add_neg, add_comm]
  have hT'_mem : MemLp (fun x ↦ T' x - x) 2 σ₀ :=
    (hT.ae_eq hTT').sub σ.hasFiniteMoment.memLp_id
  have hV_int1 : ∫⁻ x, (∫⁻ t in Ioo (0 : ℝ) 1, ‖V x t‖ₑ) ∂σ₀ < ∞ := by
    simp_rw [V, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, mul_one]
    have h1 : MemLp (fun x ↦ T' x - x) 1 σ₀ := hT'_mem.mono_exponent one_le_two
    have heq : ∫⁻ x, ‖T' x - x‖ₑ ∂σ₀ = eLpNorm (fun x ↦ T' x - x) 1 σ₀ := by
      rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable]
    rw [heq]
    exact h1.eLpNorm_lt_top
  obtain ⟨v, hce_map, -, hbound⟩ :=
    TauCeti.exists_isContinuityEquation_map σ₀ hpath_meas hV_meas hpath_ac hpath_deriv hV_int1
  have hmap_eq : (fun t ↦ σ₀.map fun x ↦ path x t) =
      fun t ↦ ((γ t : ProbabilityMeasure F) : Measure F) := by
    funext t
    rw [coe_mccannGeodesic]
    refine Measure.map_congr ?_
    filter_upwards [hTT'] with x hx
    simp only [path, hx]
  have hce : TauCeti.IsContinuityEquation (fun t ↦ ((γ t : ProbabilityMeasure F) : Measure F))
      v 0 1 := by
    rwa [← hmap_eq]
  have h2 := hbound 2 (by norm_num)
  have hmap_slice (t : ℝ) :
      σ₀.map (fun x ↦ path x t) = ((γ t : ProbabilityMeasure F) : Measure F) :=
    congrFun hmap_eq t
  simp_rw [hmap_slice] at h2
  have hdist_sq : ∫⁻ x, ‖T' x - x‖ₑ ^ (2 : ℝ) ∂σ₀ = ENNReal.ofReal (dist σ μ) ^ (2 : ℝ) := by
    obtain ⟨u, -, -, -, -, hopt, hdist, -, _⟩ := brenier_theorem σ μ hσ
    have hT_eq : ∇ (fun x ↦ (u x).toReal) =ᵐ[σ₀] T' :=
      (brenierMap_ae_eq_of_ac σ μ hσ hopt).trans hTT'
    have hhint : Integrable (fun x ↦ ‖T' x - x‖ ^ 2) σ₀ :=
      (memLp_two_iff_integrable_sq_norm hT'_mem.aestronglyMeasurable).1 hT'_mem
    have hlen : ∫⁻ x, ‖T' x - x‖ₑ ^ (2 : ℝ) ∂σ₀ = ENNReal.ofReal (∫ x, ‖T' x - x‖ ^ 2 ∂σ₀) := by
      rw [ofReal_integral_eq_lintegral_ofReal hhint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    have hint_eq : ∫ x, ‖T' x - x‖ ^ 2 ∂σ₀ = dist σ μ ^ 2 := by
      rw [hdist, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (hT_eq.symm.mono fun x hx ↦ ?_)
      simp [hx, norm_sub_rev]
    rw [hlen, hint_eq, ENNReal.ofReal_pow dist_nonneg 2, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  have hvt_sq (t : ℝ) : eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) ^ (2 : ℝ) =
      ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((γ t : ProbabilityMeasure F) : Measure F) := by
    have hv_t : AEStronglyMeasurable (v t) ((γ t : ProbabilityMeasure F) : Measure F) :=
      (hce.measurable_velocity.comp measurable_prodMk_left :
        Measurable (v t)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hv_t]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  have h2_int_le : ∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((γ t : ProbabilityMeasure F) : Measure F) ≤
      ENNReal.ofReal (dist σ μ) ^ (2 : ℝ) := by
    refine h2.trans_eq ?_
    simp_rw [V, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, mul_one]
    exact hdist_sq
  have hfin_int : ∫⁻ t in Ioo (0 : ℝ) 1,
      ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((γ t : ProbabilityMeasure F) : Measure F) ≠ ∞ :=
    (h2_int_le.trans_lt (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top)).ne
  have h2_le : ∫⁻ t in Ioo (0 : ℝ) 1,
      eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) ^ (2 : ℝ) ≤
      ENNReal.ofReal (dist σ μ) ^ (2 : ℝ) := by
    have hlhs : ∫⁻ t in Ioo (0 : ℝ) 1,
        eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) ^ (2 : ℝ) =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          ∫⁻ x, ‖v t x‖ₑ ^ (2 : ℝ) ∂((γ t : ProbabilityMeasure F) : Measure F) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hvt_sq t
    exact hlhs.symm ▸ h2_int_le
  have hseg := isGeodesicSegment_mccannGeodesic σ μ hσ
  have hlow := ae_metricDerivative_le_eLpNorm_of_lintegral_sq_ne_top
    hseg.continuousOn hce hfin_int
  have hlow_d : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ENNReal.ofReal (dist σ μ) ≤ eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) := by
    filter_upwards [hlow, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    rwa [hseg.metricDerivative_eq ht_mem] at ht
  have hv_eLp_meas : AEMeasurable
      (fun t ↦ eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) ^ (2 : ℝ))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simp_rw [hvt_sq]
    exact (hce.measurable_velocity.eNorm.pow_const 2).aemeasurable_lintegral_measure
      hce.measurable (ae_of_all _ fun t ↦ measure_ne_top _ _)
  have hsq_eq := ae_eq_of_ae_le_of_lintegral_le
    (hlow_d.mono fun _ ht ↦ ENNReal.rpow_le_rpow ht zero_le_two)
    (by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, mul_one]
      exact (ENNReal.rpow_lt_top_of_nonneg zero_le_two ENNReal.ofReal_ne_top).ne)
    hv_eLp_meas
    (by
      simpa only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, mul_one] using h2_le)
  refine ⟨v, hce, ?_⟩
  filter_upwards [hsq_eq, ae_restrict_mem measurableSet_Ioo] with t ht_sq ht_mem
  have heq : eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) =
      ENNReal.ofReal (dist σ μ) :=
    ((ENNReal.strictMono_rpow_of_pos (by norm_num : (0 : ℝ) < 2)).injective ht_sq).symm
  exact ⟨heq.trans (hseg.metricDerivative_eq ht_mem).symm, heq⟩

/-- **Tangent-field velocity identity for McCann's geodesic** (L356–360):
any jointly Borel measurable velocity field `v` pulling back along `(1 - t) • id + t • T_σ^μ`
to `T_σ^μ - id` (i.e., `v_t((1 - t) x + t T_σ^μ x) = T_σ^μ x - x` for `σ`-a.e. `x` and a.e.
`t ∈ (0, 1)`) solves the continuity equation for `mccannGeodesic` with `‖v_t‖_{L²(γ_t)} = dist σ μ
= |γ'|(t)`, and is therefore the unique tangent field of `mccannGeodesic`. -/
theorem isTangentField_mccannGeodesic_of_comp_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ)
    {v : ℝ → F → F} (hv : Measurable (Function.uncurry v))
    (hcomp : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ᵐ x ∂((σ : ProbabilityMeasure F) : Measure F),
        v t ((1 - t) • x + t • brenierMap σ μ x) = brenierMap σ μ x - x) :
    let γ := mccannGeodesic σ (brenierMap σ μ) (brenierMap_memLp_of_ac σ μ hσ)
    TauCeti.IsContinuityEquation (fun t ↦ ((γ t : ProbabilityMeasure F) : Measure F)) v 0 1 ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      (∀ᵐ x ∂((σ : ProbabilityMeasure F) : Measure F),
        v t ((1 - t) • x + t • brenierMap σ μ x) = brenierMap σ μ x - x) →
      eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) = ENNReal.ofReal (dist σ μ) ∧
      eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) =
        TauCeti.metricDerivative γ t := by
  classical
  intro γ
  let σ₀ : Measure F := ((σ : ProbabilityMeasure F) : Measure F)
  let hT : MemLp (brenierMap σ μ) 2 σ₀ := brenierMap_memLp_of_ac σ μ hσ
  let T' : F → F := hT.aemeasurable.mk (brenierMap σ μ)
  have hT'_meas : Measurable T' := hT.aemeasurable.measurable_mk
  have hTT' : brenierMap σ μ =ᵐ[σ₀] T' := hT.aemeasurable.ae_eq_mk
  let path : F → ℝ → F := fun x t ↦ (1 - t) • x + t • T' x
  have hpath_meas : Measurable (Function.uncurry path) :=
    ((continuous_const.sub continuous_snd).measurable.smul measurable_fst).add
      (continuous_snd.measurable.smul (hT'_meas.comp measurable_fst))
  have hT'_mem : MemLp (fun x ↦ T' x - x) 2 σ₀ :=
    (hT.ae_eq hTT').sub σ.hasFiniteMoment.memLp_id
  have hnorm_T : eLpNorm (fun x ↦ T' x - x) 2 σ₀ = ENNReal.ofReal (dist σ μ) := by
    obtain ⟨u, -, -, -, -, hopt, hdist, -, _⟩ := brenier_theorem σ μ hσ
    have hT_eq : ∇ (fun x ↦ (u x).toReal) =ᵐ[σ₀] T' :=
      (brenierMap_ae_eq_of_ac σ μ hσ hopt).trans hTT'
    rw [eLpNorm_two_eq_ofReal_sqrt_integral hT'_mem]
    congr 1
    rw [hdist]
    congr 1
    refine integral_congr_ae (hT_eq.symm.mono fun x hx ↦ ?_)
    simp [hx, norm_sub_rev]
  have hswap : ∀ᵐ x ∂σ₀, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      v t (path x t) = T' x - x := by
    have hm1 : Measurable (fun z : F × ℝ ↦ v z.2 (path z.1 z.2)) :=
      hv.comp (measurable_snd.prodMk hpath_meas)
    have hm2 : Measurable (fun z : F × ℝ ↦ T' z.1 - z.1) :=
      (hT'_meas.comp measurable_fst).sub measurable_fst
    have hp_meas : MeasurableSet {z : F × ℝ | v z.2 (path z.1 z.2) = T' z.1 - z.1} :=
      measurableSet_eq_fun hm1 hm2
    have _ : SFinite (volume.restrict (Ioo (0 : ℝ) 1)) := inferInstance
    rw [Measure.ae_ae_comm hp_meas]
    filter_upwards [hcomp] with t ht
    filter_upwards [ht, hTT'] with x hx htx
    simpa only [path, htx] using hx
  have hce : TauCeti.IsContinuityEquation (fun t ↦ ((γ t : ProbabilityMeasure F) : Measure F))
      v 0 1 := by
    have hmap_eq : (fun t ↦ σ₀.map fun x ↦ path x t) =
        fun t ↦ ((γ t : ProbabilityMeasure F) : Measure F) := by
      funext t
      rw [coe_mccannGeodesic]
      exact Measure.map_congr (hTT'.mono fun x hx ↦ by simp [path, hx])
    rw [← hmap_eq]
    refine TauCeti.isContinuityEquation_map σ₀ hpath_meas hv ?_ ?_ ?_
    · exact ae_of_all _ fun x ↦
        ((contDiff_const.sub contDiff_id).smul contDiff_const |>.add
          (contDiff_id.smul contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
    · filter_upwards [hswap] with x hx
      rw [ae_restrict_iff' measurableSet_Ioo] at hx
      filter_upwards [hx] with t ht htmem
      have heq := ht htmem
      have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x
      have hd2 : HasDerivAt (fun s : ℝ ↦ s • T' x) ((1 : ℝ) • T' x) t :=
        (hasDerivAt_id t).smul_const (T' x)
      rw [heq]
      convert hd1.add hd2 using 1
      simp [sub_eq_add_neg, add_comm]
    · have hlint_eq : ∫⁻ x, (∫⁻ t in Ioo (0 : ℝ) 1, ‖v t (path x t)‖ₑ) ∂σ₀ =
          ∫⁻ x, ‖T' x - x‖ₑ ∂σ₀ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hswap] with x hx
        have hl : ∫⁻ t in Ioo (0 : ℝ) 1, ‖v t (path x t)‖ₑ =
            ∫⁻ _ in Ioo (0 : ℝ) 1, ‖T' x - x‖ₑ :=
          lintegral_congr_ae (hx.mono fun t ht ↦ congrArg (‖·‖ₑ) ht)
        simpa [lintegral_const, Real.volume_Ioo] using hl
      rw [hlint_eq]
      have h1 : MemLp (fun x ↦ T' x - x) 1 σ₀ := hT'_mem.mono_exponent one_le_two
      rw [← eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable]
      exact h1.eLpNorm_lt_top
  refine ⟨hce, fun t ht hcomp_t ↦ ?_⟩
  have heq_t : eLpNorm (v t) 2 ((γ t : ProbabilityMeasure F) : Measure F) =
      eLpNorm (fun x ↦ T' x - x) 2 σ₀ := by
    have hpath_t : Measurable (fun x ↦ (1 - t) • x + t • T' x) :=
      (measurable_id.const_smul (1 - t)).add (hT'_meas.const_smul t)
    have hmap_t : σ₀.map (fun x ↦ (1 - t) • x + t • brenierMap σ μ x) =
        σ₀.map (fun x ↦ (1 - t) • x + t • T' x) :=
      Measure.map_congr (hTT'.mono fun x hx ↦ by simp [hx])
    have hv_t : AEStronglyMeasurable (v t) (σ₀.map fun x ↦ (1 - t) • x + t • T' x) :=
      (hv.comp measurable_prodMk_left : Measurable (v t)).aestronglyMeasurable
    rw [coe_mccannGeodesic, hmap_t, eLpNorm_map_measure hv_t hpath_t.aemeasurable]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hcomp_t, hTT'] with x hx htx
    simpa only [Function.comp_apply, htx] using hx
  have hseg := isGeodesicSegment_mccannGeodesic σ μ hσ
  exact ⟨heq_t.trans hnorm_T, (heq_t.trans hnorm_T).trans (hseg.metricDerivative_eq ht).symm⟩

/-- When `σ ≪ ρ`, `wassLogFun σ μ` belongs to `L²(σ; E)`. -/
theorem memLp_wassLogFun
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    MemLp (wassLogFun σ μ) 2 ((σ : ProbabilityMeasure F) : Measure F) :=
  (brenierMap_memLp_of_ac σ μ hσ).sub σ.hasFiniteMoment.memLp_id

/-- **Wasserstein logarithm element in `Lp E 2 σ`** (`log_σ^{W₂}(μ)`, L364, L379). -/
@[nolint defsWithUnderscore]
def wassLog
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    Lp F 2 ((σ : ProbabilityMeasure F) : Measure F) :=
  (memLp_wassLogFun σ μ hσ).toLp (wassLogFun σ μ)

/-- Definitional unfolding of `wassLog`. -/
theorem wassLog_def
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    wassLog σ μ hσ = (memLp_wassLogFun σ μ hσ).toLp (wassLogFun σ μ) := by
  rfl

/-- `wassLog σ μ hσ` equals `wassLogFun σ μ` `σ`-almost everywhere. -/
theorem wassLog_ae_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    (wassLog σ μ hσ : F → F) =ᵐ[((σ : ProbabilityMeasure F) : Measure F)] wassLogFun σ μ :=
  (memLp_wassLogFun σ μ hσ).coeFn_toLp

/-- **Wasserstein exponential map** (`exp_σ^{W₂}(v) = (id + v)_# σ`, L368):
the pushforward of `σ ∈ P₂(E)` along `x ↦ x + v x` for `v ∈ L²(σ; E)`. -/
@[nolint defsWithUnderscore]
def wassExp (σ : TauCeti.WassersteinSpace 2 E) (v : E → E)
    (hv : MemLp v 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    TauCeti.WassersteinSpace 2 E :=
  MeasureTheory.wassersteinPushforwardLinear σ v hv 1

/-- Definitional unfolding of `wassExp`. -/
theorem wassExp_def (σ : TauCeti.WassersteinSpace 2 E) (v : E → E)
    (hv : MemLp v 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    wassExp σ v hv = MeasureTheory.wassersteinPushforwardLinear σ v hv 1 := by
  rfl

/-- Underlying Borel measure of `wassExp σ v hv`. -/
@[simp]
theorem coe_wassExp (σ : TauCeti.WassersteinSpace 2 E) (v : E → E)
    (hv : MemLp v 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    ((wassExp σ v hv : ProbabilityMeasure E) : Measure E) =
      ((σ : ProbabilityMeasure E) : Measure E).map (fun x ↦ x + v x) := by
  rw [wassExp_def, MeasureTheory.coe_wassersteinPushforwardLinear]
  simp_rw [one_smul]

/-- `wassExp σ (h • v) (hv.const_smul h)` equals
`MeasureTheory.wassersteinPushforwardLinear σ v hv h` (L373: `(id + h v)_# σ = exp_σ^{W₂}(h v)`).
-/
theorem wassExp_smul_eq_wassersteinPushforwardLinear
    (σ : TauCeti.WassersteinSpace 2 E) (v : E → E)
    (hv : MemLp v 2 ((σ : ProbabilityMeasure E) : Measure E)) (h : ℝ) :
    wassExp σ (h • v) (hv.const_smul h) = MeasureTheory.wassersteinPushforwardLinear σ v hv h := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_wassExp, MeasureTheory.coe_wassersteinPushforwardLinear]
  rfl

/-- At `v = 0`, `wassExp σ 0 hv = σ`. -/
@[simp]
theorem wassExp_zero (σ : TauCeti.WassersteinSpace 2 E)
    (hv : MemLp (0 : E → E) 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    wassExp σ 0 hv = σ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  simp [coe_wassExp]

/-- **Right-inverse identity (`exp_σ^{W₂}(log_σ^{W₂}(μ)) = μ`, L366–369)**:
when `σ ≪ ρ`, pushing `σ` forward along `id + wassLogFun σ μ = brenierMap σ μ` recovers `μ`. -/
theorem wassExp_wassLogFun
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    wassExp σ (wassLogFun σ μ) (memLp_wassLogFun σ μ hσ) = μ := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_wassExp]
  simp only [wassLogFun_apply, add_sub_cancel]
  exact (brenierMap_hasLaw_of_ac σ μ hσ).map_eq

/-- McCann's geodesic expressed via `wassExp` and `wassLogFun`:
`mccannGeodesic σ (brenierMap σ μ) _ t = wassExp σ (t • wassLogFun σ μ) _`. -/
theorem mccannGeodesic_eq_wassExp_smul_wassLogFun
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) (t : ℝ) :
    mccannGeodesic σ (brenierMap σ μ) (brenierMap_memLp_of_ac σ μ hσ) t =
      wassExp σ (t • wassLogFun σ μ) ((memLp_wassLogFun σ μ hσ).const_smul t) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_mccannGeodesic, coe_wassExp]
  refine Measure.map_congr (ae_of_all _ fun x ↦ ?_)
  simp only [wassLogFun_apply, Pi.smul_apply, sub_smul, one_smul, smul_sub]
  abel

section WassExpDist

variable [CompleteSpace E]

/-- **Lipschitz continuity / nonexpansiveness of `wassExp σ` from `L²(σ)` to `P₂(E)`**:
`W₂(exp_σ(v₁), exp_σ(v₂)) ≤ ‖v₁ - v₂‖_{L²(σ)}`. -/
theorem dist_wassExp_le_toReal_eLpNorm_sub
    (σ : TauCeti.WassersteinSpace 2 E) {v₁ v₂ : E → E}
    (hv₁ : MemLp v₁ 2 ((σ : ProbabilityMeasure E) : Measure E))
    (hv₂ : MemLp v₂ 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    dist (wassExp σ v₁ hv₁) (wassExp σ v₂ hv₂) ≤
      (eLpNorm (fun x ↦ v₁ x - v₂ x) 2 ((σ : ProbabilityMeasure E) : Measure E)).toReal := by
  have h := dist_map_le_toReal_eLpNorm_sub (σ.hasFiniteMoment.memLp_id.add hv₁)
    (σ.hasFiniteMoment.memLp_id.add hv₂) (coe_wassExp σ v₁ hv₁) (coe_wassExp σ v₂ hv₂)
  refine h.trans_eq ?_
  congr 1
  refine eLpNorm_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, id_eq, add_sub_add_left_eq_sub]

/-- `Lp`-norm form of `dist_wassExp_le_toReal_eLpNorm_sub`. -/
theorem dist_wassExp_le_norm_sub
    (σ : TauCeti.WassersteinSpace 2 E) {v₁ v₂ : E → E}
    (hv₁ : MemLp v₁ 2 ((σ : ProbabilityMeasure E) : Measure E))
    (hv₂ : MemLp v₂ 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    dist (wassExp σ v₁ hv₁) (wassExp σ v₂ hv₂) ≤ ‖hv₁.toLp v₁ - hv₂.toLp v₂‖ := by
  refine (dist_wassExp_le_toReal_eLpNorm_sub σ hv₁ hv₂).trans_eq ?_
  have hsub : hv₁.toLp v₁ - hv₂.toLp v₂ = (hv₁.sub hv₂).toLp (fun x ↦ v₁ x - v₂ x) :=
    (MemLp.toLp_sub hv₁ hv₂).symm
  rw [hsub, Lp.norm_toLp]

/-- Distance from basepoint `σ` to `wassExp σ v hv` is at most `‖v‖_{L²(σ)}`. -/
theorem dist_self_wassExp_le_norm
    (σ : TauCeti.WassersteinSpace 2 E) {v : E → E}
    (hv : MemLp v 2 ((σ : ProbabilityMeasure E) : Measure E)) :
    dist σ (wassExp σ v hv) ≤ ‖hv.toLp v‖ := by
  have h := dist_wassExp_le_norm_sub σ (MemLp.zero : MemLp 0 2 _) hv
  simpa only [wassExp_zero, MemLp.toLp_zero, zero_sub, norm_neg] using h

end WassExpDist

/-- **Exact radial isometry of the LOT map at the basepoint `σ`** (L273, L377–379):
when `σ ≪ ρ`, `W₂(σ, μ) = ‖wassLog σ μ‖_{L²(σ)} = (∫ ‖T_σ^μ(x) - x‖² dσ)^{1/2}`. -/
theorem dist_eq_norm_wassLog
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    dist σ μ = ‖wassLog σ μ hσ‖ := by
  obtain ⟨u, -, -, -, -, hopt, hdist, -, _⟩ := brenier_theorem σ μ hσ
  have hT_eq := brenierMap_ae_eq_of_ac σ μ hσ hopt
  have hreal : dist σ μ = Real.sqrt (∫ x, ‖wassLogFun σ μ x‖ ^ 2
      ∂((σ : ProbabilityMeasure F) : Measure F)) := by
    rw [hdist]
    congr 1
    refine integral_congr_ae (hT_eq.symm.mono fun x hx ↦ ?_)
    simp [wassLogFun_apply, hx, norm_sub_rev]
  rw [hreal, wassLog_def, Lp.norm_toLp,
    sqrt_integral_sq_norm_eq_toReal_eLpNorm (memLp_wassLogFun σ μ hσ)]

/-- **Linearized OT upper bound** (L377–380):
for any `μ₁, μ₂ ∈ P₂(E)` and reference `σ ≪ ρ`, `W₂(μ₁, μ₂) ≤ ‖wassLog σ μ₁ - wassLog σ μ₂‖`. -/
theorem dist_le_norm_wassLog_sub
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ μ₁ μ₂ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    dist μ₁ μ₂ ≤ ‖wassLog σ μ₁ hσ - wassLog σ μ₂ hσ‖ := by
  have h := dist_wassExp_le_norm_sub σ (memLp_wassLogFun σ μ₁ hσ) (memLp_wassLogFun σ μ₂ hσ)
  rwa [wassExp_wassLogFun σ μ₁ hσ, wassExp_wassLogFun σ μ₂ hσ] at h

/-- **Injectivity of the LOT embedding `μ ↦ wassLog σ μ` into `L²(σ; E)`** (L377–379). -/
theorem wassLog_injective
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ρ : Measure F} [ρ.IsAddHaarMeasure]
    (σ : TauCeti.WassersteinSpace 2 F)
    (hσ : ((σ : ProbabilityMeasure F) : Measure F) ≪ ρ) :
    Function.Injective (fun μ ↦ wassLog σ μ hσ) := by
  intro μ₁ μ₂ heq
  dsimp only at heq
  have hae : wassLogFun σ μ₁ =ᵐ[((σ : ProbabilityMeasure F) : Measure F)] wassLogFun σ μ₂ := by
    refine (wassLog_ae_eq σ μ₁ hσ).symm.trans ?_
    rw [heq]
    exact wassLog_ae_eq σ μ₂ hσ
  rw [← wassExp_wassLogFun σ μ₁ hσ, ← wassExp_wassLogFun σ μ₂ hσ]
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_wassExp, coe_wassExp]
  exact Measure.map_congr (hae.mono fun x hx ↦ by
    simp only [wassLogFun_apply, sub_left_inj] at hx
    simp [hx])

end GeodesicsAndLOT

end Papers.arxiv_2408_01857
