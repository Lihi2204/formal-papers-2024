module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalSpaces.AlmostAutomorphicSpaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_08088.ZAlmostAutomorphic
public import Papers.arxiv_2406_08088.AsymptoticZAA

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Composition Theorems for $\mathbb{Z}$-Almost Automorphic Functions

This module formalizes Section 3.3 of Chávez and Quiñones Huatangari (2025, `arXiv:2406.08088`),
developing parameterized piecewise continuous, $\mathbb{Z}$-almost automorphic, and asymptotically
$\mathbb{Z}$-almost automorphic functions along with composition theorems under standard Lean
axioms:

1. **Parameterized piecewise continuous spaces $PC_{\mathbb{Z}}^1(\mathbb{T} \times X; Y)$**:
   `IsPiecewiseContinuousZParam` on $\mathbb{R} \times X$ and
   `IsPiecewiseContinuousZNonnegParam` on $\mathbb{R}^+ \times X$, together with vector-space
   closure.
2. **Uniform continuity in the second variable
   $\mathcal{C}_{\mathcal{B}}(\mathcal{T} \times X; Y)$**:
   `IsUniformlyContinuousOnSecond`, closure extension `IsUniformlyContinuousOnSecond.closure`,
   the floor-trigonometric example `isUniformlyContinuousOnSecond_floor_mul_sin_norm`, and
   composition invariance in $PC_{\mathbb{Z}}(\mathbb{R}; Y)$ and $PC_{\mathbb{Z}}(\mathbb{R}^+; Y)$
   (`isPiecewiseContinuousZ_comp`, `isPiecewiseContinuousZNonneg_comp`).
3. **Parameterized $\mathbb{Z}$-almost automorphy and vanishing**:
   `IsParamZAlmostAutomorphic` ($\mathbb{Z}AA(\mathbb{R} \times X; Y)$), `IsParamVanishingPCZ`
   ($\mathbb{Z}_0 C(\mathbb{R}^+ \times X; Y)$), and `IsParamAsymptoticallyZAlmostAutomorphic`
   ($\mathbb{Z}AAA(\mathbb{R}^+ \times X; Y)$).
4. **Composition theorems**:
   - Transfer of uniform continuity in $x$ to shift limits
     (`IsUniformlyContinuousOnSecond.of_tendstoUniformlyOn_shift`).
   - Composition in $\mathbb{Z}AA(\mathbb{R}; Y)$ (`isZAlmostAutomorphic_comp`,
     `isBoundedZAlmostAutomorphic_comp`).
   - Extension of uniform continuity from $\mathbb{R}^+$ to $\mathbb{R}$
     (`isUniformlyContinuousOnSecond_univ_of_isParamZAlmostAutomorphic`).
   - Composition in $\mathbb{Z}AAA(\mathbb{R}^+; Y)$ under relative compactness of the trajectory
     (`isAsymptoticallyZAlmostAutomorphic_comp_of_isCompact_closure`), under global uniform
     continuity (`isAsymptoticallyZAlmostAutomorphic_comp_of_univ`), and under uniform Lipschitz
     continuity (`isAsymptoticallyZAlmostAutomorphic_comp_of_lipschitz`).
-/

public section

open Filter Set Topology AlmostAutomorphic
open scoped NNReal

namespace Papers.arxiv_2406_08088

/-! ### Parameterized Piecewise Continuous Functions $PC_{\mathbb{Z}}^1(\mathbb{T} \times X; Y)$ -/

section ParameterizedPCZ

/-- A map `f : ℝ → X → Y` belongs to `PC_ℤ¹(ℝ × X; Y)` if for every `x : X`, `t ↦ f t x` lies
in `PC_ℤ(ℝ; Y)`, and for every `t : ℝ`, `x ↦ f t x` is continuous on `X`. -/
def IsPiecewiseContinuousZParam {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℝ → X → Y) : Prop :=
  (∀ x : X, IsPiecewiseContinuousZ (fun t ↦ f t x)) ∧ ∀ t : ℝ, Continuous (f t)

/-- Definitional unfolding of `IsPiecewiseContinuousZParam`. -/
theorem isPiecewiseContinuousZParam_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℝ → X → Y) :
    IsPiecewiseContinuousZParam f =
      ((∀ x : X, IsPiecewiseContinuousZ (fun t ↦ f t x)) ∧ ∀ t : ℝ, Continuous (f t)) := by rfl

/-- Characterization of `IsPiecewiseContinuousZParam`. -/
@[simp, grind =]
theorem isPiecewiseContinuousZParam_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ → X → Y} :
    IsPiecewiseContinuousZParam f ↔
      (∀ x : X, IsPiecewiseContinuousZ (fun t ↦ f t x)) ∧ ∀ t : ℝ, Continuous (f t) := by rfl

/-- Every jointly continuous map `ℝ × X → Y` belongs to `PC_ℤ¹(ℝ × X; Y)`. -/
theorem isPiecewiseContinuousZParam_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℝ → X → Y} (hf : Continuous (Function.uncurry f)) :
    IsPiecewiseContinuousZParam f :=
  ⟨fun _ ↦ isPiecewiseContinuousZ_of_continuous (hf.comp (continuous_id.prodMk continuous_const)),
   fun _ ↦ hf.comp (continuous_const.prodMk continuous_id)⟩

/-- Constant parameterized functions belong to `PC_ℤ¹(ℝ × X; Y)`. -/
theorem isPiecewiseContinuousZParam_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : Y) : IsPiecewiseContinuousZParam (fun (_ : ℝ) (_ : X) ↦ c) :=
  isPiecewiseContinuousZParam_of_continuous continuous_const

theorem IsPiecewiseContinuousZParam.eval {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℝ → X → Y} (hf : IsPiecewiseContinuousZParam f) (x : X) :
    IsPiecewiseContinuousZ (fun t ↦ f t x) :=
  (isPiecewiseContinuousZParam_iff.mp hf).1 x

theorem IsPiecewiseContinuousZParam.continuous_snd {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℝ → X → Y} (hf : IsPiecewiseContinuousZParam f) (t : ℝ) :
    Continuous (f t) :=
  (isPiecewiseContinuousZParam_iff.mp hf).2 t

theorem IsPiecewiseContinuousZParam.add {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Add Y] [ContinuousAdd Y] {f g : ℝ → X → Y} (hf : IsPiecewiseContinuousZParam f)
    (hg : IsPiecewiseContinuousZParam g) :
    IsPiecewiseContinuousZParam (fun t x ↦ f t x + g t x) :=
  ⟨fun x ↦ (hf.eval x).add (hg.eval x),
   fun t ↦ (hf.continuous_snd t).add (hg.continuous_snd t)⟩

theorem IsPiecewiseContinuousZParam.neg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Neg Y] [ContinuousNeg Y] {f : ℝ → X → Y} (hf : IsPiecewiseContinuousZParam f) :
    IsPiecewiseContinuousZParam (fun t x ↦ -f t x) :=
  ⟨fun x ↦ (hf.eval x).neg, fun t ↦ (hf.continuous_snd t).neg⟩

theorem IsPiecewiseContinuousZParam.sub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Sub Y] [ContinuousSub Y] {f g : ℝ → X → Y} (hf : IsPiecewiseContinuousZParam f)
    (hg : IsPiecewiseContinuousZParam g) :
    IsPiecewiseContinuousZParam (fun t x ↦ f t x - g t x) :=
  ⟨fun x ↦ (hf.eval x).sub (hg.eval x),
   fun t ↦ (hf.continuous_snd t).sub (hg.continuous_snd t)⟩

theorem IsPiecewiseContinuousZParam.smul {𝕜 X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul 𝕜 Y] [ContinuousConstSMul 𝕜 Y] (c : 𝕜) {f : ℝ → X → Y}
    (hf : IsPiecewiseContinuousZParam f) :
    IsPiecewiseContinuousZParam (fun t x ↦ c • f t x) :=
  ⟨fun x ↦ (hf.eval x).smul c, fun t ↦ (hf.continuous_snd t).const_smul c⟩

/-- A map `f : ℝ → X → Y` belongs to `PC_ℤ¹(ℝ⁺ × X; Y)` if for every `x : X`, `t ↦ f t x` lies
in `PC_ℤ(ℝ⁺; Y)`, and for every `t ≥ 0`, `x ↦ f t x` is continuous on `X`. -/
def IsPiecewiseContinuousZNonnegParam {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℝ → X → Y) : Prop :=
  (∀ x : X, IsPiecewiseContinuousZNonneg (fun t ↦ f t x)) ∧ ∀ t : ℝ, 0 ≤ t → Continuous (f t)

/-- Definitional unfolding of `IsPiecewiseContinuousZNonnegParam`. -/
theorem isPiecewiseContinuousZNonnegParam_def {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : ℝ → X → Y) :
    IsPiecewiseContinuousZNonnegParam f =
      ((∀ x : X, IsPiecewiseContinuousZNonneg (fun t ↦ f t x)) ∧
        ∀ t : ℝ, 0 ≤ t → Continuous (f t)) := by rfl

/-- Characterization of `IsPiecewiseContinuousZNonnegParam`. -/
@[simp, grind =]
theorem isPiecewiseContinuousZNonnegParam_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℝ → X → Y} :
    IsPiecewiseContinuousZNonnegParam f ↔
      (∀ x : X, IsPiecewiseContinuousZNonneg (fun t ↦ f t x)) ∧
        ∀ t : ℝ, 0 ≤ t → Continuous (f t) := by rfl

/-- Every function in `PC_ℤ¹(ℝ × X; Y)` restricts to `PC_ℤ¹(ℝ⁺ × X; Y)`. -/
theorem IsPiecewiseContinuousZParam.isPiecewiseContinuousZNonnegParam {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : ℝ → X → Y}
    (hf : IsPiecewiseContinuousZParam f) : IsPiecewiseContinuousZNonnegParam f :=
  ⟨fun x ↦ (hf.eval x).isPiecewiseContinuousZNonneg, fun t _ ↦ hf.continuous_snd t⟩

/-- Every map jointly continuous on `[0, ∞) × X` belongs to `PC_ℤ¹(ℝ⁺ × X; Y)`. -/
theorem isPiecewiseContinuousZNonnegParam_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℝ → X → Y}
    (hf : ContinuousOn (Function.uncurry f) (Set.Ici 0 ×ˢ Set.univ)) :
    IsPiecewiseContinuousZNonnegParam f :=
  ⟨fun _ ↦ isPiecewiseContinuousZNonneg_of_continuousOn
      (hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ht ↦ ⟨ht, trivial⟩),
   fun _ ht ↦ hf.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩⟩

theorem IsPiecewiseContinuousZNonnegParam.eval {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℝ → X → Y} (hf : IsPiecewiseContinuousZNonnegParam f) (x : X) :
    IsPiecewiseContinuousZNonneg (fun t ↦ f t x) :=
  (isPiecewiseContinuousZNonnegParam_iff.mp hf).1 x

theorem IsPiecewiseContinuousZNonnegParam.continuous_snd {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : ℝ → X → Y} (hf : IsPiecewiseContinuousZNonnegParam f) {t : ℝ}
    (ht : 0 ≤ t) : Continuous (f t) :=
  (isPiecewiseContinuousZNonnegParam_iff.mp hf).2 t ht

theorem IsPiecewiseContinuousZNonnegParam.congr {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f g : ℝ → X → Y} (hf : IsPiecewiseContinuousZNonnegParam f)
    (hfg : ∀ t ≥ 0, ∀ x : X, f t x = g t x) : IsPiecewiseContinuousZNonnegParam g :=
  ⟨fun x ↦ (hf.eval x).congr fun t ht ↦ hfg t ht x,
   fun t ht ↦ (hf.continuous_snd ht).congr fun x ↦ hfg t ht x⟩

theorem IsPiecewiseContinuousZNonnegParam.add {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Add Y] [ContinuousAdd Y] {f g : ℝ → X → Y}
    (hf : IsPiecewiseContinuousZNonnegParam f) (hg : IsPiecewiseContinuousZNonnegParam g) :
    IsPiecewiseContinuousZNonnegParam (fun t x ↦ f t x + g t x) :=
  ⟨fun x ↦ (hf.eval x).add (hg.eval x),
   fun _ ht ↦ (hf.continuous_snd ht).add (hg.continuous_snd ht)⟩

theorem IsPiecewiseContinuousZNonnegParam.neg {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Neg Y] [ContinuousNeg Y] {f : ℝ → X → Y}
    (hf : IsPiecewiseContinuousZNonnegParam f) :
    IsPiecewiseContinuousZNonnegParam (fun t x ↦ -f t x) :=
  ⟨fun x ↦ (hf.eval x).neg, fun _ ht ↦ (hf.continuous_snd ht).neg⟩

theorem IsPiecewiseContinuousZNonnegParam.sub {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Sub Y] [ContinuousSub Y] {f g : ℝ → X → Y}
    (hf : IsPiecewiseContinuousZNonnegParam f) (hg : IsPiecewiseContinuousZNonnegParam g) :
    IsPiecewiseContinuousZNonnegParam (fun t x ↦ f t x - g t x) :=
  ⟨fun x ↦ (hf.eval x).sub (hg.eval x),
   fun _ ht ↦ (hf.continuous_snd ht).sub (hg.continuous_snd ht)⟩

theorem IsPiecewiseContinuousZNonnegParam.smul {𝕜 X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SMul 𝕜 Y] [ContinuousConstSMul 𝕜 Y] (c : 𝕜) {f : ℝ → X → Y}
    (hf : IsPiecewiseContinuousZNonnegParam f) :
    IsPiecewiseContinuousZNonnegParam (fun t x ↦ c • f t x) :=
  ⟨fun x ↦ (hf.eval x).smul c, fun _ ht ↦ (hf.continuous_snd ht).const_smul c⟩

end ParameterizedPCZ

/-! ### Uniform Continuity in the Second Variable
    $\mathcal{C}_{\mathcal{B}}(\mathcal{T} \times X; Y)$ -/

section UniformlyContinuousOnSecond

/-- A parameterized map `f : ℝ → X → Y` belongs to `𝒞_B(T × X; Y)` if `x ↦ f t x` is uniformly
continuous on `B` uniformly with respect to `t ∈ T`. -/
def IsUniformlyContinuousOnSecond {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (B : Set X) (T : Set ℝ) (f : ℝ → X → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t ∈ T, ∀ x₁ ∈ B, ∀ x₂ ∈ B, dist x₁ x₂ < δ → dist (f t x₁) (f t x₂) < ε

/-- Definitional unfolding of `IsUniformlyContinuousOnSecond`. -/
theorem isUniformlyContinuousOnSecond_def {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (B : Set X) (T : Set ℝ) (f : ℝ → X → Y) :
    IsUniformlyContinuousOnSecond B T f =
      (∀ ε > 0, ∃ δ > 0, ∀ t ∈ T, ∀ x₁ ∈ B, ∀ x₂ ∈ B,
        dist x₁ x₂ < δ → dist (f t x₁) (f t x₂) < ε) := by rfl

/-- Characterization of `IsUniformlyContinuousOnSecond`. -/
@[simp, grind =]
theorem isUniformlyContinuousOnSecond_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {B : Set X} {T : Set ℝ} {f : ℝ → X → Y} :
    IsUniformlyContinuousOnSecond B T f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ t ∈ T, ∀ x₁ ∈ B, ∀ x₂ ∈ B,
        dist x₁ x₂ < δ → dist (f t x₁) (f t x₂) < ε := by rfl

/-- Monotonicity of `IsUniformlyContinuousOnSecond` in both the spatial set `B` and time set `T`. -/
theorem IsUniformlyContinuousOnSecond.mono {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {B B' : Set X} {T T' : Set ℝ} {f : ℝ → X → Y}
    (hf : IsUniformlyContinuousOnSecond B T f) (hB : B' ⊆ B) (hT : T' ⊆ T) :
    IsUniformlyContinuousOnSecond B' T' f := fun ε hε ↦
  let ⟨δ, hδ, h⟩ := hf ε hε
  ⟨δ, hδ, fun t ht x₁ hx₁ x₂ hx₂ hd ↦ h t (hT ht) x₁ (hB hx₁) x₂ (hB hx₂) hd⟩

/-- Congruence on `T × B` for `IsUniformlyContinuousOnSecond`. -/
theorem IsUniformlyContinuousOnSecond.congr {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {B : Set X} {T : Set ℝ} {f g : ℝ → X → Y}
    (hf : IsUniformlyContinuousOnSecond B T f)
    (hfg : ∀ t ∈ T, ∀ x ∈ B, f t x = g t x) :
    IsUniformlyContinuousOnSecond B T g := fun ε hε ↦
  let ⟨δ, hδ, h⟩ := hf ε hε
  ⟨δ, hδ, fun t ht x₁ hx₁ x₂ hx₂ hd ↦ by
    rw [← hfg t ht x₁ hx₁, ← hfg t ht x₂ hx₂]; exact h t ht x₁ hx₁ x₂ hx₂ hd⟩

/-- If `f` is uniformly continuous in `x ∈ B` uniformly for `t ∈ T` and continuous in `x` on `X`
for every `t ∈ T`, then `f` is uniformly continuous in `x ∈ closure B` uniformly for `t ∈ T`. -/
theorem IsUniformlyContinuousOnSecond.closure {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {B : Set X} {T : Set ℝ} {f : ℝ → X → Y}
    (hf : IsUniformlyContinuousOnSecond B T f) (hcont : ∀ t ∈ T, Continuous (f t)) :
    IsUniformlyContinuousOnSecond (closure B) T f := by
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨δ / 3, by positivity, fun t ht y₁ hy₁ y₂ hy₂ hy ↦ ?_⟩
  obtain ⟨r₁, hr₁, hcr₁⟩ := Metric.continuousAt_iff.mp ((hcont t ht).continuousAt (x := y₁))
    (ε / 4) (by positivity)
  obtain ⟨r₂, hr₂, hcr₂⟩ := Metric.continuousAt_iff.mp ((hcont t ht).continuousAt (x := y₂))
    (ε / 4) (by positivity)
  obtain ⟨x₁, hx₁B, hx₁y₁⟩ :=
    Metric.mem_closure_iff.mp hy₁ (min r₁ (δ / 3)) (lt_min hr₁ (by positivity))
  obtain ⟨x₂, hx₂B, hx₂y₂⟩ :=
    Metric.mem_closure_iff.mp hy₂ (min r₂ (δ / 3)) (lt_min hr₂ (by positivity))
  rw [dist_comm] at hx₁y₁ hx₂y₂
  have hx₁₂ : dist x₁ x₂ < δ := by
    have hd1 : dist x₁ y₁ < δ / 3 := hx₁y₁.trans_le (min_le_right _ _)
    have hd2 : dist y₂ x₂ < δ / 3 := by
      rw [dist_comm]; exact hx₂y₂.trans_le (min_le_right _ _)
    calc dist x₁ x₂ ≤ dist x₁ y₁ + dist y₁ x₂ := dist_triangle _ _ _
      _ ≤ dist x₁ y₁ + (dist y₁ y₂ + dist y₂ x₂) := by gcongr; exact dist_triangle _ _ _
      _ < δ / 3 + (δ / 3 + δ / 3) := by linarith
      _ = δ := by ring
  have h1 : dist (f t y₁) (f t x₁) < ε / 4 := by
    rw [dist_comm]; exact hcr₁ (hx₁y₁.trans_le (min_le_left _ _))
  have h2 : dist (f t x₁) (f t x₂) < ε / 2 := hδf t ht x₁ hx₁B x₂ hx₂B hx₁₂
  have h3 : dist (f t x₂) (f t y₂) < ε / 4 := hcr₂ (hx₂y₂.trans_le (min_le_left _ _))
  calc dist (f t y₁) (f t y₂) ≤ dist (f t y₁) (f t x₁) + dist (f t x₁) (f t y₂) :=
        dist_triangle _ _ _
    _ ≤ dist (f t y₁) (f t x₁) + (dist (f t x₁) (f t x₂) + dist (f t x₂) (f t y₂)) := by
        gcongr; exact dist_triangle _ _ _
    _ < ε / 4 + (ε / 2 + ε / 4) := by linarith
    _ = ε := by ring

theorem IsUniformlyContinuousOnSecond.add {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {B : Set X} {T : Set ℝ} {f g : ℝ → X → Y}
    (hf : IsUniformlyContinuousOnSecond B T f) (hg : IsUniformlyContinuousOnSecond B T g) :
    IsUniformlyContinuousOnSecond B T (fun t x ↦ f t x + g t x) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht x₁ hx₁ x₂ hx₂ hd ↦ ?_⟩
  exact (dist_add_add_le _ _ _ _).trans_lt
    ((add_lt_add (h₁ t ht x₁ hx₁ x₂ hx₂ (hd.trans_le (min_le_left _ _)))
      (h₂ t ht x₁ hx₁ x₂ hx₂ (hd.trans_le (min_le_right _ _)))).trans_eq (add_halves ε))

theorem IsUniformlyContinuousOnSecond.neg {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {B : Set X} {T : Set ℝ} {f : ℝ → X → Y}
    (hf : IsUniformlyContinuousOnSecond B T f) :
    IsUniformlyContinuousOnSecond B T (fun t x ↦ -f t x) := fun ε hε ↦
  let ⟨δ, hδ, h⟩ := hf ε hε
  ⟨δ, hδ, fun t ht x₁ hx₁ x₂ hx₂ hd ↦ by simpa [dist_neg_neg] using h t ht x₁ hx₁ x₂ hx₂ hd⟩

theorem IsUniformlyContinuousOnSecond.sub {X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {B : Set X} {T : Set ℝ} {f g : ℝ → X → Y}
    (hf : IsUniformlyContinuousOnSecond B T f) (hg : IsUniformlyContinuousOnSecond B T g) :
    IsUniformlyContinuousOnSecond B T (fun t x ↦ f t x - g t x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Any family uniformly Lipschitz in the second variable on `T` belongs to `𝒞_univ(T × X; Y)`. -/
theorem isUniformlyContinuousOnSecond_univ_of_lipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {T : Set ℝ} {f : ℝ → X → Y}
    (hlip : ∃ L : ℝ≥0, ∀ t ∈ T, LipschitzWith L (f t)) :
    IsUniformlyContinuousOnSecond Set.univ T f := by
  obtain ⟨L, hL⟩ := hlip
  intro ε hε
  refine ⟨ε / ((L : ℝ) + 1), by positivity, fun t ht x₁ _ x₂ _ hd ↦ ?_⟩
  have hle : dist (f t x₁) (f t x₂) ≤ (L : ℝ) * dist x₁ x₂ := (hL t ht).dist_le_mul x₁ x₂
  have hL_lt : (L : ℝ) * dist x₁ x₂ ≤ ((L : ℝ) + 1) * dist x₁ x₂ :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  calc dist (f t x₁) (f t x₂) ≤ ((L : ℝ) + 1) * dist x₁ x₂ := hle.trans hL_lt
    _ < ((L : ℝ) + 1) * (ε / ((L : ℝ) + 1)) :=
        mul_lt_mul_of_pos_left hd (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- **Example (Section 3.3)**: if `b : ℝ → ℝ` is bounded, then `f(t, x) = b(⌊t⌋) sin(‖x‖)` belongs
to `𝒞_X(ℝ × X; ℝ)`. -/
theorem isUniformlyContinuousOnSecond_floor_mul_sin_norm {X : Type*} [SeminormedAddCommGroup X]
    {b : ℝ → ℝ} (hb : Bornology.IsBounded (Set.range b)) :
    IsUniformlyContinuousOnSecond Set.univ Set.univ
      (fun (t : ℝ) (x : X) ↦ b (⌊t⌋ : ℝ) * Real.sin ‖x‖) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  let M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by positivity
  intro ε hε
  refine ⟨ε / M', div_pos hε hM', fun t _ x₁ _ x₂ _ hd ↦ ?_⟩
  have hb_le : |b (⌊t⌋ : ℝ)| ≤ M' := by
    have h1 : ‖b (⌊t⌋ : ℝ)‖ ≤ M := hM _ ⟨(⌊t⌋ : ℝ), rfl⟩
    rw [Real.norm_eq_abs] at h1
    linarith [le_max_left M 0]
  have hsin : |Real.sin ‖x₁‖ - Real.sin ‖x₂‖| ≤ dist x₁ x₂ :=
    (Real.abs_sin_sub_sin_le ‖x₁‖ ‖x₂‖).trans
      ((abs_norm_sub_norm_le x₁ x₂).trans_eq (dist_eq_norm x₁ x₂).symm)
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  calc |b (⌊t⌋ : ℝ)| * |Real.sin ‖x₁‖ - Real.sin ‖x₂‖|
      ≤ M' * dist x₁ x₂ := mul_le_mul hb_le hsin (abs_nonneg _) hM'.le
    _ < M' * (ε / M') := mul_lt_mul_of_pos_left hd hM'
    _ = ε := mul_div_cancel₀ ε hM'.ne'

/-- Composition invariance in `PC_ℤ(ℝ; Y)`: if `f ∈ PC_ℤ¹(ℝ × X; Y) ∩ 𝒞_B(ℝ × X; Y)` and
`x ∈ PC_ℤ(ℝ; X)` takes values in `B`, then `t ↦ f t (x t)` belongs to `PC_ℤ(ℝ; Y)`. -/
theorem isPiecewiseContinuousZ_comp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {B : Set X} {f : ℝ → X → Y} {x : ℝ → X}
    (hf : IsPiecewiseContinuousZParam f) (huc : IsUniformlyContinuousOnSecond B Set.univ f)
    (hx : IsPiecewiseContinuousZ x) (hB : Set.range x ⊆ B) :
    IsPiecewiseContinuousZ (fun t ↦ f t (x t)) := by
  have huc_cl : IsUniformlyContinuousOnSecond (closure B) Set.univ f :=
    huc.closure fun t _ ↦ hf.continuous_snd t
  refine isPiecewiseContinuousZ_iff.mpr ⟨fun n t ht ↦ ?_, fun n ↦ ?_⟩
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hδ₁f⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂x⟩ := Metric.continuousWithinAt_iff.mp
      ((isPiecewiseContinuousZ_iff.mp hx).1 n t ht) δ₁ hδ₁
    obtain ⟨δ₃, hδ₃, hδ₃ft⟩ := Metric.continuousWithinAt_iff.mp
      ((isPiecewiseContinuousZ_iff.mp (hf.eval (x t))).1 n t ht) (ε / 2) (half_pos hε)
    refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun s hs hst ↦ ?_⟩
    have h1 : dist (f s (x s)) (f s (x t)) < ε / 2 :=
      hδ₁f s trivial (x s) (hB ⟨s, rfl⟩) (x t) (hB ⟨t, rfl⟩)
        (hδ₂x hs (hst.trans_le (min_le_left _ _)))
    have h2 : dist (f s (x t)) (f t (x t)) < ε / 2 :=
      hδ₃ft hs (hst.trans_le (min_le_right _ _))
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  · let lx : X := leftLimit x n
    have hlx_mem : lx ∈ closure B := mem_closure_of_tendsto (tendsto_leftLimit hx n)
      (Filter.Eventually.of_forall fun s ↦ hB ⟨s, rfl⟩)
    let ly : Y := leftLimit (fun s ↦ f s lx) n
    refine ⟨ly, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hδ₁f⟩ := huc_cl (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_leftLimit hx n) δ₁ hδ₁,
      Metric.tendsto_nhds.mp (tendsto_leftLimit (hf.eval lx) n) (ε / 2) (half_pos hε)] with
      s hs1 hs2
    have h1 : dist (f s (x s)) (f s lx) < ε / 2 :=
      hδ₁f s trivial (x s) (subset_closure (hB ⟨s, rfl⟩)) lx hlx_mem hs1
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 hs2).trans_eq (add_halves ε))

/-- Composition invariance in `PC_ℤ(ℝ⁺; Y)`: if `f ∈ PC_ℤ¹(ℝ⁺ × X; Y) ∩ 𝒞_B(ℝ⁺ × X; Y)` and
`x ∈ PC_ℤ(ℝ⁺; X)` maps `[0, ∞)` into `B`, then `t ↦ f t (x t)` belongs to `PC_ℤ(ℝ⁺; Y)`. -/
theorem isPiecewiseContinuousZNonneg_comp {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {B : Set X} {f : ℝ → X → Y} {x : ℝ → X}
    (hf : IsPiecewiseContinuousZNonnegParam f)
    (huc : IsUniformlyContinuousOnSecond B (Set.Ici 0) f)
    (hx : IsPiecewiseContinuousZNonneg x) (hB : x '' Set.Ici 0 ⊆ B) :
    IsPiecewiseContinuousZNonneg (fun t ↦ f t (x t)) := by
  have huc_cl : IsUniformlyContinuousOnSecond (closure B) (Set.Ici 0) f :=
    huc.closure fun _ ht ↦ hf.continuous_snd ht
  refine isPiecewiseContinuousZNonneg_iff.mpr ⟨fun n t ht ↦ ?_, fun n hn ↦ ?_⟩
  · refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁, hδ₁f⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hδ₂x⟩ := Metric.continuousWithinAt_iff.mp
      ((isPiecewiseContinuousZNonneg_iff.mp hx).1 n t ht) δ₁ hδ₁
    obtain ⟨δ₃, hδ₃, hδ₃ft⟩ := Metric.continuousWithinAt_iff.mp
      ((isPiecewiseContinuousZNonneg_iff.mp (hf.eval (x t))).1 n t ht) (ε / 2) (half_pos hε)
    refine ⟨min δ₂ δ₃, lt_min hδ₂ hδ₃, fun s hs hst ↦ ?_⟩
    have hs0 : s ∈ Set.Ici (0 : ℝ) := (Nat.cast_nonneg n).trans hs.1
    have ht0 : t ∈ Set.Ici (0 : ℝ) := (Nat.cast_nonneg n).trans ht.1
    have h1 : dist (f s (x s)) (f s (x t)) < ε / 2 :=
      hδ₁f s hs0 (x s) (hB ⟨s, hs0, rfl⟩) (x t) (hB ⟨t, ht0, rfl⟩)
        (hδ₂x hs (hst.trans_le (min_le_left _ _)))
    have h2 : dist (f s (x t)) (f t (x t)) < ε / 2 :=
      hδ₃ft hs (hst.trans_le (min_le_right _ _))
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  · obtain ⟨lx, hlx⟩ := (isPiecewiseContinuousZNonneg_iff.mp hx).2 n hn
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    have hlx_mem : lx ∈ closure B := mem_closure_of_tendsto hlx <| by
      filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
      exact hB ⟨s, hs.1.le, rfl⟩
    obtain ⟨ly, hly⟩ := (isPiecewiseContinuousZNonneg_iff.mp (hf.eval lx)).2 n hn
    refine ⟨ly, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hδ₁f⟩ := huc_cl (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsLT hpos, Metric.tendsto_nhds.mp hlx δ₁ hδ₁,
      Metric.tendsto_nhds.mp hly (ε / 2) (half_pos hε)] with s hs0 hs1 hs2
    have h1 : dist (f s (x s)) (f s lx) < ε / 2 :=
      hδ₁f s hs0.1.le (x s) (subset_closure (hB ⟨s, hs0.1.le, rfl⟩)) lx hlx_mem hs1
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 hs2).trans_eq (add_halves ε))

end UniformlyContinuousOnSecond

/-! ### Parametric $\mathbb{Z}$-Almost Automorphic and Vanishing Functions -/

section ParametricZAA

/-- **Definition `DefZAA`**: `f ∈ PC_ℤ¹(ℝ × X; Y)` is `ℤ`-almost automorphic on bounded subsets
of `X` (`ℤAA(ℝ × X; Y)`) if for every bounded `B ⊆ X` and every sequence `s' : ℕ → ℤ`, there exist
a subsequence `s' ∘ φ` and a limit function `ftilde : ℝ → X → Y` such that
`f(t + s'(φ n), x) → ftilde(t, x)` and `ftilde(t - s'(φ n), x) → f(t, x)` pointwise in `t ∈ ℝ` and
uniformly for `x ∈ B`. -/
def IsParamZAlmostAutomorphic {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : ℝ → X → Y) : Prop :=
  IsPiecewiseContinuousZParam f ∧
    ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℤ,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ftilde : ℝ → X → Y, ∀ t : ℝ,
        TendstoUniformlyOn (fun n x ↦ f (t + s' (φ n)) x) (ftilde t) atTop B ∧
        TendstoUniformlyOn (fun n x ↦ ftilde (t - s' (φ n)) x) (f t) atTop B

/-- Definitional unfolding of `IsParamZAlmostAutomorphic`. -/
theorem isParamZAlmostAutomorphic_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : ℝ → X → Y) :
    IsParamZAlmostAutomorphic f =
      (IsPiecewiseContinuousZParam f ∧
        ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℤ,
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ftilde : ℝ → X → Y, ∀ t : ℝ,
            TendstoUniformlyOn (fun n x ↦ f (t + s' (φ n)) x) (ftilde t) atTop B ∧
            TendstoUniformlyOn (fun n x ↦ ftilde (t - s' (φ n)) x) (f t) atTop B) := by rfl

/-- Characterization of `IsParamZAlmostAutomorphic`. -/
@[simp, grind =]
theorem isParamZAlmostAutomorphic_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X → Y} :
    IsParamZAlmostAutomorphic f ↔
      IsPiecewiseContinuousZParam f ∧
        ∀ B : Set X, Bornology.IsBounded B → ∀ s' : ℕ → ℤ,
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ftilde : ℝ → X → Y, ∀ t : ℝ,
            TendstoUniformlyOn (fun n x ↦ f (t + s' (φ n)) x) (ftilde t) atTop B ∧
            TendstoUniformlyOn (fun n x ↦ ftilde (t - s' (φ n)) x) (f t) atTop B := by rfl

theorem isParamZAlmostAutomorphic_const {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (c : Y) :
    IsParamZAlmostAutomorphic (fun (_ : ℝ) (_ : X) ↦ c) := by
  have hconst : ∀ B : Set X, TendstoUniformlyOn (fun (_ : ℕ) (_ : X) ↦ c) (fun _ ↦ c) atTop B :=
    fun _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  exact ⟨isPiecewiseContinuousZParam_const c, fun B _ _ ↦
    ⟨id, strictMono_id, fun _ _ ↦ c, fun _ ↦ ⟨hconst B, hconst B⟩⟩⟩

/-- Every continuous parametric almost automorphic map `AA(ℝ × X; Y)` belongs to
`ℤAA(ℝ × X; Y)`. -/
theorem isParamZAlmostAutomorphic_of_isParamAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y}
    (hf : IsParamAlmostAutomorphic f) : IsParamZAlmostAutomorphic f := by
  rw [isParamAlmostAutomorphic_iff] at hf
  exact ⟨isPiecewiseContinuousZParam_of_continuous hf.1,
    fun B hB s' ↦ hf.2.2 B hB (fun n ↦ (s' n : ℝ))⟩

/-- Evaluating `f ∈ ℤAA(ℝ × X; Y)` at a fixed parameter `x : X` yields `t ↦ f t x` in
`ℤAA(ℝ; Y)`. -/
theorem IsParamZAlmostAutomorphic.eval {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) (x : X) :
    IsZAlmostAutomorphic (fun t ↦ f t x) := by
  refine isZAlmostAutomorphic_iff.mpr ⟨hf.1.eval x, fun s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf.2 {x} Bornology.isBounded_singleton s'
  exact ⟨φ, hφ, fun t ↦ ftilde t x, fun t ↦
    ⟨(hlim t).1.tendsto_at (mem_singleton x), (hlim t).2.tendsto_at (mem_singleton x)⟩⟩

theorem IsParamZAlmostAutomorphic.add {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f g : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) (hg : IsParamZAlmostAutomorphic g) :
    IsParamZAlmostAutomorphic (fun t x ↦ f t x + g t x) := by
  refine ⟨hf.1.add hg.1, fun B hB s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, ftilde, h1⟩ := hf.2 B hB s'
  obtain ⟨φ₂, hφ₂, gtilde, h2⟩ := hg.2 B hB (s' ∘ φ₁)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun t x ↦ ftilde t x + gtilde t x, fun t ↦ ⟨?_, ?_⟩⟩
  · have h1' := Metric.tendstoUniformlyOn_iff.mp (h1 t).1
    have h2' := Metric.tendstoUniformlyOn_iff.mp (h2 t).1
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hφ₂.tendsto_atTop.eventually (h1' (ε / 2) (half_pos hε)),
      h2' (ε / 2) (half_pos hε)] with n hn1 hn2 x hx
    exact (dist_add_add_le _ _ _ _).trans_lt
      ((add_lt_add (hn1 x hx) (hn2 x hx)).trans_eq (add_halves ε))
  · have h1' := Metric.tendstoUniformlyOn_iff.mp (h1 t).2
    have h2' := Metric.tendstoUniformlyOn_iff.mp (h2 t).2
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [hφ₂.tendsto_atTop.eventually (h1' (ε / 2) (half_pos hε)),
      h2' (ε / 2) (half_pos hε)] with n hn1 hn2 x hx
    exact (dist_add_add_le _ _ _ _).trans_lt
      ((add_lt_add (hn1 x hx) (hn2 x hx)).trans_eq (add_halves ε))

theorem IsParamZAlmostAutomorphic.neg {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) :
    IsParamZAlmostAutomorphic (fun t x ↦ -f t x) := by
  refine ⟨hf.1.neg, fun B hB s' ↦ ?_⟩
  obtain ⟨φ, hφ, ftilde, hlim⟩ := hf.2 B hB s'
  refine ⟨φ, hφ, fun t x ↦ -ftilde t x, fun t ↦ ⟨?_, ?_⟩⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim t).1 ε hε] with n hn x hx
    simpa [dist_neg_neg] using hn x hx
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hlim t).2 ε hε] with n hn x hx
    simpa [dist_neg_neg] using hn x hx

theorem IsParamZAlmostAutomorphic.sub {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f g : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) (hg : IsParamZAlmostAutomorphic g) :
    IsParamZAlmostAutomorphic (fun t x ↦ f t x - g t x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- A parameterized map `h : ℝ → X → Y` belongs to `ℤ₀C(ℝ⁺ × X; Y)` if `h ∈ PC_ℤ¹(ℝ⁺ × X; Y)`
and `h(t, x) → 0` as `t → +∞` uniformly on every bounded subset `B ⊆ X`. -/
def IsParamVanishingPCZ {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (h : ℝ → X → Y) : Prop :=
  IsPiecewiseContinuousZNonnegParam h ∧
    ∀ B : Set X, Bornology.IsBounded B →
      TendstoUniformlyOn (fun t x ↦ h t x) (fun _ ↦ 0) atTop B

/-- Definitional unfolding of `IsParamVanishingPCZ`. -/
theorem isParamVanishingPCZ_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (h : ℝ → X → Y) :
    IsParamVanishingPCZ h =
      (IsPiecewiseContinuousZNonnegParam h ∧
        ∀ B : Set X, Bornology.IsBounded B →
          TendstoUniformlyOn (fun t x ↦ h t x) (fun _ ↦ 0) atTop B) := by rfl

/-- Characterization of `IsParamVanishingPCZ`. -/
@[simp, grind =]
theorem isParamVanishingPCZ_iff {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {h : ℝ → X → Y} :
    IsParamVanishingPCZ h ↔
      IsPiecewiseContinuousZNonnegParam h ∧
        ∀ B : Set X, Bornology.IsBounded B →
          TendstoUniformlyOn (fun t x ↦ h t x) (fun _ ↦ 0) atTop B := by rfl

theorem isParamVanishingPCZ_zero {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] :
    IsParamVanishingPCZ (fun (_ : ℝ) (_ : X) ↦ (0 : Y)) :=
  ⟨(isPiecewiseContinuousZParam_const 0).isPiecewiseContinuousZNonnegParam,
   fun _ _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
     Filter.Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩

/-- Every continuous parameterized vanishing map `C₀(ℝ⁺ × X; Y)` belongs to
`ℤ₀C(ℝ⁺ × X; Y)`. -/
theorem isParamVanishingPCZ_of_isParamVanishingAtTop {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {h : ℝ → X → Y} (hh : IsParamVanishingAtTop h) :
    IsParamVanishingPCZ h := by
  rw [isParamVanishingAtTop_iff] at hh
  refine ⟨isPiecewiseContinuousZNonnegParam_of_continuousOn hh.1, fun B hB ↦ ?_⟩
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨T, _, hT⟩ := hh.2 B hB ε hε
  filter_upwards [eventually_ge_atTop T] with t ht x hx
  simpa [dist_zero_left] using hT t ht x hx

theorem IsParamVanishingPCZ.eval {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {h : ℝ → X → Y} (hh : IsParamVanishingPCZ h) (x : X) :
    IsVanishingPCZ (fun t ↦ h t x) :=
  isVanishingPCZ_iff.mpr
    ⟨hh.1.eval x, (hh.2 {x} Bornology.isBounded_singleton).tendsto_at (mem_singleton x)⟩

theorem IsParamVanishingPCZ.add {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {h₁ h₂ : ℝ → X → Y} (hh₁ : IsParamVanishingPCZ h₁) (hh₂ : IsParamVanishingPCZ h₂) :
    IsParamVanishingPCZ (fun t x ↦ h₁ t x + h₂ t x) := by
  refine ⟨hh₁.1.add hh₂.1, fun B hB ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hh₁.2 B hB) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hh₂.2 B hB) (ε / 2) (half_pos hε)] with t ht1 ht2 x hx
  have h1 := ht1 x hx
  have h2 := ht2 x hx
  rw [dist_zero_left] at h1 h2 ⊢
  exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

theorem IsParamVanishingPCZ.neg {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {h : ℝ → X → Y} (hh : IsParamVanishingPCZ h) :
    IsParamVanishingPCZ (fun t x ↦ -h t x) := by
  refine ⟨hh.1.neg, fun B hB ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hh.2 B hB) ε hε] with t ht x hx
  simpa [dist_zero_left] using ht x hx

theorem IsParamVanishingPCZ.sub {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {h₁ h₂ : ℝ → X → Y} (hh₁ : IsParamVanishingPCZ h₁) (hh₂ : IsParamVanishingPCZ h₂) :
    IsParamVanishingPCZ (fun t x ↦ h₁ t x - h₂ t x) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg

/-- **Definition `DefZAAA`**: `f : ℝ → X → Y` is asymptotically `ℤ`-almost automorphic in `t`,
uniformly on bounded subsets of `X` (`ℤAAA(ℝ⁺ × X; Y)`), if on `[0, ∞) × X` it decomposes as
`f t x = g t x + h t x` with `g ∈ ℤAA(ℝ × X; Y)` and `h ∈ ℤ₀C(ℝ⁺ × X; Y)`. -/
def IsParamAsymptoticallyZAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (f : ℝ → X → Y) : Prop :=
  ∃ g h : ℝ → X → Y, IsParamZAlmostAutomorphic g ∧ IsParamVanishingPCZ h ∧
    ∀ t ≥ 0, ∀ x : X, f t x = g t x + h t x

/-- Definitional unfolding of `IsParamAsymptoticallyZAlmostAutomorphic`. -/
theorem isParamAsymptoticallyZAlmostAutomorphic_def {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (f : ℝ → X → Y) :
    IsParamAsymptoticallyZAlmostAutomorphic f =
      (∃ g h : ℝ → X → Y, IsParamZAlmostAutomorphic g ∧ IsParamVanishingPCZ h ∧
        ∀ t ≥ 0, ∀ x : X, f t x = g t x + h t x) := by rfl

/-- Characterization of `IsParamAsymptoticallyZAlmostAutomorphic`. -/
@[simp, grind =]
theorem isParamAsymptoticallyZAlmostAutomorphic_iff {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y} :
    IsParamAsymptoticallyZAlmostAutomorphic f ↔
      ∃ g h : ℝ → X → Y, IsParamZAlmostAutomorphic g ∧ IsParamVanishingPCZ h ∧
        ∀ t ≥ 0, ∀ x : X, f t x = g t x + h t x := by rfl

theorem IsParamZAlmostAutomorphic.isParamAsymptoticallyZAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {g : ℝ → X → Y}
    (hg : IsParamZAlmostAutomorphic g) : IsParamAsymptoticallyZAlmostAutomorphic g :=
  ⟨g, fun _ _ ↦ 0, hg, isParamVanishingPCZ_zero, fun _ _ _ ↦ by simp⟩

theorem IsParamVanishingPCZ.isParamAsymptoticallyZAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {h : ℝ → X → Y}
    (hh : IsParamVanishingPCZ h) : IsParamAsymptoticallyZAlmostAutomorphic h :=
  ⟨fun _ _ ↦ 0, h, isParamZAlmostAutomorphic_const 0, hh, fun _ _ _ ↦ by simp⟩

theorem isParamAsymptoticallyZAlmostAutomorphic_const {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (c : Y) :
    IsParamAsymptoticallyZAlmostAutomorphic (fun (_ : ℝ) (_ : X) ↦ c) :=
  (isParamZAlmostAutomorphic_const c).isParamAsymptoticallyZAlmostAutomorphic

/-- Every continuous parametric asymptotically almost automorphic map `AAA(ℝ⁺ × X; Y)` belongs to
`ℤAAA(ℝ⁺ × X; Y)`. -/
theorem isParamAsymptoticallyZAlmostAutomorphic_of_isParamAsymptoticallyAlmostAutomorphic
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y}
    (hf : IsParamAsymptoticallyAlmostAutomorphic f) :
    IsParamAsymptoticallyZAlmostAutomorphic f := by
  rw [isParamAsymptoticallyAlmostAutomorphic_iff] at hf
  obtain ⟨g, h, hg, hh, hfg⟩ := hf
  exact ⟨g, h, isParamZAlmostAutomorphic_of_isParamAlmostAutomorphic hg,
    isParamVanishingPCZ_of_isParamVanishingAtTop hh, hfg⟩

theorem IsParamAsymptoticallyZAlmostAutomorphic.eval {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y}
    (hf : IsParamAsymptoticallyZAlmostAutomorphic f) (x : X) :
    IsAsymptoticallyZAlmostAutomorphic (fun t ↦ f t x) :=
  let ⟨g, h, hg, hh, hfg⟩ := hf
  isAsymptoticallyZAlmostAutomorphic_iff.mpr
    ⟨fun t ↦ g t x, fun t ↦ h t x, hg.eval x, hh.eval x, fun t ht ↦ hfg t ht x⟩

theorem IsParamAsymptoticallyZAlmostAutomorphic.add {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f₁ f₂ : ℝ → X → Y}
    (hf₁ : IsParamAsymptoticallyZAlmostAutomorphic f₁)
    (hf₂ : IsParamAsymptoticallyZAlmostAutomorphic f₂) :
    IsParamAsymptoticallyZAlmostAutomorphic (fun t x ↦ f₁ t x + f₂ t x) :=
  let ⟨g₁, h₁, hg₁, hh₁, e1⟩ := hf₁
  let ⟨g₂, h₂, hg₂, hh₂, e2⟩ := hf₂
  ⟨fun t x ↦ g₁ t x + g₂ t x, fun t x ↦ h₁ t x + h₂ t x, hg₁.add hg₂, hh₁.add hh₂,
    fun t ht x ↦ by dsimp only; rw [e1 t ht x, e2 t ht x]; abel⟩

end ParametricZAA

/-! ### Composition Theorems in $\mathbb{Z}AA(\mathbb{R}; Y)$ and
    $\mathbb{Z}AAA(\mathbb{R}^+; Y)$ -/

section CompositionTheorems

/-- **Observation (Section 3.3)**: if `f ∈ 𝒞_B(ℝ × X; Y)` and `f(t + sₙ, x) → f̃(t, x)` uniformly
for `x ∈ B`, then `f̃ ∈ 𝒞_B(ℝ × X; Y)`. -/
theorem IsUniformlyContinuousOnSecond.of_tendstoUniformlyOn_shift {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {B : Set X} {f ftilde : ℝ → X → Y} {s : ℕ → ℤ}
    (huc : IsUniformlyContinuousOnSecond B Set.univ f)
    (hlim : ∀ t : ℝ, TendstoUniformlyOn (fun n x ↦ f (t + s n) x) (ftilde t) atTop B) :
    IsUniformlyContinuousOnSecond B Set.univ ftilde := by
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t _ x₁ hx₁ x₂ hx₂ hd ↦ ?_⟩
  have hle : dist (ftilde t x₁) (ftilde t x₂) ≤ ε / 2 :=
    le_of_tendsto (((hlim t).tendsto_at hx₁).dist ((hlim t).tendsto_at hx₂))
      (Filter.Eventually.of_forall fun n ↦ (hδf (t + s n) trivial x₁ hx₁ x₂ hx₂ hd).le)
  exact hle.trans_lt (half_lt_self hε)

private structure ParamDiagStep {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : ℝ → X → Y) (s' : ℕ → ℤ) (k : ℕ) where
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  ftilde : ℝ → X → Y
  tendsto_fwd : ∀ t : ℝ, TendstoUniformlyOn (fun n u ↦ f (t + s' (subseq n)) u)
    (ftilde t) atTop (Metric.closedBall (0 : X) k)
  tendsto_bwd : ∀ t : ℝ, TendstoUniformlyOn (fun n u ↦ ftilde (t - s' (subseq n)) u)
    (f t) atTop (Metric.closedBall (0 : X) k)

private noncomputable def buildParamDiag {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {f : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) (s' : ℕ → ℤ) :
    ∀ k : ℕ, ParamDiagStep f s' k
  | 0 =>
    let h := (isParamZAlmostAutomorphic_iff.mp hf).2 (Metric.closedBall (0 : X) ((0 : ℕ) : ℝ))
      Metric.isBounded_closedBall s'
    let hft := (Classical.choose_spec h).2
    let hlim := Classical.choose_spec hft
    ⟨Classical.choose h, (Classical.choose_spec h).1, Classical.choose hft,
      fun t ↦ (hlim t).1, fun t ↦ (hlim t).2⟩
  | k + 1 =>
    let prev := buildParamDiag hf s' k
    let h := (isParamZAlmostAutomorphic_iff.mp hf).2 (Metric.closedBall (0 : X) (k + 1 : ℕ))
      Metric.isBounded_closedBall (s' ∘ prev.subseq)
    let hft := (Classical.choose_spec h).2
    let hlim := Classical.choose_spec hft
    ⟨prev.subseq ∘ Classical.choose h, prev.strictMono.comp (Classical.choose_spec h).1,
      Classical.choose hft, fun t ↦ (hlim t).1, fun t ↦ (hlim t).2⟩

private lemma paramDiag_factor_tail {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) (s' : ℕ → ℤ) (k : ℕ) :
    ∀ d : ℕ, ∃ β : ℕ → ℕ, (∀ m : ℕ, m ≤ β m) ∧
      (buildParamDiag hf s' (k + d)).subseq = (buildParamDiag hf s' k).subseq ∘ β
  | 0 => ⟨id, fun _ ↦ le_rfl, rfl⟩
  | d + 1 => by
    obtain ⟨β, hβ_ge, hβ_eq⟩ := paramDiag_factor_tail hf s' k d
    let prev := buildParamDiag hf s' (k + d)
    let h := (isParamZAlmostAutomorphic_iff.mp hf).2
      (Metric.closedBall (0 : X) ((k + d) + 1 : ℕ)) Metric.isBounded_closedBall
      (s' ∘ prev.subseq)
    let α := Classical.choose h
    refine ⟨β ∘ α, fun m ↦ ((Classical.choose_spec h).1.id_le m).trans (hβ_ge (α m)), ?_⟩
    have hstep : (buildParamDiag hf s' (k + (d + 1))).subseq = prev.subseq ∘ α := rfl
    rw [hstep, hβ_eq, Function.comp_assoc]

private lemma exists_diag_subseq_param {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X → Y} (hf : IsParamZAlmostAutomorphic f) (s' : ℕ → ℤ) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∃ ftilde : ℝ → X → Y, ∀ t : ℝ, ∀ u : X,
      Tendsto (fun n ↦ f (t + s' (η n)) u) atTop (𝓝 (ftilde t u)) ∧
      Tendsto (fun n ↦ ftilde (t - s' (η n)) u) atTop (𝓝 (f t u)) := by
  let D := buildParamDiag hf s'
  let η : ℕ → ℕ := fun n ↦ (D n).subseq n
  have hη : StrictMono η := strictMono_nat_of_lt_succ fun n ↦ by
    let prev := buildParamDiag hf s' n
    let h := (isParamZAlmostAutomorphic_iff.mp hf).2 (Metric.closedBall (0 : X) (n + 1 : ℕ))
      Metric.isBounded_closedBall (s' ∘ prev.subseq)
    have hsub : (D (n + 1)).subseq = prev.subseq ∘ Classical.choose h := rfl
    have hlt : n < Classical.choose h (n + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self n) ((Classical.choose_spec h).1.id_le (n + 1))
    change prev.subseq n < (D (n + 1)).subseq (n + 1)
    rw [hsub, Function.comp_apply]
    exact prev.strictMono hlt
  let ftilde : ℝ → X → Y := fun t u ↦ (D ⌈‖u‖⌉₊).ftilde t u
  refine ⟨η, hη, ftilde, fun t u ↦ ?_⟩
  let k : ℕ := ⌈‖u‖⌉₊
  have hu_mem : u ∈ Metric.closedBall (0 : X) k := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Nat.le_ceil ‖u‖
  have hmem : ∀ n ≥ k, ∃ m ≥ n, η n = (D k).subseq m := fun n hn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨β, hβ_ge, hβ_eq⟩ := paramDiag_factor_tail hf s' k d
    refine ⟨β (k + d), hβ_ge (k + d), ?_⟩
    change (buildParamDiag hf s' (k + d)).subseq (k + d) = _
    rw [hβ_eq, Function.comp_apply]
  choose idx hidx_ge hidx_eq using hmem
  have h_tend : Tendsto (fun n ↦ if h : k ≤ n then idx n h else 0) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨max k N, fun n hn ↦ by
      have hkn : k ≤ n := (le_max_left k N).trans hn
      split_ifs
      exact ((le_max_right k N).trans hn).trans (hidx_ge n hkn)⟩
  refine ⟨((((D k).tendsto_fwd t).tendsto_at hu_mem).comp h_tend).congr' ?_,
    ((((D k).tendsto_bwd t).tendsto_at hu_mem).comp h_tend).congr' ?_⟩ <;>
  · filter_upwards [eventually_ge_atTop k] with n hn
    simp only [Function.comp_apply, ftilde]
    split_ifs with h_le
    · rw [← hidx_eq n hn]
    · exact absurd hn h_le

/-- **Theorem `ThmCompAA`**: if `x ∈ ℤAA(ℝ; X)` with `B = Set.range x` and
`f ∈ ℤAA(ℝ × X; Y) ∩ 𝒞_B(ℝ × X; Y)`, then `t ↦ f t (x t)` belongs to `ℤAA(ℝ; Y)`. -/
theorem isZAlmostAutomorphic_comp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {f : ℝ → X → Y} {x : ℝ → X}
    (hx : IsZAlmostAutomorphic x) (hf : IsParamZAlmostAutomorphic f)
    (huc : IsUniformlyContinuousOnSecond (Set.range x) Set.univ f) :
    IsZAlmostAutomorphic (fun t ↦ f t (x t)) := by
  refine isZAlmostAutomorphic_iff.mpr
    ⟨isPiecewiseContinuousZ_comp hf.1 huc hx.isPiecewiseContinuousZ subset_rfl,
     fun s' ↦ ?_⟩
  obtain ⟨φ₁, hφ₁, xtilde, hxlim⟩ := (isZAlmostAutomorphic_iff.mp hx).2 s'
  obtain ⟨φ₂, hφ₂, ftilde, hflim⟩ := exists_diag_subseq_param hf (s' ∘ φ₁)
  have huc_cl : IsUniformlyContinuousOnSecond (closure (Set.range x)) Set.univ f :=
    huc.closure fun t _ ↦ hf.1.continuous_snd t
  have huc_ft : IsUniformlyContinuousOnSecond (closure (Set.range x)) Set.univ ftilde := by
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := huc_cl (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t _ x₁ hx₁ x₂ hx₂ hd ↦ ?_⟩
    have hle : dist (ftilde t x₁) (ftilde t x₂) ≤ ε / 2 :=
      le_of_tendsto ((hflim t x₁).1.dist (hflim t x₂).1)
        (Filter.Eventually.of_forall fun n ↦
          (hδf (t + (s' ∘ φ₁) (φ₂ n)) trivial x₁ hx₁ x₂ hx₂ hd).le)
    exact hle.trans_lt (half_lt_self hε)
  have hxt_mem : ∀ t : ℝ, xtilde t ∈ closure (Set.range x) := fun t ↦
    mem_closure_of_tendsto (hxlim t).1 (Filter.Eventually.of_forall fun n ↦ ⟨t + s' (φ₁ n), rfl⟩)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun t ↦ ftilde t (xtilde t), fun t ↦ ⟨?_, ?_⟩⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδf⟩ := huc_cl (ε / 2) (half_pos hε)
    have h1 := Metric.tendsto_nhds.mp ((hxlim t).1.comp hφ₂.tendsto_atTop) δ hδ
    have h2 := Metric.tendsto_nhds.mp (hflim t (xtilde t)).1 (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with n hn1 hn2
    have hd1 : dist (f (t + s' (φ₁ (φ₂ n))) (x (t + s' (φ₁ (φ₂ n)))))
        (f (t + s' (φ₁ (φ₂ n))) (xtilde t)) < ε / 2 :=
      hδf _ trivial _ (subset_closure ⟨_, rfl⟩) (xtilde t) (hxt_mem t) hn1
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd1 hn2).trans_eq (add_halves ε))
  · refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδft⟩ := huc_ft (ε / 2) (half_pos hε)
    have h1 := Metric.tendsto_nhds.mp ((hxlim t).2.comp hφ₂.tendsto_atTop) δ hδ
    have h2 := Metric.tendsto_nhds.mp (hflim t (x t)).2 (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with n hn1 hn2
    have hd1 : dist (ftilde (t - s' (φ₁ (φ₂ n))) (xtilde (t - s' (φ₁ (φ₂ n)))))
        (ftilde (t - s' (φ₁ (φ₂ n))) (x t)) < ε / 2 :=
      hδft _ trivial _ (hxt_mem _) (x t) (subset_closure ⟨t, rfl⟩) hn1
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd1 hn2).trans_eq (add_halves ε))

/-- Bounded variant of `isZAlmostAutomorphic_comp`. -/
theorem isBoundedZAlmostAutomorphic_comp {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {f : ℝ → X → Y} {x : ℝ → X}
    (hx : IsBoundedZAlmostAutomorphic x) (hf : IsParamZAlmostAutomorphic f)
    (huc : IsUniformlyContinuousOnSecond (Set.range x) Set.univ f)
    (hbdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ Set.range x))) :
    IsBoundedZAlmostAutomorphic (fun t ↦ f t (x t)) :=
  isBoundedZAlmostAutomorphic_iff.mpr
    ⟨isZAlmostAutomorphic_comp hx.isZAlmostAutomorphic hf huc,
     hbdd.subset fun _ ⟨t, ht⟩ ↦ ⟨(t, x t), ⟨trivial, ⟨t, rfl⟩⟩, ht⟩⟩

/-- Tail-to-global extension of uniform continuity in the second variable for `ℤAA(ℝ × X; Y)`. -/
theorem isUniformlyContinuousOnSecond_univ_of_tail {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {B : Set X} {f : ℝ → X → Y}
    (hB : Bornology.IsBounded B) (hf : IsParamZAlmostAutomorphic f)
    (huc : ∃ T : ℝ, IsUniformlyContinuousOnSecond B (Set.Ici T) f) :
    IsUniformlyContinuousOnSecond B Set.univ f := by
  obtain ⟨T, hucT⟩ := huc
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hucT (ε / 2) (half_pos hε)
  obtain ⟨φ, hφ, ftilde, hlim⟩ := (isParamZAlmostAutomorphic_iff.mp hf).2 B hB (fun n : ℕ ↦ (n : ℤ))
  have hφ_top : Tendsto (fun n : ℕ ↦ ((φ n : ℤ) : ℝ)) atTop atTop := by
    simpa only [Int.cast_natCast, Function.comp_def] using
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hft : ∀ u : ℝ, ∀ x₁ ∈ B, ∀ x₂ ∈ B, dist x₁ x₂ < δ →
      dist (ftilde u x₁) (ftilde u x₂) ≤ ε / 2 := by
    intro u x₁ hx₁ x₂ hx₂ hd
    have hev : ∀ᶠ n : ℕ in atTop, T ≤ u + ((φ n : ℤ) : ℝ) :=
      (tendsto_const_nhds.add_atTop hφ_top).eventually (eventually_ge_atTop T)
    refine le_of_tendsto (((hlim u).1.tendsto_at hx₁).dist ((hlim u).1.tendsto_at hx₂)) ?_
    filter_upwards [hev] with n hn
    exact (hδf (u + ((φ n : ℤ) : ℝ)) hn x₁ hx₁ x₂ hx₂ hd).le
  refine ⟨δ, hδ, fun t _ x₁ hx₁ x₂ hx₂ hd ↦ ?_⟩
  have hle : dist (f t x₁) (f t x₂) ≤ ε / 2 :=
    le_of_tendsto (((hlim t).2.tendsto_at hx₁).dist ((hlim t).2.tendsto_at hx₂))
      (Filter.Eventually.of_forall fun n ↦ hft (t - ((φ n : ℤ) : ℝ)) x₁ hx₁ x₂ hx₂ hd)
  exact hle.trans_lt (half_lt_self hε)

/-- **Lemma (Section 3.3)**: if `B ⊆ X` is bounded and `f ∈ ℤAA(ℝ × X; Y) ∩ 𝒞_B(ℝ⁺ × X; Y)`, then
`f ∈ 𝒞_B(ℝ × X; Y)`. -/
theorem isUniformlyContinuousOnSecond_univ_of_isParamZAlmostAutomorphic {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {B : Set X} {f : ℝ → X → Y}
    (hB : Bornology.IsBounded B) (hf : IsParamZAlmostAutomorphic f)
    (huc : IsUniformlyContinuousOnSecond B (Set.Ici 0) f) :
    IsUniformlyContinuousOnSecond B Set.univ f :=
  isUniformlyContinuousOnSecond_univ_of_tail hB hf ⟨0, huc⟩

private lemma isUniformlyContinuousOnSecond_decomp_of_nonneg {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {B : Set X} {f f_a f_0 : ℝ → X → Y}
    (hB : Bornology.IsBounded B) (hfa : IsParamZAlmostAutomorphic f_a)
    (hf0 : IsParamVanishingPCZ f_0) (hff : ∀ t ≥ 0, ∀ x : X, f t x = f_a t x + f_0 t x)
    (huc : IsUniformlyContinuousOnSecond B (Set.Ici 0) f) :
    IsUniformlyContinuousOnSecond B Set.univ f_a ∧
      IsUniformlyContinuousOnSecond B (Set.Ici 0) f_0 := by
  have huc_fa : IsUniformlyContinuousOnSecond B Set.univ f_a := by
    intro ε hε
    obtain ⟨δ, hδ, hδf⟩ := huc (ε / 4) (by positivity)
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hf0.2 B hB) (ε / 4) (by positivity))
    obtain ⟨φ, hφ, ftilde, hlim⟩ :=
      (isParamZAlmostAutomorphic_iff.mp hfa).2 B hB (fun n : ℕ ↦ (n : ℤ))
    have hφ_top : Tendsto (fun n : ℕ ↦ ((φ n : ℤ) : ℝ)) atTop atTop := by
      simpa only [Int.cast_natCast, Function.comp_def] using
        tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    have hft : ∀ u : ℝ, ∀ x₁ ∈ B, ∀ x₂ ∈ B, dist x₁ x₂ < δ →
        dist (ftilde u x₁) (ftilde u x₂) ≤ 3 * ε / 4 := by
      intro u x₁ hx₁ x₂ hx₂ hd
      have hev : ∀ᶠ n : ℕ in atTop, max 0 T ≤ u + ((φ n : ℤ) : ℝ) :=
        (tendsto_const_nhds.add_atTop hφ_top).eventually (eventually_ge_atTop (max 0 T))
      refine le_of_tendsto (((hlim u).1.tendsto_at hx₁).dist ((hlim u).1.tendsto_at hx₂)) ?_
      filter_upwards [hev] with n hn
      let s := u + ((φ n : ℤ) : ℝ)
      have hs0 : 0 ≤ s := (le_max_left 0 T).trans hn
      have hsT : T ≤ s := (le_max_right 0 T).trans hn
      have h1 : dist (f s x₁) (f s x₂) < ε / 4 := hδf s hs0 x₁ hx₁ x₂ hx₂ hd
      have h2 : ‖f_0 s x₁‖ < ε / 4 := by simpa [dist_zero_left] using hT s hsT x₁ hx₁
      have h3 : ‖f_0 s x₂‖ < ε / 4 := by simpa [dist_zero_left] using hT s hsT x₂ hx₂
      rw [dist_eq_norm] at h1 ⊢
      have heq : f_a s x₁ - f_a s x₂ = (f s x₁ - f s x₂) - f_0 s x₁ + f_0 s x₂ := by
        rw [hff s hs0 x₁, hff s hs0 x₂]; abel
      rw [heq]
      calc ‖(f s x₁ - f s x₂) - f_0 s x₁ + f_0 s x₂‖
          ≤ ‖(f s x₁ - f s x₂) - f_0 s x₁‖ + ‖f_0 s x₂‖ := norm_add_le _ _
        _ ≤ (‖f s x₁ - f s x₂‖ + ‖f_0 s x₁‖) + ‖f_0 s x₂‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
        _ = 3 * ε / 4 := by ring
    refine ⟨δ, hδ, fun t _ x₁ hx₁ x₂ hx₂ hd ↦ ?_⟩
    have hle : dist (f_a t x₁) (f_a t x₂) ≤ 3 * ε / 4 :=
      le_of_tendsto (((hlim t).2.tendsto_at hx₁).dist ((hlim t).2.tendsto_at hx₂))
        (Filter.Eventually.of_forall fun n ↦ hft (t - ((φ n : ℤ) : ℝ)) x₁ hx₁ x₂ hx₂ hd)
    linarith
  have huc_f0 : IsUniformlyContinuousOnSecond B (Set.Ici 0) f_0 :=
    (huc.sub (huc_fa.mono subset_rfl (subset_univ _))).congr fun t ht x _ ↦ by
      rw [hff t ht x]; simp
  exact ⟨huc_fa, huc_f0⟩

private lemma isAsymptoticallyZAlmostAutomorphic_comp_of_isBounded_closure {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f f_a f_0 : ℝ → X → Y} {x : ℝ → X}
    (hx : IsBoundedAsymptoticallyZAlmostAutomorphic x)
    (hfa : IsParamZAlmostAutomorphic f_a) (hf0 : IsParamVanishingPCZ f_0)
    (hff : ∀ t ≥ 0, ∀ u : X, f t u = f_a t u + f_0 t u)
    (huc : IsUniformlyContinuousOnSecond (closure (x '' Set.Ici 0)) (Set.Ici 0) f) :
    IsAsymptoticallyZAlmostAutomorphic (fun t ↦ f t (x t)) := by
  let B : Set X := closure (x '' Set.Ici 0)
  have hB_bdd : Bornology.IsBounded B := hx.isBounded_image_nonneg.closure
  obtain ⟨x_a, x_0, hx_a, hx_0, hxx⟩ := isBoundedAsymptoticallyZAlmostAutomorphic_iff.mp hx
  have hx_pc : IsPiecewiseContinuousZNonneg x :=
    (hx_a.isZAlmostAutomorphic.isPiecewiseContinuousZ.isPiecewiseContinuousZNonneg.add
      hx_0.isPiecewiseContinuousZNonneg).congr fun t ht ↦ (hxx t ht).symm
  have hxa_sub : Set.range x_a ⊆ B :=
    range_subset_closure_nonneg_of_isAsymptoticallyZAlmostAutomorphic
      hx_a.isZAlmostAutomorphic hx_0 hxx
  obtain ⟨huc_fa, huc_f0⟩ := isUniformlyContinuousOnSecond_decomp_of_nonneg hB_bdd hfa hf0 hff huc
  let g : ℝ → Y := fun t ↦ f_a t (x_a t)
  let h : ℝ → Y := fun t ↦ f_a t (x t) - f_a t (x_a t) + f_0 t (x t)
  have hg : IsZAlmostAutomorphic g :=
    isZAlmostAutomorphic_comp hx_a.isZAlmostAutomorphic hfa (huc_fa.mono hxa_sub subset_rfl)
  have hfa_x : IsPiecewiseContinuousZNonneg (fun t ↦ f_a t (x t)) :=
    isPiecewiseContinuousZNonneg_comp hfa.1.isPiecewiseContinuousZNonnegParam
      (huc_fa.mono subset_rfl (subset_univ _)) hx_pc subset_closure
  have hf0_x : IsPiecewiseContinuousZNonneg (fun t ↦ f_0 t (x t)) :=
    isPiecewiseContinuousZNonneg_comp hf0.1 huc_f0 hx_pc subset_closure
  have hh_pc : IsPiecewiseContinuousZNonneg h :=
    (hfa_x.sub hg.isPiecewiseContinuousZ.isPiecewiseContinuousZNonneg).add hf0_x
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδfa⟩ := huc_fa (ε / 2) (half_pos hε)
    have hx0_lim := Metric.tendsto_nhds.mp hx_0.tendsto_atTop δ hδ
    have hf0_lim := Metric.tendstoUniformlyOn_iff.mp (hf0.2 B hB_bdd) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop (0 : ℝ), hx0_lim, hf0_lim] with t ht hx0t hf0t
    have hx_mem : x t ∈ B := subset_closure ⟨t, ht, rfl⟩
    have hdist_x : dist (x t) (x_a t) < δ := by
      rw [dist_eq_norm, hxx t ht, add_sub_cancel_left]
      simpa [dist_zero_right] using hx0t
    have h1 : ‖f_a t (x t) - f_a t (x_a t)‖ < ε / 2 := by
      rw [← dist_eq_norm]; exact hδfa t trivial (x t) hx_mem (x_a t) (hxa_sub ⟨t, rfl⟩) hdist_x
    have h2 : ‖f_0 t (x t)‖ < ε / 2 := by
      simpa [dist_zero_left] using hf0t (x t) hx_mem
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  refine isAsymptoticallyZAlmostAutomorphic_iff.mpr
    ⟨g, h, hg, isVanishingPCZ_iff.mpr ⟨hh_pc, hh_lim⟩, fun t ht ↦ ?_⟩
  simp only [g, h, hff t ht (x t)]
  abel

/-- **Theorem (Section 3.3, relative compactness case)**: if `x ∈ ℤAAA(ℝ⁺; X)` has relatively
compact trajectory `B = x([0, ∞))` in `X` and `f = f_a + f_0 ∈ ℤAAA(ℝ⁺ × X; Y) ∩ 𝒞_B(ℝ⁺ × X; Y)`
with `f_a ∈ ℤAA(ℝ × X; Y)` and `f_0 ∈ ℤ₀C(ℝ⁺ × X; Y)`, then `t ↦ f t (x t)` belongs to
`ℤAAA(ℝ⁺; Y)`. -/
theorem isAsymptoticallyZAlmostAutomorphic_comp_of_isCompact_closure {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f f_a f_0 : ℝ → X → Y} {x : ℝ → X}
    (hx : IsAsymptoticallyZAlmostAutomorphic x)
    (hcomp : IsCompact (closure (x '' Set.Ici 0)))
    (hfa : IsParamZAlmostAutomorphic f_a) (hf0 : IsParamVanishingPCZ f_0)
    (hff : ∀ t ≥ 0, ∀ u : X, f t u = f_a t u + f_0 t u)
    (huc : IsUniformlyContinuousOnSecond (x '' Set.Ici 0) (Set.Ici 0) f) :
    IsAsymptoticallyZAlmostAutomorphic (fun t ↦ f t (x t)) := by
  have hx_bdd : IsBoundedAsymptoticallyZAlmostAutomorphic x :=
    isBoundedAsymptoticallyZAlmostAutomorphic_iff_and_isBounded.mpr
      ⟨hx, hcomp.isBounded.subset subset_closure⟩
  have huc_cl : IsUniformlyContinuousOnSecond (closure (x '' Set.Ici 0)) (Set.Ici 0) f := by
    refine huc.closure fun t ht ↦ ?_
    exact ((hfa.1.continuous_snd t).add (hf0.1.continuous_snd ht)).congr fun u ↦ (hff t ht u).symm
  exact isAsymptoticallyZAlmostAutomorphic_comp_of_isBounded_closure hx_bdd hfa hf0 hff huc_cl

/-- **Theorem (Section 3.3, global uniform continuity case)**: if
`f ∈ ℤAAA(ℝ⁺ × X; Y) ∩ 𝒞_X(ℝ⁺ × X; Y)` and `x ∈ ℤAAA(ℝ⁺; X) ∩ B(ℝ⁺; X)`, then `t ↦ f t (x t)`
belongs to `ℤAAA(ℝ⁺; Y)`. -/
theorem isAsymptoticallyZAlmostAutomorphic_comp_of_univ {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y} {x : ℝ → X}
    (hf : IsParamAsymptoticallyZAlmostAutomorphic f)
    (huc : IsUniformlyContinuousOnSecond Set.univ (Set.Ici 0) f)
    (hx : IsBoundedAsymptoticallyZAlmostAutomorphic x) :
    IsAsymptoticallyZAlmostAutomorphic (fun t ↦ f t (x t)) := by
  obtain ⟨f_a, f_0, hfa, hf0, hff⟩ := hf
  exact isAsymptoticallyZAlmostAutomorphic_comp_of_isBounded_closure hx hfa hf0 hff
    (huc.mono (subset_univ _) subset_rfl)

/-- **Corollary (Section 3.3, Lipschitz case)**: if `f ∈ ℤAAA(ℝ⁺ × X; Y)` is uniformly Lipschitz
in the second variable on `[0, ∞)` and `x ∈ ℤAAA(ℝ⁺; X) ∩ B(ℝ⁺; X)`, then `t ↦ f t (x t)`
belongs to `ℤAAA(ℝ⁺; Y)`. -/
theorem isAsymptoticallyZAlmostAutomorphic_comp_of_lipschitz {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : ℝ → X → Y} {x : ℝ → X}
    (hf : IsParamAsymptoticallyZAlmostAutomorphic f)
    (hlip : ∃ L : ℝ≥0, ∀ t ≥ 0, LipschitzWith L (f t))
    (hx : IsBoundedAsymptoticallyZAlmostAutomorphic x) :
    IsAsymptoticallyZAlmostAutomorphic (fun t ↦ f t (x t)) :=
  isAsymptoticallyZAlmostAutomorphic_comp_of_univ hf
    (isUniformlyContinuousOnSecond_univ_of_lipschitzWith hlip) hx

end CompositionTheorems

end Papers.arxiv_2406_08088
