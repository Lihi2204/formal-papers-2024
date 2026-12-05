module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16887.StrongOperatorDifferentiation
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differentiable Cotranslations and Evolution Operators on Banach Spaces

This module formalizes Proposition 4.7, Definitions 4.8–4.9, and Theorem 4.10 from Section 4,
together with Example 3.5 (flow cotranslations and continuity), Example 3.11 (exponential shifts),
the `LinearPMap` (`𝕃_X`) densely defined formulation, and an infinite-dimensional `ℓ²(ℕ, ℝ)`
witness that is strongly differentiable everywhere yet not operator-norm differentiable, from
Néstor Jara and Emir Molina, *Generalized nonautonomous dynamics through groupoid morphisms*
(`arXiv:2406.16887`).

## Main declarations

- `Papers.arxiv_2406_16887.isCotranslation_of_propagator`,
  `Papers.arxiv_2406_16887.isCotranslation_of_globalFlow`,
  `Papers.arxiv_2406_16887.continuous_of_globalFlow`: flow and propagator cotranslations and
  compact-open continuity (Section 3, Example 3.5 / `\label{191}`).
- `Papers.arxiv_2406_16887.IsDiffCotranslation`,
  `Papers.arxiv_2406_16887.infinitesimalGenerator`,
  `Papers.arxiv_2406_16887.infinitesimalGeneratorPMap`,
  `Papers.arxiv_2406_16887.evolutionOfCotranslation`,
  `Papers.arxiv_2406_16887.IsEvolutionOperator`,
  `Papers.arxiv_2406_16887.cotranslationOfEvolutionOperator`,
  `Papers.arxiv_2406_16887.exists_isEvolutionOperator_iff_exists_isDiffCotranslation`:
  strong-operator-topology differentiable cotranslations and evolution operators (Section 4,
  Proposition 4.7, Definitions 4.8–4.9, Theorem 4.10).
- `Papers.arxiv_2406_16887.IsDomainDiffCotranslation`,
  `Papers.arxiv_2406_16887.infinitesimalGeneratorOn`,
  `Papers.arxiv_2406_16887.IsPMapEvolutionOperator`,
  `Papers.arxiv_2406_16887.exists_isPMapEvolutionOperator_iff`:
  unbounded densely defined (`LinearPMap`, `𝕃_X`) extension of Proposition 4.7, Definitions
  4.8–4.9, and Theorem 4.10.
- `Papers.arxiv_2406_16887.expShiftUnit`, `Papers.arxiv_2406_16887.expShiftHom`,
  `Papers.arxiv_2406_16887.infinitesimalGenerator_mul_expShiftUnit`: exponential scalar
  perturbation shifting `A(t)` to `A(t) - λ • 1` (Section 3, Example 3.11).
- `Papers.arxiv_2406_16887.lpTwoOscillatingCotranslation`,
  `Papers.arxiv_2406_16887.isDiffCotranslation_lpTwoOscillating`,
  `Papers.arxiv_2406_16887.not_differentiableAt_lpTwoOscillating_norm`: concrete strongly
  differentiable cotranslation on `ℓ²(ℕ, ℝ)` that fails operator-norm differentiability.
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open Filter Topology ENNReal

/-! ### 1. Propagator cotranslations and global flows (Section 3, Example 3.5) -/

/-- Characterization of cotranslations indexed by the additive group `Multiplicative 𝕜`. -/
@[simp]
theorem isCotranslation_multiplicative_iff {𝕜 M : Type*} [AddGroup 𝕜] [Monoid M]
    (Z : 𝕜 → 𝕜 → M) :
    IsCotranslation (G := Multiplicative 𝕜) Z ↔
      ∀ r t s : 𝕜, Z r (s + t) = Z (t + r) s * Z r t :=
  Iff.rfl

/-- Any two-parameter propagator `Φ : 𝕜 → 𝕜 → M` satisfying `Φ s t * Φ t r = Φ s r` induces a
cotranslation `Z r t = Φ (t + r) r` over `Multiplicative 𝕜`. -/
theorem isCotranslation_of_propagator {𝕜 M : Type*} [AddCommGroup 𝕜] [Monoid M]
    {Φ : 𝕜 → 𝕜 → M} (hΦ : ∀ r t s : 𝕜, Φ s t * Φ t r = Φ s r) :
    IsCotranslation (G := Multiplicative 𝕜) (fun (r t : 𝕜) ↦ Φ (t + r) r) := by
  intro r t s
  change Φ ((s.toAdd + t.toAdd) + r.toAdd) r.toAdd =
    Φ (s.toAdd + (t.toAdd + r.toAdd)) (t.toAdd + r.toAdd) * Φ (t.toAdd + r.toAdd) r.toAdd
  rw [add_assoc s.toAdd t.toAdd r.toAdd]
  exact (hΦ r.toAdd (t.toAdd + r.toAdd) (s.toAdd + (t.toAdd + r.toAdd))).symm

/-- A globally defined solution flow `x_sol r ξ t` satisfying
`x_sol r ξ (t + s + r) = x_sol (s + r) (x_sol r ξ (s + r)) (t + s + r)` induces a cotranslation
`Z : Multiplicative ℝ → Multiplicative ℝ → (X ≃ₜ X)` via `(Z r t) ξ = x_sol r ξ (t + r)`. -/
theorem isCotranslation_of_globalFlow {X : Type*} [TopologicalSpace X]
    {x_sol : ℝ → X → ℝ → X}
    (hflow : ∀ (r s t : ℝ) (ξ : X),
      x_sol r ξ (t + s + r) = x_sol (s + r) (x_sol r ξ (s + r)) (t + s + r))
    {Z : ℝ → ℝ → (X ≃ₜ X)} (hZ : ∀ (r t : ℝ) (ξ : X), Z r t ξ = x_sol r ξ (t + r)) :
    IsCotranslation (G := Multiplicative ℝ) Z := by
  intro r t s
  ext ξ
  change Z r.toAdd (s.toAdd + t.toAdd) ξ = Z (t.toAdd + r.toAdd) s.toAdd (Z r.toAdd t.toAdd ξ)
  simp only [hZ]
  have hadd : s.toAdd + (t.toAdd + r.toAdd) = s.toAdd + t.toAdd + r.toAdd :=
    (add_assoc s.toAdd t.toAdd r.toAdd).symm
  rw [hadd]
  exact hflow r.toAdd t.toAdd s.toAdd ξ

/-- If the solution flow `(r, ξ, t) ↦ x_sol r ξ t` is jointly continuous, then the induced
cotranslation `Z : Multiplicative ℝ × Multiplicative ℝ → (X ≃ₜ X)` is jointly continuous in the
compact-open topology (`Homeomorph.bilateralCompactOpen`, Section 3, Example 3.5 / `\label{191}`).
-/
theorem continuous_of_globalFlow {X : Type*} [TopologicalSpace X]
    {x_sol : ℝ → X → ℝ → X}
    (hflow : ∀ (r s t : ℝ) (ξ : X),
      x_sol r ξ (t + s + r) = x_sol (s + r) (x_sol r ξ (s + r)) (t + s + r))
    {Z : ℝ → ℝ → (X ≃ₜ X)} (hZ : ∀ (r t : ℝ) (ξ : X), Z r t ξ = x_sol r ξ (t + r))
    (hxcont : Continuous (fun q : (ℝ × X) × ℝ ↦ x_sol q.1.1 q.1.2 q.2)) :
    Continuous
      (Function.uncurry (Z : Multiplicative ℝ → Multiplicative ℝ → (X ≃ₜ X))) := by
  refine (continuous_cotranslation_bilateral_iff_forward
    (Z := fun r t : Multiplicative ℝ ↦ Z r.toAdd t.toAdd)
    (isCotranslation_of_globalFlow hflow hZ)).mpr ?_
  let _ : TopologicalSpace (X ≃ₜ X) := Homeomorph.forwardCompactOpen
  rw [Homeomorph.isInducing_toContinuousMap_forwardCompactOpen.continuous_iff]
  change Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ ↦
    (Z p.1.toAdd p.2.toAdd).toContinuousMap)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have huncurry :
      (Function.uncurry fun p : Multiplicative ℝ × Multiplicative ℝ ↦
        (Z p.1.toAdd p.2.toAdd).toContinuousMap) =
      fun q : (Multiplicative ℝ × Multiplicative ℝ) × X ↦
        x_sol q.1.1.toAdd q.2 (q.1.2.toAdd + q.1.1.toAdd) := by
    ext ⟨⟨r, t⟩, ξ⟩
    simp only [Function.uncurry_apply_pair, Homeomorph.toContinuousMap_apply]
    exact hZ r.toAdd t.toAdd ξ
  rw [huncurry]
  have hr : Continuous (fun q : (Multiplicative ℝ × Multiplicative ℝ) × X ↦ q.1.1.toAdd) :=
    continuous_toAdd.comp (continuous_fst.comp continuous_fst)
  have ht : Continuous (fun q : (Multiplicative ℝ × Multiplicative ℝ) × X ↦ q.1.2.toAdd) :=
    continuous_toAdd.comp (continuous_snd.comp continuous_fst)
  exact hxcont.comp ((hr.prodMk continuous_snd).prodMk (ht.add hr))

/-! ### 2. Differentiable cotranslations and evolution operators in SOT (Section 4) -/

section EvolutionDefs

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- A cotranslation `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ` is **differentiable** (Section 4, Corollary 4.6)
if it is strongly continuous (`IsSOTContinuous`) and `t ↦ (Z r t).val` is strongly differentiable at
`t = 0` (equivalently everywhere) for every `r : 𝕜`. -/
def IsDiffCotranslation (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) : Prop :=
  IsCotranslation (G := Multiplicative 𝕜) Z ∧
    IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val) ∧
    ∀ r : 𝕜, StrongDifferentiableAt (fun t ↦ (Z r t).val) 0

omit [CompleteSpace X] in
theorem isDiffCotranslation_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) :
    IsDiffCotranslation Z ↔
      IsCotranslation (G := Multiplicative 𝕜) Z ∧
        IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val) ∧
        ∀ r : 𝕜, StrongDifferentiableAt (fun t ↦ (Z r t).val) 0 :=
  Iff.rfl

theorem isDiffCotranslation_iff_forall_snd (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) :
    IsDiffCotranslation Z ↔
      IsCotranslation (G := Multiplicative 𝕜) Z ∧
        IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val) ∧
        ∀ r t : 𝕜, StrongDifferentiableAt (fun s ↦ (Z r s).val) t := by
  refine ⟨fun ⟨hZ, hcont, h0⟩ ↦
      ⟨hZ, hcont, (cotranslation_strongDifferentiableAt_snd_iff hZ).mp h0⟩,
    fun ⟨hZ, hcont, hall⟩ ↦
      ⟨hZ, hcont, (cotranslation_strongDifferentiableAt_snd_iff hZ).mpr hall⟩⟩

omit [CompleteSpace X] in
theorem IsDiffCotranslation.isCotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) : IsCotranslation (G := Multiplicative 𝕜) Z :=
  hZ.1

omit [CompleteSpace X] in
theorem IsDiffCotranslation.sot_continuous {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) :
    IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val) :=
  hZ.2.1

omit [CompleteSpace X] in
theorem IsDiffCotranslation.strongDifferentiableAt_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (r : 𝕜) :
    StrongDifferentiableAt (fun t ↦ (Z r t).val) 0 :=
  hZ.2.2 r

theorem IsDiffCotranslation.strongDifferentiableAt_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (r t : 𝕜) :
    StrongDifferentiableAt (fun s ↦ (Z r s).val) t :=
  strongDifferentiableAt_partial₂_cotranslation_of_at_zero hZ.1 hZ.2.2 r t

theorem IsDiffCotranslation.strongDifferentiableAt_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (r t : 𝕜) :
    StrongDifferentiableAt (fun u ↦ (Z u t).val) r :=
  strongDifferentiableAt_partial₁_cotranslation_of_snd hZ.1 hZ.2.1
    hZ.strongDifferentiableAt_snd r t

omit [CompleteSpace X] in
/-- Operator-norm differentiability and continuity imply SOT `IsDiffCotranslation`. -/
theorem IsDiffCotranslation.of_norm {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : Continuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ r : 𝕜, DifferentiableAt 𝕜 (fun t ↦ (Z r t).val) 0) :
    IsDiffCotranslation Z :=
  ⟨hZ, Continuous.isSOTContinuous hcont, fun r ↦ DifferentiableAt.strongDifferentiableAt (hdiff r)⟩

/-- The **infinitesimal generator** `A(u) = ∂₂ Z(u, 0)` of a differentiable cotranslation `Z`
(Section 4, Definition 4.9), realized as a bounded operator via Banach–Steinhaus. -/
noncomputable def infinitesimalGenerator (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u : 𝕜) : X →L[𝕜] X :=
  strongPartialDeriv₂ (fun r s ↦ (Z r s).val) u 0

@[simp]
theorem infinitesimalGenerator_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u : 𝕜) :
    infinitesimalGenerator Z u = strongPartialDeriv₂ (fun r s ↦ (Z r s).val) u 0 :=
  rfl

omit [CompleteSpace X] in
/-- The infinitesimal generator viewed inside `𝕃_X` (`X →ₗ.[𝕜] X`, `LinearPMap`). -/
noncomputable def infinitesimalGeneratorPMap (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u : 𝕜) : X →ₗ.[𝕜] X :=
  strongDerivPMap (fun s ↦ (Z u s).val) 0

omit [CompleteSpace X] in
@[simp]
theorem infinitesimalGeneratorPMap_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u : 𝕜) :
    infinitesimalGeneratorPMap Z u = strongDerivPMap (fun s ↦ (Z u s).val) 0 :=
  rfl

theorem infinitesimalGeneratorPMap_eq_toDenselyDefinedPMap {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u : 𝕜) :
    infinitesimalGeneratorPMap Z u = toDenselyDefinedPMap (infinitesimalGenerator Z u) :=
  strongDerivPMap_eq_toDenselyDefinedPMap (hZ.2.2 u)

omit [CompleteSpace X] in
theorem isDenselyDefined_infinitesimalGeneratorPMap {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u : 𝕜) :
    IsDenselyDefined (infinitesimalGeneratorPMap Z u) :=
  isDenselyDefined_strongDerivPMap_of_strongDifferentiableAt (hZ.2.2 u)

omit [CompleteSpace X] in
/-- The two-parameter operator family `Ψ(u, v) = Z(v, u - v)` induced by a cotranslation `Z`
(Section 4, Proposition 4.7). -/
def evolutionOfCotranslation (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u v : 𝕜) : X →L[𝕜] X :=
  (Z v (u - v)).val

omit [CompleteSpace X] in
@[simp]
theorem evolutionOfCotranslation_def (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (u v : 𝕜) :
    evolutionOfCotranslation Z u v = (Z v (u - v)).val :=
  rfl

omit [CompleteSpace X] in
/-- Identity at equal times: `Ψ(u, u) = 1`. -/
theorem evolutionOfCotranslation_self {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z) (u : 𝕜) :
    evolutionOfCotranslation Z u u = 1 := by
  simp only [evolutionOfCotranslation, sub_self]
  exact congrArg Units.val
    (cotranslation_one_right (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd u))

omit [CompleteSpace X] in
/-- Cocycle composition law: `Ψ(u, v) * Ψ(v, w) = Ψ(u, w)` (Proposition 4.7(i)). -/
theorem evolutionOfCotranslation_mul {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z) (u v w : 𝕜) :
    evolutionOfCotranslation Z u v * evolutionOfCotranslation Z v w =
      evolutionOfCotranslation Z u w := by
  simp only [evolutionOfCotranslation]
  have hv : (v - w) + w = v := sub_add_cancel v w
  have huw : (u - v) + (v - w) = u - w := sub_add_sub_cancel u v w
  have hcot : Z w ((u - v) + (v - w)) = Z ((v - w) + w) (u - v) * Z w (v - w) :=
    hZ w (v - w) (u - v)
  rw [hv, huw] at hcot
  exact (congrArg Units.val hcot).symm

/-- First-coordinate strong derivative of `Ψ(u, v) = Z(v, u - v)`: `∂₁ Ψ(u, v) = A(u) * Ψ(u, v)`
(Proposition 4.7(ii)). -/
theorem hasStrongDerivAt_evolutionOfCotranslation_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u v : 𝕜) :
    HasStrongDerivAt (fun s ↦ evolutionOfCotranslation Z s v)
      (infinitesimalGenerator Z u * evolutionOfCotranslation Z u v) u := by
  have h2 := hasStrongDerivAt_partial₂_cotranslation_of_at_zero hZ.1 hZ.2.2 v (u - v)
  rw [add_sub_cancel] at h2
  simpa [evolutionOfCotranslation, infinitesimalGenerator] using h2.comp_sub_const

theorem strongPartialDeriv₁_evolutionOfCotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u v : 𝕜) :
    strongPartialDeriv₁ (evolutionOfCotranslation Z) u v =
      infinitesimalGenerator Z u * evolutionOfCotranslation Z u v :=
  (hasStrongDerivAt_evolutionOfCotranslation_fst hZ u v).strongDeriv_eq

omit [CompleteSpace X] in
theorem evolutionOfCotranslation_apply_self {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z) (v : 𝕜) (ξ : X) :
    evolutionOfCotranslation Z v v ξ = ξ := by
  rw [evolutionOfCotranslation_self hZ v, one_apply_eq_self]

/-- For every `v : 𝕜` and initial value `ξ : X`, the trajectory `u ↦ Ψ(u, v) ξ` satisfies
`Ψ(v, v) ξ = ξ` and solves `dx/du = A(u) x(u)` everywhere on `𝕜` (Proposition 4.7(iv)). -/
theorem hasDerivAt_evolutionOfCotranslation_apply {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u v : 𝕜) (ξ : X) :
    HasDerivAt (fun s ↦ evolutionOfCotranslation Z s v ξ)
      (infinitesimalGenerator Z u (evolutionOfCotranslation Z u v ξ)) u := by
  simpa [mul_apply_eq_comp] using hasStrongDerivAt_evolutionOfCotranslation_fst hZ u v ξ

/-- Second-coordinate strong derivative of `Ψ(u, v) = Z(v, u - v)`:
`∂₂ Ψ(u, v) = - (Ψ(u, v) * A(v))` (Proposition 4.7(iii)). -/
theorem hasStrongDerivAt_evolutionOfCotranslation_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u v : 𝕜) :
    HasStrongDerivAt (fun s ↦ evolutionOfCotranslation Z u s)
      (- (evolutionOfCotranslation Z u v * infinitesimalGenerator Z v)) v := by
  have hfn : (fun s ↦ evolutionOfCotranslation Z u s) =
      (fun s ↦ (Z 0 u).val * (ZInv Z 0 s).val) := by
    funext s
    have hcot : Z 0 ((u - s) + s) = Z (s + 0) (u - s) * Z 0 s :=
      hZ.1 (Multiplicative.ofAdd 0) (Multiplicative.ofAdd s) (Multiplicative.ofAdd (u - s))
    rw [sub_add_cancel, add_zero] at hcot
    have hmul : Z s (u - s) = Z 0 u * (Z 0 s)⁻¹ := by
      rw [hcot, mul_inv_cancel_right]
    exact congrArg Units.val hmul
  have hinv_cont : ∀ x : X, ContinuousAt (fun s ↦ (Z 0 s)⁻¹.val x) v := by
    intro x
    have heq : (fun s ↦ (Z 0 s)⁻¹.val x) = fun s ↦ (Z s (-s)).val x := by
      funext s
      have hinv : (Z 0 s)⁻¹ = Z (s + 0) (-s) :=
        cotranslation_inv (G := Multiplicative 𝕜) hZ.1
          (Multiplicative.ofAdd 0) (Multiplicative.ofAdd s)
      rw [add_zero] at hinv
      rw [hinv]
    rw [heq]
    have hc := (isSOTContinuous_iff_forall_continuous.mp hZ.2.1) x
    exact (hc.comp (continuous_id.prodMk continuous_neg)).continuousAt
  have hinv_deriv : HasStrongDerivAt (fun s ↦ (ZInv Z 0 s).val)
      (- ((ZInv Z 0 v).val *
        strongPartialDeriv₂ (fun r t ↦ (Z r t).val) 0 v *
        (ZInv Z 0 v).val)) v :=
    hasStrongDerivAt_units_inv_of_continuousAt_sot
      (hZ.strongDifferentiableAt_snd 0 v).hasStrongDerivAt hinv_cont
  have hprod := hinv_deriv.const_mul (Z 0 u).val
  have h0v : (Z 0 u).val * (ZInv Z 0 v).val = evolutionOfCotranslation Z u v := by
    have hcot : Z 0 ((u - v) + v) = Z (v + 0) (u - v) * Z 0 v :=
      hZ.1 (Multiplicative.ofAdd 0) (Multiplicative.ofAdd v) (Multiplicative.ofAdd (u - v))
    rw [sub_add_cancel, add_zero] at hcot
    have hmul : Z v (u - v) = Z 0 u * (Z 0 v)⁻¹ := by
      rw [hcot, mul_inv_cancel_right]
    exact (congrArg Units.val hmul).symm
  have hp2 : strongPartialDeriv₂ (fun r t ↦ (Z r t).val) 0 v *
      (ZInv Z 0 v).val = infinitesimalGenerator Z v := by
    have hlem := strongPartialDeriv₂_cotranslation_of_at_zero hZ.1 hZ.2.2 0 v
    rw [zero_add] at hlem
    rw [hlem, mul_assoc]
    have hcancel : (Z 0 v).val * (ZInv Z 0 v).val = 1 := Units.mul_inv (Z 0 v)
    rw [hcancel, mul_one]
    rfl
  have hval : (Z 0 u).val *
      (- ((ZInv Z 0 v).val *
        strongPartialDeriv₂ (fun r t ↦ (Z r t).val) 0 v *
        (ZInv Z 0 v).val)) =
      - (evolutionOfCotranslation Z u v * infinitesimalGenerator Z v) := by
    rw [mul_neg, ← mul_assoc, ← mul_assoc, h0v, mul_assoc, hp2]
  rw [← hfn, hval] at hprod
  exact hprod

theorem strongPartialDeriv₂_evolutionOfCotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u v : 𝕜) :
    strongPartialDeriv₂ (evolutionOfCotranslation Z) u v =
      - (evolutionOfCotranslation Z u v * infinitesimalGenerator Z v) :=
  (hasStrongDerivAt_evolutionOfCotranslation_snd hZ u v).strongDeriv_eq

omit [CompleteSpace X] in
/-- A strongly continuous **evolution operator** `Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)` associated to
`A : 𝕜 → (X →L[𝕜] X)` (Section 4, Definition 4.8). -/
structure IsEvolutionOperator (Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (A : 𝕜 → (X →L[𝕜] X)) : Prop where
  /-- Identity at equal times: `Ψ(r, r) = 1`. -/
  map_self : ∀ r : 𝕜, Ψ r r = 1
  /-- Two-parameter cocycle property: `Ψ(r, t) * Ψ(t, s) = Ψ(r, s)`. -/
  map_comp : ∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s
  /-- Joint strong-operator continuity of `(r, t) ↦ Ψ(r, t)`. -/
  sot_continuous : IsSOTContinuous (Function.uncurry Ψ)
  /-- Forward differential equation in SOT: `∂₁ Ψ(r, t) = A(r) * Ψ(r, t)`. -/
  hasStrongDerivAt_fst : ∀ r t : 𝕜, HasStrongDerivAt (fun u ↦ Ψ u t) (A r * Ψ r t) r
  /-- Backward differential equation in SOT: `∂₂ Ψ(r, t) = - (Ψ(r, t) * A(t))`. -/
  hasStrongDerivAt_snd : ∀ r t : 𝕜, HasStrongDerivAt (fun s ↦ Ψ r s) (- (Ψ r t * A t)) t

omit [CompleteSpace X] in
theorem isEvolutionOperator_def (Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (A : 𝕜 → (X →L[𝕜] X)) :
    IsEvolutionOperator Ψ A ↔
      (∀ r : 𝕜, Ψ r r = 1) ∧
      (∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s) ∧
      IsSOTContinuous (Function.uncurry Ψ) ∧
      (∀ r t : 𝕜, HasStrongDerivAt (fun u ↦ Ψ u t) (A r * Ψ r t) r) ∧
      (∀ r t : 𝕜, HasStrongDerivAt (fun s ↦ Ψ r s) (- (Ψ r t * A t)) t) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

omit [CompleteSpace X] in
/-- Operator-norm continuity and differentiability give an `IsEvolutionOperator`. -/
theorem IsEvolutionOperator.of_norm {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →L[𝕜] X)}
    (h1 : ∀ r : 𝕜, Ψ r r = 1) (h2 : ∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s)
    (hcont : Continuous (Function.uncurry Ψ))
    (h4 : ∀ r t : 𝕜, HasDerivAt (fun u ↦ Ψ u t) (A r * Ψ r t) r)
    (h5 : ∀ r t : 𝕜, HasDerivAt (fun s ↦ Ψ r s) (- (Ψ r t * A t)) t) :
    IsEvolutionOperator Ψ A :=
  ⟨h1, h2, Continuous.isSOTContinuous hcont, fun r t ↦ HasDerivAt.hasStrongDerivAt (h4 r t),
    fun r t ↦ HasDerivAt.hasStrongDerivAt (h5 r t)⟩

omit [CompleteSpace X] in
/-- Every value `Ψ(r, t)` of an evolution operator is invertible with inverse `Ψ(t, r)`. -/
def IsEvolutionOperator.toUnit {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →L[𝕜] X)}
    (hΨ : IsEvolutionOperator Ψ A) (r t : 𝕜) : (X →L[𝕜] X)ˣ where
  val := Ψ r t
  inv := Ψ t r
  val_inv := (hΨ.map_comp r t r).trans (hΨ.map_self r)
  inv_val := (hΨ.map_comp t r t).trans (hΨ.map_self t)

omit [CompleteSpace X] in
@[simp]
theorem IsEvolutionOperator.toUnit_val {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →L[𝕜] X)}
    (hΨ : IsEvolutionOperator Ψ A) (r t : 𝕜) :
    (hΨ.toUnit r t).val = Ψ r t :=
  rfl

omit [CompleteSpace X] in
/-- The cotranslation `Z(r, t) = Ψ(t + r, r)` induced by an evolution operator `Ψ` (Theorem 4.10).
-/
def cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →L[𝕜] X)}
    (hΨ : IsEvolutionOperator Ψ A) (r t : 𝕜) : (X →L[𝕜] X)ˣ :=
  hΨ.toUnit (t + r) r

omit [CompleteSpace X] in
@[simp]
theorem cotranslationOfEvolutionOperator_val {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →L[𝕜] X)}
    (hΨ : IsEvolutionOperator Ψ A) (r t : 𝕜) :
    (cotranslationOfEvolutionOperator hΨ r t).val = Ψ (t + r) r :=
  rfl

omit [CompleteSpace X] in
theorem isCotranslation_cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →L[𝕜] X)} (hΨ : IsEvolutionOperator Ψ A) :
    IsCotranslation (G := Multiplicative 𝕜)
      (fun (r t : 𝕜) ↦ cotranslationOfEvolutionOperator hΨ r t) := by
  intro r t s
  apply Units.ext
  change (cotranslationOfEvolutionOperator hΨ r.toAdd (s.toAdd + t.toAdd)).val =
    ((cotranslationOfEvolutionOperator hΨ (t.toAdd + r.toAdd) s.toAdd) *
      (cotranslationOfEvolutionOperator hΨ r.toAdd t.toAdd)).val
  simp only [Units.val_mul, cotranslationOfEvolutionOperator_val]
  have hadd : (s.toAdd + t.toAdd) + r.toAdd = s.toAdd + (t.toAdd + r.toAdd) :=
    add_assoc s.toAdd t.toAdd r.toAdd
  rw [hadd]
  exact (hΨ.map_comp (s.toAdd + (t.toAdd + r.toAdd)) (t.toAdd + r.toAdd) r.toAdd).symm

omit [CompleteSpace X] in
theorem hasStrongDerivAt_cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →L[𝕜] X)} (hΨ : IsEvolutionOperator Ψ A) (r t : 𝕜) :
    HasStrongDerivAt (fun s ↦ (cotranslationOfEvolutionOperator hΨ r s).val)
      (A (t + r) * Ψ (t + r) r) t := by
  simpa [cotranslationOfEvolutionOperator] using
    (hΨ.hasStrongDerivAt_fst (t + r) r).comp_add_const

omit [CompleteSpace X] in
theorem sot_continuous_cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →L[𝕜] X)} (hΨ : IsEvolutionOperator Ψ A) :
    IsSOTContinuous (Function.uncurry fun r t ↦
      (cotranslationOfEvolutionOperator hΨ r t).val) := by
  have hcomp :
      (Function.uncurry fun r t ↦ (cotranslationOfEvolutionOperator hΨ r t).val) =
        (Function.uncurry Ψ) ∘ (fun p : 𝕜 × 𝕜 ↦ (p.2 + p.1, p.1)) := rfl
  rw [hcomp, isSOTContinuous_iff_forall_continuous]
  intro x
  have hcont := (isSOTContinuous_iff_forall_continuous.mp hΨ.sot_continuous) x
  exact hcont.comp ((continuous_snd.add continuous_fst).prodMk continuous_fst)

omit [CompleteSpace X] in
theorem isDiffCotranslation_cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →L[𝕜] X)} (hΨ : IsEvolutionOperator Ψ A) :
    IsDiffCotranslation (cotranslationOfEvolutionOperator hΨ) where
  left := isCotranslation_cotranslationOfEvolutionOperator hΨ
  right.left := sot_continuous_cotranslationOfEvolutionOperator hΨ
  right.right r :=
    (hasStrongDerivAt_cotranslationOfEvolutionOperator hΨ r 0).strongDifferentiableAt

theorem infinitesimalGenerator_cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →L[𝕜] X)} (hΨ : IsEvolutionOperator Ψ A) :
    infinitesimalGenerator (cotranslationOfEvolutionOperator hΨ) = A := by
  funext r
  have h0 := (hasStrongDerivAt_cotranslationOfEvolutionOperator hΨ r 0).strongDeriv_eq
  rw [zero_add, hΨ.map_self r, mul_one] at h0
  exact h0

omit [CompleteSpace X] in
/-- Round-trip identity `evolutionOfCotranslation (cotranslationOfEvolutionOperator hΨ) = Ψ`. -/
theorem evolutionOfCotranslation_cotranslationOfEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →L[𝕜] X)} (hΨ : IsEvolutionOperator Ψ A) :
    evolutionOfCotranslation (cotranslationOfEvolutionOperator hΨ) = Ψ := by
  funext u v
  simp only [evolutionOfCotranslation, cotranslationOfEvolutionOperator_val, sub_add_cancel]

/-- **Proposition 4.7**: any differentiable cotranslation `Z` induces a strongly
continuous evolution operator `Ψ(u, v) = Z(v, u - v)` associated to `infinitesimalGenerator Z`.
-/
theorem IsDiffCotranslation.isEvolutionOperator {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) :
    IsEvolutionOperator (evolutionOfCotranslation Z) (infinitesimalGenerator Z) where
  map_self := evolutionOfCotranslation_self hZ.1
  map_comp := evolutionOfCotranslation_mul hZ.1
  sot_continuous := by
    have hcomp : Function.uncurry (evolutionOfCotranslation Z) =
        (Function.uncurry fun r t ↦ (Z r t).val) ∘
          (fun p : 𝕜 × 𝕜 ↦ (p.2, p.1 - p.2)) := rfl
    rw [hcomp, isSOTContinuous_iff_forall_continuous]
    intro x
    have hc := (isSOTContinuous_iff_forall_continuous.mp hZ.2.1) x
    exact hc.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  hasStrongDerivAt_fst := hasStrongDerivAt_evolutionOfCotranslation_fst hZ
  hasStrongDerivAt_snd := hasStrongDerivAt_evolutionOfCotranslation_snd hZ

/-- Round-trip identity `cotranslationOfEvolutionOperator hZ.isEvolutionOperator = Z`. -/
theorem cotranslationOfEvolutionOperator_evolutionOfCotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) :
    cotranslationOfEvolutionOperator hZ.isEvolutionOperator = Z := by
  funext r t
  ext
  simp only [cotranslationOfEvolutionOperator_val, evolutionOfCotranslation, add_sub_cancel_right]

/-- **Theorem 4.10**: a coefficient family `A : 𝕜 → (X →L[𝕜] X)` admits an
associated strongly continuous evolution operator `Ψ` if and only if `A` is the infinitesimal
generator of a differentiable cotranslation `Z`. -/
theorem exists_isEvolutionOperator_iff_exists_isDiffCotranslation (A : 𝕜 → (X →L[𝕜] X)) :
    (∃ Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X), IsEvolutionOperator Ψ A) ↔
      (∃ Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ,
        IsDiffCotranslation Z ∧ infinitesimalGenerator Z = A) := by
  refine ⟨fun ⟨Ψ, hΨ⟩ ↦ ?_, fun ⟨Z, hZ, hgen⟩ ↦ ?_⟩
  · exact ⟨cotranslationOfEvolutionOperator hΨ,
      isDiffCotranslation_cotranslationOfEvolutionOperator hΨ,
      infinitesimalGenerator_cotranslationOfEvolutionOperator hΨ⟩
  · refine ⟨evolutionOfCotranslation Z, ?_⟩
    rw [← hgen]
    exact hZ.isEvolutionOperator

private theorem hasStrongDerivAt_apply {u : 𝕜 → (X →L[𝕜] X)} {du : X →L[𝕜] X}
    {x : 𝕜 → X} {dx : X} {t₀ : 𝕜}
    (hu : HasStrongDerivAt u du t₀) (hx : HasDerivAt x dx t₀) :
    HasDerivAt (fun t ↦ u t (x t)) (du (x t₀) + u t₀ dx) t₀ := by
  obtain ⟨δ, hδ, C, hC, hbd⟩ := exists_nhds_norm_le_of_continuousAt_sot hu.continuousAt_apply
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let y : 𝕜 → X := fun h ↦ h⁻¹ • (x (t₀ + h) - x t₀)
  have hy_lim : Tendsto y (𝓝[≠] 0) (𝓝 dx) := by
    simpa [y] using hasDerivAt_iff_tendsto_slope_zero.mp hx
  have hu_lim : Tendsto (fun h : 𝕜 ↦ u (t₀ + h) dx) (𝓝[≠] 0) (𝓝 (u t₀ dx)) := by
    have hcont0 : ContinuousAt (fun h : 𝕜 ↦ u (t₀ + h) dx) 0 := by
      have hc : ContinuousAt (fun t : 𝕜 ↦ u t dx) (t₀ + 0) := by
        simpa [add_zero] using hu.continuousAt_apply dx
      exact hc.comp (continuousAt_const.add continuousAt_id)
    simpa [add_zero] using hcont0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : 𝕜) ≤ 𝓝 0)
  have hterm1 : Tendsto (fun h : 𝕜 ↦ u (t₀ + h) (y h)) (𝓝[≠] 0) (𝓝 (u t₀ dx)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / (2 * (C + 1)) := by positivity
    have hev_ball : ∀ᶠ h : 𝕜 in 𝓝[≠] 0, ‖(t₀ + h) - t₀‖ < δ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hδ)] with h hh
      simpa [dist_zero_right] using hh
    filter_upwards [hev_ball, hy_lim.eventually (Metric.ball_mem_nhds _ hε2),
      hu_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with h hδh hyh huh
    rw [dist_eq_norm] at hyh huh ⊢
    have hC1 : ‖u (t₀ + h)‖ ≤ C := hbd (t₀ + h) hδh
    have hsub : u (t₀ + h) (y h) - u t₀ dx =
        u (t₀ + h) (y h - dx) + (u (t₀ + h) dx - u t₀ dx) := by
      rw [map_sub]; abel
    have hprod_lt : C * ‖y h - dx‖ ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hyh.le hC
    have hε_half : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc
      ‖u (t₀ + h) (y h) - u t₀ dx‖
          ≤ ‖u (t₀ + h) (y h - dx)‖ + ‖u (t₀ + h) dx - u t₀ dx‖ := by
            rw [hsub]; exact norm_add_le _ _
      _ ≤ ‖u (t₀ + h)‖ * ‖y h - dx‖ + ‖u (t₀ + h) dx - u t₀ dx‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y h - dx‖ + ‖u (t₀ + h) dx - u t₀ dx‖ := by gcongr
      _ ≤ C * (ε / (2 * (C + 1))) + ‖u (t₀ + h) dx - u t₀ dx‖ := by linarith
      _ < C * (ε / (2 * (C + 1))) + ε / 2 := by linarith
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hterm2 : Tendsto (fun h : 𝕜 ↦ h⁻¹ • (u (t₀ + h) (x t₀) - u t₀ (x t₀))) (𝓝[≠] 0)
      (𝓝 (du (x t₀))) := by
    simpa using hasDerivAt_iff_tendsto_slope_zero.mp (hu (x t₀))
  have hsum : Tendsto
      (fun h : 𝕜 ↦ u (t₀ + h) (y h) + h⁻¹ • (u (t₀ + h) (x t₀) - u t₀ (x t₀)))
      (𝓝[≠] 0) (𝓝 (du (x t₀) + u t₀ dx)) := by
    simpa [add_comm] using hterm1.add hterm2
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_)
  dsimp only [y]
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub, ← smul_add]
  congr 1
  abel

/-- Uniqueness of global solutions to the nonautonomous initial-value problem
`dx/du = A(u) x(u)` with `x(v) = ξ` whenever `A` admits an associated evolution operator `Ψ`
(Theorem 4.10). -/
theorem IsEvolutionOperator.eq_apply_of_hasDerivAt
    {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →L[𝕜] X)}
    (hΨ : IsEvolutionOperator Ψ A) {x : 𝕜 → X}
    (hx : ∀ u : 𝕜, HasDerivAt x (A u (x u)) u) {v : 𝕜} {ξ : X}
    (hv : x v = ξ) (u : 𝕜) :
    x u = Ψ u v ξ := by
  let g : 𝕜 → X := fun s ↦ Ψ v s (x s)
  have hg_deriv : ∀ s : 𝕜, HasDerivAt g 0 s := fun s ↦ by
    have hd := hasStrongDerivAt_apply (hΨ.hasStrongDerivAt_snd v s) (hx s)
    have hzero : (- (Ψ v s * A s)) (x s) + Ψ v s (A s (x s)) = 0 := by
      simp [mul_apply_eq_comp]
    rwa [hzero] at hd
  have hg_const : g u = g v :=
    convex_univ.is_const_of_fderivWithin_eq_zero
      (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by rw [fderivWithin_univ, (hg_deriv s).hasFDerivAt.fderiv]; simp)
      trivial trivial
  have hvu : Ψ v u (x u) = ξ := hg_const.trans (by simp [g, hΨ.map_self v, hv])
  calc
    x u = (Ψ u v * Ψ v u) (x u) := by
          rw [hΨ.map_comp u v u, hΨ.map_self u, one_apply_eq_self]
    _ = Ψ u v ξ := congrArg (Ψ u v) hvu

end EvolutionDefs

/-! ### 3. Unbounded `LinearPMap` (`𝕃_X`) generators and evolution operators (Section 4) -/

section DomainEvolution

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Domain-differentiable cotranslation `Z` on a time-varying dense family of domains
`D : 𝕜 → Submodule 𝕜 X`, extending Section 4 to unbounded generators `A : 𝕜 → (X →ₗ.[𝕜] X)`
(`𝕃_X`). -/
structure IsDomainDiffCotranslation (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ)
    (D : 𝕜 → Submodule 𝕜 X) : Prop where
  /-- Groupoid cocycle property. -/
  isCotranslation : IsCotranslation (G := Multiplicative 𝕜) Z
  /-- Strong-operator continuity of `(r, t) ↦ Z(r, t)`. -/
  sot_continuous : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)
  /-- Each domain `D r` is dense in `X`. -/
  dense_domain : ∀ r : 𝕜, Dense (D r : Set X)
  /-- Forward invariance of the time-dependent domains: `Z(r, t)(D r) ⊆ D(t + r)`. -/
  mapsTo_domain : ∀ r t : 𝕜, ∀ x ∈ D r, (Z r t).val x ∈ D (t + r)
  /-- Strong differentiability at `t = 0` on vectors in `D r`. -/
  differentiableAt_zero : ∀ r : 𝕜, ∀ x ∈ D r, DifferentiableAt 𝕜 (fun s ↦ (Z r s).val x) 0

/-- Densely defined infinitesimal generator `infinitesimalGeneratorOn Z D u : X →ₗ.[𝕜] X` (`𝕃_X`)
obtained by restricting `strongDerivPMap (fun s ↦ (Z u s).val) 0` to `D u`. -/
noncomputable def infinitesimalGeneratorOn (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ)
    (D : 𝕜 → Submodule 𝕜 X) (u : 𝕜) : X →ₗ.[𝕜] X :=
  (strongDerivPMap (fun s ↦ (Z u s).val) 0).domRestrict (D u)

theorem infinitesimalGeneratorOn_domain {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    {D : 𝕜 → Submodule 𝕜 X} (hZ : IsDomainDiffCotranslation Z D) (u : 𝕜) :
    (infinitesimalGeneratorOn Z D u).domain = D u := by
  dsimp only [infinitesimalGeneratorOn]
  rw [LinearPMap.domRestrict_domain, strongDerivPMap_domain, inf_eq_left]
  intro x hx
  exact mem_strongDerivDomain_iff.mpr (hZ.differentiableAt_zero u x hx)

theorem infinitesimalGeneratorOn_apply {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    {D : 𝕜 → Submodule 𝕜 X} (u : 𝕜) (x : (infinitesimalGeneratorOn Z D u).domain) :
    infinitesimalGeneratorOn Z D u x = deriv (fun s ↦ (Z u s).val x.1) 0 := by
  have hx' : x.1 ∈ (strongDerivPMap (fun s ↦ (Z u s).val) 0).domain := x.2.2
  dsimp only [infinitesimalGeneratorOn]
  rw [LinearPMap.domRestrict_apply (y := ⟨x.1, hx'⟩) rfl, strongDerivPMap_apply]

theorem isDenselyDefined_infinitesimalGeneratorOn {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    {D : 𝕜 → Submodule 𝕜 X} (hZ : IsDomainDiffCotranslation Z D) (u : 𝕜) :
    IsDenselyDefined (infinitesimalGeneratorOn Z D u) := by
  rw [isDenselyDefined_def, infinitesimalGeneratorOn_domain hZ u]
  exact hZ.dense_domain u

theorem IsDiffCotranslation.isDomainDiffCotranslation
    {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} (hZ : IsDiffCotranslation Z) :
    IsDomainDiffCotranslation Z (fun _ ↦ ⊤) where
  isCotranslation := hZ.1
  sot_continuous := hZ.2.1
  dense_domain _ := dense_univ
  mapsTo_domain _ _ _ _ := trivial
  differentiableAt_zero r x _ := hZ.2.2 r x

theorem infinitesimalGeneratorOn_top [CompleteSpace X] {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (u : 𝕜) :
    infinitesimalGeneratorOn Z (fun _ ↦ ⊤) u =
      toDenselyDefinedPMap (infinitesimalGenerator Z u) := by
  refine LinearPMap.ext ?_ ?_
  · rw [infinitesimalGeneratorOn_domain hZ.isDomainDiffCotranslation, toDenselyDefinedPMap_domain]
  · intro x hx₁ hx₂
    rw [infinitesimalGeneratorOn_apply, toDenselyDefinedPMap_apply]
    exact (strongDeriv_apply (hZ.2.2 u) x).symm

/-- Strongly continuous **evolution operator** `Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)` associated to a family
of densely defined unbounded operators `A : 𝕜 → (X →ₗ.[𝕜] X)` (`A(t) ∈ 𝕃_X`, Section 4,
Definition 4.8). -/
structure IsPMapEvolutionOperator (Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (A : 𝕜 → (X →ₗ.[𝕜] X)) : Prop where
  /-- Identity at equal times: `Ψ(r, r) = 1`. -/
  map_self : ∀ r : 𝕜, Ψ r r = 1
  /-- Two-parameter cocycle property: `Ψ(r, t) * Ψ(t, s) = Ψ(r, s)`. -/
  map_comp : ∀ r t s : 𝕜, Ψ r t * Ψ t s = Ψ r s
  /-- Joint strong-operator continuity of `(r, t) ↦ Ψ(r, t)`. -/
  sot_continuous : IsSOTContinuous (Function.uncurry Ψ)
  /-- Each generator `A t` is densely defined (`A t ∈ 𝕃_X`). -/
  dense_domain : ∀ t : 𝕜, IsDenselyDefined (A t)
  /-- Domain propagation: `Ψ(r, t)((A t).domain) ⊆ (A r).domain`. -/
  mapsTo_domain : ∀ r t : 𝕜, ∀ x ∈ (A t).domain, Ψ r t x ∈ (A r).domain
  /-- Forward differential equation on `(A t).domain`: `d/du [Ψ(u, t) x] = A(r) (Ψ(r, t) x)`. -/
  hasDerivAt_fst : ∀ r t : 𝕜, ∀ x (hx : x ∈ (A t).domain),
    HasDerivAt (fun u ↦ Ψ u t x) (A r ⟨Ψ r t x, mapsTo_domain r t x hx⟩) r
  /-- Backward differential equation on `(A t).domain`: `d/ds [Ψ(r, s) x] = - Ψ(r, t) (A(t) x)`. -/
  hasDerivAt_snd : ∀ r t : 𝕜, ∀ x (hx : x ∈ (A t).domain),
    HasDerivAt (fun s ↦ Ψ r s x) (- (Ψ r t (A t ⟨x, hx⟩))) t

/-- Every value `Ψ(r, t)` of a `LinearPMap` evolution operator is invertible with inverse `Ψ(t, r)`.
-/
def IsPMapEvolutionOperator.toUnit {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →ₗ.[𝕜] X)}
    (hΨ : IsPMapEvolutionOperator Ψ A) (r t : 𝕜) : (X →L[𝕜] X)ˣ where
  val := Ψ r t
  inv := Ψ t r
  val_inv := (hΨ.map_comp r t r).trans (hΨ.map_self r)
  inv_val := (hΨ.map_comp t r t).trans (hΨ.map_self t)

@[simp]
theorem IsPMapEvolutionOperator.toUnit_val {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →ₗ.[𝕜] X)}
    (hΨ : IsPMapEvolutionOperator Ψ A) (r t : 𝕜) :
    (hΨ.toUnit r t).val = Ψ r t :=
  rfl

/-- The cotranslation `Z(r, t) = Ψ(t + r, r)` induced by a `LinearPMap` evolution operator `Ψ`.
-/
def cotranslationOfPMapEvolutionOperator {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →ₗ.[𝕜] X)}
    (hΨ : IsPMapEvolutionOperator Ψ A) (r t : 𝕜) : (X →L[𝕜] X)ˣ :=
  hΨ.toUnit (t + r) r

@[simp]
theorem cotranslationOfPMapEvolutionOperator_val {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)}
    {A : 𝕜 → (X →ₗ.[𝕜] X)} (hΨ : IsPMapEvolutionOperator Ψ A) (r t : 𝕜) :
    (cotranslationOfPMapEvolutionOperator hΨ r t).val = Ψ (t + r) r :=
  rfl

theorem isDomainDiffCotranslation_cotranslationOfPMapEvolutionOperator
    {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →ₗ.[𝕜] X)} (hΨ : IsPMapEvolutionOperator Ψ A) :
    IsDomainDiffCotranslation (cotranslationOfPMapEvolutionOperator hΨ)
      (fun u ↦ (A u).domain) where
  isCotranslation r t s := by
    apply Units.ext
    change Ψ ((s.toAdd + t.toAdd) + r.toAdd) r.toAdd =
      Ψ (s.toAdd + (t.toAdd + r.toAdd)) (t.toAdd + r.toAdd) * Ψ (t.toAdd + r.toAdd) r.toAdd
    rw [add_assoc s.toAdd t.toAdd r.toAdd]
    exact (hΨ.map_comp (s.toAdd + (t.toAdd + r.toAdd)) (t.toAdd + r.toAdd) r.toAdd).symm
  sot_continuous := by
    have hcomp :
        (Function.uncurry fun r t ↦ (cotranslationOfPMapEvolutionOperator hΨ r t).val) =
          (Function.uncurry Ψ) ∘ (fun p : 𝕜 × 𝕜 ↦ (p.2 + p.1, p.1)) := rfl
    rw [hcomp, isSOTContinuous_iff_forall_continuous]
    intro x
    have hc := (isSOTContinuous_iff_forall_continuous.mp hΨ.sot_continuous) x
    exact hc.comp ((continuous_snd.add continuous_fst).prodMk continuous_fst)
  dense_domain := hΨ.dense_domain
  mapsTo_domain r t x hx := hΨ.mapsTo_domain (t + r) r x hx
  differentiableAt_zero r x hx := by
    have hf := HasDerivAt.comp_add_const 0 r (by simpa [zero_add] using hΨ.hasDerivAt_fst r r x hx)
    exact hf.differentiableAt

theorem infinitesimalGeneratorOn_cotranslationOfPMapEvolutionOperator
    {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →ₗ.[𝕜] X)} (hΨ : IsPMapEvolutionOperator Ψ A) :
    infinitesimalGeneratorOn (cotranslationOfPMapEvolutionOperator hΨ)
      (fun u ↦ (A u).domain) = A := by
  funext u
  have hdom := infinitesimalGeneratorOn_domain
    (isDomainDiffCotranslation_cotranslationOfPMapEvolutionOperator hΨ) u
  refine LinearPMap.ext hdom fun x hx₁ hx₂ ↦ ?_
  rw [infinitesimalGeneratorOn_apply]
  have hf := HasDerivAt.comp_add_const 0 u (by simpa [zero_add] using hΨ.hasDerivAt_fst u u x hx₂)
  have hval : Ψ u u x = x := by rw [hΨ.map_self u]; rfl
  simp only [cotranslationOfPMapEvolutionOperator_val]
  rw [hf.deriv]
  exact congrArg (A u) (Subtype.ext hval)

theorem evolutionOfCotranslation_cotranslationOfPMapEvolutionOperator
    {Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X)} {A : 𝕜 → (X →ₗ.[𝕜] X)} (hΨ : IsPMapEvolutionOperator Ψ A) :
    evolutionOfCotranslation (cotranslationOfPMapEvolutionOperator hΨ) = Ψ := by
  funext u v
  simp only [evolutionOfCotranslation, cotranslationOfPMapEvolutionOperator_val, sub_add_cancel]

/-- For every `v : 𝕜` and initial value `ξ ∈ D v`, the trajectory `u ↦ Ψ(u, v) ξ` stays in
`D u` and solves `dx/du = A(u) x(u)` everywhere on `𝕜` (Proposition 4.7(iv), `LinearPMap`
form). -/
theorem hasDerivAt_evolutionOfCotranslation_apply_on
    {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {D : 𝕜 → Submodule 𝕜 X}
    (hZ : IsDomainDiffCotranslation Z D) (u v : 𝕜) {ξ : X} (hξ : ξ ∈ D v) :
    HasDerivAt (fun s ↦ evolutionOfCotranslation Z s v ξ)
      (infinitesimalGeneratorOn Z D u
        ⟨evolutionOfCotranslation Z u v ξ, by
          rw [infinitesimalGeneratorOn_domain hZ u, evolutionOfCotranslation_def]
          have hmem := hZ.mapsTo_domain v (u - v) ξ hξ
          rwa [sub_add_cancel] at hmem⟩) u := by
  let y : X := (Z v (u - v)).val ξ
  have hyD : y ∈ D u := by
    have hmem := hZ.mapsTo_domain v (u - v) ξ hξ
    rwa [sub_add_cancel] at hmem
  have hy_shift := HasDerivAt.comp_sub_const u u
    (by simpa only [sub_self] using (hZ.differentiableAt_zero u y hyD).hasDerivAt)
  have hfn : (fun s ↦ (Z u (s - u)).val y) = fun s ↦ evolutionOfCotranslation Z s v ξ := by
    funext s
    have hcot := hZ.isCotranslation (Multiplicative.ofAdd v)
      (Multiplicative.ofAdd (u - v)) (Multiplicative.ofAdd (s - u))
    change Z v ((s - u) + (u - v)) = Z ((u - v) + v) (s - u) * Z v (u - v) at hcot
    rw [show (s - u) + (u - v) = s - v by ring, sub_add_cancel] at hcot
    exact (congrArg (fun w : (X →L[𝕜] X)ˣ ↦ w.val ξ) hcot).symm
  rw [hfn] at hy_shift
  rw [infinitesimalGeneratorOn_apply]
  exact hy_shift

/-- **Proposition 4.7 (`\label{178}`, `LinearPMap` form)**: every domain-differentiable
cotranslation `Z` on a Banach space `X` induces a strongly continuous evolution operator
`Ψ(u, v) = Z(v, u - v)` associated to the densely defined generator `infinitesimalGeneratorOn Z D`.
-/
theorem IsDomainDiffCotranslation.isPMapEvolutionOperator [CompleteSpace X]
    {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {D : 𝕜 → Submodule 𝕜 X}
    (hZ : IsDomainDiffCotranslation Z D) :
    IsPMapEvolutionOperator (evolutionOfCotranslation Z) (infinitesimalGeneratorOn Z D) where
  map_self := evolutionOfCotranslation_self hZ.isCotranslation
  map_comp := evolutionOfCotranslation_mul hZ.isCotranslation
  sot_continuous := by
    have hcomp : Function.uncurry (evolutionOfCotranslation Z) =
        (Function.uncurry fun r t ↦ (Z r t).val) ∘
          (fun p : 𝕜 × 𝕜 ↦ (p.2, p.1 - p.2)) := rfl
    rw [hcomp, isSOTContinuous_iff_forall_continuous]
    intro x
    have hc := (isSOTContinuous_iff_forall_continuous.mp hZ.sot_continuous) x
    exact hc.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))
  dense_domain := isDenselyDefined_infinitesimalGeneratorOn hZ
  mapsTo_domain r t x hx := by
    rw [infinitesimalGeneratorOn_domain hZ t] at hx
    rw [infinitesimalGeneratorOn_domain hZ r, evolutionOfCotranslation_def]
    have hmem := hZ.mapsTo_domain t (r - t) x hx
    rwa [sub_add_cancel] at hmem
  hasDerivAt_fst r t x hx :=
    hasDerivAt_evolutionOfCotranslation_apply_on hZ r t
      ((infinitesimalGeneratorOn_domain hZ t) ▸ hx)
  hasDerivAt_snd r t x hx := by
    have hxD : x ∈ D t := (infinitesimalGeneratorOn_domain hZ t) ▸ hx
    have hcont_t : ∀ y : X, ContinuousAt (fun s ↦ evolutionOfCotranslation Z r s y) t := by
      intro y
      have hc := (isSOTContinuous_iff_forall_continuous.mp hZ.sot_continuous) y
      exact (hc.comp (continuous_id.prodMk (continuous_const.sub continuous_id))).continuousAt
    obtain ⟨δ, hδ, C, hC, hbd⟩ := exists_nhds_norm_le_of_continuousAt_sot hcont_t
    let L : X := infinitesimalGeneratorOn Z D t ⟨x, hx⟩
    have hL : deriv (fun h ↦ (Z t h).val x) 0 = L := (infinitesimalGeneratorOn_apply t ⟨x, hx⟩).symm
    have hw_lim : Tendsto (fun h : 𝕜 ↦ h⁻¹ • ((Z t h).val x - x)) (𝓝[≠] 0) (𝓝 L) := by
      have hd := (hZ.differentiableAt_zero t x hxD).hasDerivAt
      have hz0 : (Z t 0).val x = x := by
        have h1 := congrArg Units.val
          (cotranslation_one_right (G := Multiplicative 𝕜) hZ.isCotranslation
            (Multiplicative.ofAdd t))
        change (Z t 0).val = 1 at h1
        rw [h1, one_apply_eq_self]
      simpa only [zero_add, hz0, hL] using hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hpsi_lim : Tendsto (fun h : 𝕜 ↦ evolutionOfCotranslation Z r (t + h) L)
        (𝓝[≠] 0) (𝓝 (evolutionOfCotranslation Z r t L)) := by
      have hc : ContinuousAt (fun h : 𝕜 ↦ evolutionOfCotranslation Z r (t + h) L) 0 := by
        have ht0 : ContinuousAt (fun s : 𝕜 ↦ evolutionOfCotranslation Z r s L) (t + 0) := by
          simpa [add_zero] using hcont_t L
        exact ht0.comp (continuousAt_const.add continuousAt_id)
      simpa [add_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : 𝕜) ≤ 𝓝 0)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hmain : Tendsto
        (fun h : 𝕜 ↦ - (evolutionOfCotranslation Z r (t + h) (h⁻¹ • ((Z t h).val x - x))))
        (𝓝[≠] 0) (𝓝 (- (evolutionOfCotranslation Z r t L))) := by
      refine Tendsto.neg ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < ε / (2 * (C + 1)) := by positivity
      have hev_ball : ∀ᶠ h : 𝕜 in 𝓝[≠] 0, ‖(t + h) - t‖ < δ := by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hδ)] with h hh
        simpa [dist_zero_right] using hh
      filter_upwards [hev_ball, hw_lim.eventually (Metric.ball_mem_nhds _ hε2),
        hpsi_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with h hδh hwh hph
      rw [dist_eq_norm] at hwh hph ⊢
      have hC1 : ‖evolutionOfCotranslation Z r (t + h)‖ ≤ C := hbd (t + h) hδh
      let w : X := h⁻¹ • ((Z t h).val x - x)
      have hsub : evolutionOfCotranslation Z r (t + h) w - evolutionOfCotranslation Z r t L =
          evolutionOfCotranslation Z r (t + h) (w - L) +
            (evolutionOfCotranslation Z r (t + h) L - evolutionOfCotranslation Z r t L) := by
        rw [map_sub]
        abel
      have hprod_lt : C * ‖w - L‖ ≤ C * (ε / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_left hwh.le hC
      have hε_half : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      calc
        ‖evolutionOfCotranslation Z r (t + h) w - evolutionOfCotranslation Z r t L‖
            ≤ ‖evolutionOfCotranslation Z r (t + h) (w - L)‖ +
                ‖evolutionOfCotranslation Z r (t + h) L - evolutionOfCotranslation Z r t L‖ := by
              rw [hsub]; exact norm_add_le _ _
        _ ≤ ‖evolutionOfCotranslation Z r (t + h)‖ * ‖w - L‖ +
                ‖evolutionOfCotranslation Z r (t + h) L - evolutionOfCotranslation Z r t L‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * ‖w - L‖ +
                ‖evolutionOfCotranslation Z r (t + h) L - evolutionOfCotranslation Z r t L‖ := by
              gcongr
        _ ≤ C * (ε / (2 * (C + 1))) +
                ‖evolutionOfCotranslation Z r (t + h) L - evolutionOfCotranslation Z r t L‖ := by
              linarith
        _ < C * (ε / (2 * (C + 1))) + ε / 2 := by linarith
        _ ≤ ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    refine hmain.congr' (Eventually.of_forall fun h ↦ ?_)
    have hcomp : evolutionOfCotranslation Z r (t + h) ((Z t h).val x) =
        evolutionOfCotranslation Z r t x := by
      have hmul := congrArg (fun T : X →L[𝕜] X ↦ T x)
        (evolutionOfCotranslation_mul hZ.isCotranslation r (t + h) t)
      have hstep : evolutionOfCotranslation Z (t + h) t = (Z t h).val := by
        simp [evolutionOfCotranslation]
      change evolutionOfCotranslation Z r (t + h) (evolutionOfCotranslation Z (t + h) t x) =
        evolutionOfCotranslation Z r t x at hmul
      rwa [hstep] at hmul
    rw [ContinuousLinearMap.map_smul, ← smul_neg, map_sub, hcomp, neg_sub]

theorem cotranslationOfPMapEvolutionOperator_evolutionOfCotranslation [CompleteSpace X]
    {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ} {D : 𝕜 → Submodule 𝕜 X}
    (hZ : IsDomainDiffCotranslation Z D) :
    cotranslationOfPMapEvolutionOperator hZ.isPMapEvolutionOperator = Z := by
  funext r t
  ext
  simp only [cotranslationOfPMapEvolutionOperator_val, evolutionOfCotranslation,
    add_sub_cancel_right]

/-- **Theorem 4.10 (`\label{179}`, `LinearPMap` form)**: an operator family `A : 𝕜 → (X →ₗ.[𝕜] X)`
(`A(t) ∈ 𝕃_X`) admits an associated strongly continuous evolution operator `Ψ` if and only if `A`
is the infinitesimal generator of a domain-differentiable cotranslation `Z` on a dense domain family
`D : 𝕜 → Submodule 𝕜 X`. -/
theorem exists_isPMapEvolutionOperator_iff [CompleteSpace X] (A : 𝕜 → (X →ₗ.[𝕜] X)) :
    (∃ Ψ : 𝕜 → 𝕜 → (X →L[𝕜] X), IsPMapEvolutionOperator Ψ A) ↔
      (∃ (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (D : 𝕜 → Submodule 𝕜 X),
        IsDomainDiffCotranslation Z D ∧ infinitesimalGeneratorOn Z D = A) := by
  refine ⟨fun ⟨Ψ, hΨ⟩ ↦ ?_, fun ⟨Z, D, hZ, hgen⟩ ↦ ?_⟩
  · exact ⟨cotranslationOfPMapEvolutionOperator hΨ, fun u ↦ (A u).domain,
      isDomainDiffCotranslation_cotranslationOfPMapEvolutionOperator hΨ,
      infinitesimalGeneratorOn_cotranslationOfPMapEvolutionOperator hΨ⟩
  · refine ⟨evolutionOfCotranslation Z, ?_⟩
    rw [← hgen]
    exact hZ.isPMapEvolutionOperator

end DomainEvolution

/-! ### 4. Exponential scalar shift of cotranslations and generators (Section 3, Example 3.11) -/

section ExponentialShift

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The scalar exponential factor `exp(-λ t)` over `𝕜`. -/
noncomputable def expShiftScalar (lam t : 𝕜) : 𝕜 :=
  NormedSpace.exp (t • (-lam))

@[simp]
theorem expShiftScalar_zero (lam : 𝕜) : expShiftScalar lam 0 = 1 := by
  simp [expShiftScalar]

theorem expShiftScalar_add (lam s t : 𝕜) :
    expShiftScalar lam (s + t) = expShiftScalar lam s * expShiftScalar lam t := by
  simp only [expShiftScalar, add_smul]
  exact NormedSpace.exp_add

theorem hasDerivAt_expShiftScalar (lam t : 𝕜) :
    HasDerivAt (expShiftScalar lam) (expShiftScalar lam t * (-lam)) t :=
  hasDerivAt_exp_smul_const (-lam) t

/-- The central invertible operator `exp(-λ t) • 1` in `(X →L[𝕜] X)ˣ`. -/
noncomputable def expShiftUnit (lam t : 𝕜) : (X →L[𝕜] X)ˣ where
  val := expShiftScalar lam t • (1 : X →L[𝕜] X)
  inv := expShiftScalar lam (-t) • (1 : X →L[𝕜] X)
  val_inv := by
    rw [smul_mul_smul_comm, mul_one, ← expShiftScalar_add, add_neg_cancel, expShiftScalar_zero,
      one_smul]
  inv_val := by
    rw [smul_mul_smul_comm, mul_one, ← expShiftScalar_add, neg_add_cancel, expShiftScalar_zero,
      one_smul]

@[simp]
theorem expShiftUnit_val (lam t : 𝕜) :
    (expShiftUnit (X := X) lam t).val = expShiftScalar lam t • (1 : X →L[𝕜] X) :=
  rfl

/-- The group homomorphism `t ↦ exp(-λ t) • 1` from `Multiplicative 𝕜` into `(X →L[𝕜] X)ˣ`. -/
noncomputable def expShiftHom (lam : 𝕜) : Multiplicative 𝕜 →* (X →L[𝕜] X)ˣ where
  toFun t := expShiftUnit lam (Multiplicative.toAdd t)
  map_one' := by
    apply Units.ext
    simp
  map_mul' s t := by
    apply Units.ext
    simp only [Units.val_mul, expShiftUnit_val, toAdd_mul, expShiftScalar_add, mul_smul,
      smul_mul_smul_comm, mul_one]

/-- Multiplying a cotranslation `Z` on the right by `exp(-λ t) • 1` preserves the cotranslation
property. -/
theorem isCotranslation_mul_expShiftUnit {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z) (lam : 𝕜) :
    IsCotranslation (G := Multiplicative 𝕜) (fun (r t : 𝕜) ↦ Z r t * expShiftUnit lam t) := by
  have h := IsCotranslation.mul_monoidHom hZ (expShiftHom (X := X) lam) fun g h k ↦ by
    apply Units.ext
    simp only [Units.val_mul, expShiftHom, MonoidHom.coe_mk, OneHom.coe_mk, expShiftUnit_val,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  intro r t s
  exact h r t s

theorem hasDerivAt_expShiftUnit (lam t : 𝕜) :
    HasDerivAt (fun s ↦ (expShiftUnit (X := X) lam s).val)
      ((expShiftScalar lam t * (-lam)) • (1 : X →L[𝕜] X)) t := by
  simpa [expShiftUnit_val] using (hasDerivAt_expShiftScalar lam t).smul_const (1 : X →L[𝕜] X)

section BanachShift

variable [CompleteSpace X]

/-- Multiplying a differentiable cotranslation `Z` by `exp(-λ t) • 1` yields a differentiable
cotranslation in SOT. -/
theorem isDiffCotranslation_mul_expShiftUnit {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (lam : 𝕜) :
    IsDiffCotranslation (fun r t ↦ Z r t * expShiftUnit lam t) where
  left := isCotranslation_mul_expShiftUnit hZ.1 lam
  right.left := by
    rw [isSOTContinuous_iff_forall_continuous]
    intro x
    have hc := (isSOTContinuous_iff_forall_continuous.mp hZ.2.1) x
    have hsc : Continuous (fun p : 𝕜 × 𝕜 ↦ expShiftScalar lam p.2) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_expShiftScalar lam t).continuousAt).comp
        continuous_snd
    have hfn : (fun p : 𝕜 × 𝕜 ↦ (Z p.1 p.2 * expShiftUnit lam p.2).val x) =
        fun p ↦ expShiftScalar lam p.2 • (Z p.1 p.2).val x := by
      ext ⟨r, t⟩
      simp [Units.val_mul, expShiftUnit_val, smul_apply]
    change Continuous (fun p : 𝕜 × 𝕜 ↦ (Z p.1 p.2 * expShiftUnit lam p.2).val x)
    rw [hfn]
    exact hsc.smul hc
  right.right r :=
    ((hZ.2.2 r).hasStrongDerivAt.mul
      (HasDerivAt.hasStrongDerivAt (hasDerivAt_expShiftUnit (X := X) lam 0))).strongDifferentiableAt

/-- Multiplying a differentiable cotranslation `Z` by `exp(-λ t) • 1` shifts its infinitesimal
generator from `A(u)` to `A(u) - λ • 1`. -/
theorem infinitesimalGenerator_mul_expShiftUnit {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsDiffCotranslation Z) (lam u : 𝕜) :
    infinitesimalGenerator (fun r t ↦ Z r t * expShiftUnit lam t) u =
      infinitesimalGenerator Z u - lam • (1 : X →L[𝕜] X) := by
  have hprod := (hZ.2.2 u).hasStrongDerivAt.mul
    (HasDerivAt.hasStrongDerivAt (hasDerivAt_expShiftUnit (X := X) lam 0))
  have hderiv : strongDeriv (fun s ↦ (Z u s * expShiftUnit lam s).val) 0 =
      strongPartialDeriv₂ (fun r s ↦ (Z r s).val) u 0 * (expShiftUnit (X := X) lam 0).val +
        (Z u 0).val * ((expShiftScalar lam 0 * (-lam)) • (1 : X →L[𝕜] X)) :=
    hprod.strongDeriv_eq
  have hz0 : (Z u 0).val = 1 :=
    congrArg Units.val
      (cotranslation_one_right (G := Multiplicative 𝕜) hZ.1 (Multiplicative.ofAdd u))
  rw [infinitesimalGenerator, strongPartialDeriv₂_def, hderiv, expShiftUnit_val,
    expShiftScalar_zero, one_smul, mul_one, hz0, one_mul, one_mul, neg_smul, ← sub_eq_add_neg]
  rfl

/-- The autonomous exponential family `Z(r, t) = exp(-λ t) • 1` is a differentiable cotranslation
on any Banach space `X` with infinitesimal generator `-λ • 1`. -/
theorem isDiffCotranslation_expShiftUnit (lam : 𝕜) :
    IsDiffCotranslation (fun _ t ↦ expShiftUnit (X := X) lam t) := by
  have h1 : IsDiffCotranslation (fun _ _ : 𝕜 ↦ (1 : (X →L[𝕜] X)ˣ)) :=
    IsDiffCotranslation.of_norm (fun _ _ _ ↦ by simp) continuous_const
      (fun _ ↦ differentiableAt_const _)
  have h := isDiffCotranslation_mul_expShiftUnit h1 lam
  refine ⟨fun r t s ↦ ?_, ?_, fun r ↦ ?_⟩
  · simpa only [one_mul] using h.1 r t s
  · simpa only [one_mul] using h.2.1
  · simpa only [one_mul] using h.2.2 r

theorem infinitesimalGenerator_expShiftUnit (lam u : 𝕜) :
    infinitesimalGenerator (fun _ t ↦ expShiftUnit (X := X) lam t) u =
      - (lam • (1 : X →L[𝕜] X)) := by
  have h1 : IsDiffCotranslation (fun _ _ : 𝕜 ↦ (1 : (X →L[𝕜] X)ˣ)) :=
    IsDiffCotranslation.of_norm (fun _ _ _ ↦ by simp) continuous_const
      (fun _ ↦ differentiableAt_const _)
  have h := infinitesimalGenerator_mul_expShiftUnit h1 lam u
  have hgen0 : infinitesimalGenerator (fun _ _ : 𝕜 ↦ (1 : (X →L[𝕜] X)ˣ)) u = 0 := by
    change strongDeriv (fun _ : 𝕜 ↦ (1 : X →L[𝕜] X)) 0 = 0
    exact (HasDerivAt.hasStrongDerivAt
      (hasDerivAt_const (0 : 𝕜) (1 : X →L[𝕜] X))).strongDeriv_eq
  simpa only [one_mul, hgen0, zero_sub] using h

end BanachShift

end ExponentialShift

/-! ### 5. Infinite-dimensional `ℓ²(ℕ, ℝ)` SOT-not-norm witness (Section 4) -/

section LpTwoWitness

theorem memℓp_diagMul {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun n ↦ a n * x n) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hsum : Summable (fun n : ℕ ↦ C ^ 2 * ‖x n‖ ^ (2 : ℝ≥0∞).toReal) :=
    ((lp.memℓp x).summable hp).mul_left (C ^ 2)
  refine hsum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htwo, Real.norm_eq_abs, Real.rpow_two, Real.rpow_two, abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by simpa [abs_of_nonneg hC] using ha n)) (sq_nonneg _)

/-- Bounded diagonal multiplication operator on `ℓ²(ℕ, ℝ)` for a bounded sequence `|a n| ≤ C`. -/
noncomputable def diagMulCLM (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ a n * x n, memℓp_diagMul hC ha x⟩
      map_add' := fun x y ↦ by
        ext n
        change a n * (x n + y n) = a n * x n + a n * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change a n * (c * x n) = c * (a n * x n)
        ring }
    C
    fun x ↦ by
      have hmono : ‖(⟨fun n ↦ a n * x n, memℓp_diagMul hC ha x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤
          ‖C • x‖ := by
        refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (ha n) (abs_nonneg _)
      exact hmono.trans ((lp.norm_const_smul_le (by norm_num : (2 : ℝ≥0∞) ≠ 0) C x).trans
        (by rw [Real.norm_eq_abs, abs_of_nonneg hC]))

@[simp]
theorem diagMulCLM_apply_apply (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    diagMulCLM a C hC ha x n = a n * x n :=
  rfl

theorem diagMulCLM_single (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C)
    (n : ℕ) (c : ℝ) :
    diagMulCLM a C hC ha (lp.single 2 n c) = (a n * c) • lp.single 2 n 1 := by
  ext m
  simp only [diagMulCLM_apply_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [Pi.single_eq_of_ne hmn]

theorem diagMulCLM_norm_le (a : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, |a n| ≤ C) :
    ‖diagMulCLM a C hC ha‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Uniformly norm-bounded diagonal operators converge strongly whenever each diagonal entry
converges pointwise. -/
theorem diagMulCLM_tendsto_sot {α : Type*} {F : Filter α} {a : α → ℕ → ℝ} {b : ℕ → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (ha : ∀ t n, |a t n| ≤ C) (hb : ∀ n, |b n| ≤ C)
    (hlim : ∀ n, Tendsto (fun t ↦ a t n) F (𝓝 (b n))) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun t ↦ diagMulCLM (a t) C hC (ha t) x) F
      (𝓝 (diagMulCLM b C hC hb x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hhas : HasSum (fun n : ℕ ↦ lp.single 2 n (x n)) x :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, lp.single 2 n (x n))
      atTop (𝓝 x) :=
    hhas.tendsto_sum_nat
  have hεtail : 0 < ε / (4 * (C + 1)) := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_lim (ε / (4 * (C + 1))) hεtail
  let pN : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ n ∈ Finset.range N, lp.single 2 n (x n)
  let tail : lp (fun _ : ℕ ↦ ℝ) 2 := x - pN
  have htail : ‖tail‖ < ε / (4 * (C + 1)) := by
    simpa [tail, pN, dist_eq_norm, norm_sub_rev] using hN N le_rfl
  have hpN_lim : Tendsto (fun t ↦ diagMulCLM (a t) C hC (ha t) pN) F
      (𝓝 (diagMulCLM b C hC hb pN)) := by
    have hfin : ∀ (t_a : ℕ → ℝ) (ht : ∀ n, |t_a n| ≤ C),
        diagMulCLM t_a C hC ht pN =
          ∑ n ∈ Finset.range N, (t_a n * x n) • (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℝ) 2) := by
      intro t_a ht
      simp only [pN, map_sum, diagMulCLM_single]
    have hsum_t : Tendsto
        (fun t ↦
          ∑ n ∈ Finset.range N, (a t n * x n) • (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℝ) 2)) F
        (𝓝 (∑ n ∈ Finset.range N,
          (b n * x n) • (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℝ) 2))) :=
      tendsto_finsetSum (Finset.range N) fun n _ ↦
        ((hlim n).mul_const (x n)).smul_const (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℝ) 2)
    simpa only [hfin] using hsum_t
  filter_upwards [hpN_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with t ht
  rw [dist_eq_norm] at ht ⊢
  have hx_eq : x = pN + tail := by simp [tail]
  have hsplit : diagMulCLM (a t) C hC (ha t) x - diagMulCLM b C hC hb x =
      (diagMulCLM (a t) C hC (ha t) pN - diagMulCLM b C hC hb pN) +
        (diagMulCLM (a t) C hC (ha t) tail - diagMulCLM b C hC hb tail) := by
    nth_rw 1 2 [hx_eq]
    simp only [map_add]
    abel
  have htail_bound :
      ‖diagMulCLM (a t) C hC (ha t) tail - diagMulCLM b C hC hb tail‖ ≤
        2 * C * ‖tail‖ := by
    calc
      ‖diagMulCLM (a t) C hC (ha t) tail - diagMulCLM b C hC hb tail‖
          ≤ ‖diagMulCLM (a t) C hC (ha t) tail‖ + ‖diagMulCLM b C hC hb tail‖ :=
            norm_sub_le _ _
      _ ≤ ‖diagMulCLM (a t) C hC (ha t)‖ * ‖tail‖ + ‖diagMulCLM b C hC hb‖ * ‖tail‖ := by
            gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖tail‖ + C * ‖tail‖ := by
            gcongr
            · exact diagMulCLM_norm_le _ _ _ _
            · exact diagMulCLM_norm_le _ _ _ _
      _ = 2 * C * ‖tail‖ := by ring
  have htail_half : 2 * C * ‖tail‖ ≤ ε / 2 := by
    have hmul : 2 * C * ‖tail‖ ≤ 2 * C * (ε / (4 * (C + 1))) :=
      mul_le_mul_of_nonneg_left htail.le (by positivity)
    have hhalf : 2 * C * (ε / (4 * (C + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hmul.trans hhalf
  calc
    ‖diagMulCLM (a t) C hC (ha t) x - diagMulCLM b C hC hb x‖
        ≤ ‖diagMulCLM (a t) C hC (ha t) pN - diagMulCLM b C hC hb pN‖ +
            ‖diagMulCLM (a t) C hC (ha t) tail - diagMulCLM b C hC hb tail‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le ht (htail_bound.trans htail_half)
    _ = ε := add_halves ε

/-- Scalar entries `exp((sin((n+1)(r+t)) - sin((n+1)r))/(n+1))` for the infinite-dimensional
`ℓ²(ℕ, ℝ)` SOT-not-norm witness. -/
noncomputable def lpTwoOscillatingScalar (n : ℕ) (r t : ℝ) : ℝ :=
  Real.exp ((Real.sin ((n + 1 : ℝ) * (r + t)) - Real.sin ((n + 1 : ℝ) * r)) / ((n : ℝ) + 1))

theorem lpTwoOscillatingScalar_abs_le (n : ℕ) (r t : ℝ) :
    |lpTwoOscillatingScalar n r t| ≤ Real.exp 2 := by
  rw [lpTwoOscillatingScalar, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hnum : Real.sin ((n + 1 : ℝ) * (r + t)) - Real.sin ((n + 1 : ℝ) * r) ≤ 2 := by
    linarith [Real.sin_le_one ((n + 1 : ℝ) * (r + t)), Real.neg_one_le_sin ((n + 1 : ℝ) * r)]
  have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (div_le_self (by norm_num : (0 : ℝ) ≤ 2) hden).trans'
    (div_le_div_of_nonneg_right hnum (by positivity))

theorem lpTwoOscillatingScalar_add (n : ℕ) (r t s : ℝ) :
    lpTwoOscillatingScalar n r (s + t) =
      lpTwoOscillatingScalar n (t + r) s * lpTwoOscillatingScalar n r t := by
  simp only [lpTwoOscillatingScalar, ← Real.exp_add]
  congr 1
  have h1 : (n + 1 : ℝ) * (r + (s + t)) = (n + 1 : ℝ) * (t + r + s) := by ring
  have h2 : (n + 1 : ℝ) * (t + r) = (n + 1 : ℝ) * (r + t) := by ring
  rw [h1, h2]
  ring

theorem lpTwoOscillatingScalar_zero (n : ℕ) (r : ℝ) :
    lpTwoOscillatingScalar n r 0 = 1 := by
  simp [lpTwoOscillatingScalar]

theorem lpTwoOscillatingScalar_neg (n : ℕ) (r t : ℝ) :
    lpTwoOscillatingScalar n r t * lpTwoOscillatingScalar n (t + r) (-t) = 1 := by
  rw [mul_comm, ← lpTwoOscillatingScalar_add, neg_add_cancel, lpTwoOscillatingScalar_zero]

/-- Invertible operator family on `ℓ²(ℕ, ℝ)` defining a strongly differentiable cotranslation that
fails operator-norm differentiability at `t = 0`. -/
noncomputable def lpTwoOscillatingCotranslation (r t : ℝ) :
    (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)ˣ where
  val := diagMulCLM (fun n ↦ lpTwoOscillatingScalar n r t) (Real.exp 2) (Real.exp_pos 2).le
    (fun n ↦ lpTwoOscillatingScalar_abs_le n r t)
  inv := diagMulCLM (fun n ↦ lpTwoOscillatingScalar n (t + r) (-t)) (Real.exp 2)
    (Real.exp_pos 2).le (fun n ↦ lpTwoOscillatingScalar_abs_le n (t + r) (-t))
  val_inv := by
    ext x n
    simp only [mul_apply_eq_comp, one_apply_eq_self, diagMulCLM_apply_apply]
    have hmul := lpTwoOscillatingScalar_neg n r t
    linear_combination (x n) * hmul
  inv_val := by
    ext x n
    simp only [mul_apply_eq_comp, one_apply_eq_self, diagMulCLM_apply_apply]
    have hmul := lpTwoOscillatingScalar_neg n r t
    linear_combination (x n) * hmul

theorem isCotranslation_lpTwoOscillating :
    IsCotranslation (G := Multiplicative ℝ) lpTwoOscillatingCotranslation := by
  intro r t s
  apply Units.ext
  ext x n
  simp only [Units.val_mul, mul_apply_eq_comp, lpTwoOscillatingCotranslation,
    diagMulCLM_apply_apply]
  change lpTwoOscillatingScalar n r.toAdd (s.toAdd + t.toAdd) * x n =
    lpTwoOscillatingScalar n (t.toAdd + r.toAdd) s.toAdd *
      (lpTwoOscillatingScalar n r.toAdd t.toAdd * x n)
  rw [lpTwoOscillatingScalar_add, mul_assoc]

theorem isSOTContinuous_lpTwoOscillating :
    IsSOTContinuous (Function.uncurry fun r t ↦ (lpTwoOscillatingCotranslation r t).val) := by
  rw [isSOTContinuous_iff_forall_continuous]
  intro x
  rw [continuous_iff_continuousAt]
  intro p
  refine diagMulCLM_tendsto_sot (F := 𝓝 p) (Real.exp_pos 2).le
    (fun q n ↦ lpTwoOscillatingScalar_abs_le n q.1 q.2)
    (fun n ↦ lpTwoOscillatingScalar_abs_le n p.1 p.2) (fun n ↦ ?_) x
  have hcont : Continuous (fun q : ℝ × ℝ ↦ lpTwoOscillatingScalar n q.1 q.2) := by
    refine Real.continuous_exp.comp (Continuous.div_const ?_ _)
    refine (Real.continuous_sin.comp (continuous_const.mul
      (continuous_fst.add continuous_snd))).sub
      (Real.continuous_sin.comp (continuous_const.mul continuous_fst))
  exact hcont.continuousAt

private theorem lpTwoOscillating_sin_diff_le (n : ℕ) (r h : ℝ) :
    |((Real.sin ((n + 1 : ℝ) * (r + h)) - Real.sin ((n + 1 : ℝ) * r)) / ((n : ℝ) + 1))| ≤
      |h| := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hlip := Real.lipschitzWith_sin.dist_le_mul ((n + 1 : ℝ) * (r + h)) ((n + 1 : ℝ) * r)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  calc
    |Real.sin ((n + 1 : ℝ) * (r + h)) - Real.sin ((n + 1 : ℝ) * r)|
        ≤ |(n + 1 : ℝ) * (r + h) - (n + 1 : ℝ) * r| := hlip
    _ = |((n : ℝ) + 1) * h| := by ring_nf
    _ = |h| * ((n : ℝ) + 1) := by rw [abs_mul, abs_of_pos hpos, mul_comm]

theorem hasStrongDerivAt_lpTwoOscillating_snd_zero (r : ℝ) :
    HasStrongDerivAt (fun t ↦ (lpTwoOscillatingCotranslation r t).val)
      (diagMulCLM (fun n ↦ Real.cos ((n + 1 : ℝ) * r)) (Real.exp 1) (Real.exp_pos 1).le
        fun _ ↦ (Real.abs_cos_le_one _).trans (Real.one_le_exp zero_le_one)) 0 := by
  rw [hasStrongDerivAt_iff_tendsto_sot, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro x
  let q : ℝ → ℕ → ℝ := fun h n ↦
    if |h| ≤ 1 ∧ h ≠ 0 then (lpTwoOscillatingScalar n r h - 1) / h else Real.cos ((n + 1 : ℝ) * r)
  have h2_le_exp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq_bd : ∀ (h : ℝ) (n : ℕ), |q h n| ≤ Real.exp 1 := by
    intro h n
    dsimp only [q]
    split_ifs with hh
    · have hu_le : |((Real.sin ((n + 1 : ℝ) * (r + h)) -
          Real.sin ((n + 1 : ℝ) * r)) / ((n : ℝ) + 1))| ≤ 1 :=
        (lpTwoOscillating_sin_diff_le n r h).trans hh.1
      have hexp := Real.abs_exp_sub_one_le hu_le
      rw [abs_div]
      refine (div_le_div_of_nonneg_right (hexp.trans
        (mul_le_mul_of_nonneg_left (lpTwoOscillating_sin_diff_le n r h) (by norm_num)))
        (abs_nonneg h)).trans ?_
      rw [mul_div_assoc, div_self (abs_ne_zero.mpr hh.2), mul_one]
      exact h2_le_exp1
    · exact (Real.abs_cos_le_one _).trans (Real.one_le_exp zero_le_one)
  have hlim : Tendsto (fun h : ℝ ↦ diagMulCLM (q h) (Real.exp 1) (Real.exp_pos 1).le (hq_bd h) x)
      (𝓝[≠] 0)
      (𝓝 (diagMulCLM (fun n ↦ Real.cos ((n + 1 : ℝ) * r)) (Real.exp 1) (Real.exp_pos 1).le
        (fun _ ↦ (Real.abs_cos_le_one _).trans (Real.one_le_exp zero_le_one)) x)) := by
    refine diagMulCLM_tendsto_sot (F := 𝓝[≠] 0) (Real.exp_pos 1).le hq_bd _ (fun n ↦ ?_) x
    have hf : HasDerivAt (fun t ↦ lpTwoOscillatingScalar n r t)
        (Real.cos ((n + 1 : ℝ) * r)) 0 := by
      have harg : HasDerivAt
          (fun t ↦ (Real.sin ((n + 1 : ℝ) * (r + t)) -
            Real.sin ((n + 1 : ℝ) * r)) / ((n : ℝ) + 1))
          (Real.cos ((n + 1 : ℝ) * r)) 0 := by
        have hlin : HasDerivAt (fun t ↦ (n + 1 : ℝ) * (r + t)) ((n : ℝ) + 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add r).const_mul ((n : ℝ) + 1)
        have hs := (Real.hasDerivAt_sin ((n + 1 : ℝ) * (r + 0))).comp 0 hlin
        have hsub := hs.sub_const (Real.sin ((n + 1 : ℝ) * r))
        have hdiv := hsub.div_const ((n : ℝ) + 1)
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        simpa [add_zero, mul_div_cancel_right₀ _ hne] using hdiv
      simpa [lpTwoOscillatingScalar, add_zero] using harg.exp
    have hsl : Tendsto (fun h : ℝ ↦ (lpTwoOscillatingScalar n r h - 1) / h)
        (𝓝[≠] 0) (𝓝 (Real.cos ((n + 1 : ℝ) * r))) := by
      simpa [lpTwoOscillatingScalar_zero, inv_mul_eq_div] using
        hasDerivAt_iff_tendsto_slope_zero.mp hf
    have hball : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)]
        with h hh
      simpa [Metric.mem_closedBall, Real.dist_eq] using hh
    refine hsl.congr' ?_
    filter_upwards [hball, self_mem_nhdsWithin] with h hh hne
    dsimp only [q]
    split_ifs with hc
    · rfl
    · exact absurd ⟨hh, hne⟩ hc
  have hball : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| ≤ 1 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one)]
      with h hh
    simpa [Metric.mem_closedBall, Real.dist_eq] using hh
  refine hlim.congr' ?_
  filter_upwards [hball, self_mem_nhdsWithin] with h hh hne
  ext m
  dsimp only [toSOTCLM_apply, q]
  split_ifs with hc
  · simp only [smul_apply, sub_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, lpTwoOscillatingCotranslation, diagMulCLM_apply_apply, zero_add,
      lpTwoOscillatingScalar_zero]
    ring
  · exact absurd ⟨hh, hne⟩ hc

theorem isDiffCotranslation_lpTwoOscillating :
    IsDiffCotranslation lpTwoOscillatingCotranslation where
  left := isCotranslation_lpTwoOscillating
  right.left := isSOTContinuous_lpTwoOscillating
  right.right r := (hasStrongDerivAt_lpTwoOscillating_snd_zero r).strongDifferentiableAt

theorem infinitesimalGenerator_lpTwoOscillating (u : ℝ) :
    infinitesimalGenerator lpTwoOscillatingCotranslation u =
      diagMulCLM (fun n ↦ Real.cos ((n + 1 : ℝ) * u)) (Real.exp 1) (Real.exp_pos 1).le
        fun _ ↦ (Real.abs_cos_le_one _).trans (Real.one_le_exp zero_le_one) :=
  (hasStrongDerivAt_lpTwoOscillating_snd_zero u).strongDeriv_eq

/-- Even though `lpTwoOscillatingCotranslation` is strongly differentiable everywhere on `ℓ²(ℕ, ℝ)`,
`t ↦ (lpTwoOscillatingCotranslation 0 t).val` is not differentiable at `t = 0` in the uniform
operator norm. -/
theorem not_differentiableAt_lpTwoOscillating_norm :
    ¬ DifferentiableAt ℝ (fun t ↦ (lpTwoOscillatingCotranslation 0 t).val) 0 := by
  intro hdiff
  have hstrong := HasDerivAt.hasStrongDerivAt hdiff.hasDerivAt
  have hderiv_eq : deriv (fun t ↦ (lpTwoOscillatingCotranslation 0 t).val) 0 =
      (1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [← hstrong.strongDeriv_eq]
    change infinitesimalGenerator lpTwoOscillatingCotranslation 0 = 1
    rw [infinitesimalGenerator_lpTwoOscillating]
    ext x n
    simp
  have hlim : Tendsto
      (fun h : ℝ ↦ h⁻¹ • ((lpTwoOscillatingCotranslation 0 h).val -
        (lpTwoOscillatingCotranslation 0 0).val))
      (𝓝[≠] 0) (𝓝 (1 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
    rw [hderiv_eq] at hs
    simpa [zero_add] using hs
  let hseq : ℕ → ℝ := fun n ↦ Real.pi / ((n : ℝ) + 1)
  have hseq_ne : ∀ n : ℕ, hseq n ≠ 0 := fun n ↦ div_ne_zero Real.pi_ne_zero (by positivity)
  have hseq_lim : Tendsto hseq atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_ne⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [hseq, div_eq_mul_inv] using (tendsto_const_nhds (x := Real.pi)).mul hinv
  have hnorm_lim : Tendsto
      (fun n : ℕ ↦
        ‖(hseq n)⁻¹ • ((lpTwoOscillatingCotranslation 0 (hseq n)).val -
          (lpTwoOscillatingCotranslation 0 0).val) - 1‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa [sub_self, norm_zero] using (hlim.comp hseq_lim).sub_const 1 |>.norm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) (1 / 2) (by norm_num)
  have hN_lt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN_lt
  let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 N 1
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  have hsin_eq : Real.sin ((N + 1 : ℝ) * hseq N) = 0 := by
    have harg : (N + 1 : ℝ) * hseq N = Real.pi := by
      dsimp only [hseq]
      have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [harg, Real.sin_pi]
  have hsc : lpTwoOscillatingScalar N 0 (hseq N) = 1 := by
    simp [lpTwoOscillatingScalar, hsin_eq]
  have heval_e :
      ((hseq N)⁻¹ • ((lpTwoOscillatingCotranslation 0 (hseq N)).val -
        (lpTwoOscillatingCotranslation 0 0).val) - 1) e = -e := by
    ext m
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_neg,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, lpTwoOscillatingCotranslation,
      diagMulCLM_apply_apply, e, lp.single_apply]
    by_cases hmN : m = N
    · subst hmN
      rw [hsc, lpTwoOscillatingScalar_zero]
      ring
    · simp [Pi.single_eq_of_ne hmN]
  have h1_le : (1 : ℝ) ≤
      ‖(hseq N)⁻¹ • ((lpTwoOscillatingCotranslation 0 (hseq N)).val -
        (lpTwoOscillatingCotranslation 0 0).val) - 1‖ := by
    have hop := ContinuousLinearMap.le_opNorm
      ((hseq N)⁻¹ • ((lpTwoOscillatingCotranslation 0 (hseq N)).val -
        (lpTwoOscillatingCotranslation 0 0).val) - 1) e
    rw [he_norm, mul_one, heval_e, norm_neg, he_norm] at hop
    exact hop
  linarith

end LpTwoWitness

end Papers.arxiv_2406_16887
