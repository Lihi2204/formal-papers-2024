module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav Karamched, Jack Schmidt, David
   Murrugarra, "Observability of complex systems via conserved quantities", arXiv:2408.00143v2,
   https://arxiv.org/abs/2408.00143v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2408_00143.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Main Theorem: Conserved-Quantity Reduction of Observability

This module formalizes Section 2 (`\label{sec:results}`, Theorem `\label{main_thm}`) of
Bhargav Karamched, Jack Schmidt, and David Murrugarra, *"Observability of complex systems via
conserved quantities"* (`arXiv:2408.00143`):

1. **Conserved-quantity level-set observability via the Implicit Function Theorem
   (`implicitStateMap`, `reducedObservable`, `main_thm_level_set`, `main_thm_implicit_fun`)**:
   On a partitioned Banach state space `E₁ × E₂` (representing non-sufficient variables `r : E₁`
   and sufficient variables `s : E₂`), if `G : E₁ × E₂ → F` is a conserved quantity of `f`,
   `G` is strictly differentiable at `x₀ = (r₀, s₀)` with derivative `G'`, and the partial
   derivative `∂G/∂s = G' ∘L .inr ℝ E₁ E₂` is invertible, then the implicit state map
   `ψ : E₁ → E₂` solves `G (r, s) = G x₀ ↔ ψ r = s` near `x₀` with strict derivative
   `-(G' ∘L .inr ℝ E₁ E₂).inverse ∘L (G' ∘L .inl ℝ E₁ E₂)`. Consequently, observability of
   the sufficient output `g(s)` on a forward-invariant neighborhood intersected with the level set
   `G ⁻¹' {G x₀}` implies observability of the reduced output `ĝ(r) = g(ψ(r))` on the same
   level-set neighborhood.
2. **Differential embedding chain rule and full column rank (`reducedDiffEmbedding`,
   `main_thm_embedding_chain_rule`, `main_thm_embedding_fderiv_injective`,
   `main_thm_embedding_finrank`, `main_thm_embedding_locally_injective`)**:
   For a differential embedding `Φ : E₂ → Z` strictly differentiable at `s₀ = ψ r₀`, the
   composition `Φ̂ = Φ ∘ ψ : E₁ → Z` has strict derivative
   `Φ' ∘L (-(G' ∘L .inr ℝ E₁ E₂).inverse ∘L (G' ∘L .inl ℝ E₁ E₂))`, which is injective (and has
   full rank `Module.finrank ℝ E₁` in finite dimensions) whenever `Φ'` and `∂G/∂r` are injective,
   implying local injectivity of `Φ ∘ ψ` near `r₀`.
3. **Finite-dimensional Euclidean specialization and non-degenerate witness
   (`partialJacobianS`, `main_thm_euclidean`, `witness_main_thm_level_set`)**:
   Specialization to `(Fin r → ℝ) × (Fin m → ℝ)` via nonzero determinant of the `m × m` Jacobian
   matrix `∂G/∂s`, together with an explicit non-degenerate nonlinear 2D system
   `dr/dt = r * s`, `ds/dt = -r * s` with conserved quantity `G(r, s) = r + s` and sufficient
   observable `g(s) = s`.

## Main declarations

- `implicitStateMap`, `reducedObservable`, `implicitStateMap_eventually_eq_iff`,
  `implicitStateMap_apply_fst`, `implicitStateMap_apply_eq_iff`,
  `hasStrictFDerivAt_implicitStateMap`, `fderiv_implicitStateMap`.
- `main_thm_level_set`, `main_thm_implicit_fun`, `main_thm_local_level_set`.
- `reducedDiffEmbedding`, `main_thm_embedding_chain_rule`,
  `main_thm_embedding_chain_rule_of_snd`, `fderiv_reducedDiffEmbedding`,
  `main_thm_embedding_fderiv_injective`, `main_thm_embedding_finrank`,
  `main_thm_embedding_locally_injective`.
- `partialJacobianS`, `partialJacobianR`, `isInvertible_inr_of_isUnit_det_partialJacobianS`,
  `main_thm_euclidean`.
- `witnessField`, `witnessConserved`, `witnessObs`, `witnessSol`, `witness_nondegenerate_point`,
  `witness_main_thm_level_set`.

## Source correspondence

Compiled source `revision.tex` (`arXiv:2408.00143`):
- Section 2, Eq. (8)–(12) and Theorem `\label{main_thm}`: `implicitStateMap`,
  `reducedObservable`, `hasStrictFDerivAt_implicitStateMap`, `main_thm_level_set`,
  `main_thm_implicit_fun`, `main_thm_euclidean`.
- Section 2, proof of Theorem `\label{main_thm}` (lines 247–272): `reducedDiffEmbedding`,
  `main_thm_embedding_chain_rule`, `main_thm_embedding_fderiv_injective`,
  `main_thm_embedding_finrank`, `main_thm_embedding_locally_injective`.

## Formalization notes

See `README.md#formalization-notes` (§1): Theorem 4 requires restricting
initial states to a fixed level set `G(r, s) = c` (with `∂G/∂s` square invertible) rather than a
full neighborhood in `ℝⁿ`, the chain-rule product order in line 268 is `DΦ(s₀) ∘L Dψ(r₀)`, and
injectivity of `Φ ∘ ψ` requires `∂Φ/∂s` and `∂G/∂r` to be injective.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2408_00143

/-! ### Conserved-quantity level-set observability via the Implicit Function Theorem -/

section ImplicitLevelSet

variable {E₁ E₂ F Y : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The implicit state map `ψ : E₁ → E₂` expressing the sufficient variables `s : E₂` locally
as a function of the remaining variables `r : E₁` along the level set `G(r, s) = G(x₀)`,
constructed via `HasStrictFDerivAt.implicitFunctionOfProdDomain`. -/
noncomputable def implicitStateMap {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) : E₁ → E₂ :=
  hG.implicitFunctionOfProdDomain hGs

/-- The reduced observation map `ĝ = g ∘ ψ : E₁ → Y` obtained by composing a sufficient-variable
observable `g : E₂ → Y` with the implicit state map `ψ : E₁ → E₂`. -/
noncomputable def reducedObservable (g : E₂ → Y) {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {x₀ : E₁ × E₂} (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) : E₁ → Y :=
  g ∘ implicitStateMap hG hGs

@[simp]
theorem reducedObservable_apply (g : E₂ → Y) {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {x₀ : E₁ × E₂} (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) (r : E₁) :
    reducedObservable g hG hGs r = g (implicitStateMap hG hGs r) :=
  rfl

/-- Eventually in a neighborhood of `x₀`, membership in the level set `G v = G x₀` is equivalent
to `implicitStateMap hG hGs v.1 = v.2`. -/
theorem implicitStateMap_eventually_eq_iff {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {x₀ : E₁ × E₂} (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    ∀ᶠ v in 𝓝 x₀, G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2 :=
  hG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hGs

/-- At the base point `x₀ = (r₀, s₀)`, the implicit state map satisfies `ψ r₀ = s₀`. -/
@[simp]
theorem implicitStateMap_apply_fst {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    implicitStateMap hG hGs x₀.1 = x₀.2 :=
  ((implicitStateMap_eventually_eq_iff hG hGs).self_of_nhds).mp rfl

/-- On any subset `Ω₀` where the implicit function equivalence holds, `G v = G x₀` holds if and
only if `implicitStateMap hG hGs v.1 = v.2`. -/
theorem implicitStateMap_apply_eq_iff {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    {Ω₀ : Set (E₁ × E₂)}
    (hΩ₀ : ∀ v ∈ Ω₀, G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2)
    {v : E₁ × E₂} (hv : v ∈ Ω₀) :
    G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2 :=
  hΩ₀ v hv

/-- Strict Fréchet derivative of the implicit state map `ψ : E₁ → E₂` at `x₀.1`:
`Dψ(r₀) = -(∂G/∂s)⁻¹ ∘L (∂G/∂r)`. -/
theorem hasStrictFDerivAt_implicitStateMap {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {x₀ : E₁ × E₂} (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    HasStrictFDerivAt (implicitStateMap hG hGs)
      (-(G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse ∘L
        (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂)) x₀.1 :=
  hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hGs

/-- Fréchet derivative formula `fderiv ℝ ψ x₀.1 = -(∂G/∂s)⁻¹ ∘L (∂G/∂r)`. -/
theorem fderiv_implicitStateMap {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    fderiv ℝ (implicitStateMap hG hGs) x₀.1 =
      -(G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse ∘L
        (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂) :=
  (hasStrictFDerivAt_implicitStateMap hG hGs).hasFDerivAt.fderiv

/-- **Conserved-Quantity Level-Set Observability (`main_thm_level_set`)**:
Let `G : E₁ × E₂ → F` be a conserved quantity of `f : E₁ × E₂ → E₁ × E₂`, strictly differentiable
at `x₀` with invertible partial derivative `∂G/∂s`. Let `Ω₀` be a subset of the implicit-function
equivalence neighborhood around `x₀` such that `Ω₀` is forward-invariant along `G ⁻¹' {G x₀}`.
If the system with sufficient-variable output `z ↦ g z.2` is observable on `Ω₀ ∩ G ⁻¹' {G x₀}`,
then the system with reduced output `z ↦ reducedObservable g hG hGs z.1` is also observable on
`Ω₀ ∩ G ⁻¹' {G x₀}`. -/
theorem main_thm_level_set {f : E₁ × E₂ → E₁ × E₂} {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {g : E₂ → Y} {sol : (E₁ × E₂) → ℝ → (E₁ × E₂)} {x₀ : E₁ × E₂} {Ω₀ : Set (E₁ × E₂)}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hcons : IsConservedQuantity f G)
    (hΩ₀_ift : ∀ v ∈ Ω₀, G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2)
    (hΩ₀_inv : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, ∀ t ≥ (0 : ℝ), sol z t ∈ Ω₀)
    (hinit : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, sol z 0 = z)
    (htraj : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, IsTrajectory f (sol z))
    (hobs : IsObservableOn sol (fun z : E₁ × E₂ ↦ g z.2) (Ω₀ ∩ G ⁻¹' {G x₀})) :
    IsObservableOn sol (fun z : E₁ × E₂ ↦ reducedObservable g hG hGs z.1)
      (Ω₀ ∩ G ⁻¹' {G x₀}) := by
  refine (isObservableOn_congr fun z hz t ht ↦ ?_).mp hobs
  have hGz_eq : G (sol z t) = G x₀ := by
    calc
      G (sol z t) = G (sol z 0) := hcons (sol z) (htraj z hz) t ht
      _ = G z := by rw [hinit z hz]
      _ = G x₀ := hz.2
  have hsol_mem : sol z t ∈ Ω₀ := hΩ₀_inv z hz t ht
  have hψ_eq : implicitStateMap hG hGs (sol z t).1 = (sol z t).2 :=
    (hΩ₀_ift (sol z t) hsol_mem).mp hGz_eq
  simp [reducedObservable_apply, hψ_eq]

/-- **Existential Conserved-Quantity Observability Theorem (`main_thm_implicit_fun`)**:
Under the hypotheses of `main_thm_level_set`, there exists a reduced observation map
`gHat : E₁ → Y` (namely `g ∘ ψ`) rendering the system observable on `Ω₀ ∩ G ⁻¹' {G x₀}`. -/
theorem main_thm_implicit_fun {f : E₁ × E₂ → E₁ × E₂} {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {g : E₂ → Y} {sol : (E₁ × E₂) → ℝ → (E₁ × E₂)} {x₀ : E₁ × E₂} {Ω₀ : Set (E₁ × E₂)}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hcons : IsConservedQuantity f G)
    (hΩ₀_ift : ∀ v ∈ Ω₀, G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2)
    (hΩ₀_inv : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, ∀ t ≥ (0 : ℝ), sol z t ∈ Ω₀)
    (hinit : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, sol z 0 = z)
    (htraj : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, IsTrajectory f (sol z))
    (hobs : IsObservableOn sol (fun z : E₁ × E₂ ↦ g z.2) (Ω₀ ∩ G ⁻¹' {G x₀})) :
    ∃ gHat : E₁ → Y,
      IsObservableOn sol (fun z : E₁ × E₂ ↦ gHat z.1) (Ω₀ ∩ G ⁻¹' {G x₀}) :=
  ⟨reducedObservable g hG hGs,
    main_thm_level_set hG hGs hcons hΩ₀_ift hΩ₀_inv hinit htraj hobs⟩

/-- Local neighborhood form of `main_thm_level_set`: given any open neighborhood `U` of `x₀` whose
intersection with the implicit-function equivalence interior is forward-invariant along
`G ⁻¹' {G x₀}`, there is an open neighborhood `Ω₀ ⊆ U` of `x₀` on which `Ω₀ ∩ G ⁻¹' {G x₀}` is
observable through `reducedObservable g hG hGs`. -/
theorem main_thm_local_level_set {f : E₁ × E₂ → E₁ × E₂} {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F}
    {g : E₂ → Y} {sol : (E₁ × E₂) → ℝ → (E₁ × E₂)} {x₀ : E₁ × E₂} {U : Set (E₁ × E₂)}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hcons : IsConservedQuantity f G)
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U)
    (hinv : ∀ z ∈ (U ∩ interior {v | G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2}) ∩
      G ⁻¹' {G x₀}, ∀ t ≥ (0 : ℝ),
      sol z t ∈ U ∩ interior {v | G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2})
    (hinit : ∀ z ∈ U ∩ G ⁻¹' {G x₀}, sol z 0 = z)
    (htraj : ∀ z ∈ U ∩ G ⁻¹' {G x₀}, IsTrajectory f (sol z))
    (hobs : IsObservableOn sol (fun z : E₁ × E₂ ↦ g z.2) (U ∩ G ⁻¹' {G x₀})) :
    ∃ Ω₀ : Set (E₁ × E₂), IsOpen Ω₀ ∧ x₀ ∈ Ω₀ ∧ Ω₀ ⊆ U ∧
      IsObservableOn sol (fun z : E₁ × E₂ ↦ reducedObservable g hG hGs z.1)
        (Ω₀ ∩ G ⁻¹' {G x₀}) := by
  let S := {v : E₁ × E₂ | G v = G x₀ ↔ implicitStateMap hG hGs v.1 = v.2}
  refine ⟨U ∩ interior S, hU_open.inter isOpen_interior,
    ⟨hx₀U, mem_interior_iff_mem_nhds.mpr (implicitStateMap_eventually_eq_iff hG hGs)⟩,
    inter_subset_left, ?_⟩
  refine main_thm_level_set hG hGs hcons (fun v hv ↦ interior_subset hv.2) hinv
    (fun z hz ↦ hinit z ⟨hz.1.1, hz.2⟩) (fun z hz ↦ htraj z ⟨hz.1.1, hz.2⟩) ?_
  exact hobs.mono (inter_subset_inter_left _ inter_subset_left)

end ImplicitLevelSet

/-! ### Differential embedding chain rule and full column rank -/

section DifferentialEmbeddingChainRule

variable {E₁ E₂ F : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The composed differential embedding `Φ̂ = Φ ∘ ψ : E₁ → Z` obtained by pulling back a
sufficient-variable differential embedding `Φ : E₂ → Z` along the implicit state map
`ψ : E₁ → E₂`. -/
noncomputable def reducedDiffEmbedding {Z : Type*} (Φ : E₂ → Z)
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) : E₁ → Z :=
  Φ ∘ implicitStateMap hG hGs

@[simp]
theorem reducedDiffEmbedding_apply {Z : Type*} (Φ : E₂ → Z)
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) (r : E₁) :
    reducedDiffEmbedding Φ hG hGs r = Φ (implicitStateMap hG hGs r) :=
  rfl

section DifferentialEmbeddingDeriv

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Chain-Rule Strict Derivative for the Reduced Differential Embedding**:
If `Φ : E₂ → Z` is strictly differentiable at `s₀ = ψ r₀` with derivative `Φ'`, then `Φ ∘ ψ` is
strictly differentiable at `r₀` with derivative `Φ' ∘L (-(∂G/∂s)⁻¹ ∘L (∂G/∂r))`. -/
theorem main_thm_embedding_chain_rule {Φ : E₂ → Z} {Φ' : E₂ →L[ℝ] Z}
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hΦ : HasStrictFDerivAt Φ Φ' (implicitStateMap hG hGs x₀.1)) :
    HasStrictFDerivAt (reducedDiffEmbedding Φ hG hGs)
      (Φ' ∘L (-(G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse ∘L
        (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂))) x₀.1 :=
  hΦ.comp x₀.1 (hasStrictFDerivAt_implicitStateMap hG hGs)

/-- Variant of `main_thm_embedding_chain_rule` taking differentiability of `Φ` directly at
`x₀.2`. -/
theorem main_thm_embedding_chain_rule_of_snd {Φ : E₂ → Z} {Φ' : E₂ →L[ℝ] Z}
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hΦ : HasStrictFDerivAt Φ Φ' x₀.2) :
    HasStrictFDerivAt (reducedDiffEmbedding Φ hG hGs)
      (Φ' ∘L (-(G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse ∘L
        (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂))) x₀.1 :=
  main_thm_embedding_chain_rule hG hGs
    (by simpa [implicitStateMap_apply_fst hG hGs] using hΦ)

/-- Explicit Fréchet derivative formula
`fderiv ℝ (Φ ∘ ψ) r₀ = Φ' ∘L (-(∂G/∂s)⁻¹ ∘L (∂G/∂r))`. -/
theorem fderiv_reducedDiffEmbedding {Φ : E₂ → Z} {Φ' : E₂ →L[ℝ] Z}
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hΦ : HasStrictFDerivAt Φ Φ' (implicitStateMap hG hGs x₀.1)) :
    fderiv ℝ (reducedDiffEmbedding Φ hG hGs) x₀.1 =
      Φ' ∘L (-(G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).inverse ∘L
        (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂)) :=
  (main_thm_embedding_chain_rule hG hGs hΦ).hasFDerivAt.fderiv

/-- **Injectivity of the Reduced Embedding Derivative**:
If `Φ'` is injective (full column rank of `∂Φ/∂s`) and `∂G/∂r = G' ∘L .inl ℝ E₁ E₂` is injective
(full column rank of `∂G/∂r`), then `fderiv ℝ (Φ ∘ ψ) r₀` is injective. -/
theorem main_thm_embedding_fderiv_injective {Φ : E₂ → Z} {Φ' : E₂ →L[ℝ] Z}
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hΦ : HasStrictFDerivAt Φ Φ' (implicitStateMap hG hGs x₀.1))
    (hΦ'_inj : Function.Injective Φ')
    (hGr_inj : Function.Injective (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂)) :
    Function.Injective (fderiv ℝ (reducedDiffEmbedding Φ hG hGs) x₀.1) := by
  rw [fderiv_reducedDiffEmbedding hG hGs hΦ]
  intro v₁ v₂ h
  simp only [ContinuousLinearMap.comp_apply, neg_apply] at h
  exact hGr_inj (hGs.inverse.injective (neg_injective (hΦ'_inj h)))

/-- **Full Rank of the Reduced Embedding Derivative**:
Injectivity of `Φ'` and `∂G/∂r` implies that the range of `fderiv ℝ (Φ ∘ ψ) r₀` has `ℝ`-rank equal
to `Module.finrank ℝ E₁`. -/
theorem main_thm_embedding_finrank {Φ : E₂ → Z} {Φ' : E₂ →L[ℝ] Z}
    {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hΦ : HasStrictFDerivAt Φ Φ' (implicitStateMap hG hGs x₀.1))
    (hΦ'_inj : Function.Injective Φ')
    (hGr_inj : Function.Injective (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂)) :
    Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (reducedDiffEmbedding Φ hG hGs) x₀.1).toLinearMap) =
      Module.finrank ℝ E₁ :=
  LinearMap.finrank_range_of_inj
    (main_thm_embedding_fderiv_injective hG hGs hΦ hΦ'_inj hGr_inj)

/-- **Local Injectivity of the Reduced Differential Embedding**:
When `E₁` is finite-dimensional and both `Φ'` and `∂G/∂r` are injective, the reduced
differential embedding `Φ ∘ ψ : E₁ → Z` is injective on a neighborhood of `x₀.1`. -/
theorem main_thm_embedding_locally_injective [FiniteDimensional ℝ E₁] {Φ : E₂ → Z}
    {Φ' : E₂ →L[ℝ] Z} {G : E₁ × E₂ → F} {G' : E₁ × E₂ →L[ℝ] F} {x₀ : E₁ × E₂}
    (hG : HasStrictFDerivAt G G' x₀)
    (hGs : (G' ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible)
    (hΦ : HasStrictFDerivAt Φ Φ' (implicitStateMap hG hGs x₀.1))
    (hΦ'_inj : Function.Injective Φ')
    (hGr_inj : Function.Injective (G' ∘L ContinuousLinearMap.inl ℝ E₁ E₂)) :
    ∃ U ∈ 𝓝 x₀.1, Set.InjOn (reducedDiffEmbedding Φ hG hGs) U := by
  let L := fderiv ℝ (reducedDiffEmbedding Φ hG hGs) x₀.1
  have hLinj : Function.Injective L :=
    main_thm_embedding_fderiv_injective hG hGs hΦ hΦ'_inj hGr_inj
  let e : E₁ ≃L[ℝ] LinearMap.range L.toLinearMap :=
    (LinearEquiv.ofInjective L.toLinearMap hLinj).toContinuousLinearEquiv
  let N : ℝ := ‖(e.symm : LinearMap.range L.toLinearMap →L[ℝ] E₁)‖
  have hN_nonneg : 0 ≤ N := norm_nonneg _
  let c : NNReal := ⟨1 / (2 * (N + 1)), by positivity⟩
  have hc_pos : (0 : NNReal) < c := by
    change (0 : ℝ) < 1 / (2 * (N + 1))
    positivity
  have hstrict : HasStrictFDerivAt (reducedDiffEmbedding Φ hG hGs) L x₀.1 := by
    dsimp only [L]
    rw [fderiv_reducedDiffEmbedding hG hGs hΦ]
    exact main_thm_embedding_chain_rule hG hGs hΦ
  obtain ⟨U, hU_nhds, happrox⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hc_pos)
  refine ⟨U, hU_nhds, fun x hx y hy hxy ↦ ?_⟩
  have hnorm_xy : ‖x - y‖ ≤ N * ‖L (x - y)‖ := by
    have he_inv : e.symm (e (x - y)) = x - y := e.symm_apply_apply (x - y)
    calc
      ‖x - y‖ = ‖e.symm (e (x - y))‖ := by rw [he_inv]
      _ ≤ N * ‖e (x - y)‖ := (e.symm : LinearMap.range L.toLinearMap →L[ℝ] E₁).le_opNorm _
      _ = N * ‖L (x - y)‖ := rfl
  have hdiff_bound : ‖L (x - y)‖ ≤ (c : ℝ) * ‖x - y‖ := by
    have h1 := happrox x hx y hy
    rw [hxy, sub_self, zero_sub, norm_neg] at h1
    exact h1
  have hNc_lt : N * (c : ℝ) < 1 := by
    change N * (1 / (2 * (N + 1))) < 1
    have hpos : (0 : ℝ) < 2 * (N + 1) := by positivity
    rw [mul_one_div, div_lt_one hpos]
    linarith
  have hle : (1 - N * (c : ℝ)) * ‖x - y‖ ≤ 0 := by
    have hmul : N * ‖L (x - y)‖ ≤ N * ((c : ℝ) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left hdiff_bound hN_nonneg
    nlinarith
  have hzero : ‖x - y‖ ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (sub_pos.mpr hNc_lt)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

end DifferentialEmbeddingDeriv

end DifferentialEmbeddingChainRule

/-! ### Finite-dimensional Euclidean specialization -/

section EuclideanSpecialization

/-- The `m × m` partial Jacobian matrix `∂G/∂s` associated with a Fréchet derivative
`G' : ((Fin r → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ)`. -/
noncomputable def partialJacobianS {r m : ℕ}
    (G' : ((Fin r → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix'
    ((G' ∘L ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin m → ℝ)).toLinearMap)

/-- The `ℓ × r` partial Jacobian matrix `∂G/∂r` associated with a Fréchet derivative
`G' : ((Fin r → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin ℓ → ℝ)`. -/
noncomputable def partialJacobianR {r m ℓ : ℕ}
    (G' : ((Fin r → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin ℓ → ℝ)) : Matrix (Fin ℓ) (Fin r) ℝ :=
  LinearMap.toMatrix'
    ((G' ∘L ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin m → ℝ)).toLinearMap)

/-- Nonzero determinant of the `m × m` partial Jacobian matrix `∂G/∂s` implies invertibility of
the partial Fréchet derivative `G' ∘L .inr ℝ (Fin r → ℝ) (Fin m → ℝ)`. -/
theorem isInvertible_inr_of_isUnit_det_partialJacobianS {r m : ℕ}
    (G' : ((Fin r → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ))
    (hdet : IsUnit (partialJacobianS G').det) :
    (G' ∘L ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin m → ℝ)).IsInvertible := by
  let Gs : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    G' ∘L ContinuousLinearMap.inr ℝ (Fin r → ℝ) (Fin m → ℝ)
  have hdet_ne : Gs.det ≠ 0 := by
    change LinearMap.det Gs.toLinearMap ≠ 0
    rw [← Matrix.toLin'_toMatrix' Gs.toLinearMap, LinearMap.det_toLin']
    exact hdet.ne_zero
  exact ⟨Gs.toContinuousLinearEquivOfDetNeZero hdet_ne,
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero Gs hdet_ne⟩

/-- **Finite-Dimensional Euclidean Conserved-Quantity Observability (`main_thm_euclidean`)**:
Specialization of `main_thm_level_set` to coordinate spaces `(Fin r → ℝ) × (Fin m → ℝ)` with
conserved quantity `G : (Fin r → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)` whose `m × m` partial Jacobian
matrix `∂G/∂s` has unit (nonzero) determinant. -/
theorem main_thm_euclidean {r m : ℕ} {Y : Type*}
    {f : (Fin r → ℝ) × (Fin m → ℝ) → (Fin r → ℝ) × (Fin m → ℝ)}
    {G : (Fin r → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {G' : ((Fin r → ℝ) × (Fin m → ℝ)) →L[ℝ] (Fin m → ℝ)}
    {g : (Fin m → ℝ) → Y}
    {sol : ((Fin r → ℝ) × (Fin m → ℝ)) → ℝ → ((Fin r → ℝ) × (Fin m → ℝ))}
    {x₀ : (Fin r → ℝ) × (Fin m → ℝ)}
    {Ω₀ : Set ((Fin r → ℝ) × (Fin m → ℝ))}
    (hG : HasStrictFDerivAt G G' x₀)
    (hdet : IsUnit (partialJacobianS G').det)
    (hcons : IsConservedQuantity f G)
    (hΩ₀_ift : ∀ v ∈ Ω₀,
      G v = G x₀ ↔
        implicitStateMap hG (isInvertible_inr_of_isUnit_det_partialJacobianS G' hdet) v.1 = v.2)
    (hΩ₀_inv : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, ∀ t ≥ (0 : ℝ), sol z t ∈ Ω₀)
    (hinit : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, sol z 0 = z)
    (htraj : ∀ z ∈ Ω₀ ∩ G ⁻¹' {G x₀}, IsTrajectory f (sol z))
    (hobs : IsObservableOn sol (fun z : (Fin r → ℝ) × (Fin m → ℝ) ↦ g z.2)
      (Ω₀ ∩ G ⁻¹' {G x₀})) :
    IsObservableOn sol
      (fun z : (Fin r → ℝ) × (Fin m → ℝ) ↦
        reducedObservable g hG (isInvertible_inr_of_isUnit_det_partialJacobianS G' hdet) z.1)
      (Ω₀ ∩ G ⁻¹' {G x₀}) :=
  main_thm_level_set hG (isInvertible_inr_of_isUnit_det_partialJacobianS G' hdet)
    hcons hΩ₀_ift hΩ₀_inv hinit htraj hobs

end EuclideanSpecialization

/-! ### Non-degenerate intended-domain witness -/

section NonDegenerateWitness

/-- Nonlinear 2D ODE vector field `dr/dt = r * s`, `ds/dt = -r * s`. -/
def witnessField : ℝ × ℝ → ℝ × ℝ :=
  fun x ↦ (x.1 * x.2, -x.1 * x.2)

/-- Conserved quantity `G(r, s) = r + s` for `witnessField`. -/
def witnessConserved : ℝ × ℝ → ℝ :=
  fun x ↦ x.1 + x.2

/-- Sufficient-variable observable `g(s) = s`. -/
def witnessObs : ℝ → ℝ :=
  fun s ↦ s

/-- Exact closed-form solution flow of `dr/dt = r * s`, `ds/dt = -r * s` on `r + s ≠ 0`. -/
noncomputable def witnessSol (z : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  let c := z.1 + z.2
  let d := z.1 + z.2 * Real.exp (-c * t)
  (c * z.1 / d, c * z.2 * Real.exp (-c * t) / d)

/-- Strict Fréchet derivative of `witnessConserved` at `(2, 0)`. -/
theorem witnessConserved_hasStrictFDerivAt :
    HasStrictFDerivAt witnessConserved
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ((2 : ℝ), (0 : ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt

/-- Invertibility of the partial derivative `∂G/∂s = id` for `witnessConserved`. -/
theorem witnessConserved_isInvertible_inr :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  have heq :
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
        ContinuousLinearMap.inr ℝ ℝ ℝ = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  rw [heq]
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

/-- `G(r, s) = r + s` is a conserved quantity of `dr/dt = r * s`, `ds/dt = -r * s`. -/
theorem witnessConserved_isConservedQuantity :
    IsConservedQuantity witnessField witnessConserved := by
  let G' := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  refine isConservedQuantity_of_isConservedByFDeriv (fun z ↦ G'.differentiableAt) fun z ↦ ?_
  have hfderiv : fderiv ℝ witnessConserved z = G' := G'.hasFDerivAt.fderiv
  rw [hfderiv]
  simp [G', witnessField]

private lemma witness_denom_pos {z : ℝ × ℝ} (hsum : z.1 + z.2 = 2)
    (hr : |z.1 - 2| < 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < z.1 + z.2 * Real.exp (-(z.1 + z.2) * t) := by
  rw [hsum]
  have hr_gt : 1 < z.1 := by linarith [(abs_lt.mp hr).1]
  rcases le_or_gt 0 z.2 with hs | hs
  · have hexp : 0 ≤ z.2 * Real.exp (-2 * t) := mul_nonneg hs (Real.exp_nonneg _)
    linarith
  · have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul : z.2 ≤ z.2 * Real.exp (-2 * t) := by
      simpa using mul_le_mul_of_nonpos_left hexp_le (le_of_lt hs)
    linarith

private lemma witness_denom_ge_two_of_neg {z : ℝ × ℝ} (hsum : z.1 + z.2 = 2)
    (hs : z.2 < 0) {t : ℝ} (ht : 0 ≤ t) :
    2 ≤ z.1 + z.2 * Real.exp (-2 * t) := by
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmul : z.2 ≤ z.2 * Real.exp (-2 * t) := by
    simpa using mul_le_mul_of_nonpos_left hexp_le (le_of_lt hs)
  linarith

/-- Initial condition `witnessSol z 0 = z` on the level set `r + s = 2`. -/
theorem witnessSol_zero {z : ℝ × ℝ} (hsum : z.1 + z.2 = 2) :
    witnessSol z 0 = z := by
  ext <;> simp [witnessSol, hsum]

/-- Forward-time trajectory property `IsTrajectory witnessField (witnessSol z)` on `r + s = 2`
near `(2, 0)`. -/
theorem witnessSol_isTrajectory {z : ℝ × ℝ} (hsum : z.1 + z.2 = 2) (hr : |z.1 - 2| < 1) :
    IsTrajectory witnessField (witnessSol z) := by
  intro t ht
  have hd_pos : 0 < z.1 + z.2 * Real.exp (-2 * t) := by
    simpa [hsum] using witness_denom_pos hsum hr ht
  have hd_ne : z.1 + z.2 * Real.exp (-2 * t) ≠ 0 := ne_of_gt hd_pos
  have hd_ne' : z.1 + z.2 * Real.exp (-(t * 2)) ≠ 0 := by
    simpa [mul_comm] using hd_ne
  have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [Function.comp_def, mul_comm] using
      ((Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2)))
  have hd_deriv : HasDerivAt (fun s : ℝ ↦ z.1 + z.2 * Real.exp (-2 * s))
      (z.2 * (-2 * Real.exp (-2 * t))) t :=
    (hexp_deriv.const_mul z.2).const_add z.1
  have hr_deriv : HasDerivAt (fun s : ℝ ↦ 2 * z.1 / (z.1 + z.2 * Real.exp (-2 * s)))
      ((0 * (z.1 + z.2 * Real.exp (-2 * t)) -
        2 * z.1 * (z.2 * (-2 * Real.exp (-2 * t)))) /
        (z.1 + z.2 * Real.exp (-2 * t)) ^ 2) t :=
    (hasDerivAt_const t (2 * z.1)).div hd_deriv hd_ne
  have hs_deriv :
      HasDerivAt (fun s : ℝ ↦ 2 * z.2 * Real.exp (-2 * s) / (z.1 + z.2 * Real.exp (-2 * s)))
        (((2 * z.2 * (-2 * Real.exp (-2 * t))) * (z.1 + z.2 * Real.exp (-2 * t)) -
          (2 * z.2 * Real.exp (-2 * t)) * (z.2 * (-2 * Real.exp (-2 * t)))) /
          (z.1 + z.2 * Real.exp (-2 * t)) ^ 2) t := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * z.2 * Real.exp (-2 * s))
        (2 * z.2 * (-2 * Real.exp (-2 * t))) t := by
      simpa [mul_assoc] using hexp_deriv.const_mul (2 * z.2)
    exact hnum.div hd_deriv hd_ne
  have hprod := hr_deriv.prodMk hs_deriv
  have hfun_eq :
      (fun s : ℝ ↦
        (2 * z.1 / (z.1 + z.2 * Real.exp (-2 * s)),
          2 * z.2 * Real.exp (-2 * s) / (z.1 + z.2 * Real.exp (-2 * s)))) = witnessSol z := by
    ext s : 1
    simp [witnessSol, hsum]
  have hderiv_eq :
      ((0 * (z.1 + z.2 * Real.exp (-2 * t)) -
          2 * z.1 * (z.2 * (-2 * Real.exp (-2 * t)))) /
          (z.1 + z.2 * Real.exp (-2 * t)) ^ 2,
        ((2 * z.2 * (-2 * Real.exp (-2 * t))) * (z.1 + z.2 * Real.exp (-2 * t)) -
          (2 * z.2 * Real.exp (-2 * t)) * (z.2 * (-2 * Real.exp (-2 * t)))) /
          (z.1 + z.2 * Real.exp (-2 * t)) ^ 2) = witnessField (witnessSol z t) := by
    ext <;> simp [witnessSol, witnessField, hsum] <;> field_simp [hd_ne']; ring
  rw [hfun_eq] at hprod
  exact hderiv_eq ▸ hprod

/-- Forward invariance of `Metric.ball (2, 0) δ` (`0 < δ < 1`) along `witnessSol` on the level set
`r + s = 2`. -/
theorem witnessSol_mem_ball {δ : ℝ} (hδ_lt : δ < 1) {z : ℝ × ℝ}
    (hz_ball : z ∈ Metric.ball ((2 : ℝ), (0 : ℝ)) δ) (hsum : z.1 + z.2 = 2)
    {t : ℝ} (ht : 0 ≤ t) :
    witnessSol z t ∈ Metric.ball ((2 : ℝ), (0 : ℝ)) δ := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz_ball ⊢
  simp only [Real.dist_eq, sub_zero] at hz_ball ⊢
  have hs_lt : |z.2| < δ := hz_ball.2
  have hr_lt_one : |z.1 - 2| < 1 := lt_trans hz_ball.1 hδ_lt
  have hd_pos : 0 < z.1 + z.2 * Real.exp (-2 * t) := by
    simpa [hsum] using witness_denom_pos hsum hr_lt_one ht
  have hd_ne : z.1 + z.2 * Real.exp (-2 * t) ≠ 0 := ne_of_gt hd_pos
  have hs_bound : |(witnessSol z t).2| ≤ |z.2| := by
    have hval : (witnessSol z t).2 =
        2 * z.2 * Real.exp (-2 * t) / (z.1 + z.2 * Real.exp (-2 * t)) := by
      simp [witnessSol, hsum]
    rw [hval, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (Real.exp_pos _), abs_of_pos hd_pos]
    rcases le_or_gt 0 z.2 with hs | hs
    · have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hnum : 2 * |z.2| * Real.exp (-2 * t) ≤ 2 * |z.2| * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hden : z.1 ≤ z.1 + z.2 * Real.exp (-2 * t) := by
        linarith [mul_nonneg hs (Real.exp_nonneg (-2 * t))]
      have hr_gt : 1 < z.1 := by linarith [(abs_lt.mp hr_lt_one).1]
      have hden_ge : 1 ≤ z.1 + z.2 * Real.exp (-2 * t) := by linarith
      rw [div_le_iff₀ hd_pos]
      nlinarith [abs_nonneg z.2]
    · have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hden_ge : 2 ≤ z.1 + z.2 * Real.exp (-2 * t) := witness_denom_ge_two_of_neg hsum hs ht
      rw [div_le_iff₀ hd_pos]
      nlinarith [abs_nonneg z.2]
  have hr_eq_s : |(witnessSol z t).1 - 2| = |(witnessSol z t).2| := by
    have hsum_t : (witnessSol z t).1 + (witnessSol z t).2 = 2 := by
      have hd_ne' : z.1 + z.2 * Real.exp (-(2 * t)) ≠ 0 := by simpa [neg_mul] using hd_ne
      simp only [witnessSol, hsum]
      field_simp [hd_ne']
    have hsub : (witnessSol z t).1 - 2 = -(witnessSol z t).2 := by linarith
    rw [hsub, abs_neg]
  exact ⟨lt_of_le_of_lt (hr_eq_s ▸ hs_bound) hs_lt, lt_of_le_of_lt hs_bound hs_lt⟩

/-- Observability of `witnessSol` via `witnessObs` (`g(s) = s`) on `Ω₀ ∩ G ⁻¹' {2}`. -/
theorem witness_observable_on_level_set (Ω₀ : Set (ℝ × ℝ)) :
    IsObservableOn witnessSol (fun z : ℝ × ℝ ↦ witnessObs z.2)
      (Ω₀ ∩ witnessConserved ⁻¹' {witnessConserved ((2 : ℝ), (0 : ℝ))}) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hsum₁ : z₁.1 + z₁.2 = 2 := by simpa [witnessConserved] using hz₁.2
  have hsum₂ : z₂.1 + z₂.2 = 2 := by simpa [witnessConserved] using hz₂.2
  have hs_eq : z₁.2 = z₂.2 := by
    have h0 := congrFun heq ⟨0, le_rfl⟩
    simp only [nonnegOutputTrajectory_apply, witnessObs] at h0
    rw [witnessSol_zero hsum₁, witnessSol_zero hsum₂] at h0
    exact h0
  ext
  · linarith
  · exact hs_eq

/-- Non-degeneracy of the witness domain: any ball `Metric.ball (2, 0) δ` (`0 < δ < 1`)
intersected with the level set `G ⁻¹' {2}` contains a non-equilibrium state where
`witnessField z ≠ 0`. -/
theorem witness_nondegenerate_point {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < 1) :
    ∃ z ∈ Metric.ball ((2 : ℝ), (0 : ℝ)) δ ∩
      witnessConserved ⁻¹' {witnessConserved ((2 : ℝ), (0 : ℝ))},
      witnessField z ≠ 0 := by
  refine ⟨(2 - δ / 2, δ / 2), ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos (half_pos hδ)]
    exact ⟨half_lt_self hδ, half_lt_self hδ⟩
  · simp [witnessConserved]
  · intro hzero
    have hzero2 : (witnessField (2 - δ / 2, δ / 2)).2 = 0 := congrArg Prod.snd hzero
    simp only [witnessField, neg_mul, neg_eq_zero, mul_eq_zero, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false] at hzero2
    rcases hzero2 with h1 | h2 <;> linarith

/-- **Non-Degenerate Intended-Domain Witness Instantiating `main_thm_level_set`**:
For the nonlinear system `dr/dt = r * s`, `ds/dt = -r * s` with conserved quantity
`G(r, s) = r + s` and sufficient observable `g(s) = s`, there exists an open neighborhood `Ω₀` of
`(2, 0)` (containing non-equilibrium trajectories) such that all hypotheses of `main_thm_level_set`
hold jointly and the reduced output `reducedObservable witnessObs ...` is observable on
`Ω₀ ∩ G ⁻¹' {G (2, 0)}`. -/
theorem witness_main_thm_level_set :
    ∃ Ω₀ : Set (ℝ × ℝ), IsOpen Ω₀ ∧ ((2 : ℝ), (0 : ℝ)) ∈ Ω₀ ∧
      (∃ z ∈ Ω₀ ∩ witnessConserved ⁻¹' {witnessConserved ((2 : ℝ), (0 : ℝ))},
        witnessField z ≠ 0) ∧
      IsObservableOn witnessSol
        (fun z : ℝ × ℝ ↦
          reducedObservable witnessObs witnessConserved_hasStrictFDerivAt
            witnessConserved_isInvertible_inr z.1)
        (Ω₀ ∩ witnessConserved ⁻¹' {witnessConserved ((2 : ℝ), (0 : ℝ))}) := by
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ := Metric.mem_nhds_iff.mp
    (implicitStateMap_eventually_eq_iff witnessConserved_hasStrictFDerivAt
      witnessConserved_isInvertible_inr)
  let δ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨Metric.ball ((2 : ℝ), (0 : ℝ)) δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos,
    witness_nondegenerate_point hδ_pos hδ_lt_one, ?_⟩
  refine main_thm_level_set witnessConserved_hasStrictFDerivAt witnessConserved_isInvertible_inr
    witnessConserved_isConservedQuantity
    (fun v hv ↦ hball₀ (Metric.ball_subset_ball (le_of_lt hδ_lt_δ₀) hv))
    (fun z hz t ht ↦ witnessSol_mem_ball hδ_lt_one hz.1 (by simpa [witnessConserved] using hz.2) ht)
    (fun z hz ↦ witnessSol_zero (by simpa [witnessConserved] using hz.2))
    (fun z hz ↦ ?_)
    (witness_observable_on_level_set _)
  have hr_lt : |z.1 - 2| < 1 := by
    have hz1 := hz.1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hz1
    exact lt_trans hz1.1 hδ_lt_one
  exact witnessSol_isTrajectory (by simpa [witnessConserved] using hz.2) hr_lt

end NonDegenerateWitness

end Papers.arxiv_2408_00143
