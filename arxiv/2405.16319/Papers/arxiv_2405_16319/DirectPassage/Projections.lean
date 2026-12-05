module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v2, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.DirectPassage.GradedLex
public import Papers.arxiv_2405_16319.HolomorphicDomains
public import Papers.arxiv_2405_16319.NecessaryConditions

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Feature Subspaces, Curve Projection Limits, and Tail-Kernel Positivity

Finite-dimensional feature subspaces in `ℓ²(ℕ^g)`, curve-limit convergence of orthogonal
projections, and tail-kernel quotient positivity for Section 5.4 of
McCullough and Tsikalas, *"The complete Pick property for pairs of kernels and Shimorin's
factorization"* (`arXiv:2405.16319v2`), proved under standard Lean axioms.

## Main declarations
* `featureSpanSubspace`, `spanSubspace`, `spanSubspaceZero`,
  `instFiniteDimensionalSpanSubspace`, `instFiniteDimensionalSpanSubspaceZero`,
  `instHasOrthogonalProjectionSpanSubspace`, `instHasOrthogonalProjectionSpanSubspaceZero`.
* `stdBasisVec_notMem_spanSubspace`, `stdBasisVec_notMem_spanSubspaceZero`.
* `exists_curve_tendsto_spanProjection_forall`, `exists_curve_tendsto_spanProjection`.
* `zeroKernel_eq_inner_one_sub_starProjection`,
  `posSemidef_tailDiagKernel_div_of_isCompletePickPair`.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Section 5.4 (lines 1865–1869): `featureSpanSubspace`, `spanSubspace`, `spanSubspaceZero`,
  `stdBasisVec_notMem_spanSubspace`, `stdBasisVec_notMem_spanSubspaceZero`.
* `\label{l:Pconverge:2}`: `exists_curve_tendsto_spanProjection_forall`,
  `exists_curve_tendsto_spanProjection`.
* `\label{l:Lnkpos}`: `zeroKernel_eq_inner_one_sub_starProjection`,
  `posSemidef_tailDiagKernel_div_of_isCompletePickPair`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Submodule

/-! ### 1. Feature Subspaces and Linear Independence in `ℓ²(ℕ^g)` -/

section FeatureSubspaces
variable {g : ℕ}

/-- The subspace of `ℓ²(ℕ^g)` spanned by `{diagFeatureVec ℓc x : x ∈ S}` for `S : Set Ω`. -/
def featureSpanSubspace {Ω : Set (Fin g → ℂ)} {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {ℓc : (Fin g → ℕ) → ℝ} (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (S : Set Ω) :
    Submodule ℂ (lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ ((fun x : Ω ↦ diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x.1
    (hℓ.subset_diagConvDomain x.2)) '' S)

/-- Definitional unfolding of `featureSpanSubspace`. -/
theorem featureSpanSubspace_def {Ω : Set (Fin g → ℂ)} {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {ℓc : (Fin g → ℕ) → ℝ} (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (S : Set Ω) :
    featureSpanSubspace hℓ S = Submodule.span ℂ ((fun x : Ω ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain x.2)) '' S) := by rfl

/-- `featureSpanSubspace hℓ S` is finite-dimensional whenever `S` is finite. -/
instance instFiniteDimensionalFeatureSpanSubspace {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (S : Set Ω) [Finite S] :
    FiniteDimensional ℂ (featureSpanSubspace hℓ S) :=
  FiniteDimensional.span_of_finite ℂ ((Set.toFinite S).image _)

/-- `featureSpanSubspace hℓ S` admits an orthogonal projection whenever `S` is finite. -/
instance instHasOrthogonalProjectionFeatureSpanSubspace {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (S : Set Ω) [Finite S] :
    (featureSpanSubspace hℓ S).HasOrthogonalProjection := by
  have : CompleteSpace (featureSpanSubspace hℓ S) :=
    FiniteDimensional.completeSpace ℂ (featureSpanSubspace hℓ S)
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace (featureSpanSubspace hℓ S)

/-- The subspace `M_{k, Λ}` of `ℓ²(ℕ^g)` spanned by `{e_{a^0}, ..., e_{a^{k-1}}}` and
`{diagFeatureVec ℓc λ : λ ∈ Λ}` (`k = 0` gives `M_Λ`, `k = m + 1` gives `M_{m, Λ}`). -/
def spanSubspace [NeZero g] {Ω : Set (Fin g → ℂ)} {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {ℓc : (Fin g → ℕ) → ℝ} (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ)
    (Λ : Set (Fin g → ℂ)) (hΛ : ∀ x ∈ Λ, x ∈ Ω) : Submodule ℂ (lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ ((fun j ↦ stdBasisVec (gradedLexEnum g j)) '' (Finset.range k : Set ℕ)) ⊔
    Submodule.span ℂ (Set.range fun x : Λ ↦
      diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2)))

/-- Definitional unfolding of `spanSubspace`. -/
theorem spanSubspace_def [NeZero g] {Ω : Set (Fin g → ℂ)} {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {ℓc : (Fin g → ℕ) → ℝ} (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ)
    (Λ : Set (Fin g → ℂ)) (hΛ : ∀ x ∈ Λ, x ∈ Ω) :
    spanSubspace hℓ k Λ hΛ =
      Submodule.span ℂ ((fun j ↦ stdBasisVec (gradedLexEnum g j)) '' (Finset.range k : Set ℕ)) ⊔
        Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x.1
          (hℓ.subset_diagConvDomain (hΛ x.1 x.2))) := by rfl

/-- The zero-normalized subspace `M^0_{k, Λ}` of `ℓ²(ℕ^g)` spanned by `{e_{a^1}, ..., e_{a^k}}` and
`{diagFeatureVec ℓc λ - e_0 : λ ∈ Λ}` (`k = 0` gives `M^0_Λ`, `k = m + 1` gives `M^0_{m, Λ}`). -/
def spanSubspaceZero [NeZero g] {Ω : Set (Fin g → ℂ)} {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ}
    {ℓc : (Fin g → ℕ) → ℝ} (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ)
    (Λ : Set (Fin g → ℂ)) (hΛ : ∀ x ∈ Λ, x ∈ Ω) : Submodule ℂ (lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ ((fun j ↦ stdBasisVec (gradedLexEnum g (j + 1))) '' (Finset.range k : Set ℕ)) ⊔
    Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x.1
      (hℓ.subset_diagConvDomain (hΛ x.1 x.2)) - stdBasisVec 0)

/-- Definitional unfolding of `spanSubspaceZero`. -/
theorem spanSubspaceZero_def [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) (Λ : Set (Fin g → ℂ)) (hΛ : ∀ x ∈ Λ, x ∈ Ω) :
    spanSubspaceZero hℓ k Λ hΛ =
      Submodule.span ℂ
          ((fun j ↦ stdBasisVec (gradedLexEnum g (j + 1))) '' (Finset.range k : Set ℕ)) ⊔
        Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x.1
          (hℓ.subset_diagConvDomain (hΛ x.1 x.2)) - stdBasisVec 0) := by rfl

/-- `spanSubspace` is finite-dimensional whenever `Λ` is finite. -/
instance instFiniteDimensionalSpanSubspace [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) (Λ : Set (Fin g → ℂ)) [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) : FiniteDimensional ℂ (spanSubspace hℓ k Λ hΛ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ
      ((fun j ↦ stdBasisVec (gradedLexEnum g j)) '' (Finset.range k : Set ℕ))) :=
    FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2)))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finiteDimensional_sup _ _

/-- `spanSubspaceZero` is finite-dimensional whenever `Λ` is finite. -/
instance instFiniteDimensionalSpanSubspaceZero [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) (Λ : Set (Fin g → ℂ)) [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) : FiniteDimensional ℂ (spanSubspaceZero hℓ k Λ hΛ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ
      ((fun j ↦ stdBasisVec (gradedLexEnum g (j + 1))) '' (Finset.range k : Set ℕ))) :=
    FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2)) -
        stdBasisVec 0)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finiteDimensional_sup _ _

/-- `spanSubspace` admits an orthogonal projection whenever `Λ` is finite. -/
instance instHasOrthogonalProjectionSpanSubspace [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) (Λ : Set (Fin g → ℂ)) [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) : (spanSubspace hℓ k Λ hΛ).HasOrthogonalProjection :=
  have := FiniteDimensional.completeSpace ℂ (spanSubspace hℓ k Λ hΛ)
  Submodule.HasOrthogonalProjection.ofCompleteSpace (spanSubspace hℓ k Λ hΛ)

/-- `spanSubspaceZero` admits an orthogonal projection whenever `Λ` is finite. -/
instance instHasOrthogonalProjectionSpanSubspaceZero [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) (Λ : Set (Fin g → ℂ)) [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) : (spanSubspaceZero hℓ k Λ hΛ).HasOrthogonalProjection :=
  have := FiniteDimensional.completeSpace ℂ (spanSubspaceZero hℓ k Λ hΛ)
  Submodule.HasOrthogonalProjection.ofCompleteSpace (spanSubspaceZero hℓ k Λ hΛ)

/-- Membership of `diagFeatureVec ℓc x` in `spanSubspace hℓ k Λ hΛ` for `x ∈ Λ`. -/
theorem mem_spanSubspace_diagFeatureVec [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) {Λ : Set (Fin g → ℂ)}
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) {x : Fin g → ℂ} (hx : x ∈ Λ) :
    diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x
      (hℓ.subset_diagConvDomain (hΛ x hx)) ∈ spanSubspace hℓ k Λ hΛ :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)

/-- Membership of `diagFeatureVec ℓc x - stdBasisVec 0` in `spanSubspaceZero hℓ k Λ hΛ` for
`x ∈ Λ`. -/
theorem mem_spanSubspaceZero_diagFeatureVec_sub [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) {Λ : Set (Fin g → ℂ)}
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) {x : Fin g → ℂ} (hx : x ∈ Λ) :
    diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) x
      (hℓ.subset_diagConvDomain (hΛ x hx)) - stdBasisVec 0 ∈ spanSubspaceZero hℓ k Λ hΛ :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)

/-- When `k = 0`, `spanSubspace hℓ 0 Λ hΛ` is spanned by `{diagFeatureVec ℓc x : x ∈ Λ}`. -/
theorem spanSubspace_zero_eq [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (Λ : Set (Fin g → ℂ)) (hΛ : ∀ x ∈ Λ, x ∈ Ω) :
    spanSubspace hℓ 0 Λ hΛ = Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2))) := by
  simp [spanSubspace]

/-- When `k = 0`, `spanSubspaceZero hℓ 0 Λ hΛ` is spanned by
`{diagFeatureVec ℓc x - stdBasisVec 0 : x ∈ Λ}`. -/
theorem spanSubspaceZero_zero_eq [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (Λ : Set (Fin g → ℂ)) (hΛ : ∀ x ∈ Λ, x ∈ Ω) :
    spanSubspaceZero hℓ 0 Λ hΛ = Submodule.span ℂ (Set.range fun x : Λ ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2)) -
        stdBasisVec 0) := by simp [spanSubspaceZero]

/-- When `Λ = ∅`, `spanSubspace hℓ (n + 1) ∅ hΛ` equals
`monomialSpanSubspace (gradedLexInitial g n)`. -/
theorem spanSubspace_succ_empty_eq [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (n : ℕ) (hΛ : ∀ x ∈ (∅ : Set (Fin g → ℂ)), x ∈ Ω) :
    spanSubspace hℓ (n + 1) ∅ hΛ = monomialSpanSubspace (gradedLexInitial g n) := by
  have hemp : (Set.range fun x : (∅ : Set (Fin g → ℂ)) ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2))) = ∅ := by
    ext; simp
  rw [spanSubspace_def, hemp, Submodule.span_empty, sup_bot_eq, monomialSpanSubspace_def,
    gradedLexInitial_def, Finset.coe_image, Set.image_image]

/-- When `Λ = ∅`, `spanSubspaceZero hℓ (n + 1) ∅ hΛ` equals
`monomialSpanSubspace ((Finset.Icc 1 (n + 1)).image (gradedLexEnum g))`. -/
theorem spanSubspaceZero_succ_empty_eq [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (n : ℕ) (hΛ : ∀ x ∈ (∅ : Set (Fin g → ℂ)), x ∈ Ω) :
    spanSubspaceZero hℓ (n + 1) ∅ hΛ =
      monomialSpanSubspace ((Finset.Icc 1 (n + 1)).image (gradedLexEnum g)) := by
  have hemp : (Set.range fun x : (∅ : Set (Fin g → ℂ)) ↦ diagFeatureVec ℓc
      (fun a ↦ (hℓ.coeff_pos a).le) x.1 (hℓ.subset_diagConvDomain (hΛ x.1 x.2)) - stdBasisVec 0) =
      ∅ := by ext; simp
  rw [spanSubspaceZero_def, hemp, Submodule.span_empty, sup_bot_eq, monomialSpanSubspace_def,
    image_Icc_one_succ_gradedLexEnum, Finset.coe_image, Set.image_image]

private lemma linearCombination_monomials_zero_of_high_degree {ι : Type*} [Fintype ι]
    {pts : ι → Fin g → ℂ} (hpts0 : ∀ i, pts i ≠ 0) (hpts_inj : Function.Injective pts)
    {β : ι → ℂ} {K : ℕ}
    (hzero : ∀ a : Fin g → ℕ, K ≤ multiLen a → ∑ i : ι, β i * ∏ j : Fin g, star (pts i j) ^ a j = 0)
    (x : ι) : β x = 0 := by
  classical
  let m := Fintype.card ι; let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let f : Fin m ⊕ pairs → (Fin g → ℂ) → ℂ := Sum.elim
    (fun i ξ ↦ ∑ j : Fin g, ξ j * star (pts (e i) j))
    (fun p ξ ↦ ∑ j : Fin g, ξ j * (star (pts (e p.1.1) j) - star (pts (e p.1.2) j)))
  have hf_diff (idx : Fin m ⊕ pairs) : DifferentiableOn ℂ (f idx) Set.univ := by
    let linMap (c : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
      ∑ j : Fin g, (ContinuousLinearMap.proj j).smulRight (c j)
    rcases idx with i | p
    · exact (linMap (fun j ↦ star (pts (e i) j))).differentiableOn.congr fun ξ _ ↦ by
        simp [f, linMap]
    · exact (linMap (fun j ↦ star (pts (e p.1.1) j) - star (pts (e p.1.2) j))
        ).differentiableOn.congr fun ξ _ ↦ by simp [f, linMap]
  have hf_nz (idx : Fin m ⊕ pairs) : ∃ ξ ∈ (Set.univ : Set (Fin g → ℂ)), f idx ξ ≠ 0 := by
    rcases idx with i | ⟨⟨i₁, i₂⟩, hp⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (hpts0 (e i))
      refine ⟨Pi.single j (1 : ℂ), trivial, ?_⟩
      change ∑ r : Fin g, (Pi.single j (1 : ℂ) : Fin g → ℂ) r * star (pts (e i) r) ≠ 0
      rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [Pi.single_eq_of_ne hrj]) (by simp),
        Pi.single_eq_same, one_mul]; exact star_ne_zero.mpr hj
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (show pts (e i₁) ≠ pts (e i₂) from
        fun h ↦ (Finset.mem_filter.mp hp).2 (e.injective (hpts_inj h)))
      refine ⟨Pi.single j (1 : ℂ), trivial, ?_⟩
      change ∑ r : Fin g, (Pi.single j (1 : ℂ) : Fin g → ℂ) r *
        (star (pts (e i₁) r) - star (pts (e i₂) r)) ≠ 0
      rw [Finset.sum_eq_single j (fun r _ hrj ↦ by simp [Pi.single_eq_of_ne hrj]) (by simp),
        Pi.single_eq_same, one_mul, sub_ne_zero]; exact fun h ↦ hj (star_injective h)
  obtain ⟨ξ, _, hξ⟩ := exists_mem_forall_ne_zero_of_differentiableOn isOpen_univ isPreconnected_univ
    ⟨0, trivial⟩ hf_diff hf_nz
  let z : Fin m → ℂ := fun i ↦ ∑ j : Fin g, ξ j * star (pts (e i) j)
  have hz_inj : Function.Injective z := fun i₁ i₂ h ↦ by_contra fun hne ↦
    hξ (Sum.inr ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩) <| by
      change ∑ j : Fin g, ξ j * (star (pts (e i₁) j) - star (pts (e i₂) j)) = 0
      simp_rw [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr h
  have hpow_zero (d : ℕ) (hd : K ≤ d) : ∑ i : Fin m, β (e i) * z i ^ d = 0 := by
    have hexp (i : Fin m) : z i ^ d = ∑ a ∈ Finset.univ.piAntidiag d,
        ((Nat.multinomial Finset.univ a : ℕ) : ℂ) * (∏ j : Fin g, ξ j ^ a j) *
          ∏ j : Fin g, star (pts (e i) j) ^ a j := by
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      exact Finset.sum_congr rfl fun a _ ↦ by simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hlen : multiLen a = d := by rw [multiLen_def]; exact (Finset.mem_piAntidiag.mp ha).1
    have hfactor : (∑ i : Fin m, β (e i) * (((Nat.multinomial Finset.univ a : ℕ) : ℂ) *
          (∏ j : Fin g, ξ j ^ a j) * ∏ j : Fin g, star (pts (e i) j) ^ a j)) =
        (((Nat.multinomial Finset.univ a : ℕ) : ℂ) * ∏ j : Fin g, ξ j ^ a j) *
          ∑ y : ι, β y * ∏ j : Fin g, star (pts y j) ^ a j := by
      rw [Finset.mul_sum, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl)]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, hzero a (hlen.symm ▸ hd), mul_zero]
  let v : Fin m → ℂ := fun i ↦ β (e i) * z i ^ K
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz_inj fun r ↦ by
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hpow_zero (K + r.1) (Nat.le_add_right K r.1))
    dsimp only [v]; rw [pow_add]; ring
  have hvi : β (e (e.symm x)) * z (e.symm x) ^ K = 0 := congr_fun hv0 (e.symm x)
  rw [Equiv.apply_symm_apply] at hvi
  exact (mul_eq_zero.mp hvi).resolve_right (pow_ne_zero K (hξ (Sum.inl (e.symm x))))

/-- For any finite `Λ ⊆ Ω \ {0}`, `e_{a^k}` does not lie in `spanSubspace hℓ k Λ`. -/
theorem stdBasisVec_notMem_spanSubspace [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) {Λ : Set (Fin g → ℂ)} [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) (hΛ0 : ∀ x ∈ Λ, x ≠ 0) :
    stdBasisVec (gradedLexEnum g k) ∉ spanSubspace hℓ k Λ hΛ := by
  classical
  cases nonempty_fintype Λ
  intro hmem
  rw [spanSubspace_def, Submodule.mem_sup] at hmem
  obtain ⟨u, hu, w, hw, huw⟩ := hmem
  rw [Finsupp.mem_span_image_iff_linearCombination] at hu
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw
  obtain ⟨α, hα_supp, rfl⟩ := hu; obtain ⟨β, rfl⟩ := hw
  have hcoord (a : Fin g → ℕ) (ha : multiLen (gradedLexEnum g k) < multiLen a) :
      ∑ x : Λ, β x * ∏ j : Fin g, star (x.1 j) ^ a j = 0 := by
    have heval := congrArg (fun f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 ↦ f a) huw
    have hL1 : (Finsupp.linearCombination ℂ (fun j ↦ stdBasisVec (gradedLexEnum g j)) α) a = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : a ≠ gradedLexEnum g j := fun h ↦
        not_lt_of_ge (multiLen_gradedLexEnum_mono (Finset.mem_range.mp (hα_supp hj)).le) (h ▸ ha)
      simp [lp.coeFn_smul, stdBasisVec_apply, hne]
    have hR : stdBasisVec (gradedLexEnum g k) a = 0 := by
      have hne : a ≠ gradedLexEnum g k := by rintro rfl; exact lt_irrefl _ ha
      simp [stdBasisVec_apply, hne]
    have hL2 : (β.sum fun x (c : ℂ) ↦ c • diagFeatureVec ℓc (fun b ↦ (hℓ.coeff_pos b).le) x.1
          (hℓ.subset_diagConvDomain (hΛ x.1 x.2))) a =
        ((Real.sqrt (ℓc a) : ℝ) : ℂ) * ∑ x : Λ, β x * ∏ j : Fin g, star (x.1 j) ^ a j := by
      rw [Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum,
        ← Finset.sum_subset (Finset.subset_univ β.support) fun x _ hx ↦ by
          simp [Finsupp.notMem_support_iff.mp hx]]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, diagFeatureVec_apply]; ring
    rw [lp.coeFn_add, Pi.add_apply, hL1, zero_add, hL2, hR] at heval
    exact (mul_eq_zero.mp heval).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓ.coeff_pos a)).ne')
  have hβ0 (x : Λ) : β x = 0 :=
    linearCombination_monomials_zero_of_high_degree (pts := Subtype.val)
      (fun y ↦ hΛ0 y.1 y.2) Subtype.val_injective (K := multiLen (gradedLexEnum g k) + 1)
      (fun a ha ↦ hcoord a (Nat.lt_of_succ_le ha)) x
  have hw0 : (β.sum fun x (c : ℂ) ↦ c • diagFeatureVec ℓc (fun b ↦ (hℓ.coeff_pos b).le) x.1
        (hℓ.subset_diagConvDomain (hΛ x.1 x.2))) = 0 := by
    rw [Finsupp.sum]; exact Finset.sum_eq_zero fun x _ ↦ by rw [hβ0 x, zero_smul]
  rw [hw0, add_zero] at huw
  have heval := congrArg (fun f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 ↦ f (gradedLexEnum g k)) huw
  rw [Finsupp.linearCombination_apply, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply,
    stdBasisVec_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at heval
  have h0 : (∑ j ∈ α.support, (α j • stdBasisVec (gradedLexEnum g j)) (gradedLexEnum g k)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hne : gradedLexEnum g k ≠ gradedLexEnum g j :=
        fun h ↦ ne_of_gt (Finset.mem_range.mp (hα_supp hj)) ((gradedLexEnum g).injective h)
      simp [lp.coeFn_smul, stdBasisVec_apply, hne]
  rw [h0] at heval; exact zero_ne_one heval

/-- For any finite `Λ ⊆ Ω \ {0}`, `e_{a^{k+1}}` does not lie in `spanSubspaceZero hℓ k Λ`. -/
theorem stdBasisVec_notMem_spanSubspaceZero [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) {Λ : Set (Fin g → ℂ)} [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) (hΛ0 : ∀ x ∈ Λ, x ≠ 0) :
    stdBasisVec (gradedLexEnum g (k + 1)) ∉ spanSubspaceZero hℓ k Λ hΛ := by
  intro hmem
  have hsub : spanSubspaceZero hℓ k Λ hΛ ≤ spanSubspace hℓ (k + 1) Λ hΛ := by
    refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨j + 1, Finset.mem_coe.mpr
        (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp (Finset.mem_coe.mp hj)))),
        rfl⟩)
    · rintro _ ⟨x, rfl⟩
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span ⟨x, rfl⟩))
        (Submodule.mem_sup_left (Submodule.subset_span ⟨0,
          Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.succ_pos k)),
          by dsimp only; rw [gradedLexEnum_zero]⟩))
  exact stdBasisVec_notMem_spanSubspace hℓ (k + 1) hΛ hΛ0 (hsub hmem)

end FeatureSubspaces

/-! ### 2. Curve Projection Limits -/

section CurveProjectionLimits
variable {g : ℕ}

private lemma prod_star_pow_curve (r : Fin g → ℕ) (t : ℝ) (a : Fin g → ℕ) :
    ∏ j : Fin g, star ((t : ℂ) ^ r j) ^ a j = ((t ^ (∑ j : Fin g, a j * r j) : ℝ) : ℂ) := by
  push_cast; rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [star_pow, Complex.star_def, Complex.conj_ofReal, ← pow_mul, mul_comm]

private lemma sup_span_singleton_sub_eq {H : Type*} [AddCommGroup H] [Module ℂ H]
    (A B : Submodule ℂ H) {u p γ : H} {c : ℂ} (hc : c ≠ 0) (hp : p ∈ A)
    (hγ : γ = c⁻¹ • (u - p)) :
    A ⊔ (Submodule.span ℂ {u} ⊔ B) = (A ⊔ B) ⊔ Submodule.span ℂ {γ} := by
  have hu : u = p + c • γ := by rw [hγ, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]
  refine le_antisymm
    (sup_le (le_sup_of_le_left le_sup_left)
      (sup_le (Submodule.span_le.mpr ?_) (le_sup_of_le_left le_sup_right)))
    (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_right)) (Submodule.span_le.mpr ?_))
  · rintro _ rfl; rw [hu]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left hp))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · rintro _ rfl; rw [hγ]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span rfl)))
      (Submodule.mem_sup_left hp))

private lemma range_insert_subtype_eq {α β : Type*} (y : α) (Λ : Set α)
    (f : ∀ x ∈ insert y Λ, β) :
    (Set.range fun x : ↑(insert y Λ) ↦ f x.1 x.2) =
      insert (f y (Set.mem_insert y Λ))
        (Set.range fun x : Λ ↦ f x.1 (Set.mem_insert_of_mem y x.2)) := by
  ext w; simp only [Set.mem_range, Set.mem_insert_iff, Subtype.exists]
  exact ⟨fun ⟨x, hx, hw⟩ ↦ hx.elim (fun hxy ↦ Or.inl (by subst hxy; exact hw.symm))
      (fun hxΛ ↦ Or.inr ⟨x, hxΛ, hw⟩),
    fun h ↦ h.elim (fun hwu ↦ ⟨y, Or.inl rfl, hwu.symm⟩) (fun ⟨x, hxΛ, hw⟩ ↦ ⟨x, Or.inr hxΛ, hw⟩)⟩

private lemma tendsto_tail_ratio_zero [NeZero g] {ℓc : (Fin g → ℕ) → ℝ} (hℓpos : ∀ a, 0 < ℓc a)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hRD : (fun _ : Fin g ↦ (R : ℂ)) ∈ Complex.diagConvDomain ℓc)
    {r : Fin g → ℕ} (hr : ∀ j, 0 < r j) {m : ℕ}
    (hord : ∀ j : ℕ, m < j →
      ∑ i : Fin g, gradedLexEnum g m i * r i < ∑ i : Fin g, gradedLexEnum g j i * r i) :
    Tendsto (fun t : ℝ ↦ ∑' a : Fin g → ℕ, if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
      else ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - (∑ i : Fin g, gradedLexEnum g m i * r i))))
      (𝓝[Set.Ioo 0 R] 0) (𝓝 0) := by
  let d₀ : ℕ := ∑ i : Fin g, gradedLexEnum g m i * r i
  have hsum_R : Summable fun a : Fin g → ℕ ↦ ℓc a * R ^ (2 * ∑ i : Fin g, a i * r i) := by
    have hRD' : (fun j : Fin g ↦ ((R ^ r j : ℝ) : ℂ)) ∈ Complex.diagConvDomain ℓc :=
      Complex.isCompleteReinhardt_iff.mp (Complex.isCompleteReinhardt_diagConvDomain ℓc) hRD fun j ↦
        by rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR0.le _),
             Real.norm_of_nonneg hR0.le]; exact pow_le_of_le_one hR0.le hR1.le (hr j).ne'
    exact (Complex.reCLM.summable
      (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hRD' hRD')).congr fun a ↦ by
      change ((ℓc a : ℂ) * ∏ j : Fin g,
        (((R ^ r j : ℝ) : ℂ) * starRingEnd ℂ ((R ^ r j : ℝ) : ℂ)) ^ a j).re = _
      have hp : (∏ j : Fin g, (((R ^ r j : ℝ) : ℂ) * starRingEnd ℂ ((R ^ r j : ℝ) : ℂ)) ^ a j) =
          ((R ^ (2 * ∑ j : Fin g, a j * r j) : ℝ) : ℂ) := by
        have hterm (j : Fin g) :
            (((R ^ r j : ℝ) : ℂ) * starRingEnd ℂ ((R ^ r j : ℝ) : ℂ)) ^ a j =
              ((R ^ (2 * (a j * r j)) : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
          congr 1; rw [← sq, ← pow_mul, ← pow_mul]; congr 1; ring
        simp_rw [hterm]; push_cast; rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      rw [hp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hM_sum : Summable fun a : Fin g → ℕ ↦ if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
      else ℓc a * R ^ (2 * ((∑ i : Fin g, a i * r i) - d₀)) := by
    have hRpow : 0 < R ^ (2 * d₀) := pow_pos hR0 _
    refine (hsum_R.div_const (R ^ (2 * d₀))).of_nonneg_of_le
      (fun a ↦ by have := hℓpos a; split_ifs <;> positivity) fun a ↦ ?_
    split_ifs with ha
    · have := hℓpos a; positivity
    · have hgt : d₀ < ∑ i : Fin g, a i * r i := by
        have := hord ((gradedLexEnum g).symm a) (not_le.mp ha)
        rwa [(gradedLexEnum g).apply_symm_apply] at this
      rw [show R ^ (2 * ((∑ i : Fin g, a i * r i) - d₀)) =
          R ^ (2 * ∑ i : Fin g, a i * r i) / R ^ (2 * d₀) by
        rw [eq_div_iff hRpow.ne', ← pow_add, ← mul_add, Nat.sub_add_cancel hgt.le], mul_div_assoc]
  set M : ℝ := ∑' a : Fin g → ℕ, if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
    else ℓc a * R ^ (2 * ((∑ i : Fin g, a i * r i) - d₀))
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) R,
      (∑' a : Fin g → ℕ, if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
        else ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - d₀))) ≤ (t / R) ^ 2 * M := by
    intro t ⟨ht0, htR⟩
    have hterm_le (a : Fin g → ℕ) :
        (if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
          else ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - d₀))) ≤
        (t / R) ^ 2 * (if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
          else ℓc a * R ^ (2 * ((∑ i : Fin g, a i * r i) - d₀))) := by
      split_ifs with ha
      · simp
      · have hgt : d₀ < ∑ i : Fin g, a i * r i := by
          have := hord ((gradedLexEnum g).symm a) (not_le.mp ha)
          rwa [(gradedLexEnum g).apply_symm_apply] at this
        set e : ℕ := (∑ i : Fin g, a i * r i) - d₀
        have he1 : 1 ≤ e := Nat.sub_pos_of_lt hgt
        have hpow_le : (t / R) ^ (2 * e) ≤ (t / R) ^ 2 :=
          pow_le_pow_of_le_one (div_nonneg ht0.le hR0.le) ((div_le_one hR0).mpr htR.le) (by omega)
        rw [show t ^ (2 * e) = (t / R) ^ (2 * e) * R ^ (2 * e) by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR0.ne')]]
        have h1 : ℓc a * ((t / R) ^ (2 * e) * R ^ (2 * e)) ≤
            ℓc a * ((t / R) ^ 2 * R ^ (2 * e)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hR0.le (2 * e))) (hℓpos a).le
        linarith
    have hsum_t : Summable fun a : Fin g → ℕ ↦ if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
        else ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - d₀)) :=
      Summable.of_nonneg_of_le (fun a ↦ by have := hℓpos a; split_ifs <;> positivity)
        hterm_le (hM_sum.mul_left ((t / R) ^ 2))
    rw [← tsum_mul_left]; exact hsum_t.tsum_le_tsum hterm_le (hM_sum.mul_left ((t / R) ^ 2))
  refine squeeze_zero'
    (by filter_upwards [self_mem_nhdsWithin] with t ht
        exact tsum_nonneg fun a ↦ by have := hℓpos a; have := ht.1; split_ifs <;> positivity)
    (by filter_upwards [self_mem_nhdsWithin] with t ht using hbound t ht) ?_
  have hlim : Tendsto (fun t : ℝ ↦ (t / R) ^ 2 * M) (𝓝[Set.Ioo 0 R] 0) (𝓝 ((0 / R) ^ 2 * M)) :=
    (((continuous_id.div_const R).pow 2).mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  rwa [zero_div, zero_pow two_ne_zero, zero_mul] at hlim

/-- Universal curve projection limit lemma: for any open `Ω ⊆ Fin g → ℂ` containing `0` (`g ≥ 1`),
`k : ℕ`, and finite `Λ ⊆ Ω \ {0}`, there exist `δ > 0` and a continuous curve `v` into
`Ω \ ({0} ∪ Λ)` along which `P_{k, Λ_t} → P_{k+1, Λ}` and `P^0_{k, Λ_t} → P^0_{k+1, Λ}` in operator
norm as `t → 0⁺` simultaneously for every normalized diagonal holomorphic kernel on `Ω`. -/
theorem exists_curve_tendsto_spanProjection_forall [NeZero g] {Ω : Set (Fin g → ℂ)}
    (hΩ : IsOpen Ω) (h0Ω : (0 : Fin g → ℂ) ∈ Ω) (k : ℕ) {Λ : Set (Fin g → ℂ)} [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) (hΛ0 : ∀ x ∈ Λ, x ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (v : ℝ → (Fin g → ℂ)) (hvΩ : ∀ t ∈ Set.Ioc 0 δ, v t ∈ Ω)
      (_ : ∀ t ∈ Set.Ioc 0 δ, v t ≠ 0) (_ : ∀ t ∈ Set.Ioc 0 δ, v t ∉ Λ),
      ContinuousOn v (Set.Ioc 0 δ) ∧
      ∀ {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
        (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc),
        Tendsto (fun t ↦ if ht : t ∈ Set.Ioc 0 δ then
            (spanSubspace hℓ.isDiagHolomorphicKernelOn k (insert (v t) Λ)
              (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ t ht)
                (hΛ x))).starProjection else 0) (𝓝[Set.Ioi 0] 0)
          (𝓝 (spanSubspace hℓ.isDiagHolomorphicKernelOn (k + 1) Λ hΛ).starProjection) ∧
        Tendsto (fun t ↦ if ht : t ∈ Set.Ioc 0 δ then
            (spanSubspaceZero hℓ.isDiagHolomorphicKernelOn k (insert (v t) Λ)
              (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ t ht)
                (hΛ x))).starProjection else 0) (𝓝[Set.Ioi 0] 0)
          (𝓝 (spanSubspaceZero hℓ.isDiagHolomorphicKernelOn (k + 1) Λ hΛ).starProjection) := by
  classical
  let r : Fin g → ℕ := expWeights g (gradedLexEnum g (k + 1))
  have hr_pos : ∀ j, 0 < r j := expWeights_pos g (gradedLexEnum g (k + 1))
  have hord_k : ∀ j, k < j →
      ∑ i : Fin g, gradedLexEnum g k i * r i < ∑ i : Fin g, gradedLexEnum g j i * r i :=
    fun j hj ↦ weighted_sum_lt_of_gradedLexLt
      (multiLen_gradedLexEnum_mono (Nat.le_succ k)) (gradedLexEnum_lt_iff.mp hj)
  have hord_k1 : ∀ j, k + 1 < j →
      ∑ i : Fin g, gradedLexEnum g (k + 1) i * r i < ∑ i : Fin g, gradedLexEnum g j i * r i :=
    fun j hj ↦ weighted_sum_lt_of_gradedLexLt le_rfl (gradedLexEnum_lt_iff.mp hj)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (hΩ.sdiff (Set.toFinite Λ).isClosed) 0
    ⟨h0Ω, fun h0 ↦ hΛ0 0 h0 rfl⟩
  let R : ℝ := min (r₀ / 2) (1 / 2)
  have hR0 : 0 < R := lt_min (half_pos hr₀) (by norm_num)
  have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hR_r₀ : R < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hR_mem_Ω : (fun _ : Fin g ↦ (R : ℂ)) ∈ Ω := (hball (by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]; intro _
    rwa [Complex.norm_real, Real.norm_of_nonneg hR0.le])).1
  let v : ℝ → (Fin g → ℂ) := fun t j ↦ (t : ℂ) ^ r j
  have hv_cont : Continuous v := continuous_pi fun j ↦ Complex.continuous_ofReal.pow (r j)
  have hv_mem_ball (t : ℝ) (ht0 : 0 ≤ t) (htR : t ≤ R) : v t ∈ ball (0 : Fin g → ℂ) r₀ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]; intro j
    rw [show ‖v t j‖ = t ^ r j by simp [v, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]]
    exact (pow_le_of_le_one ht0 (htR.trans hR1.le) (hr_pos j).ne').trans_lt (htR.trans_lt hR_r₀)
  have hv_norm_pos (t : ℝ) (ht : 0 < t) : v t ≠ 0 := fun h0 ↦ ht.ne' <| by
    simpa [v, pow_eq_zero_iff (hr_pos 0).ne', Complex.ofReal_eq_zero] using congr_fun h0 (0 : Fin g)
  let δ : ℝ := R / 2; have hδ_pos : 0 < δ := half_pos hR0; have hδ_lt_R : δ < R := half_lt_self hR0
  have hvΩ_R (t : ℝ) (ht : t ∈ Set.Icc 0 R) : v t ∈ Ω := (hball (hv_mem_ball t ht.1 ht.2)).1
  have hvΩ_δ (t : ℝ) (ht : t ∈ Set.Ioc 0 δ) : v t ∈ Ω :=
    hvΩ_R t ⟨ht.1.le, ht.2.trans hδ_lt_R.le⟩
  refine ⟨δ, hδ_pos, v, hvΩ_δ, fun t ht ↦ hv_norm_pos t ht.1,
    fun t ht ↦ (hball (hv_mem_ball t ht.1.le (ht.2.trans hδ_lt_R.le))).2, hv_cont.continuousOn,
    fun {ℓ ℓc} hℓ ↦ ?_⟩
  have hℓd := hℓ.isDiagHolomorphicKernelOn
  have hRD : (fun _ : Fin g ↦ (R : ℂ)) ∈ Complex.diagConvDomain ℓc :=
    hℓd.subset_diagConvDomain hR_mem_Ω
  let makeCurve (m : ℕ) : ℝ → lp (fun _ : Fin g → ℕ ↦ ℂ) 2 := fun t ↦ if ht : t ∈ Set.Ioc 0 R then
    (((Real.sqrt (ℓc (gradedLexEnum g m)) : ℝ) : ℂ) *
      (t : ℂ) ^ (∑ i : Fin g, gradedLexEnum g m i * r i))⁻¹ •
      (diagFeatureVec ℓc (fun a ↦ (hℓd.coeff_pos a).le) (v t)
          (hℓd.subset_diagConvDomain (hvΩ_R t ⟨ht.1.le, ht.2⟩)) -
        ∑ j ∈ Finset.range m, (((Real.sqrt (ℓc (gradedLexEnum g j)) : ℝ) : ℂ) *
          (t : ℂ) ^ (∑ i : Fin g, gradedLexEnum g j i * r i)) • stdBasisVec (gradedLexEnum g j))
    else stdBasisVec (gradedLexEnum g m)
  have hcurve_lim (m : ℕ) (hord_m : ∀ j, m < j →
      ∑ i : Fin g, gradedLexEnum g m i * r i < ∑ i : Fin g, gradedLexEnum g j i * r i) :
      Tendsto (makeCurve m) (𝓝[Set.Ioi 0] 0) (𝓝 (stdBasisVec (gradedLexEnum g m))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let dm : ℕ := ∑ i : Fin g, gradedLexEnum g m i * r i
    have hsq_eq (t : ℝ) (ht : t ∈ Set.Ioo 0 R) :
        ‖makeCurve m t - stdBasisVec (gradedLexEnum g m)‖ ^ 2 = (ℓc (gradedLexEnum g m))⁻¹ *
          ∑' a : Fin g → ℕ, if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
            else ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - dm)) := by
      have htIoc : t ∈ Set.Ioc 0 R := ⟨ht.1, ht.2.le⟩
      have hcoord (a : Fin g → ℕ) : (makeCurve m t - stdBasisVec (gradedLexEnum g m)) a =
          if (gradedLexEnum g).symm a ≤ m then 0
          else (((Real.sqrt (ℓc (gradedLexEnum g m)) : ℝ) : ℂ) * (t : ℂ) ^ dm)⁻¹ *
            (((Real.sqrt (ℓc a) : ℝ) : ℂ) * (t : ℂ) ^ (∑ i : Fin g, a i * r i)) := by
        have hp_curve : ∏ j : Fin g, star (v t j) ^ a j = (t : ℂ) ^ (∑ i : Fin g, a i * r i) := by
          dsimp only [v]; rw [prod_star_pow_curve]; push_cast; rfl
        simp only [makeCurve, htIoc, ↓reduceDIte, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sum,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, diagFeatureVec_apply,
          stdBasisVec_apply]
        rw [hp_curve]
        have hsum_eval : (∑ j ∈ Finset.range m, ((Real.sqrt (ℓc (gradedLexEnum g j)) : ℝ) : ℂ) *
              (t : ℂ) ^ (∑ i : Fin g, gradedLexEnum g j i * r i) *
              (if a = gradedLexEnum g j then (1 : ℂ) else 0)) =
            if (gradedLexEnum g).symm a < m then
              ((Real.sqrt (ℓc a) : ℝ) : ℂ) * (t : ℂ) ^ (∑ i : Fin g, a i * r i) else 0 := by
          by_cases hlt : (gradedLexEnum g).symm a < m
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
              Finset.sum_eq_single ((gradedLexEnum g).symm a)]
            · rw [(gradedLexEnum g).apply_symm_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
                mul_one]
            · intro j _ hj; simp [show a ≠ gradedLexEnum g j from
                fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])]
            · intro hna; exact (hna (Finset.mem_range.mpr hlt)).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]; refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp [show a ≠ gradedLexEnum g j from fun h ↦ hlt
              (by rw [h, Equiv.symm_apply_apply]; exact Finset.mem_range.mp hj)]
        rw [hsum_eval]
        have hsqrt_ne : ((Real.sqrt (ℓc (gradedLexEnum g m)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓd.coeff_pos _)).ne'
        have ht_ne : (t : ℂ) ^ dm ≠ 0 := pow_ne_zero dm (Complex.ofReal_ne_zero.mpr ht.1.ne')
        by_cases hle : (gradedLexEnum g).symm a ≤ m
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
          rcases hle.eq_or_lt with heq | hlt
          · have ha_eq : a = gradedLexEnum g m := by
              rw [← (gradedLexEnum g).apply_symm_apply a, heq]
            subst ha_eq
            have hnotlt : ¬ (gradedLexEnum g).symm (gradedLexEnum g m) < m := by
              rw [Equiv.symm_apply_apply]; exact lt_irrefl m
            rw [ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, sub_zero]
            change (((Real.sqrt (ℓc (gradedLexEnum g m)) : ℝ) : ℂ) * (t : ℂ) ^ dm)⁻¹ *
              (((Real.sqrt (ℓc (gradedLexEnum g m)) : ℝ) : ℂ) * (t : ℂ) ^ dm) - 1 = 0
            rw [inv_mul_cancel₀ (mul_ne_zero hsqrt_ne ht_ne), sub_self]
          · have ha_ne : a ≠ gradedLexEnum g m := fun h ↦
              ne_of_lt hlt (by rw [h, Equiv.symm_apply_apply])
            rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
              ite_eq_right_iff.mpr fun h ↦ (ha_ne h).elim, sub_self, mul_zero, sub_zero]
        · have hnotlt : ¬ (gradedLexEnum g).symm a < m := by omega
          have ha_ne : a ≠ gradedLexEnum g m := fun h ↦ hle (by rw [h, Equiv.symm_apply_apply])
          rw [ite_eq_right_iff.mpr fun h ↦ (hnotlt h).elim,
            ite_eq_right_iff.mpr fun h ↦ (ha_ne h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hle h).elim, sub_zero, sub_zero]
      have hnorm_sq : ‖makeCurve m t - stdBasisVec (gradedLexEnum g m)‖ ^ 2 =
          ∑' a : Fin g → ℕ, ‖(makeCurve m t - stdBasisVec (gradedLexEnum g m)) a‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum
          (by simp : 0 < (2 : ℝ≥0∞).toReal) (makeCurve m t - stdBasisVec (gradedLexEnum g m))
      rw [hnorm_sq, ← tsum_mul_left]; refine tsum_congr fun a ↦ ?_
      rw [hcoord a]; split_ifs with hle
      · simp
      · have hgt : dm < ∑ i : Fin g, a i * r i := by
          have := hord_m ((gradedLexEnum g).symm a) (not_le.mp hle)
          rwa [(gradedLexEnum g).apply_symm_apply] at this
        have hpow_div : (t ^ (∑ i : Fin g, a i * r i)) / (t ^ dm) =
            t ^ ((∑ i : Fin g, a i * r i) - dm) := by
          rw [div_eq_iff (pow_ne_zero dm ht.1.ne'), ← pow_add, Nat.sub_add_cancel hgt.le]
        rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg ht.1.le, mul_inv,
          mul_pow, mul_pow, mul_pow, inv_pow, inv_pow,
          Real.sq_sqrt (hℓd.coeff_pos _).le, Real.sq_sqrt (hℓd.coeff_pos _).le]
        calc (ℓc (gradedLexEnum g m))⁻¹ * ((t ^ dm) ^ 2)⁻¹ *
              (ℓc a * (t ^ ∑ i : Fin g, a i * r i) ^ 2)
            = (ℓc (gradedLexEnum g m))⁻¹ * (ℓc a * ((t ^ ∑ i : Fin g, a i * r i) / t ^ dm) ^ 2) :=
              by rw [div_pow, div_eq_mul_inv]; ring
          _ = (ℓc (gradedLexEnum g m))⁻¹ * (ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - dm))) :=
              by rw [hpow_div, ← pow_mul, mul_comm _ 2]
    have hlim_sq : Tendsto (fun t : ℝ ↦ ‖makeCurve m t - stdBasisVec (gradedLexEnum g m)‖ ^ 2)
        (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ (ℓc (gradedLexEnum g m))⁻¹ *
            ∑' a : Fin g → ℕ, if (gradedLexEnum g).symm a ≤ m then (0 : ℝ)
              else ℓc a * t ^ (2 * ((∑ i : Fin g, a i * r i) - dm))) (𝓝[Set.Ioo 0 R] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (ℓc (gradedLexEnum g m))⁻¹)).mul
          (tendsto_tail_ratio_zero hℓd.coeff_pos hR0 hR1 hRD hr_pos hord_m)
      have hnhds_eq : 𝓝[Set.Ioi (0 : ℝ)] 0 = 𝓝[Set.Ioo (0 : ℝ) R] 0 := by
        refine le_antisymm ?_ (nhdsWithin_mono 0 Set.Ioo_subset_Ioi_self); rw [nhdsWithin_le_iff]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR0)] with t ht0 htR
        exact ⟨ht0, htR⟩
      rw [hnhds_eq]
      exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hsq_eq t ht).symm)
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim_sq.sqrt
  have hspan_eq (t : ℝ) (ht : t ∈ Set.Ioc 0 δ) : spanSubspace hℓd k (insert (v t) Λ)
      (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ_δ t ht) (hΛ x)) =
      spanSubspace hℓd k Λ hΛ ⊔ Submodule.span ℂ {makeCurve k t} := by
    have htR : t ∈ Set.Ioc 0 R := ⟨ht.1, ht.2.trans hδ_lt_R.le⟩
    rw [spanSubspace_def, spanSubspace_def,
      range_insert_subtype_eq (v t) Λ (fun x hx ↦ diagFeatureVec ℓc (fun a ↦ (hℓd.coeff_pos a).le) x
        (hℓd.subset_diagConvDomain ((Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ_δ t ht)
          (hΛ x)))), Submodule.span_insert]
    exact sup_span_singleton_sub_eq _ _
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓd.coeff_pos _)).ne')
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.1.ne')))
      (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
      (by simp only [makeCurve, htR, ↓reduceDIte]; rfl)
  have hspanZero_eq (t : ℝ) (ht : t ∈ Set.Ioc 0 δ) : spanSubspaceZero hℓd k (insert (v t) Λ)
      (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ_δ t ht) (hΛ x)) =
      spanSubspaceZero hℓd k Λ hΛ ⊔ Submodule.span ℂ {makeCurve (k + 1) t} := by
    have htR : t ∈ Set.Ioc 0 R := ⟨ht.1, ht.2.trans hδ_lt_R.le⟩
    have hsum_split : (∑ j ∈ Finset.range (k + 1),
          (((Real.sqrt (ℓc (gradedLexEnum g j)) : ℝ) : ℂ) *
            (t : ℂ) ^ (∑ i : Fin g, gradedLexEnum g j i * r i)) • stdBasisVec (gradedLexEnum g j)) =
        stdBasisVec 0 + ∑ j ∈ Finset.range k,
          (((Real.sqrt (ℓc (gradedLexEnum g (j + 1))) : ℝ) : ℂ) *
            (t : ℂ) ^ (∑ i : Fin g, gradedLexEnum g (j + 1) i * r i)) •
              stdBasisVec (gradedLexEnum g (j + 1)) := by
      rw [Finset.sum_range_succ', show (((Real.sqrt (ℓc (gradedLexEnum g 0)) : ℝ) : ℂ) *
            (t : ℂ) ^ (∑ i : Fin g, gradedLexEnum g 0 i * r i)) •
              stdBasisVec (gradedLexEnum g 0) = stdBasisVec 0 by
            simp [gradedLexEnum_zero, hℓ.coeff_zero], add_comm]
    rw [spanSubspaceZero_def, spanSubspaceZero_def,
      range_insert_subtype_eq (v t) Λ (fun x hx ↦ diagFeatureVec ℓc (fun a ↦ (hℓd.coeff_pos a).le) x
        (hℓd.subset_diagConvDomain ((Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ_δ t ht)
          (hΛ x))) - stdBasisVec 0), Submodule.span_insert]
    exact sup_span_singleton_sub_eq _ _
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hℓd.coeff_pos _)).ne')
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.1.ne')))
      (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
      (by simp only [makeCurve, htR, ↓reduceDIte, hsum_split]; congr 1; abel)
  have htarget_eq : spanSubspace hℓd (k + 1) Λ hΛ =
      spanSubspace hℓd k Λ hΛ ⊔ Submodule.span ℂ {stdBasisVec (gradedLexEnum g k)} := by
    simp only [spanSubspace_def, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq,
      Submodule.span_insert]; ac_rfl
  have htargetZero_eq : spanSubspaceZero hℓd (k + 1) Λ hΛ =
      spanSubspaceZero hℓd k Λ hΛ ⊔ Submodule.span ℂ {stdBasisVec (gradedLexEnum g (k + 1))} := by
    simp only [spanSubspaceZero_def, Finset.range_add_one, Finset.coe_insert, Set.image_insert_eq,
      Submodule.span_insert]; ac_rfl
  have hlim1 := Submodule.tendsto_starProjection_sup_span_singleton
    (spanSubspace hℓd k Λ hΛ) (stdBasisVec_notMem_spanSubspace hℓd k hΛ hΛ0) (hcurve_lim k hord_k)
  have hlim2 := Submodule.tendsto_starProjection_sup_span_singleton
    (spanSubspaceZero hℓd k Λ hΛ) (stdBasisVec_notMem_spanSubspaceZero hℓd k hΛ hΛ0)
    (hcurve_lim (k + 1) hord_k1)
  refine ⟨by rw [starProjection_congr htarget_eq]; refine hlim1.congr' ?_
             filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with t
               ht0 htδ
             have ht : t ∈ Set.Ioc 0 δ := ⟨ht0, htδ.le⟩
             simp only [ht, ↓reduceDIte]; exact starProjection_congr (hspan_eq t ht).symm,
    by rw [starProjection_congr htargetZero_eq]; refine hlim2.congr' ?_
       filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with t ht0 htδ
       have ht : t ∈ Set.Ioc 0 δ := ⟨ht0, htδ.le⟩
       simp only [ht, ↓reduceDIte]; exact starProjection_congr (hspanZero_eq t ht).symm⟩

/-- Curve projection limit lemma for a single normalized diagonal holomorphic kernel `ℓ`. -/
theorem exists_curve_tendsto_spanProjection [NeZero g] {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc) (k : ℕ) {Λ : Set (Fin g → ℂ)} [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) (hΛ0 : ∀ x ∈ Λ, x ≠ 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (v : ℝ → (Fin g → ℂ)) (hvΩ : ∀ t ∈ Set.Ioc 0 δ, v t ∈ Ω)
      (_ : ∀ t ∈ Set.Ioc 0 δ, v t ≠ 0) (_ : ∀ t ∈ Set.Ioc 0 δ, v t ∉ Λ),
      ContinuousOn v (Set.Ioc 0 δ) ∧
      Tendsto (fun t ↦ if ht : t ∈ Set.Ioc 0 δ then
          (spanSubspace hℓ.isDiagHolomorphicKernelOn k (insert (v t) Λ)
            (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ t ht)
              (hΛ x))).starProjection else 0) (𝓝[Set.Ioi 0] 0)
        (𝓝 (spanSubspace hℓ.isDiagHolomorphicKernelOn (k + 1) Λ hΛ).starProjection) ∧
      Tendsto (fun t ↦ if ht : t ∈ Set.Ioc 0 δ then
          (spanSubspaceZero hℓ.isDiagHolomorphicKernelOn k (insert (v t) Λ)
            (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ t ht)
              (hΛ x))).starProjection else 0) (𝓝[Set.Ioi 0] 0)
        (𝓝 (spanSubspaceZero hℓ.isDiagHolomorphicKernelOn (k + 1) Λ hΛ).starProjection) :=
  let ⟨δ, hδ, v, hvΩ, hv0, hvΛ, hv_cont, hall⟩ := exists_curve_tendsto_spanProjection_forall
    hℓ.isDiagHolomorphicKernelOn.isOpen hℓ.isDiagHolomorphicKernelOn.zero_mem k hΛ hΛ0
  ⟨δ, hδ, v, hvΩ, hv0, hvΛ, hv_cont, hall hℓ⟩

end CurveProjectionLimits

/-! ### 3. Reproducing Kernel of Orthogonal Complements and Tail-Kernel Positivity -/

section TailKernelPositivity
variable {g : ℕ}

/-- For a diagonal holomorphic kernel `ℓ` on `Ω` and a finite subset `S : Set Ω`, the
zero-vanishing kernel `zeroKernel ℓ _ S z w` equals the inner product
`⟪(1 - (featureSpanSubspace hℓ S).starProjection) (diagFeatureVec ℓc _ z _),
diagFeatureVec ℓc _ w _⟫_ℂ` in `ℓ²(ℕ^g)`. -/
theorem zeroKernel_eq_inner_one_sub_starProjection {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) (S : Set Ω) [Finite S] (z w : Ω) :
    zeroKernel (fun x y : Ω ↦ ℓ x.1 y.1) hℓ.posSemidef S z w =
      ⟪(1 - (featureSpanSubspace hℓ S).starProjection)
          (diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) z.1 (hℓ.subset_diagConvDomain z.2)),
        diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) w.1 (hℓ.subset_diagConvDomain w.2)⟫_ℂ := by
  classical
  let feat (u : Ω) : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 :=
    diagFeatureVec ℓc (fun a ↦ (hℓ.coeff_pos a).le) u.1 (hℓ.subset_diagConvDomain u.2)
  have hmain : ∀ (T : Finset Ω) (z w : Ω),
      zeroKernel (fun x y : Ω ↦ ℓ x.1 y.1) hℓ.posSemidef (T : Set Ω) z w =
        ⟪(1 - (featureSpanSubspace hℓ (T : Set Ω)).starProjection) (feat z), feat w⟫_ℂ := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro z w
      have hemp : featureSpanSubspace hℓ ((∅ : Finset Ω) : Set Ω) = ⊥ := by
        rw [Finset.coe_empty, featureSpanSubspace_def, Set.image_empty, Submodule.span_empty]
      rw [starProjection_congr hemp, Submodule.starProjection_bot, sub_zero, Finset.coe_empty]
      change zeroKernel (fun x y : Ω ↦ ℓ x.1 y.1) hℓ.posSemidef ∅ z w = ⟪feat z, feat w⟫_ℂ
      rw [hℓ.inner_diagFeatureVec z.2 w.2]
      let : Fact (TauCeti.positiveDefiniteKernelOperator (fun x y : Ω ↦ ℓ x.1 y.1)).PosSemidef :=
        ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hℓ.posSemidef⟩
      let H := hℓ.posSemidef.KolmogorovSpace
      let e : zeroSubmodule H (∅ : Set Ω) ≃ₗᵢ[ℂ] H :=
        { toLinearEquiv := (LinearEquiv.ofEq _ ⊤ (by ext f; simp)).trans Submodule.topEquiv
          norm_map' := fun _ ↦ rfl }
      have hker_eq : RKHS.kernel (zeroSubmodule H (∅ : Set Ω)) = RKHS.kernel H :=
        (RKHS.exists_linearIsometryEquiv_coe_eq_iff_kernel_eq
          (H₁ := zeroSubmodule H (∅ : Set Ω)) (H₂ := H)).mp ⟨e, fun _ _ ↦ rfl⟩
      rw [RKHS.zeroKernel_def]; dsimp only
      rw [hker_eq, RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply,
        mul_one]
    | @insert x T' _ ih =>
      intro z w
      let M := featureSpanSubspace hℓ (T' : Set Ω)
      have hins : featureSpanSubspace hℓ ((insert x T' : Finset Ω) : Set Ω) =
          M ⊔ Submodule.span ℂ {feat x} := by
        rw [Finset.coe_insert, featureSpanSubspace_def, Set.image_insert_eq, Submodule.span_insert,
          sup_comm, ← featureSpanSubspace_def]
      let u (y : Ω) : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 := Mᗮ.starProjection (feat y)
      have hu_eq (y : Ω) : u y = (1 - M.starProjection) (feat y) :=
        Submodule.starProjection_orthogonal_val (K := M) (feat y)
      have hu_inner (y₁ y₂ : Ω) : ⟪u y₁, feat y₂⟫_ℂ = ⟪u y₁, u y₂⟫_ℂ := by
        conv_lhs => rw [show feat y₂ = M.starProjection (feat y₂) + u y₂ by
          rw [hu_eq]; exact (add_sub_cancel (M.starProjection (feat y₂)) (feat y₂)).symm]
        rw [inner_add_right, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal M (u y₁)).mp
          (Mᗮ.starProjection_apply_mem _) _ (M.starProjection_apply_mem _)), zero_add]
      have ih_u (y₁ y₂ : Ω) :
          zeroKernel (fun a b : Ω ↦ ℓ a.1 b.1) hℓ.posSemidef (T' : Set Ω) y₁ y₂ =
            ⟪u y₁, u y₂⟫_ℂ := by rw [ih y₁ y₂, ← hu_eq, hu_inner]
      rw [starProjection_congr hins, Finset.coe_insert, RKHS.zeroKernel_insert,
        Submodule.starProjection_sup_span_singleton_eq_add M (feat x)]
      by_cases hxx : zeroKernel (fun a b : Ω ↦ ℓ a.1 b.1) hℓ.posSemidef (T' : Set Ω) x x = 0
      · simp only [hxx, ↓reduceIte]
        have hux0 : u x = 0 := inner_self_eq_zero.mp (by rwa [← ih_u x x])
        rw [starProjection_congr (show Submodule.span ℂ {u x} = ⊥ by
            rw [hux0, Submodule.span_zero_singleton]),
          Submodule.starProjection_bot, add_zero]; exact ih z w
      · simp only [hxx, ↓reduceIte]
        rw [RKHS.schurKernel_apply, ih_u z w, ih_u z x, ih_u x w, ih_u x x]
        have hsub : (1 - (M.starProjection +
            (Submodule.span ℂ {Mᗮ.starProjection (feat x)}).starProjection)) (feat z) =
            u z - (Submodule.span ℂ {u x}).starProjection (feat z) := by
          change feat z - (M.starProjection (feat z) +
            (Submodule.span ℂ {u x}).starProjection (feat z)) = _
          rw [← sub_sub]; congr 1; exact (hu_eq z).symm
        rw [hsub, inner_sub_left, hu_inner z w]; congr 1
        rw [Submodule.starProjection_singleton, inner_smul_left, hu_inner x z, hu_inner x w,
          RCLike.ofReal_eq_complex_ofReal, map_div₀, Complex.conj_ofReal, Complex.ofReal_pow,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u x), RCLike.ofReal_eq_complex_ofReal,
          inner_conj_symm, div_mul_eq_mul_div]
  let S₀ : Finset Ω := (Set.toFinite S).toFinset
  have hS : (S₀ : Set Ω) = S := Set.Finite.coe_toFinset (Set.toFinite S)
  have h0 := hmain S₀ z w
  rwa [starProjection_congr (congrArg (featureSpanSubspace hℓ) hS), hS] at h0

private lemma posSemidef_of_tendsto_pointwise {X κ : Type*} {l : Filter κ} [l.NeBot]
    {K : κ → X → X → ℂ} {L : X → X → ℂ} (hK : ∀ t, Matrix.PosSemidef (K t))
    (hlim : ∀ x y, Tendsto (fun t ↦ K t x y) l (𝓝 (L x y))) : Matrix.PosSemidef L := by
  have hherm : (Matrix.of L).IsHermitian := by
    ext x y; exact tendsto_nhds_unique ((Complex.conjCLE.continuous.tendsto (L y x)).comp
      (hlim y x)) ((hlim x y).congr fun t ↦ ((hK t).isHermitian.apply x y).symm)
  refine TauCeti.posSemidef_of_support_posSemidef _ hherm fun c ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hherm.submatrix Subtype.val) fun v ↦ ?_
  have hq_lim : Tendsto
      (fun t ↦ star v ⬝ᵥ ((Matrix.of (K t)).submatrix Subtype.val Subtype.val).mulVec v)
      l (𝓝 (star v ⬝ᵥ ((Matrix.of L).submatrix Subtype.val Subtype.val).mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply, Finset.mul_sum]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      tendsto_const_nhds.mul ((hlim i.1 j.1).mul tendsto_const_nhds)
  have hq_nn (t : κ) := RCLike.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ((hK t).submatrix Subtype.val)).2 v)
  exact RCLike.nonneg_iff.mpr
    ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq_lim)
        (Filter.Eventually.of_forall fun t ↦ (hq_nn t).1),
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hq_lim)
        (tendsto_const_nhds.congr fun t ↦ (hq_nn t).2.symm)⟩

/-- For any complete Pick pair `(k, ℓ)` of normalized diagonal holomorphic kernels on `Ω` (`g ≥ 1`)
and any `n : ℕ`, `(z, w) ↦ gradedLexTailKernel ℓc n z w / k z w` is positive semidefinite on `Ω`. -/
theorem posSemidef_tailDiagKernel_div_of_isCompletePickPair [NeZero g] {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) (n : ℕ) :
    Matrix.PosSemidef fun z w : Ω ↦ gradedLexTailKernel ℓc n z.1 w.1 / k z.1 w.1 := by
  have hkd := hk.isDiagHolomorphicKernelOn; have hℓd := hℓ.isDiagHolomorphicKernelOn
  let feat (u : Ω) :=
    diagFeatureVec ℓc (fun a ↦ (hℓd.coeff_pos a).le) u.1 (hℓd.subset_diagConvDomain u.2)
  have hk_ne : ∀ z ∈ Ω, ∀ w ∈ Ω, k z w ≠ 0 :=
    ne_zero_of_isCompletePickPair_of_holomorphic hkd.isOpen hkd.isPreconnected
      hkd.isHolomorphicKernelOn hℓd.isHolomorphicKernelOn
      ⟨0, hℓd.zero_mem, 0, hℓd.zero_mem, (hℓd.diag_pos hℓd.zero_mem).2⟩ hcp
  have hstep : ∀ (m : ℕ) (Λ : Set (Fin g → ℂ)) [Finite Λ] (hΛ : ∀ x ∈ Λ, x ∈ Ω)
      (_ : ∀ x ∈ Λ, x ≠ 0), Matrix.PosSemidef fun z w : Ω ↦
        ⟪(1 - (spanSubspace hℓd (m + 1) Λ hΛ).starProjection) (feat z), feat w⟫_ℂ / k z.1 w.1 := by
    intro m; induction m with
    | zero =>
      intro Λ _ hΛ _
      let S : Set Ω := insert ⟨0, hℓd.zero_mem⟩ (Set.range fun x : Λ ↦ (⟨x.1, hΛ x.1 x.2⟩ : Ω))
      have hS_fin : S.Finite := (Set.finite_range _).insert _; have : Finite S := hS_fin
      obtain ⟨gK, hgK_psd, hgK_eq⟩ := exists_posSemidef_mul_zeroKernel_of_isCompletePickPair hcp
        (fun x ↦ (hkd.diag_pos x.2).2) hS_fin
      have hM_eq : spanSubspace hℓd 1 Λ hΛ = featureSpanSubspace hℓd S := by
        have h0eq := diagFeatureVec_zero_eq (fun a ↦ (hℓd.coeff_pos a).le) hℓ.coeff_zero
          (hℓd.subset_diagConvDomain hℓd.zero_mem)
        simp only [spanSubspace_def, featureSpanSubspace_def, S, Finset.range_one,
          Finset.coe_singleton, Set.image_singleton, gradedLexEnum_zero, Set.image_insert_eq,
          Submodule.span_insert, ← h0eq]
        congr 1; congr 1; ext v; simp only [Set.mem_range, Set.mem_image, Subtype.exists]
        refine ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, hΛ a ha, ⟨a, ha, rfl⟩, h⟩, ?_⟩
        rintro ⟨w, _, ⟨a, ha, hwa⟩, rfl⟩
        have hwa' : a = w := congrArg Subtype.val hwa; subst hwa'; exact ⟨a, ha, rfl⟩
      have hdiv_eq : (fun z w : Ω ↦ ⟪(1 - (spanSubspace hℓd 1 Λ hΛ).starProjection) (feat z),
          feat w⟫_ℂ / k z.1 w.1) = gK := by
        ext z w
        rw [starProjection_congr hM_eq, ← zeroKernel_eq_inner_one_sub_starProjection hℓd S z w,
          hgK_eq z w, mul_div_cancel_left₀ _ (hk_ne z.1 z.2 w.1 w.2)]
      exact hdiv_eq.symm ▸ hgK_psd
    | succ m ih =>
      intro Λ _ hΛ hΛ0
      obtain ⟨δ, hδ, v, hvΩ, hv0, _, _, hlim, _⟩ :=
        exists_curve_tendsto_spanProjection hℓ (m + 1) hΛ hΛ0
      let K_fun (t : ℝ) (z w : Ω) : ℂ := if ht : t ∈ Set.Ioc 0 δ then
        ⟪(1 - (spanSubspace hℓd (m + 1) (insert (v t) Λ) (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
          (fun h ↦ h ▸ hvΩ t ht) (hΛ x))).starProjection) (feat z), feat w⟫_ℂ / k z.1 w.1 else 0
      have hK_psd (t : ℝ) : Matrix.PosSemidef (K_fun t) := by
        by_cases ht : t ∈ Set.Ioc 0 δ
        · simp only [K_fun, ht, ↓reduceDIte]
          exact ih (insert (v t) Λ)
            (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ t ht) (hΛ x))
            (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hv0 t ht) (hΛ0 x))
        · simp only [K_fun, ht, ↓reduceDIte]; exact Matrix.PosSemidef.zero
      have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
      refine posSemidef_of_tendsto_pointwise (l := 𝓝[Set.Ioi 0] 0) hK_psd fun z w ↦ ?_
      have hcont_eval : Continuous fun P : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ]
          lp (fun _ : Fin g → ℕ ↦ ℂ) 2 ↦ ⟪(1 - P) (feat z), feat w⟫_ℂ / k z.1 w.1 :=
        ((((ContinuousLinearMap.apply ℂ _ (feat z)).continuous.comp
          (continuous_const.sub continuous_id)).inner continuous_const).div_const _)
      refine ((hcont_eval.tendsto _).comp hlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with t ht0 htδ
      have ht : t ∈ Set.Ioc 0 δ := ⟨ht0, htδ.le⟩
      simp only [Function.comp_apply, K_fun, ht, ↓reduceDIte]
  have hemp_Ω : ∀ x ∈ (∅ : Set (Fin g → ℂ)), x ∈ Ω := fun _ h ↦ h.elim
  have hmain := hstep n ∅ hemp_Ω (fun _ h ↦ h.elim)
  have htail_eq (z w : Ω) :
      ⟪(1 - (spanSubspace hℓd (n + 1) ∅ hemp_Ω).starProjection) (feat z), feat w⟫_ℂ =
        gradedLexTailKernel ℓc n z.1 w.1 := by
    rw [starProjection_congr (spanSubspace_succ_empty_eq hℓd n hemp_Ω),
      lp.inner_eq_tsum, gradedLexTailKernel_def, Complex.diagSeriesKernel_def]
    refine tsum_congr fun a ↦ ?_
    change inner ℂ (((feat z - (monomialSpanSubspace (gradedLexInitial g n)).starProjection
      (feat z))) a) (feat w a) = _
    rw [lp.coeFn_sub, Pi.sub_apply, starProjection_monomialSpanSubspace_apply]
    split_ifs with ha
    · simp
    · simp only [sub_zero, feat, diagFeatureVec_apply, RCLike.inner_apply, Complex.star_def,
        map_mul, map_prod, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
      have hsq : ((Real.sqrt (ℓc a) : ℝ) : ℂ) * ((Real.sqrt (ℓc a) : ℝ) : ℂ) = (ℓc a : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hℓd.coeff_pos a).le]
      have hpr : (∏ j : Fin g, z.1 j ^ a j) * (∏ j : Fin g, starRingEnd ℂ (w.1 j) ^ a j) =
          ∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ a j := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
      calc (((Real.sqrt (ℓc a) : ℝ) : ℂ) * ∏ j, starRingEnd ℂ (w.1 j) ^ a j) *
            (((Real.sqrt (ℓc a) : ℝ) : ℂ) * ∏ j, z.1 j ^ a j)
          = (((Real.sqrt (ℓc a) : ℝ) : ℂ) * ((Real.sqrt (ℓc a) : ℝ) : ℂ)) *
              ((∏ j, z.1 j ^ a j) * (∏ j, starRingEnd ℂ (w.1 j) ^ a j)) := by ring
        _ = (ℓc a : ℂ) * ∏ j, (z.1 j * starRingEnd ℂ (w.1 j)) ^ a j := by rw [hsq, hpr]
  exact (show (fun z w : Ω ↦ gradedLexTailKernel ℓc n z.1 w.1 / k z.1 w.1) = fun z w : Ω ↦
    ⟪(1 - (spanSubspace hℓd (n + 1) ∅ hemp_Ω).starProjection) (feat z), feat w⟫_ℂ / k z.1 w.1 by
      ext z w; rw [htail_eq z w]).symm ▸ hmain

end TailKernelPositivity
end Papers.arxiv_2405_16319
