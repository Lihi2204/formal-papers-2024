module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Brojatsch, Bastian Harrach, "On the
   required number of electrodes for uniqueness and convex reformulation in an inverse
   coefficient problem", arXiv:2411.00482, https://arxiv.org/abs/2411.00482, DOI:
   https://doi.org/10.1088/1361-6420/ae1055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00482.DiscretizedForward
public import Papers.arxiv_2411_00482.ForwardProblem

/-!
# Main Uniqueness, Convex Semidefinite Reconstruction, and Galerkin Discretization Theorems

Combining the abstract finite-grid Loewner monotonicity and convexity criteria
(`AbstractCriteria`), the discretized semidefinite programming theory (`DiscretizedForward`), and
the continuous Sobolev variational forward problem (`ForwardProblem`) for `arXiv:2411.00482`, this
module establishes:

1. **Continuous PDE main theorems**: symmetry, Loewner antitonicity, Loewner convexity, and the
   localized-potential directional derivative identity for `shuntForwardMap`, followed by the
   finite-grid uniqueness and inverse Lipschitz stability criterion (`uniqshunt`), box-scoped
   converse monotonicity (`shuntForwardMap_converse_monotonicity`), and noiseless/noisy convex
   semidefinite reconstruction (`shuntForwardMap_mainsemidefishunt_a`,
   `shuntForwardMap_mainsemidefishunt_b`, `mainsemidefishunt`).
2. **Galerkin finite-element discretization bridge**: stiffness matrix `galerkinStiffnessMatrix`,
   Robin boundary matrices `galerkinRobinMatrix`, electrode load matrix `galerkinLoadMatrix`, and
   discretized forward map `galerkinForwardMap` over finite collections in `shuntSubmodule`,
   quadratic-form and current-forcing identities, strict positive definiteness of the Galerkin
   system matrix under linear independence via Peetre coercivity, the Galerkin variational solution
   `galerkinSolution`, and direct Galerkin specializations of smoothness, exact Fréchet
   differentiation, Loewner antitonicity/convexity, Schur-complement linear matrix inequality
   equivalence, uniqueness, and noiseless/noisy linear semidefinite programming reconstruction.

## Main declarations

* Continuous forward-map Loewner properties and localized potentials:
  `shuntForwardMap_isSymmOn`, `shuntForwardMap_isLoewnerAntitoneOn`,
  `shuntForwardMap_isLoewnerConvexOn`, `shuntForwardMap_localized_potential_identity`.
* Continuous inverse-problem uniqueness, Lipschitz stability, and convex reconstruction:
  `uniqshunt`, `shuntForwardMap_converse_monotonicity`, `shuntForwardMap_mainsemidefishunt_a`,
  `shuntForwardMap_mainsemidefishunt_b`, `mainsemidefishunt`.
* Galerkin finite-element assembly and coercivity:
  `galerkinStiffnessMatrix`, `galerkinStiffnessMatrix_isSymm`,
  `galerkinStiffnessMatrix_posSemidef`, `galerkinRobinMatrix`, `galerkinRobinMatrix_isSymm`,
  `galerkinRobinMatrix_posSemidef`, `galerkinLoadMatrix`, `galerkinForwardMap`,
  `dotProduct_galerkinSystemMatrix_mulVec`, `dotProduct_galerkinLoadMatrix_mulVec`,
  `galerkinSystemMatrix_posDef_of_linearIndependent`, `galerkinSolution`,
  `apply_galerkinSolution_eq`, `galerkinForwardMap_mulVec_apply`.
* Galerkin calculus, Schur-complement equivalence, and semidefinite reconstruction:
  `galerkinForwardMap_isSymm`, `galerkinForwardMap_isSymmOn`, `galerkinForwardMap_posSemidef`,
  `galerkinForwardMap_posDef`, `galerkinForwardMap_contDiffOn`, `galerkinForwardMap_hasFDerivAt`,
  `galerkinForwardMap_fderiv`, `galerkinForwardMap_fderiv_nonpos`,
  `galerkinForwardMap_isLoewnerAntitoneOn`, `galerkinForwardMap_fderiv_le_sub`,
  `galerkinForwardMap_isLoewnerConvexOn`, `galerkinForwardMap_le_iff_block_posSemidef`,
  `galerkin_uniqshunt`, `galerkin_mainsemidefishunt_a`, `galerkin_mainsemidefishunt_b`,
  `galerkin_mainsemidefishunt`.

## Source correspondence

`requirednumberofelectrodes.tex` (`arXiv:2411.00482`), lines 289–386,
426–435, 533, 553–568, 637–691:
* `\label{uniqshunt}` & `\label{criterion1}` (lines 289–309, 533): `uniqshunt`.
* `\label{mainsemidefishunt}`, & `\label{semidefiniteform}` (lines 329–362):
  `shuntForwardMap_converse_monotonicity`, `shuntForwardMap_mainsemidefishunt_a`,
  `shuntForwardMap_mainsemidefishunt_b`, `mainsemidefishunt`.
* `\label{monoton}` & `\label{localizedpotentialproperty}` (lines 364–385, 426–432):
  `shuntForwardMap_isSymmOn`, `shuntForwardMap_isLoewnerAntitoneOn`,
  `shuntForwardMap_isLoewnerConvexOn`, `shuntForwardMap_localized_potential_identity`.
* Galerkin discretization & `\label{discreteinverseproblem}` / `\label{lineareqn}` (lines 555–568,
  638–691): `galerkinStiffnessMatrix`, `galerkinRobinMatrix`, `galerkinLoadMatrix`,
  `galerkinForwardMap`, `dotProduct_galerkinSystemMatrix_mulVec`,
  `dotProduct_galerkinLoadMatrix_mulVec`, `galerkinSystemMatrix_posDef_of_linearIndependent`,
  `galerkinSolution`, `apply_galerkinSolution_eq`, `galerkinForwardMap_mulVec_apply`,
  `galerkinForwardMap_le_iff_block_posSemidef`, `galerkin_uniqshunt`,
  `galerkin_mainsemidefishunt_a`, `galerkin_mainsemidefishunt_b`, `galerkin_mainsemidefishunt`.

## Formalization Notes

* `\label{mainsemidefishunt}` (line 334): uses repaired `convexStepBound n a b` (`- 4n + 5`).
* Lines 301 & 361: injectivity and converse monotonicity are scoped to `box n a b`.
* `\label{localizedpotentialproperty}` (line 431): uses `γ`, `i : Fin n`, and
  `euclideanSurfaceMeasure Ω₁` consistently on both sides.
* `\label{mainsemidefishunt}(b)` (line 356): uses `d_j` via `convexStabilityConst`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_00482

open MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Part 1: Continuous PDE Main Theorems -/

section ContinuousMainTheorems

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hshunt : IsShuntDomain Ω Ω₁) {m n : ℕ}
  (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
  {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
  {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)

private lemma shuntForwardMap_contDiffOn_posOrthant :
    ContDiffOn ℝ ⊤ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) (posOrthant n) := by
  rw [posOrthant_def]
  exact shuntForwardMap_contDiffOn hd hshunt E hΓ hσ₁ hσ₂

/-- The continuous shunt-electrode forward map takes real symmetric matrix values on the positive
orthant `posOrthant n`. -/
theorem shuntForwardMap_isSymmOn :
    IsSymmOn (posOrthant n) (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) :=
  isSymmOn_iff.mpr fun _ hγ ↦
    shuntForwardMap_isSymm hd hshunt E hΓ hσ₁ hσ₂ (mem_posOrthant.mp hγ)

/-- The continuous shunt-electrode forward map is monotonically non-increasing in the Loewner
partial order on `posOrthant n`. -/
theorem shuntForwardMap_isLoewnerAntitoneOn :
    IsLoewnerAntitoneOn (posOrthant n) (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) :=
  isLoewnerAntitoneOn_iff.mpr fun _ hγ₀ _ _ hle ↦
    shuntForwardMap_antitone hd hshunt E hΓ hσ₁ hσ₂ (mem_posOrthant.mp hγ₀) hle

/-- The continuous shunt-electrode forward map is convex in the Loewner partial order on
`posOrthant n`. -/
theorem shuntForwardMap_isLoewnerConvexOn :
    IsLoewnerConvexOn (posOrthant n) (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) :=
  isLoewnerConvexOn_iff.mpr fun _ hγ₀ _ hγ₁ _ ht ↦
    shuntForwardMap_convex hd hshunt E hΓ hσ₁ hσ₂
      (mem_posOrthant.mp hγ₀) (mem_posOrthant.mp hγ₁) ht

/-- **Localized-potential directional derivative identity**: for any `γ ∈ posOrthant n`, partition
index `i : Fin n`, and applied current vector `I : Fin m → ℝ`, the quadratic form of the
directional Fréchet derivative of `shuntForwardMap` along `e'_i - e_i` equals the `L²(Γ_i)` trace
energy of `u_γ^{(I)}` minus the sum of its `L²(Γ_j)` trace energies over `j ≠ i`. -/
theorem shuntForwardMap_localized_potential_identity {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n)
    (i : Fin n) (I : Fin m → ℝ) :
    I ⬝ᵥ ((fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂) γ
        (negStdBasis n i - stdBasis n i)) *ᵥ I) =
      (∫ x, (robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x) ^ 2
        ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ i))) -
      ∑ j ∈ Finset.univ.erase i,
        ∫ x, (robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
            (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x) ^ 2
          ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ j)) := by
  let f : Fin n → ℝ := fun j ↦
    ∫ x, (robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
        (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x) ^ 2
      ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ j))
  rw [shuntForwardMap_fderiv_dotProduct hd hshunt E hΓ hσ₁ hσ₂ (mem_posOrthant.mp hγ)
    (negStdBasis n i - stdBasis n i) I I]
  have hsq : ∀ j : Fin n,
      (∫ x, robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x *
        robinTraceL hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
          (shuntSolution hd hshunt E hΓ hσ₁ hσ₂ γ I : W1p volume Ω 2) x
        ∂((euclideanSurfaceMeasure (Ω₁ : Set (EuclideanSpace ℝ (Fin d)))).restrict (Γ j))) =
        f j := fun j ↦
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
  simp_rw [hsq]
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ (negStdBasis n i - stdBasis n i) j * f j) (Finset.mem_univ i)]
  have hi : (negStdBasis n i - stdBasis n i) i * f i = -f i := by
    simp [negStdBasis_self, stdBasis_self]
  have herase : ∑ j ∈ Finset.univ.erase i, (negStdBasis n i - stdBasis n i) j * f j =
      ∑ j ∈ Finset.univ.erase i, f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [negStdBasis_ne hne, stdBasis_ne hne]
  rw [hi, herase]
  ring

end ContinuousMainTheorems

section ContinuousInverseCriteria

private lemma attach_quotient_bound {n m : ℕ} {a b lam : ℝ}
    {F : (Fin n → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (h : 0 < lam ∧
      (∀ γ ∈ box n a b, Function.Injective (fderiv ℝ F γ) ∧
        ∀ v : Fin n → ℝ, lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖) ∧
      Set.InjOn F (box n a b) ∧
      (∀ γ₁ ∈ box n a b, ∀ γ₂ ∈ box n a b, lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖)) :
    0 < lam ∧
      (∀ γ ∈ box n a b, Function.Injective (fderiv ℝ F γ) ∧
        (∀ v : Fin n → ℝ, lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖) ∧
        (∀ v : Fin n → ℝ, v ≠ 0 → lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖)) ∧
      Set.InjOn F (box n a b) ∧
      (∀ γ₁ ∈ box n a b, ∀ γ₂ ∈ box n a b, lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖) :=
  ⟨h.1, fun γ hγ ↦ ⟨(h.2.1 γ hγ).1, (h.2.1 γ hγ).2, fun v hv ↦
    (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr ((h.2.1 γ hγ).2 v)⟩, h.2.2⟩

/-- **Finite-grid uniqueness and inverse Lipschitz stability for the shunt electrode model**:
for resolution `2 ≤ n`, electrode count `2 ≤ m`, positive conductivities `0 < σ₁`, `0 < σ₂`, and
lower parameter bound `0 < a` (no hypothesis `a < b` is needed, as `0 < lam` holds unconditionally
from the finite grid and the box conclusions hold vacuously when `b < a`), if
`fderiv ℝ (shuntForwardMap ...) (evalPoint n a 1 j k) (testDir n a b 1 j) ⋠ 0` for all
`j : Fin n` and `k ∈ {2, ..., uniqStepBound a b}`, then `0 < lam`, `fderiv ℝ F γ` is injective on
`box n a b` with lower bound `lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖` (`lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖` for
`v ≠ 0`), and `F` is injective on `box n a b` with `lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖`. -/
theorem uniqshunt {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (uniqStepBound a b),
      ¬ (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂)
        (evalPoint n a 1 j k) (testDir n a b 1 j) ≤ 0)) :
    let F := shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂
    let lam := uniqStabilityConst (by omega) (by omega)
      (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂) a b ha
    0 < lam ∧
      (∀ γ ∈ box n a b, Function.Injective (fderiv ℝ F γ) ∧
        (∀ v : Fin n → ℝ, lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖) ∧
        (∀ v : Fin n → ℝ, v ≠ 0 → lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖)) ∧
      Set.InjOn F (box n a b) ∧
      (∀ γ₁ ∈ box n a b, ∀ γ₂ ∈ box n a b, lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖) :=
  attach_quotient_bound <| uniqshunt2 hn hm ha
    ((shuntForwardMap_contDiffOn_posOrthant hd hshunt E hΓ hσ₁ hσ₂).of_le le_top)
    (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerAntitoneOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerConvexOn hd hshunt E hΓ hσ₁ hσ₂) hgrid

/-- **Converse monotonicity for `shuntForwardMap` on `box n a b`**: under the `C = n - 1`
finite-grid condition with `convexStepBound n a b`, if `x, y ∈ box n a b` are distinct and
`shuntForwardMap ... y ≤ shuntForwardMap ... x`, then `0 < ∑ i, (y i - x i)`. -/
theorem shuntForwardMap_converse_monotonicity {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {x y : Fin n → ℝ} (hx : x ∈ box n a b) (hy : y ∈ box n a b) (hne : x ≠ y)
    (hloew : shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ y ≤
      shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ x) :
    0 < ∑ i, (y i - x i) :=
  converse_monotonicity_on_box hn hm ha
    ((shuntForwardMap_contDiffOn_posOrthant hd hshunt E hΓ hσ₁ hσ₂).of_le le_top)
    (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerAntitoneOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerConvexOn hd hshunt E hΓ hσ₁ hσ₂)
    hgrid hx hy hne hloew

/-- **Noiseless convex semidefinite reconstruction for `shuntForwardMap`**: under the `C = n - 1`
finite-grid condition with `convexStepBound n a b`, every true parameter `γhat ∈ box n a b` is the
unique minimizer of `∑ i, γ i` over `{γ ∈ box n a b | shuntForwardMap ... γ ≤ F γhat}`. -/
theorem shuntForwardMap_mainsemidefishunt_a {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) :
    let F := shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂
    let S := {γ ∈ box n a b | F γ ≤ F γhat}
    IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γhat ∧
      ∀ γ ∈ S, IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) S γ → γ = γhat :=
  mainsemidefishunt_a hn hm ha
    ((shuntForwardMap_contDiffOn_posOrthant hd hshunt E hΓ hσ₁ hσ₂).of_le le_top)
    (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerAntitoneOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerConvexOn hd hshunt E hΓ hσ₁ hσ₂)
    hgrid hγhat

/-- **Noisy convex semidefinite reconstruction for `shuntForwardMap`**: under the `C = n - 1`
finite-grid condition with `convexStepBound n a b`, for any `γhat ∈ box n a b`, noise bound `δ : ℝ`
(note `0 ≤ δ` follows automatically from `‖F γhat - Yδ‖ ≤ δ`, so `0 < δ` is omitted), and symmetric
measurement `Yδ` with `‖F γhat - Yδ‖ ≤ δ`, the relaxed feasible set
`{γ ∈ box n a b | F γ ≤ Yδ + δ • 1}` attains a minimum of `∑ i, γ i` and every minimizer `γδ`
satisfies `‖γhat - γδ‖ ≤ 2 * δ * (n - 1) / lam`. -/
theorem shuntForwardMap_mainsemidefishunt_b {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) {δ : ℝ}
    {Yδ : Matrix (Fin m) (Fin m) ℝ} (hYδ_symm : Yδ.IsSymm)
    (hnoise : ‖shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂ γhat - Yδ‖ ≤ δ) :
    let F := shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂
    let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
    let S := {γ ∈ box n a b | F γ ≤ Yupper}
    let lam := convexStabilityConst hn (by omega)
      (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂) a b ha
    (∃ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ) ∧
      ∀ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ →
        ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam :=
  mainsemidefishunt_b hn hm ha
    ((shuntForwardMap_contDiffOn_posOrthant hd hshunt E hΓ hσ₁ hσ₂).of_le le_top)
    (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerAntitoneOn hd hshunt E hΓ hσ₁ hσ₂)
    (shuntForwardMap_isLoewnerConvexOn hd hshunt E hΓ hσ₁ hσ₂)
    hgrid hγhat hYδ_symm hnoise

/-- **Combined convex semidefinite reconstruction, uniqueness, and stability for the shunt
electrode model**: for `2 ≤ n`, `2 ≤ m`, positive conductivities `0 < σ₁`, `0 < σ₂`, and `0 < a`
(omitting unused `a < b` and `0 < δ` hypotheses), if the `C = n - 1` finite-grid criterion holds up
to `convexStepBound n a b`, then with `lam = convexStabilityConst`:
1. `0 < lam`, `fderiv ℝ F γ` is injective on `box n a b` with lower bound
   `lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖` (`lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖` for `v ≠ 0`), and `F` is
   injective on `box n a b` with `lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖`;
2. Every `γhat ∈ box n a b` is the unique minimizer of `∑ i, γ i` over
   `{γ ∈ box n a b | F γ ≤ F γhat}`;
3. For every `γhat ∈ box n a b` and symmetric `Yδ` with `‖F γhat - Yδ‖ ≤ δ`, the relaxed convex
   problem over `{γ ∈ box n a b | F γ ≤ Yδ + δ • 1}` attains a minimum and every minimizer `γδ`
   satisfies `‖γhat - γδ‖ ≤ 2 * δ * (n - 1) / lam`. -/
theorem mainsemidefishunt {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    (E : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0)) :
    let F := shuntForwardMap hd hshunt E hΓ hσ₁ hσ₂
    let lam := convexStabilityConst hn (by omega)
      (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂) a b ha
    (0 < lam ∧
      (∀ γ ∈ box n a b, Function.Injective (fderiv ℝ F γ) ∧
        (∀ v : Fin n → ℝ, lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖) ∧
        (∀ v : Fin n → ℝ, v ≠ 0 → lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖)) ∧
      Set.InjOn F (box n a b) ∧
      (∀ γ₁ ∈ box n a b, ∀ γ₂ ∈ box n a b, lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖)) ∧
    (∀ γhat ∈ box n a b,
      let S := {γ ∈ box n a b | F γ ≤ F γhat}
      IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γhat ∧
        ∀ γ ∈ S, IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) S γ → γ = γhat) ∧
    (∀ γhat ∈ box n a b, ∀ {δ : ℝ} {Yδ : Matrix (Fin m) (Fin m) ℝ}, Yδ.IsSymm →
      ‖F γhat - Yδ‖ ≤ δ →
      let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
      let S := {γ ∈ box n a b | F γ ≤ Yupper}
      (∃ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ) ∧
        ∀ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ →
          ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam) :=
  ⟨attach_quotient_bound <| convex_criterion_uniqshunt2 hn hm ha
      ((shuntForwardMap_contDiffOn_posOrthant hd hshunt E hΓ hσ₁ hσ₂).of_le le_top)
      (shuntForwardMap_isSymmOn hd hshunt E hΓ hσ₁ hσ₂)
      (shuntForwardMap_isLoewnerAntitoneOn hd hshunt E hΓ hσ₁ hσ₂)
      (shuntForwardMap_isLoewnerConvexOn hd hshunt E hΓ hσ₁ hσ₂) hgrid,
    fun _ hγhat ↦ shuntForwardMap_mainsemidefishunt_a hn hm hd hshunt E hΓ hσ₁ hσ₂ ha hgrid hγhat,
    fun _ hγhat _ _ hYδ hnoise ↦
      shuntForwardMap_mainsemidefishunt_b hn hm hd hshunt E hΓ hσ₁ hσ₂ ha hgrid hγhat hYδ hnoise⟩

end ContinuousInverseCriteria

/-! ### Part 2: Galerkin Finite-Element Discretization Bridge -/

section GalerkinAssembly

private lemma dotProduct_matrixOfBilin_mulVec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : ℕ} (b : V →L[ℝ] V →L[ℝ] ℝ) (Λ : Fin D → V) (c v : Fin D → ℝ) :
    c ⬝ᵥ (Matrix.of (fun i j ↦ b (Λ i) (Λ j)) *ᵥ v) =
      b (∑ i : Fin D, c i • Λ i) (∑ j : Fin D, v j • Λ j) := by
  rw [_root_.map_sum b (fun i ↦ c i • Λ i) Finset.univ, FunLike.coe_sum, Finset.sum_apply,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_smul b (c i) (Λ i), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sum,
    Matrix.mulVec, dotProduct]
  refine congrArg (c i * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]

private lemma dotProduct_discretizedSystemMatrix_bilin {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D n : ℕ} (b₀ : V →L[ℝ] V →L[ℝ] ℝ) (b : Fin n → V →L[ℝ] V →L[ℝ] ℝ)
    (Λ : Fin D → V) (γ : Fin n → ℝ) (c v : Fin D → ℝ) :
    c ⬝ᵥ (discretizedSystemMatrix (Matrix.of fun i j ↦ b₀ (Λ i) (Λ j))
        (fun k ↦ Matrix.of fun i j ↦ b k (Λ i) (Λ j)) γ *ᵥ v) =
      (b₀ + ∑ k : Fin n, γ k • b k) (∑ i : Fin D, c i • Λ i) (∑ j : Fin D, v j • Λ j) := by
  have hsum_mulVec : ∀ (f : Fin n → Matrix (Fin D) (Fin D) ℝ),
      c ⬝ᵥ ((∑ k : Fin n, f k) *ᵥ v) = ∑ k : Fin n, c ⬝ᵥ (f k *ᵥ v) := by
    intro f
    classical
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_insert hk]
  rw [discretizedSystemMatrix_def, Matrix.add_mulVec, dotProduct_add, hsum_mulVec,
    dotProduct_matrixOfBilin_mulVec, add_apply, add_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_matrixOfBilin_mulVec,
    smul_apply, smul_apply, smul_eq_mul]

private lemma exists_sum_smul_of_mem_span_range {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : ℕ} (Λ : Fin D → V) {v : V} (hv : v ∈ Submodule.span ℝ (Set.range Λ)) :
    ∃ w : Fin D → ℝ, ∑ j : Fin D, w j • Λ j = v := by
  classical
  let L : (Fin D → ℝ) →ₗ[ℝ] V :=
    { toFun := fun w ↦ ∑ j : Fin D, w j • Λ j
      map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hsub : Set.range Λ ⊆ (LinearMap.range L : Set V) := by
    rintro _ ⟨j₀, rfl⟩
    exact ⟨Pi.single j₀ 1, by simp [L, Pi.single_apply]⟩
  exact Submodule.span_le.mpr hsub hv

private lemma galerkin_variational_aux {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D m : ℕ} (b : V →L[ℝ] V →L[ℝ] ℝ) (hb_symm : ∀ u w : V, b u w = b w u)
    (f : V →L[ℝ] ℝ) (Λ : Fin D → V) {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.PosDef)
    (hsys : ∀ c w : Fin D → ℝ,
      c ⬝ᵥ (A *ᵥ w) = b (∑ i : Fin D, c i • Λ i) (∑ j : Fin D, w j • Λ j))
    {P : Matrix (Fin D) (Fin m) ℝ} (I : Fin m → ℝ)
    (hload : ∀ w : Fin D → ℝ, w ⬝ᵥ (P *ᵥ I) = f (∑ j : Fin D, w j • Λ j))
    {v : V} (hv : v ∈ Submodule.span ℝ (Set.range Λ)) :
    b (∑ i : Fin D, (A⁻¹ *ᵥ (P *ᵥ I)) i • Λ i) v = f v := by
  obtain ⟨w, rfl⟩ := exists_sum_smul_of_mem_span_range Λ hv
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  rw [hb_symm, ← hsys, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec,
    hload]

private lemma discretizedForwardMap_mulVec_apply_aux {D n m : ℕ}
    (B₀ : Matrix (Fin D) (Fin D) ℝ) (B : Fin n → Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin m) ℝ) (γ : Fin n → ℝ) (I : Fin m → ℝ) (k : Fin m) :
    (discretizedForwardMap B₀ B P γ *ᵥ I) k =
      (Pᵀ *ᵥ ((discretizedSystemMatrix B₀ B γ)⁻¹ *ᵥ (P *ᵥ I))) k := by
  rw [discretizedForwardMap_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma transpose_mulVec_eq_eval_sum {V : Type*} [AddCommMonoid V] [Module ℝ V]
    [TopologicalSpace V] {D m : ℕ} (g : Fin m → V →L[ℝ] ℝ) (Λ : Fin D → V) (c : Fin D → ℝ)
    (k : Fin m) :
    ((Matrix.of fun i j ↦ g j (Λ i))ᵀ *ᵥ c) k = g k (∑ i : Fin D, c i • Λ i) := by
  rw [map_sum]
  change ∑ i : Fin D, (Matrix.of fun i j ↦ g j (Λ i))ᵀ k i * c i = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hshunt : IsShuntDomain Ω Ω₁) {m n D : ℕ}
  {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}

/-- Galerkin conductivity stiffness matrix `B₀ : Matrix (Fin D) (Fin D) ℝ` with entries
`(B₀)_{i, j} = ∫_Ω σ ⟪∇Λ_i, ∇Λ_j⟫ dx` for `Λ : Fin D → H¹_□(Ω)`. -/
def galerkinStiffnessMatrix (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂ (Λ i) (Λ j)

theorem galerkinStiffnessMatrix_def (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ =
      Matrix.of fun i j ↦
        conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂
          (Λ i) (Λ j) := by rfl

@[simp, grind =]
theorem galerkinStiffnessMatrix_apply (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (i j : Fin D) :
    galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ i j =
      conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂ (Λ i) (Λ j) := by rfl

/-- Symmetry of the Galerkin stiffness matrix `galerkinStiffnessMatrix`. -/
theorem galerkinStiffnessMatrix_isSymm (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [galerkinStiffnessMatrix_apply, conductivityOnShunt_apply]
  exact conductivityForm_symm Ω Ω₁ σ₁ σ₂ (Λ j : W1p volume Ω 2) (Λ i : W1p volume Ω 2)

/-- Positive semidefiniteness of `galerkinStiffnessMatrix` for `0 ≤ σ₁`, `0 ≤ σ₂`. -/
theorem galerkinStiffnessMatrix_posSemidef {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (galerkinStiffnessMatrix_isSymm hd hshunt σ₁ σ₂ Λ),
      fun c ↦ ?_⟩
  rw [star_trivial]
  exact ((dotProduct_matrixOfBilin_mulVec
    (conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂) Λ c c).trans
    (conductivityOnShunt_apply hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂ _ _)).symm ▸
    ((mul_nonneg (le_min hσ₁ hσ₂) (sq_nonneg _)).trans (conductivityForm_self_ge Ω Ω₁ σ₁ σ₂ _))

/-- Galerkin Robin boundary mass matrices `B : Fin n → Matrix (Fin D) (Fin D) ℝ` with entries
`(B_k)_{i, j} = ∫_{Γ_k} Λ_i Λ_j ds` for `Λ : Fin D → H¹_□(Ω)`. -/
def galerkinRobinMatrix (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (k : Fin n) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ boundaryRobinOnShunt hd hshunt.isBoundedLipschitzDomain_outer
    hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ k) (Λ i) (Λ j)

theorem galerkinRobinMatrix_def (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (k : Fin n) :
    galerkinRobinMatrix hd hshunt Γ Λ k =
      Matrix.of fun i j ↦ boundaryRobinOnShunt hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ k) (Λ i) (Λ j) := by rfl

@[simp, grind =]
theorem galerkinRobinMatrix_apply (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (k : Fin n) (i j : Fin D) :
    galerkinRobinMatrix hd hshunt Γ Λ k i j =
      boundaryRobinOnShunt hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ k) (Λ i) (Λ j) := by rfl

/-- Symmetry of each Galerkin Robin boundary matrix `galerkinRobinMatrix ... k`. -/
theorem galerkinRobinMatrix_isSymm (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (k : Fin n) :
    (galerkinRobinMatrix hd hshunt Γ Λ k).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [galerkinRobinMatrix_apply, boundaryRobinOnShunt_apply]
  exact boundaryRobinForm_symm hd hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer
    (Γ k) (Λ j : W1p volume Ω 2) (Λ i : W1p volume Ω 2)

/-- Positive semidefiniteness of each Galerkin Robin boundary matrix `galerkinRobinMatrix ... k`. -/
theorem galerkinRobinMatrix_posSemidef (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (k : Fin n) :
    (galerkinRobinMatrix hd hshunt Γ Λ k).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (galerkinRobinMatrix_isSymm hd hshunt Γ Λ k), fun c ↦ ?_⟩
  rw [star_trivial]
  exact ((dotProduct_matrixOfBilin_mulVec
    (boundaryRobinOnShunt hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ k)) Λ c c).trans
    (boundaryRobinOnShunt_apply hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ k) _ _)).symm ▸
    (boundaryRobinForm_self_nonneg hd hshunt.isBoundedLipschitzDomain_inner
      hshunt.inner_le_outer (Γ k) _)

/-- Galerkin electrode load matrix `P : Matrix (Fin D) (Fin m) ℝ` whose `(i, k)` entry is the
constant electrode trace voltage `electrodeVoltageL ... k (Λ i)` of basis element `Λ i` on `E k`. -/
def galerkinLoadMatrix
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    Matrix (Fin D) (Fin m) ℝ :=
  Matrix.of fun i k ↦ electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E k (Λ i)

theorem galerkinLoadMatrix_def
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    galerkinLoadMatrix hd hshunt Λ =
      Matrix.of fun i k ↦
        electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E k (Λ i) := by rfl

@[simp, grind =]
theorem galerkinLoadMatrix_apply
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (i : Fin D) (k : Fin m) :
    galerkinLoadMatrix hd hshunt Λ i k =
      electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E k (Λ i) := by rfl

/-- Galerkin discretized shunt-electrode forward operator
`γ ↦ Pᵀ * (B₀ + ∑ k, γ k • B k)⁻¹ * P` associated to `Λ : Fin D → H¹_□(Ω)`. -/
def galerkinForwardMap (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (γ : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  discretizedForwardMap (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
    (galerkinRobinMatrix hd hshunt Γ Λ) (galerkinLoadMatrix hd hshunt Λ) γ

theorem galerkinForwardMap_def (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ =
      discretizedForwardMap (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
        (galerkinRobinMatrix hd hshunt Γ Λ) (galerkinLoadMatrix hd hshunt Λ) := by rfl

@[simp, grind =]
theorem galerkinForwardMap_apply (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (γ : Fin n → ℝ) :
    galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ =
      discretizedForwardMap (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
        (galerkinRobinMatrix hd hshunt Γ Λ) (galerkinLoadMatrix hd hshunt Λ) γ := by rfl

/-- **Galerkin bilinear-form identity**: the quadratic/bilinear pairing of
`discretizedSystemMatrix B₀ B γ` on coefficient vectors `c, v : Fin D → ℝ` equals
`shuntBilinearForm` evaluated on `∑ i, c i • Λ i` and `∑ j, v j • Λ j`. -/
theorem dotProduct_galerkinSystemMatrix_mulVec (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (σ₁ σ₂ : ℝ) (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (γ : Fin n → ℝ) (c v : Fin D → ℝ) :
    c ⬝ᵥ (discretizedSystemMatrix (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
        (galerkinRobinMatrix hd hshunt Γ Λ) γ *ᵥ v) =
      shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
        hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
        (∑ i : Fin D, c i • Λ i) (∑ j : Fin D, v j • Λ j) :=
  (dotProduct_discretizedSystemMatrix_bilin
    (conductivityOnShunt hd hshunt.isBoundedLipschitzDomain_outer E Ω₁ σ₁ σ₂)
    (fun k ↦ boundaryRobinOnShunt hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E (Γ k))
    Λ γ c v).trans
    (DFunLike.congr_fun
      (DFunLike.congr_fun
        (shuntBilinearForm_def hd hshunt.isBoundedLipschitzDomain_outer
          hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ).symm
        (∑ i : Fin D, c i • Λ i))
      (∑ j : Fin D, v j • Λ j))

/-- **Galerkin load-vector identity**: `c ⬝ᵥ (P *ᵥ I)` equals the applied-current forcing
functional `currentForcingL ... I` evaluated at `∑ i, c i • Λ i`. -/
theorem dotProduct_galerkinLoadMatrix_mulVec
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (c : Fin D → ℝ) (I : Fin m → ℝ) :
    c ⬝ᵥ (galerkinLoadMatrix hd hshunt Λ *ᵥ I) =
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I (∑ i : Fin D, c i • Λ i) := by
  rw [currentForcingL_apply]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change c i * ∑ k : Fin m, galerkinLoadMatrix hd hshunt Λ i k * I k =
    ∑ k : Fin m, I k * (c i * electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E k (Λ i))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [galerkinLoadMatrix_apply]
  ring

/-- **Strict positive definiteness of the Galerkin system matrix**: when `Λ` is linearly
independent in `shuntSubmodule`, `Γ` partitions `∂Ω₁`, `0 < σ₁`, `0 < σ₂`, and
`γ ∈ posOrthant n`, the Galerkin system matrix `B₀ + ∑ k, γ k • B k` is strictly positive
definite by coercivity of `shuntBilinearForm`. -/
theorem galerkinSystemMatrix_posDef_of_linearIndependent
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) :
    (discretizedSystemMatrix (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
      (galerkinRobinMatrix hd hshunt Γ Λ) γ).PosDef := by
  obtain ⟨C, hC_pos, hcoer⟩ :=
    isCoercive_shuntBilinearForm hd hshunt E hΓ hσ₁ hσ₂ (mem_posOrthant.mp hγ)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr
      (discretizedSystemMatrix_isSymm (galerkinStiffnessMatrix_isSymm hd hshunt σ₁ σ₂ Λ)
        (galerkinRobinMatrix_isSymm hd hshunt Γ Λ) γ), fun c hc ↦ ?_⟩
  rw [star_trivial, dotProduct_galerkinSystemMatrix_mulVec]
  let u : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E := ∑ i : Fin D, c i • Λ i
  have hu_ne : u ≠ 0 := fun hu0 ↦ hc (funext (Fintype.linearIndependent_iff.mp hΛ c hu0))
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  exact (by positivity : 0 < C * ‖u‖ * ‖u‖).trans_le (hcoer u)

/-- Finite-element Galerkin variational approximation `u_{γ, D}^{(I)} = ∑ i, c_i • Λ_i ∈ H¹_□(Ω)`
with coefficient vector `c = (B₀ + ∑ k, γ k • B k)⁻¹ *ᵥ (P *ᵥ I)`. -/
def galerkinSolution (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (γ : Fin n → ℝ) (I : Fin m → ℝ) :
    shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E :=
  let c := (discretizedSystemMatrix (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
    (galerkinRobinMatrix hd hshunt Γ Λ) γ)⁻¹ *ᵥ (galerkinLoadMatrix hd hshunt Λ *ᵥ I)
  ∑ i : Fin D, c i • Λ i

theorem galerkinSolution_def (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (γ : Fin n → ℝ) (I : Fin m → ℝ) :
    galerkinSolution hd hshunt Γ σ₁ σ₂ Λ γ I =
      ∑ i : Fin D, ((discretizedSystemMatrix (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
        (galerkinRobinMatrix hd hshunt Γ Λ) γ)⁻¹ *ᵥ
          (galerkinLoadMatrix hd hshunt Λ *ᵥ I)) i • Λ i := by rfl

/-- **Galerkin variational equation**: for linearly independent `Λ`, `γ ∈ posOrthant n`, and
applied current `I : Fin m → ℝ`, `galerkinSolution` satisfies
`b_γ(u_{γ, D}^{(I)}, v) = currentForcingL I v` for every `v ∈ Submodule.span ℝ (Set.range Λ)`. -/
theorem apply_galerkinSolution_eq
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n)
    (I : Fin m → ℝ) {v : shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hv : v ∈ Submodule.span ℝ (Set.range Λ)) :
    shuntBilinearForm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ
      (galerkinSolution hd hshunt Γ σ₁ σ₂ Λ γ I) v =
      currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I v :=
  galerkin_variational_aux _
    (shuntBilinearForm_symm hd hshunt.isBoundedLipschitzDomain_outer
      hshunt.isBoundedLipschitzDomain_inner hshunt.inner_le_outer E Γ σ₁ σ₂ γ)
    (currentForcingL hd hshunt.isBoundedLipschitzDomain_outer E I) Λ
    (galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ)
    (dotProduct_galerkinSystemMatrix_mulVec hd hshunt Γ σ₁ σ₂ Λ γ) I
    (fun w ↦ dotProduct_galerkinLoadMatrix_mulVec hd hshunt Λ w I) hv

/-- Action of `galerkinForwardMap` on any applied current vector `I : Fin m → ℝ` yields the vector
of electrode trace voltages of `galerkinSolution`. -/
theorem galerkinForwardMap_mulVec_apply
    (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    (γ : Fin n → ℝ) (I : Fin m → ℝ) (k : Fin m) :
    (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ *ᵥ I) k =
      electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E k
        (galerkinSolution hd hshunt Γ σ₁ σ₂ Λ γ I) :=
  (discretizedForwardMap_mulVec_apply_aux (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
    (galerkinRobinMatrix hd hshunt Γ Λ) (galerkinLoadMatrix hd hshunt Λ) γ I k).trans
    (transpose_mulVec_eq_eval_sum
      (electrodeVoltageL hd hshunt.isBoundedLipschitzDomain_outer E) Λ _ k)

end GalerkinAssembly

section GalerkinCalculusAndSDP

variable {d : ℕ} (hd : 0 < d) {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))}
  (hshunt : IsShuntDomain Ω Ω₁) {m n D : ℕ}
  {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}

/-- Symmetry of `galerkinForwardMap` at every parameter vector `γ : Fin n → ℝ`. -/
theorem galerkinForwardMap_isSymm (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) (γ : Fin n → ℝ) :
    (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ).IsSymm :=
  discretizedForwardMap_isSymm (galerkinLoadMatrix hd hshunt Λ)
    (galerkinStiffnessMatrix_isSymm hd hshunt σ₁ σ₂ Λ)
    (galerkinRobinMatrix_isSymm hd hshunt Γ Λ) γ

/-- Symmetry of `galerkinForwardMap` on `posOrthant n`. -/
theorem galerkinForwardMap_isSymmOn (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))) (σ₁ σ₂ : ℝ)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E) :
    IsSymmOn (posOrthant n) (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) :=
  isSymmOn_iff.mpr fun γ _ ↦ galerkinForwardMap_isSymm hd hshunt Γ σ₁ σ₂ Λ γ

/-- Positive semidefiniteness of `galerkinForwardMap` for `0 ≤ σ₁`, `0 ≤ σ₂`, and `0 ≤ γ`. -/
theorem galerkinForwardMap_posSemidef (Γ : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂)
    (Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E)
    {γ : Fin n → ℝ} (hγ : 0 ≤ γ) :
    (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ).PosSemidef :=
  discretizedForwardMap_posSemidef_of_nonneg (galerkinLoadMatrix hd hshunt Λ)
    (galerkinStiffnessMatrix_posSemidef hd hshunt hσ₁ hσ₂ Λ)
    (galerkinRobinMatrix_posSemidef hd hshunt Γ Λ) hγ

/-- Strict positive definiteness of `galerkinForwardMap` on `posOrthant n` when `Λ` is linearly
independent and `(galerkinLoadMatrix hd hshunt Λ).mulVec` is injective. -/
theorem galerkinForwardMap_posDef {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ)
    (hP : Function.Injective (galerkinLoadMatrix hd hshunt Λ).mulVec)
    {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) :
    (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ).PosDef :=
  discretizedForwardMap_posDef
    (galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ) hP

/-- Infinite differentiability (`ContDiffOn ℝ ⊤`) of `galerkinForwardMap` on `posOrthant n`. -/
theorem galerkinForwardMap_contDiffOn {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) :
    ContDiffOn ℝ ⊤ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) (posOrthant n) := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_contDiffOn _ _ _ fun _ hγ ↦
    galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ

/-- Exact Fréchet differentiability of `galerkinForwardMap` at every `γ ∈ posOrthant n`. -/
theorem galerkinForwardMap_hasFDerivAt {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) :
    HasFDerivAt (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ)
      (discretizedForwardDeriv (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
        (galerkinRobinMatrix hd hshunt Γ Λ) (galerkinLoadMatrix hd hshunt Λ) γ) γ := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_hasFDerivAt _ _ _
    (galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ)

/-- Exact Fréchet derivative matrix formula for `galerkinForwardMap` at `γ ∈ posOrthant n`. -/
theorem galerkinForwardMap_fderiv {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) (δ : Fin n → ℝ) :
    let B₀ := galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ
    let B := galerkinRobinMatrix hd hshunt Γ Λ
    let P := galerkinLoadMatrix hd hshunt Λ
    fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) γ δ =
      - ∑ i : Fin n, δ i • (Pᵀ * (discretizedSystemMatrix B₀ B γ)⁻¹ᵀ * B i *
        (discretizedSystemMatrix B₀ B γ)⁻¹ * P) := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_fderiv _ _ _
    (galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ) δ

/-- Non-positivity of the directional Fréchet derivative of `galerkinForwardMap` along `0 ≤ δ`. -/
theorem galerkinForwardMap_fderiv_nonpos {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n)
    {δ : Fin n → ℝ} (hδ : 0 ≤ δ) :
    fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) γ δ ≤ 0 := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_fderiv_nonpos _ _ _ (galerkinRobinMatrix_posSemidef hd hshunt Γ Λ)
    (fun _ hγ' ↦ galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ')
    hγ hδ

/-- Loewner antitonicity of `galerkinForwardMap` on `posOrthant n`. -/
theorem galerkinForwardMap_isLoewnerAntitoneOn {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) :
    IsLoewnerAntitoneOn (posOrthant n) (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_isLoewnerAntitoneOn _ _ _
    (galerkinRobinMatrix_posSemidef hd hshunt Γ Λ)
    (fun _ hγ ↦ galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ)

/-- First-order Loewner convexity inequality for `galerkinForwardMap` on `posOrthant n`. -/
theorem galerkinForwardMap_fderiv_le_sub {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {γ γ₀ : Fin n → ℝ} (hγ : γ ∈ posOrthant n)
    (hγ₀ : γ₀ ∈ posOrthant n) :
    fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) γ₀ (γ - γ₀) ≤
      galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ -
        galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ₀ := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_fderiv_le_sub _ _ _
    (fun _ hγ' ↦ galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ')
    hγ hγ₀

/-- Loewner convexity of `galerkinForwardMap` on `posOrthant n`. -/
theorem galerkinForwardMap_isLoewnerConvexOn {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) :
    IsLoewnerConvexOn (posOrthant n) (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ) := by
  rw [galerkinForwardMap_def]
  exact discretizedForwardMap_isLoewnerConvexOn _ _ _ fun _ hγ ↦
    galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ

/-- **Galerkin Schur-complement linear matrix inequality equivalence**: for `γ ∈ posOrthant n`,
`galerkinForwardMap ... γ ≤ Yhat` holds if and only if the `(D + m) × (D + m)` affine block matrix
`(∑ j, γ j • blockRobinMatrix (B j)) + blockDataMatrix B₀ P Yhat` is positive semidefinite. -/
theorem galerkinForwardMap_le_iff_block_posSemidef {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : IsFrontierPartition Ω₁ Γ) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) (Yhat : Matrix (Fin m) (Fin m) ℝ)
    {γ : Fin n → ℝ} (hγ : γ ∈ posOrthant n) :
    let B₀ := galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ
    let B := galerkinRobinMatrix hd hshunt Γ Λ
    let P := galerkinLoadMatrix hd hshunt Λ
    galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ ≤ Yhat ↔
      0 ≤ (∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)) + blockDataMatrix B₀ P Yhat :=
  discretizedForwardMap_le_iff_block_posSemidef _ _ _ Yhat
    (galerkinSystemMatrix_posDef_of_linearIndependent hd hshunt hΓ hσ₁ hσ₂ hΛ hγ)

end GalerkinCalculusAndSDP

section GalerkinInverseTheorems

private lemma galerkin_semidefinite_feasible_eq {n m D : ℕ} {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {a b : ℝ} (ha : 0 < a) (Y : Matrix (Fin m) (Fin m) ℝ) :
    {γ ∈ box n a b | galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ ≤ Y} =
      {γ ∈ box n a b |
        -(blockDataMatrix (galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ)
          (galerkinLoadMatrix hd hshunt Λ) Y) ≤
          ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (galerkinRobinMatrix hd hshunt Γ Λ j)} :=
  Set.ext fun γ ↦ and_congr_right fun hγ ↦
    (galerkinForwardMap_le_iff_block_posSemidef hd hshunt hΓ hσ₁ hσ₂ hΛ Y
      (box_subset_posOrthant ha hγ)).trans (by rw [neg_le_iff_add_nonneg', add_comm])

/-- **Galerkin finite-grid uniqueness and inverse Lipschitz stability**: under linear independence
of `Λ : Fin D → H¹_□(Ω)` and the `C = 1` finite-grid test up to `uniqStepBound a b`, `0 < lam`,
`fderiv ℝ (galerkinForwardMap ...) γ` is injective on `box n a b` with lower bound
`lam * ‖v‖ ≤ ‖fderiv ℝ ... γ v‖` (`lam ≤ ‖fderiv ℝ ... γ v‖ / ‖v‖` for `v ≠ 0`), and
`galerkinForwardMap` is injective on `box n a b` with `lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖`. -/
theorem galerkin_uniqshunt {n m D : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (uniqStepBound a b),
      ¬ (fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ)
        (evalPoint n a 1 j k) (testDir n a b 1 j) ≤ 0)) :
    let F := galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ
    let lam := uniqStabilityConst (by omega) (by omega)
      (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ) a b ha
    0 < lam ∧
      (∀ γ ∈ box n a b, Function.Injective (fderiv ℝ F γ) ∧
        (∀ v : Fin n → ℝ, lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖) ∧
        (∀ v : Fin n → ℝ, v ≠ 0 → lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖)) ∧
      Set.InjOn F (box n a b) ∧
      (∀ γ₁ ∈ box n a b, ∀ γ₂ ∈ box n a b, lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖) :=
  attach_quotient_bound <| uniqshunt2 hn hm ha
    ((galerkinForwardMap_contDiffOn hd hshunt hΓ hσ₁ hσ₂ hΛ).of_le le_top)
    (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ)
    (galerkinForwardMap_isLoewnerAntitoneOn hd hshunt hΓ hσ₁ hσ₂ hΛ)
    (galerkinForwardMap_isLoewnerConvexOn hd hshunt hΓ hσ₁ hσ₂ hΛ) hgrid

/-- **Galerkin noiseless linear semidefinite programming reconstruction**: under linear
independence of `Λ` and the `C = n - 1` finite-grid test up to `convexStepBound n a b`, every
`γhat ∈ box n a b` is the unique minimizer of `∑ i, γ i` over
`{γ ∈ box n a b | -(blockDataMatrix B₀ P (F γhat)) ≤ ∑ j, γ j • blockRobinMatrix (B j)}`. -/
theorem galerkin_mainsemidefishunt_a {n m D : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) :
    let B₀ := galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ
    let B := galerkinRobinMatrix hd hshunt Γ Λ
    let P := galerkinLoadMatrix hd hshunt Λ
    let Yhat := galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γhat
    let S := {γ ∈ box n a b |
      -(blockDataMatrix B₀ P Yhat) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
    IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γhat ∧
      ∀ γ ∈ S, IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) S γ → γ = γhat := by
  intro B₀ B P Yhat S
  have hS : {γ ∈ box n a b | galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ ≤ Yhat} = S :=
    galerkin_semidefinite_feasible_eq hd hshunt hΓ hσ₁ hσ₂ hΛ ha Yhat
  rw [← hS]
  exact mainsemidefishunt_a hn hm ha
    ((galerkinForwardMap_contDiffOn hd hshunt hΓ hσ₁ hσ₂ hΛ).of_le le_top)
    (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ)
    (galerkinForwardMap_isLoewnerAntitoneOn hd hshunt hΓ hσ₁ hσ₂ hΛ)
    (galerkinForwardMap_isLoewnerConvexOn hd hshunt hΓ hσ₁ hσ₂ hΛ) hgrid hγhat

/-- **Galerkin noisy linear semidefinite programming reconstruction**: under linear independence
of `Λ` and the `C = n - 1` finite-grid test up to `convexStepBound n a b`, for any
`γhat ∈ box n a b` and symmetric `Yδ` with `‖galerkinForwardMap ... γhat - Yδ‖ ≤ δ`, the linear
matrix inequality feasible set attains a minimum of `∑ i, γ i` and every minimizer `γδ` satisfies
`‖γhat - γδ‖ ≤ 2 * δ * (n - 1) / lam`. -/
theorem galerkin_mainsemidefishunt_b {n m D : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0))
    {γhat : Fin n → ℝ} (hγhat : γhat ∈ box n a b) {δ : ℝ}
    {Yδ : Matrix (Fin m) (Fin m) ℝ} (hYδ_symm : Yδ.IsSymm)
    (hnoise : ‖galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γhat - Yδ‖ ≤ δ) :
    let B₀ := galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ
    let B := galerkinRobinMatrix hd hshunt Γ Λ
    let P := galerkinLoadMatrix hd hshunt Λ
    let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
    let S := {γ ∈ box n a b |
      -(blockDataMatrix B₀ P Yupper) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
    let lam := convexStabilityConst hn (by omega)
      (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ) a b ha
    (∃ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ) ∧
      ∀ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ →
        ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam := by
  intro B₀ B P Yupper S lam
  have hS : {γ ∈ box n a b | galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ γ ≤ Yupper} = S :=
    galerkin_semidefinite_feasible_eq hd hshunt hΓ hσ₁ hσ₂ hΛ ha Yupper
  rw [← hS]
  exact mainsemidefishunt_b hn hm ha
    ((galerkinForwardMap_contDiffOn hd hshunt hΓ hσ₁ hσ₂ hΛ).of_le le_top)
    (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ)
    (galerkinForwardMap_isLoewnerAntitoneOn hd hshunt hΓ hσ₁ hσ₂ hΛ)
    (galerkinForwardMap_isLoewnerConvexOn hd hshunt hΓ hσ₁ hσ₂ hΛ) hgrid hγhat hYδ_symm hnoise

/-- **Combined Galerkin linear semidefinite programming reconstruction, uniqueness, and stability**:
under linear independence of `Λ` and the `C = n - 1` finite-grid test up to `convexStepBound n a b`
(omitting unused `a < b` and `0 < δ` hypotheses), `galerkinForwardMap` satisfies Fréchet-derivative
injectivity and uniform lower bounds, box injectivity and inverse Lipschitz stability, exact
noiseless recovery via the linear SDP, and explicit noisy recovery error bounds via the linear SDP.
-/
theorem galerkin_mainsemidefishunt {n m D : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {d : ℕ} (hd : 0 < d)
    {Ω Ω₁ : Opens (EuclideanSpace ℝ (Fin d))} (hshunt : IsShuntDomain Ω Ω₁)
    {E : Fin m → Set (EuclideanSpace ℝ (Fin d))}
    {Γ : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsFrontierPartition Ω₁ Γ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    {Λ : Fin D → shuntSubmodule hd hshunt.isBoundedLipschitzDomain_outer E}
    (hΛ : LinearIndependent ℝ Λ) {a b : ℝ} (ha : 0 < a)
    (hgrid : ∀ j : Fin n, ∀ k ∈ Finset.Icc 2 (convexStepBound n a b),
      ¬ (fderiv ℝ (galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ)
        (evalPoint n a ((n : ℝ) - 1) j k) (testDir n a b ((n : ℝ) - 1) j) ≤ 0)) :
    let B₀ := galerkinStiffnessMatrix hd hshunt σ₁ σ₂ Λ
    let B := galerkinRobinMatrix hd hshunt Γ Λ
    let P := galerkinLoadMatrix hd hshunt Λ
    let F := galerkinForwardMap hd hshunt Γ σ₁ σ₂ Λ
    let lam := convexStabilityConst hn (by omega)
      (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ) a b ha
    (0 < lam ∧
      (∀ γ ∈ box n a b, Function.Injective (fderiv ℝ F γ) ∧
        (∀ v : Fin n → ℝ, lam * ‖v‖ ≤ ‖fderiv ℝ F γ v‖) ∧
        (∀ v : Fin n → ℝ, v ≠ 0 → lam ≤ ‖fderiv ℝ F γ v‖ / ‖v‖)) ∧
      Set.InjOn F (box n a b) ∧
      (∀ γ₁ ∈ box n a b, ∀ γ₂ ∈ box n a b, lam * ‖γ₁ - γ₂‖ ≤ ‖F γ₁ - F γ₂‖)) ∧
    (∀ γhat ∈ box n a b,
      let Yhat := F γhat
      let S := {γ ∈ box n a b |
        -(blockDataMatrix B₀ P Yhat) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
      IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γhat ∧
        ∀ γ ∈ S, IsMinOn (fun γ' : Fin n → ℝ ↦ ∑ i, γ' i) S γ → γ = γhat) ∧
    (∀ γhat ∈ box n a b, ∀ {δ : ℝ} {Yδ : Matrix (Fin m) (Fin m) ℝ}, Yδ.IsSymm →
      ‖F γhat - Yδ‖ ≤ δ →
      let Yupper := Yδ + δ • (1 : Matrix (Fin m) (Fin m) ℝ)
      let S := {γ ∈ box n a b |
        -(blockDataMatrix B₀ P Yupper) ≤ ∑ j : Fin n, γ j • blockRobinMatrix (m := m) (B j)}
      (∃ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ) ∧
        ∀ γδ ∈ S, IsMinOn (fun γ : Fin n → ℝ ↦ ∑ i, γ i) S γδ →
          ‖γhat - γδ‖ ≤ 2 * δ * ((n : ℝ) - 1) / lam) :=
  ⟨attach_quotient_bound <| convex_criterion_uniqshunt2 hn hm ha
      ((galerkinForwardMap_contDiffOn hd hshunt hΓ hσ₁ hσ₂ hΛ).of_le le_top)
      (galerkinForwardMap_isSymmOn hd hshunt Γ σ₁ σ₂ Λ)
      (galerkinForwardMap_isLoewnerAntitoneOn hd hshunt hΓ hσ₁ hσ₂ hΛ)
      (galerkinForwardMap_isLoewnerConvexOn hd hshunt hΓ hσ₁ hσ₂ hΛ) hgrid,
    fun _ hγhat ↦ galerkin_mainsemidefishunt_a hn hm hd hshunt hΓ hσ₁ hσ₂ hΛ ha hgrid hγhat,
    fun _ hγhat _ _ hYδ hnoise ↦
      galerkin_mainsemidefishunt_b hn hm hd hshunt hΓ hσ₁ hσ₂ hΛ ha hgrid hγhat hYδ hnoise⟩

end GalerkinInverseTheorems

end Papers.arxiv_2411_00482
