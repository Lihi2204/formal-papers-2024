module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Anthony Weston, "Beyond trees:
   the metric geometry of subsets of weighted Hamming cubes", arXiv:2404.06684 (v2),
   https://arxiv.org/abs/2404.06684, DOI: https://doi.org/10.1007/s00010-025-01254-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import PaperLib.Topology.MetricSpace.NegativeType.GeneralizedRoundness
public import PaperLib.Topology.MetricSpace.NegativeType.PolygonalEquality
public import PaperLib.Topology.MetricSpace.NegativeType.QuadraticMConstant
public import PaperLib.Topology.MetricSpace.NegativeType.Ultrametric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import PaperLib.Topology.MetricSpace.NegativeType.Supremal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Background: $p$-Negative Type, Generalized Roundness, the $M$-Constant, and Polygonal Equalities

This module formalizes Section 2 (Sections 2.1–2.3) of Ian Doust and Anthony Weston, *Beyond
trees: the metric geometry of subsets of weighted Hamming cubes*, `arXiv:2404.06684v2`, proved
under standard Lean axioms:

1. **Cofactor sum (`cofSum`)**: definition, minor expansion on `Fin (m + 1)`, and the nonsingular
   inverse identity `A.det * ⟪Matrix.toEuclideanLin A⁻¹ 1, 1⟫_ℝ = cofSum A`.
2. **`p`-negative type, gap, generalized roundness, Sánchez, and Faver et al.**: enumerated
   quadratic form characterizations, `1`-negative type of `ℓ¹` subsets, the `p`-negative type gap
   extremal property, the Lennard–Tonge–Weston equivalence and interval theorem, Sánchez's minimum
   formula, Faver et al.'s ultrametric characterization, and the Li–Weston strict interval.
3. **Example 2.5 (`Ex25Space`)**: the 5-point metric space with parameter `α = 12 / 7` whose
   distance matrix is invertible while failing strict `1`-negative type (`wp(Ex25Space) = 1`),
   with exact formulas for `det (D_p)`, its first positive root, and `⟪D_p⁻¹ 1, 1⟫_ℝ`.
4. **The `M`-constant**: Doust–Wolf range and strict-inverse characterizations, the Nickolas–Wolf
   diameter bound on `ℓ¹`, equivalence of `IsUnit (distMatrix X).det` and strict `1`-negative type
   for finite subsets of `ℓ¹`, and the Kelleher–Miller–Osborne–Weston affine-independence theorem.
5. **Polygonal equalities**: finite-space zero-sum quadratic characterization, strict `p`-negative
   type equivalence, the polygonal-equality interval `[wp(X), ∞)`, and the `ℓ¹` kernel remark at
   `wp(X) = 1`.

## Main declarations

* `Papers.«arxiv-2404.06684».cofSum`, `Papers.«arxiv-2404.06684».cofSum_eq_sum_submatrix_det`,
  `Papers.«arxiv-2404.06684».det_mul_inner_inv_allOnes_eq_cofSum`.
* `Papers.«arxiv-2404.06684».p_neg_type_iff_enumerated`,
  `Papers.«arxiv-2404.06684».isPNegativeType_one_of_isometry_piLp`,
  `Papers.«arxiv-2404.06684».sanchez_supremal_formula`,
  `Papers.«arxiv-2404.06684».supremal_eq_top_iff_ultrametric`,
  `Papers.«arxiv-2404.06684».setOf_strictPNegativeType_eq_Ico`.
* `Papers.«arxiv-2404.06684».Ex25Space`, `Papers.«arxiv-2404.06684».distMatrix_ex25`,
  `Papers.«arxiv-2404.06684».det_pDistMatrix_ex25`,
  `Papers.«arxiv-2404.06684».det_pDistMatrix_ex25_root`,
  `Papers.«arxiv-2404.06684».inner_inv_pDistMatrix_ex25_allOnes`,
  `Papers.«arxiv-2404.06684».supremalPNegativeType_ex25`,
  `Papers.«arxiv-2404.06684».not_isStrictPNegativeType_one_ex25`,
  `Papers.«arxiv-2404.06684».isUnit_det_distMatrix_ex25`.
* `Papers.«arxiv-2404.06684».doustWolf_range_formula`,
  `Papers.«arxiv-2404.06684».doustWolf_strict_inv_formula`,
  `Papers.«arxiv-2404.06684».nickolasWolf_l1_diam_bound`,
  `Papers.«arxiv-2404.06684».isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp`,
  `Papers.«arxiv-2404.06684».isStrictPNegativeType_and_isUnit_det_of_affineIndependent_piLp`.
* `Papers.«arxiv-2404.06684».hasNontrivialPolygonalEquality_fintype_iff_paper`,
  `Papers.«arxiv-2404.06684».strictPNegativeType_iff_not_hasNontrivialPolygonalEquality`,
  `Papers.«arxiv-2404.06684».setOf_hasNontrivialPolygonalEquality_eq_Ici`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`), Section 2
(`main.tex` lines 241–520).
-/

public section

namespace Papers.arxiv_2404_06684

open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Cofactor Sum and Inverse All-Ones Pairing -/

/-- The cofactor sum `cof(A) = ∑ i, ∑ j, A.cofactor i j` of a square matrix `A`. -/
def cofSum {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) : R :=
  ∑ i : n, ∑ j : n, A.cofactor i j

theorem cofSum_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (A : Matrix n n R) :
    cofSum A = ∑ i : n, ∑ j : n, A.cofactor i j := by rfl

/-- Minor expansion of `cofSum` on `Fin (m + 1)`:
`cof(A) = ∑ i, ∑ j, (-1)^(i + j) * det(A_{i|j})`. -/
theorem cofSum_eq_sum_submatrix_det {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    cofSum A = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (-1 : R) ^ ((i : ℕ) + (j : ℕ)) * (A.submatrix i.succAbove j.succAbove).det := by
  rw [cofSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    A.cofactor_eq_sign_mul_minor_det i j

/-- For any invertible real square matrix `A`,
`det(A) * ⟪A⁻¹ 1, 1⟫_ℝ = cof(A)`. -/
theorem det_mul_inner_inv_allOnes_eq_cofSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hdet : IsUnit A.det) :
    A.det * ⟪Matrix.toEuclideanLin A⁻¹ (EuclideanSpace.allOnes n),
      EuclideanSpace.allOnes n⟫_ℝ = cofSum A := by
  have hne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  have hinner : ⟪Matrix.toEuclideanLin A⁻¹ (EuclideanSpace.allOnes n),
      EuclideanSpace.allOnes n⟫_ℝ = ∑ i : n, ∑ j : n, A⁻¹ i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, star_trivial, EuclideanSpace.ofLp_allOnes_apply, one_mul]
    change (A⁻¹.mulVec (EuclideanSpace.allOnes n).ofLp) i = ∑ j : n, A⁻¹ i j
    simp [Matrix.mulVec, dotProduct]
  have hswap : (∑ i : n, ∑ j : n, A.cofactor i j) = ∑ j : n, ∑ i : n, A.cofactor i j :=
    Finset.sum_comm
  rw [hinner, Finset.mul_sum, cofSum_def, hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul, Matrix.cofactor_apply]

/-- Division form of `det_mul_inner_inv_allOnes_eq_cofSum`:
`⟪A⁻¹ 1, 1⟫_ℝ = cof(A) / det(A)` when `IsUnit A.det`. -/
theorem inner_inv_allOnes_eq_cofSum_div_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hdet : IsUnit A.det) :
    ⟪Matrix.toEuclideanLin A⁻¹ (EuclideanSpace.allOnes n), EuclideanSpace.allOnes n⟫_ℝ =
      cofSum A / A.det := by
  have hne : A.det ≠ 0 := isUnit_iff_ne_zero.mp hdet
  exact eq_div_of_mul_eq hne (by rw [mul_comm, det_mul_inner_inv_allOnes_eq_cofSum A hdet])

/-! ### 2. `p`-Negative Type, Gap, Generalized Roundness, Sánchez, and Faver et al. -/

/-- Enumerated quadratic-form characterization of `p`-negative type on a finite pseudometric
space indexed by `x : Fin n ≃ X`. -/
theorem p_neg_type_iff_enumerated {p : ℝ} {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (x : Fin n ≃ X) :
    Metric.IsPNegativeType p X ↔
      ∀ ξ : Fin n → ℝ, (∑ i : Fin n, ξ i = 0) →
        ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * ξ i * ξ j ≤ 0 := by
  let _ : Fintype X := Fintype.ofEquiv (Fin n) x
  rw [Metric.isPNegativeType_fintype_iff]
  refine ⟨fun h ξ hξ ↦ ?_, fun h η hη ↦ ?_⟩
  · let η : EuclideanSpace ℝ X := WithLp.toLp 2 (fun y ↦ ξ (x.symm y))
    have hη_mem : η ∈ EuclideanSpace.zeroSumSubmodule X := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
      change ∑ y : X, ξ (x.symm y) = 0
      rw [x.symm.sum_comp]
      exact hξ
    have hle := h η hη_mem
    rw [Metric.inner_pDistLin_self] at hle
    have hsum : (∑ a : X, ∑ b : X, Metric.distPow p a b * η.ofLp a * η.ofLp b) =
        ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * ξ i * ξ j := by
      rw [← x.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← x.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [η]
    rwa [← hsum]
  · have hsum : ∑ i : Fin n, η.ofLp (x i) = 0 := by
      rw [x.sum_comp]
      exact EuclideanSpace.mem_zeroSumSubmodule_iff.mp hη
    have hle := h (fun i ↦ η.ofLp (x i)) hsum
    rw [Metric.inner_pDistLin_self]
    have hrew : (∑ a : X, ∑ b : X, Metric.distPow p a b * η.ofLp a * η.ofLp b) =
        ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * η.ofLp (x i) * η.ofLp (x j) := by
      rw [← x.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ (x.sum_comp _).symm
    rwa [hrew]

/-- Enumerated quadratic-form characterization of strict `p`-negative type on a finite
pseudometric space indexed by `x : Fin n ≃ X`. -/
theorem strict_p_neg_type_iff_enumerated {p : ℝ} {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (x : Fin n ≃ X) :
    Metric.IsStrictPNegativeType p X ↔
      ∀ ξ : Fin n → ℝ, (∑ i : Fin n, ξ i = 0) → ξ ≠ 0 →
        ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * ξ i * ξ j < 0 := by
  let _ : Fintype X := Fintype.ofEquiv (Fin n) x
  rw [Metric.isStrictPNegativeType_fintype_iff]
  refine ⟨fun h ξ hξ hne ↦ ?_, fun h η hη hne ↦ ?_⟩
  · let η : EuclideanSpace ℝ X := WithLp.toLp 2 (fun y ↦ ξ (x.symm y))
    have hη_mem : η ∈ EuclideanSpace.zeroSumSubmodule X := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
      change ∑ y : X, ξ (x.symm y) = 0
      rw [x.symm.sum_comp]
      exact hξ
    have hη_ne : η ≠ 0 := fun h0 ↦ hne <| funext fun i ↦ by
      have hi : η.ofLp (x i) = 0 := by rw [h0]; rfl
      simpa [η] using hi
    have hlt := h η hη_mem hη_ne
    rw [Metric.inner_pDistLin_self] at hlt
    have hsum : (∑ a : X, ∑ b : X, Metric.distPow p a b * η.ofLp a * η.ofLp b) =
        ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * ξ i * ξ j := by
      rw [← x.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← x.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [η]
    rwa [← hsum]
  · have hsum : ∑ i : Fin n, η.ofLp (x i) = 0 := by
      rw [x.sum_comp]
      exact EuclideanSpace.mem_zeroSumSubmodule_iff.mp hη
    have hne' : (fun i ↦ η.ofLp (x i)) ≠ 0 := fun h0 ↦ hne <| by
      ext y
      have hy : η.ofLp (x (x.symm y)) = 0 := congrFun h0 (x.symm y)
      simpa using hy
    have hlt := h (fun i ↦ η.ofLp (x i)) hsum hne'
    rw [Metric.inner_pDistLin_self]
    have hrew : (∑ a : X, ∑ b : X, Metric.distPow p a b * η.ofLp a * η.ofLp b) =
        ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * η.ofLp (x i) * η.ofLp (x j) := by
      rw [← x.sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ (x.sum_comp _).symm
    rwa [hrew]

/-- Enumerated `rpow` form of `p`-negative type for `p > 0`. -/
theorem p_neg_type_iff_enumerated_rpow {p : ℝ} (hp : 0 < p) {X : Type*} [PseudoMetricSpace X]
    {n : ℕ} (x : Fin n ≃ X) :
    Metric.IsPNegativeType p X ↔
      ∀ ξ : Fin n → ℝ, (∑ i : Fin n, ξ i = 0) →
        ∑ i : Fin n, ∑ j : Fin n, dist (x i) (x j) ^ p * ξ i * ξ j ≤ 0 := by
  simp_rw [← Metric.distPow_of_pos hp]
  exact p_neg_type_iff_enumerated x

/-- Enumerated `rpow` form of strict `p`-negative type for `p > 0`. -/
theorem strict_p_neg_type_iff_enumerated_rpow {p : ℝ} (hp : 0 < p) {X : Type*}
    [PseudoMetricSpace X] {n : ℕ} (x : Fin n ≃ X) :
    Metric.IsStrictPNegativeType p X ↔
      ∀ ξ : Fin n → ℝ, (∑ i : Fin n, ξ i = 0) → ξ ≠ 0 →
        ∑ i : Fin n, ∑ j : Fin n, dist (x i) (x j) ^ p * ξ i * ξ j < 0 := by
  simp_rw [← Metric.distPow_of_pos hp]
  exact strict_p_neg_type_iff_enumerated x

/-- Fact (i) (`main.tex` line 277): every pseudometric space embedding isometrically into `ℓ¹(ι)`
has `1`-negative type. -/
theorem isPNegativeType_one_of_isometry_piLp {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f) : Metric.IsPNegativeType 1 X :=
  hf.isPNegativeType (Metric.isPNegativeType_one_piLp_real ι)

/-- Every subset of `(ℝ^ι, ‖·‖₁)` has `1`-negative type. -/
theorem isPNegativeType_one_subset_piLp {ι : Type*} [Fintype ι]
    (S : Set (PiLp 1 (fun _ : ι ↦ ℝ))) : Metric.IsPNegativeType 1 S :=
  isPNegativeType_one_of_isometry_piLp isometry_subtype_coe

/-- The `p`-negative type gap `Γ_p(X)` is the greatest nonnegative constant satisfying
`Γ * ‖ξ‖₁² + 2 * ⟪D_p ξ, ξ⟫_ℝ ≤ 0` on `F₀(X)` (`\label{p-gap}`). -/
theorem isGreatest_pNegativeTypeGap {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nontrivial X]
    {p : ℝ} (hp : Metric.IsPNegativeType p X) :
    IsGreatest {Γ : ℝ | 0 ≤ Γ ∧ ∀ ξ ∈ EuclideanSpace.zeroSumSubmodule X,
      Γ * (∑ x : X, |ξ.ofLp x|) ^ 2 + 2 * ⟪Metric.pDistLin p X ξ, ξ⟫_ℝ ≤ 0}
      (Metric.pNegativeTypeGap p X) :=
  ⟨⟨Metric.pNegativeTypeGap_nonneg p X, fun _ hξ ↦
      Metric.pNegativeTypeGap_mul_sum_abs_sq_add_le_zero hp hξ⟩,
    fun _ hΓ ↦ Metric.le_pNegativeTypeGap_of_forall hΓ.2⟩

/-- Lennard–Tonge–Weston theorem (i) (`\label{intervals}`): for `p ≥ 0`, `p`-negative type is
equivalent to generalized roundness `p`. -/
theorem pNegativeType_iff_hasGeneralizedRoundness {X : Type*} [PseudoMetricSpace X] {p : ℝ}
    (hp : 0 ≤ p) : Metric.IsPNegativeType p X ↔ Metric.HasGeneralizedRoundness p X :=
  Metric.isPNegativeType_iff_hasGeneralizedRoundness hp

/-- Lennard–Tonge–Weston theorem (ii), finite case (`\label{intervals}`): when `wp(X) < ∞`, the
set of generalized roundness exponents is `[0, wp(X)]`. -/
theorem hasGeneralizedRoundness_interval_Icc {X : Type*} [PseudoMetricSpace X]
    (h : Metric.maximalGeneralizedRoundness X ≠ ⊤) :
    {p : ℝ | 0 ≤ p ∧ Metric.HasGeneralizedRoundness p X} =
      Set.Icc 0 (Metric.maximalGeneralizedRoundness X).toReal :=
  Metric.setOf_hasGeneralizedRoundness_eq_Icc h

/-- Lennard–Tonge–Weston theorem (ii), infinite case (`\label{intervals}`): when `wp(X) = ∞`,
the set of generalized roundness exponents is `[0, ∞)`. -/
theorem hasGeneralizedRoundness_interval_Ici {X : Type*} [PseudoMetricSpace X]
    (h : Metric.maximalGeneralizedRoundness X = ⊤) :
    {p : ℝ | 0 ≤ p ∧ Metric.HasGeneralizedRoundness p X} = Set.Ici 0 :=
  Metric.setOf_hasGeneralizedRoundness_eq_Ici h

/-- Sánchez's minimum formula (`\label{Sanchez}`): on a finite metric space with `wp(X) < ∞`,
`wp(X)` is the least `p ≥ 0` such that `det(D_p) = 0` or `⟪D_p⁻¹ 1, 1⟫_ℝ = 0`. -/
theorem sanchez_supremal_formula {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    (h : Metric.supremalPNegativeType X ≠ ⊤) :
    IsLeast {p : ℝ | 0 ≤ p ∧ ((Metric.pDistMatrix p X).det = 0 ∨
      ⟪Matrix.toEuclideanLin (Metric.pDistMatrix p X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ = 0)}
      (Metric.supremalPNegativeType X).toReal :=
  Metric.isLeast_sanchez_supremalPNegativeType h

/-- Theorem of Faver et al. (`main.tex` line 350): `wp(X) = ∞` if and only if `X` is an
ultrametric space. -/
theorem supremal_eq_top_iff_ultrametric {X : Type*} [MetricSpace X] :
    Metric.supremalPNegativeType X = ⊤ ↔ IsUltrametricDist X :=
  Metric.supremalPNegativeType_eq_top_iff_isUltrametricDist X

/-- Li–Weston strict interval (`\label{LW-str}`): on a finite metric space with `wp(X) < ∞`, the
set of nonnegative strict `p`-negative type exponents is `[0, wp(X))`. -/
theorem setOf_strictPNegativeType_eq_Ico {X : Type*} [MetricSpace X] [Finite X]
    (h : Metric.supremalPNegativeType X ≠ ⊤) :
    {p : ℝ | 0 ≤ p ∧ Metric.IsStrictPNegativeType p X} =
      Set.Ico 0 (Metric.supremalPNegativeType X).toReal :=
  Metric.setOf_isStrictPNegativeType_eq_Ico h

/-! ### 3. Example 2.5 (`\label{Inv-not-strict}`, `α = 12 / 7`) -/

/-- The five-point metric space from Example 2.5 (`main.tex` lines 361–380), partitioned into a
3-point block `{0, 1, 2}` and a 2-point block `{3, 4}` with intra-block distance `α = 12 / 7`
and inter-block distance `1`. -/
@[ext]
structure Ex25Space where
  /-- Underlying vertex index in `Fin 5`. -/
  val : Fin 5
  deriving DecidableEq

/-- Canonical bijection between `Fin 5` and `Ex25Space`. -/
def ex25Equiv : Fin 5 ≃ Ex25Space where
  toFun := Ex25Space.mk
  invFun := Ex25Space.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem ex25Equiv_apply (i : Fin 5) : ex25Equiv i = Ex25Space.mk i := by rfl

@[simp, grind =]
theorem ex25Equiv_symm_apply (x : Ex25Space) : ex25Equiv.symm x = x.val := by rfl

instance : Fintype Ex25Space := Fintype.ofEquiv (Fin 5) ex25Equiv

theorem ex25Space_card : Fintype.card Ex25Space = 5 := by
  rw [Fintype.card_congr ex25Equiv.symm, Fintype.card_fin]

instance : Nontrivial Ex25Space :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

noncomputable instance : MetricSpace Ex25Space :=
  let _ : TopologicalSpace Ex25Space := ⊥
  have _ : DiscreteTopology Ex25Space := ⟨rfl⟩
  let d : Ex25Space → Ex25Space → ℝ := fun u v ↦
    if u = v then 0 else if decide (u.val.1 < 3) = decide (v.val.1 < 3) then (12 / 7 : ℝ) else 1
  MetricSpace.ofDistTopology d
    (fun u ↦ by simp [d])
    (fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp [d]
      · have hvu : v ≠ u := Ne.symm huv
        simp only [d, huv, hvu, ↓reduceIte, eq_comm])
    (fun u v w ↦ by
      by_cases huv : u = v
      · subst huv; simp [d]
      · by_cases hvw : v = w
        · subst hvw; simp [d]
        · by_cases huw : u = w
          · subst huw
            have h1 : 0 ≤ d u v := by dsimp only [d]; split_ifs <;> norm_num
            have h2 : 0 ≤ d v u := by dsimp only [d]; split_ifs <;> norm_num
            have h0 : d u u = 0 := by simp [d]
            linarith
          · have h1 : 1 ≤ d u v := by dsimp only [d]; split_ifs <;> norm_num
            have h2 : 1 ≤ d v w := by dsimp only [d]; split_ifs <;> norm_num
            have h3 : d u w ≤ 12 / 7 := by dsimp only [d]; split_ifs <;> norm_num
            linarith)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, one_pos, fun y hy ↦ by
      have hxy : x = y := by
        by_contra hne
        have h1 : 1 ≤ d x y := by dsimp only [d]; split_ifs <;> norm_num
        linarith
      rwa [← hxy]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun u v h ↦ by
      by_contra hne
      have h1 : 1 ≤ d u v := by dsimp only [d]; split_ifs <;> norm_num
      linarith)

private lemma dist_ex25_def (u v : Ex25Space) :
    dist u v = if u = v then 0 else
      if decide (u.val.1 < 3) = decide (v.val.1 < 3) then (12 / 7 : ℝ) else 1 := by rfl

/-- Explicit distance matrix of `Ex25Space` (`main.tex` lines 363–371). -/
theorem distMatrix_ex25 :
    (Metric.distMatrix Ex25Space).submatrix ex25Equiv ex25Equiv =
      Matrix.of ![![0, 12 / 7, 12 / 7, 1, 1],
                  ![12 / 7, 0, 12 / 7, 1, 1],
                  ![12 / 7, 12 / 7, 0, 1, 1],
                  ![1, 1, 1, 0, 12 / 7],
                  ![1, 1, 1, 12 / 7, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Metric.distMatrix_apply, dist_ex25_def, Ex25Space.ext_iff]

private def ex25Block (a : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, a, a, 1, 1], ![a, 0, a, 1, 1], ![a, a, 0, 1, 1],
    ![1, 1, 1, 0, a], ![1, 1, 1, a, 0]]

private lemma pDistMatrix_ex25_submatrix (p : ℝ) :
    (Metric.pDistMatrix p Ex25Space).submatrix ex25Equiv ex25Equiv =
      ex25Block ((12 / 7 : ℝ) ^ p) := by
  ext i j
  simp only [Matrix.submatrix_apply, Metric.pDistMatrix_apply, ex25Equiv_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ex25Block, Metric.distPow_def, dist_ex25_def, Ex25Space.ext_iff]

private lemma det_ex25Block (a : ℝ) : (ex25Block a).det = 6 * a ^ 3 - 2 * a ^ 5 := by
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![1, -1, 0, 0, 0], ![0, 1, -1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, -1], ![0, 0, 0, 0, 1]]
  let Q : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![1, 1, 1, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 1, 0, 0],
      ![0, 0, 0, 1, 1], ![0, 0, 0, 0, 1]]
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![-a, 0, 0, 0, 0], ![0, -a, 0, 0, 0], ![a, 2 * a, 2 * a, 1, 2],
      ![0, 0, 0, -a, 0], ![1, 2, 3, a, a]]
  have hP_upper : P.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [P]
  have hQ_upper : Q.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Q]
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hP_upper, Fin.prod_univ_five]; norm_num [P]
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hQ_upper, Fin.prod_univ_five]; norm_num [Q]
  have hB : P * ex25Block a * Q = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, B, ex25Block, Matrix.mul_apply, Fin.sum_univ_five] <;> ring
  have hdet_eq : (ex25Block a).det = B.det := by
    rw [← hB, Matrix.det_mul, Matrix.det_mul, hP_det, hQ_det, one_mul, mul_one]
  rw [hdet_eq, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have hB0 : B 0 0 = -a ∧ B 0 1 = 0 ∧ B 0 2 = 0 ∧ B 0 3 = 0 ∧ B 0 4 = 0 := by
    simp [B]
  rw [hB0.1, hB0.2.1, hB0.2.2.1, hB0.2.2.2.1, hB0.2.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero, add_zero]
  let B₁ : Matrix (Fin 4) (Fin 4) ℝ := B.submatrix Fin.succ (0 : Fin 5).succAbove
  change -a * B₁.det = 6 * a ^ 3 - 2 * a ^ 5
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hB1 : B₁ 0 0 = -a ∧ B₁ 0 1 = 0 ∧ B₁ 0 2 = 0 ∧ B₁ 0 3 = 0 := by
    simp [B₁, B]
  rw [hB1.1, hB1.2.1, hB1.2.2.1, hB1.2.2.2]
  simp only [Fin.val_zero, pow_zero, one_mul, zero_mul, mul_zero, add_zero]
  let B₂ : Matrix (Fin 3) (Fin 3) ℝ := B₁.submatrix Fin.succ (0 : Fin 4).succAbove
  have hB2_det : B₂.det = -a * (2 * a ^ 2 - 6) := by
    rw [Matrix.det_fin_three]
    have h00 : B₂ 0 0 = 2 * a := by simp [B₂, B₁, B]
    have h01 : B₂ 0 1 = 1 := by simp [B₂, B₁, B]
    have h02 : B₂ 0 2 = 2 := by simp [B₂, B₁, B]
    have h10 : B₂ 1 0 = 0 := by simp [B₂, B₁, B]
    have h11 : B₂ 1 1 = -a := by simp [B₂, B₁, B]
    have h12 : B₂ 1 2 = 0 := by simp [B₂, B₁, B]
    have h20 : B₂ 2 0 = 3 := by simp [B₂, B₁, B]
    have h21 : B₂ 2 1 = a := by simp [B₂, B₁, B]
    have h22 : B₂ 2 2 = a := by simp [B₂, B₁, B]
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  change -a * (-a * B₂.det) = 6 * a ^ 3 - 2 * a ^ 5
  rw [hB2_det]
  ring

/-- Determinant of the `p`-distance matrix `D_p` on `Ex25Space` for every `p : ℝ`:
`det(D_p) = 6 * (12 / 7)^(3 * p) - 2 * (12 / 7)^(5 * p)`. -/
theorem det_pDistMatrix_ex25 (p : ℝ) :
    (Metric.pDistMatrix p Ex25Space).det =
      6 * (12 / 7 : ℝ) ^ (3 * p) - 2 * (12 / 7 : ℝ) ^ (5 * p) := by
  have hsub : ((Metric.pDistMatrix p Ex25Space).submatrix ex25Equiv ex25Equiv).det =
      (Metric.pDistMatrix p Ex25Space).det :=
    Matrix.det_submatrix_equiv_self ex25Equiv (Metric.pDistMatrix p Ex25Space)
  rw [← hsub, pDistMatrix_ex25_submatrix, det_ex25Block]
  have hp3 : ((12 / 7 : ℝ) ^ p) ^ 3 = (12 / 7 : ℝ) ^ (3 * p) := by
    rw [← Real.rpow_natCast ((12 / 7 : ℝ) ^ p) 3, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hp5 : ((12 / 7 : ℝ) ^ p) ^ 5 = (12 / 7 : ℝ) ^ (5 * p) := by
    rw [← Real.rpow_natCast ((12 / 7 : ℝ) ^ p) 5, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hp3, hp5]

private lemma rpow_two_mul_ex25_eq_three_iff (p : ℝ) :
    (12 / 7 : ℝ) ^ (2 * p) = 3 ↔ p = Real.log 3 / (2 * Real.log (12 / 7)) := by
  have hα_pos : (0 : ℝ) < 12 / 7 := by norm_num
  have hlog_pos : 0 < Real.log (12 / 7) := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos hα_pos]
  conv_lhs => rhs; rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  rw [Real.exp_eq_exp]
  constructor <;> intro h
  · rw [eq_div_iff (by positivity)]
    linarith
  · rw [h]
    field_simp [hlog_pos.ne']

/-- Characterization of the zeros of `det(D_p)` on `Ex25Space`:
`det(D_p) = 0 ↔ p = log 3 / (2 * log (12 / 7))`. -/
theorem det_pDistMatrix_ex25_eq_zero_iff (p : ℝ) :
    (Metric.pDistMatrix p Ex25Space).det = 0 ↔
      p = Real.log 3 / (2 * Real.log (12 / 7)) := by
  rw [det_pDistMatrix_ex25]
  have hα_pos : (0 : ℝ) < 12 / 7 := by norm_num
  have h3p : (12 / 7 : ℝ) ^ (3 * p) > 0 := Real.rpow_pos_of_pos hα_pos (3 * p)
  have h5p : (12 / 7 : ℝ) ^ (5 * p) = (12 / 7 : ℝ) ^ (3 * p) * (12 / 7 : ℝ) ^ (2 * p) := by
    rw [← Real.rpow_add hα_pos]; congr 1; ring
  rw [h5p]
  have hfac : 6 * (12 / 7 : ℝ) ^ (3 * p) -
      2 * ((12 / 7 : ℝ) ^ (3 * p) * (12 / 7 : ℝ) ^ (2 * p)) =
      2 * (12 / 7 : ℝ) ^ (3 * p) * (3 - (12 / 7 : ℝ) ^ (2 * p)) := by ring
  rw [hfac, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero, eq_comm]
  exact rpow_two_mul_ex25_eq_three_iff p

/-- First positive root of `det(D_p)` on `Ex25Space`:
`p₀ = log 3 / (2 * log (12 / 7)) > 1` is the unique real root of `det(D_p) = 0`. -/
theorem det_pDistMatrix_ex25_root :
    (Metric.pDistMatrix (Real.log 3 / (2 * Real.log (12 / 7))) Ex25Space).det = 0 ∧
      (1 : ℝ) < Real.log 3 / (2 * Real.log (12 / 7)) ∧
      ∀ p : ℝ, (Metric.pDistMatrix p Ex25Space).det = 0 →
        p = Real.log 3 / (2 * Real.log (12 / 7)) := by
  have hlog_pos : 0 < Real.log (12 / 7) := Real.log_pos (by norm_num)
  have hlog_lt : 2 * Real.log (12 / 7) < Real.log 3 := by
    have hpow : 2 * Real.log (12 / 7) = Real.log ((12 / 7 : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hpow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨(det_pDistMatrix_ex25_eq_zero_iff _).mpr rfl, ?_,
    fun p hp ↦ (det_pDistMatrix_ex25_eq_zero_iff p).mp hp⟩
  rw [lt_div_iff₀ (by positivity), one_mul]
  exact hlog_lt

/-- Exact inverse distance quadratic sum on `Ex25Space` (`main.tex` line 377):
when `(12 / 7)^(2 * p) ≠ 3`,
`⟪D_p⁻¹ 1, 1⟫_ℝ = (7 * (12 / 7)^p - 12) / (2 * ((12 / 7)^(2 * p) - 3))`. -/
theorem inner_inv_pDistMatrix_ex25_allOnes {p : ℝ} (hp : (12 / 7 : ℝ) ^ (2 * p) ≠ 3) :
    ⟪Matrix.toEuclideanLin (Metric.pDistMatrix p Ex25Space)⁻¹ (EuclideanSpace.allOnes Ex25Space),
      EuclideanSpace.allOnes Ex25Space⟫_ℝ =
      (7 * (12 / 7 : ℝ) ^ p - 12) / (2 * ((12 / 7 : ℝ) ^ (2 * p) - 3)) := by
  have hdet_ne : (Metric.pDistMatrix p Ex25Space).det ≠ 0 := by
    intro h0
    exact hp ((rpow_two_mul_ex25_eq_three_iff p).mpr
      ((det_pDistMatrix_ex25_eq_zero_iff p).mp h0))
  have hdet : IsUnit (Metric.pDistMatrix p Ex25Space).det := isUnit_iff_ne_zero.mpr hdet_ne
  set a : ℝ := (12 / 7 : ℝ) ^ p
  have ha2 : a ^ 2 = (12 / 7 : ℝ) ^ (2 * p) := by
    dsimp only [a]
    rw [← Real.rpow_natCast ((12 / 7 : ℝ) ^ p) 2, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hden : a ^ 2 - 3 ≠ 0 := by
    rw [ha2]
    exact sub_ne_zero.mpr hp
  let x : ℝ := (a - 2) / (2 * (a ^ 2 - 3))
  let y : ℝ := (2 * a - 3) / (2 * (a ^ 2 - 3))
  let b : EuclideanSpace ℝ Ex25Space :=
    WithLp.toLp 2 (fun u : Ex25Space ↦ if u.val.1 < 3 then x else y)
  have hb_eq : Metric.pDistLin p Ex25Space b = EuclideanSpace.allOnes Ex25Space := by
    ext u
    rw [Metric.ofLp_pDistLin_apply, EuclideanSpace.ofLp_allOnes_apply, ← ex25Equiv.sum_comp]
    have hent : ∀ j : Fin 5,
        Metric.distPow p u (ex25Equiv j) * b.ofLp (ex25Equiv j) =
          if u.val.1 < 3 then
            (if u.val = j then 0 else if j.1 < 3 then a * x else y)
          else
            (if u.val = j then 0 else if j.1 < 3 then x else a * y) := by
      intro j
      fin_cases j <;> rcases u with ⟨u⟩ <;> fin_cases u <;>
        simp [b, Metric.distPow_def, dist_ex25_def, Ex25Space.ext_iff, a]
    simp_rw [hent]
    rcases u with ⟨u⟩
    fin_cases u <;> simp [Fin.sum_univ_five] <;>
      · dsimp only [x, y]
        field_simp [hden]
        ring
  have hinv_b : Matrix.toEuclideanLin (Metric.pDistMatrix p Ex25Space)⁻¹
      (EuclideanSpace.allOnes Ex25Space) = b := by
    rw [← hb_eq, Metric.pDistLin_eq_toEuclideanLin]
    ext u
    change ((Metric.pDistMatrix p Ex25Space)⁻¹.mulVec
      ((Metric.pDistMatrix p Ex25Space).mulVec b.ofLp)) u = b.ofLp u
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hinv_b, EuclideanSpace.inner_allOnes_right, ← ex25Equiv.sum_comp, Fin.sum_univ_five]
  have hb_eval : b.ofLp (ex25Equiv 0) = x ∧ b.ofLp (ex25Equiv 1) = x ∧
      b.ofLp (ex25Equiv 2) = x ∧ b.ofLp (ex25Equiv 3) = y ∧ b.ofLp (ex25Equiv 4) = y := by
    simp [b]
  rw [hb_eval.1, hb_eval.2.1, hb_eval.2.2.1, hb_eval.2.2.2.1, hb_eval.2.2.2.2]
  dsimp only [x, y]
  rw [← ha2]
  field_simp [hden]
  ring

/-- `Ex25Space` has exact supremal `p`-negative type `wp(Ex25Space) = 1`. -/
theorem supremalPNegativeType_ex25 : Metric.supremalPNegativeType Ex25Space = 1 := by
  have hnot_ultra : ¬ IsUltrametricDist Ex25Space := by
    intro hU
    have htri := hU.dist_triangle_max ⟨0⟩ ⟨3⟩ ⟨1⟩
    have h01 : dist (⟨0⟩ : Ex25Space) ⟨1⟩ = 12 / 7 := by
      simp [dist_ex25_def, Ex25Space.ext_iff]
    have h03 : dist (⟨0⟩ : Ex25Space) ⟨3⟩ = 1 := by
      simp [dist_ex25_def, Ex25Space.ext_iff]
    have h31 : dist (⟨3⟩ : Ex25Space) ⟨1⟩ = 1 := by
      simp [dist_ex25_def, Ex25Space.ext_iff]
    rw [h01, h03, h31] at htri
    norm_num at htri
  have hfin : Metric.supremalPNegativeType Ex25Space ≠ ⊤ :=
    fun htop ↦ hnot_ultra (supremal_eq_top_iff_ultrametric.mp htop)
  have hleast := sanchez_supremal_formula hfin
  have h1_mem : (1 : ℝ) ∈ {p : ℝ | 0 ≤ p ∧ ((Metric.pDistMatrix p Ex25Space).det = 0 ∨
      ⟪Matrix.toEuclideanLin (Metric.pDistMatrix p Ex25Space)⁻¹
        (EuclideanSpace.allOnes Ex25Space), EuclideanSpace.allOnes Ex25Space⟫_ℝ = 0)} := by
    refine ⟨zero_le_one, Or.inr ?_⟩
    have hne : (12 / 7 : ℝ) ^ (2 * (1 : ℝ)) ≠ 3 := by norm_num
    rw [inner_inv_pDistMatrix_ex25_allOnes hne]
    norm_num
  have h1_lb : (1 : ℝ) ∈ lowerBounds {p : ℝ | 0 ≤ p ∧ ((Metric.pDistMatrix p Ex25Space).det = 0 ∨
      ⟪Matrix.toEuclideanLin (Metric.pDistMatrix p Ex25Space)⁻¹
        (EuclideanSpace.allOnes Ex25Space), EuclideanSpace.allOnes Ex25Space⟫_ℝ = 0)} := by
    intro p ⟨_, hor⟩
    by_contra! hlt
    have hα_gt : (1 : ℝ) < 12 / 7 := by norm_num
    have h2p_lt : (12 / 7 : ℝ) ^ (2 * p) < 3 := by
      calc (12 / 7 : ℝ) ^ (2 * p) < (12 / 7 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hα_gt (by linarith)
        _ < 3 := by norm_num
    have h2p_ne : (12 / 7 : ℝ) ^ (2 * p) ≠ 3 := h2p_lt.ne
    rcases hor with hdet0 | hinner0
    · exact h2p_ne ((rpow_two_mul_ex25_eq_three_iff p).mpr
        ((det_pDistMatrix_ex25_eq_zero_iff p).mp hdet0))
    · rw [inner_inv_pDistMatrix_ex25_allOnes h2p_ne] at hinner0
      have hp_lt : (12 / 7 : ℝ) ^ p < 12 / 7 := by
        simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hα_gt hlt
      have hnum_neg : 7 * (12 / 7 : ℝ) ^ p - 12 < 0 := by linarith
      have hden_neg : 2 * ((12 / 7 : ℝ) ^ (2 * p) - 3) < 0 := by linarith
      have hpos : 0 < (7 * (12 / 7 : ℝ) ^ p - 12) / (2 * ((12 / 7 : ℝ) ^ (2 * p) - 3)) :=
        div_pos_of_neg_of_neg hnum_neg hden_neg
      linarith
  have htoReal : (Metric.supremalPNegativeType Ex25Space).toReal = 1 :=
    hleast.unique ⟨h1_mem, h1_lb⟩
  rw [← Metric.ofReal_toReal_supremalPNegativeType hfin, htoReal, ENNReal.ofReal_one]

/-- `Ex25Space` does not have strict `1`-negative type. -/
theorem not_isStrictPNegativeType_one_ex25 : ¬ Metric.IsStrictPNegativeType 1 Ex25Space := by
  have hfin : Metric.supremalPNegativeType Ex25Space ≠ ⊤ := by
    rw [supremalPNegativeType_ex25]; exact ENNReal.one_ne_top
  have hnot := Metric.not_isStrictPNegativeType_supremalPNegativeType hfin
  rwa [supremalPNegativeType_ex25, ENNReal.toReal_one] at hnot

/-- The distance matrix `Metric.distMatrix Ex25Space` is invertible (`det(D) ≠ 0`). -/
theorem isUnit_det_distMatrix_ex25 : IsUnit (Metric.distMatrix Ex25Space).det := by
  rw [← Metric.pDistMatrix_one, isUnit_iff_ne_zero, det_pDistMatrix_ex25]
  norm_num

/-! ### 4. The `M`-Constant, Doust–Wolf, Nickolas–Wolf, and KMOW -/

/-- Doust–Wolf range formula (`\label{DWo3.2}`, Theorem 3.2 of `[DWo]`): on a nontrivial finite
metric space of `1`-negative type, `D_1 b = 1` admits a solution with `⟪b, 1⟫_ℝ ≥ 0`, the value
`⟪b, 1⟫_ℝ` is independent of `b`, and `M(X) < ∞ ↔ ⟪b, 1⟫_ℝ > 0` with `M(X) = ⟪b, 1⟫_ℝ⁻¹`. -/
theorem doustWolf_range_formula {X : Type*} [MetricSpace X] [Fintype X] [Nontrivial X]
    (h : Metric.IsPNegativeType 1 X) :
    (∃ b : EuclideanSpace ℝ X,
      Metric.pDistLin 1 X b = EuclideanSpace.allOnes X ∧ 0 ≤ ⟪b, EuclideanSpace.allOnes X⟫_ℝ) ∧
    (∀ b₁ b₂ : EuclideanSpace ℝ X,
      Metric.pDistLin 1 X b₁ = EuclideanSpace.allOnes X →
      Metric.pDistLin 1 X b₂ = EuclideanSpace.allOnes X →
      ⟪b₁, EuclideanSpace.allOnes X⟫_ℝ = ⟪b₂, EuclideanSpace.allOnes X⟫_ℝ) ∧
    (∀ b : EuclideanSpace ℝ X,
      Metric.pDistLin 1 X b = EuclideanSpace.allOnes X →
      (Metric.quadMConstant X < ⊤ ↔ 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ) ∧
      (0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ →
        Metric.quadMConstant X = (((⟪b, EuclideanSpace.allOnes X⟫_ℝ)⁻¹ : ℝ) : EReal) ∧
        Metric.finiteQuadMConstant X = (⟪b, EuclideanSpace.allOnes X⟫_ℝ)⁻¹)) :=
  ⟨Metric.exists_pDistLin_one_eq_allOnes h,
    fun _ _ hb₁ hb₂ ↦ Metric.inner_allOnes_eq_of_pDistLin_one_eq_allOnes h hb₁ hb₂,
    fun _ hb ↦ ⟨Metric.quadMConstant_lt_top_iff_inner_allOnes_pos h hb,
      fun hs ↦ ⟨Metric.quadMConstant_eq_coe_inv_inner_allOnes h hb hs,
        Metric.finiteQuadMConstant_eq_inv_inner_allOnes h hb hs⟩⟩⟩

/-- Doust–Wolf strict inverse formula (`\label{DInv-iff-M_finite}`, Theorem 3.3 of `[DWo]`):
on a nontrivial finite metric space of strict `1`-negative type, `D_X` is invertible, `M(X) < ∞`,
and `M(X) = 1 / ⟪D_X⁻¹ 1, 1⟫_ℝ`. -/
theorem doustWolf_strict_inv_formula {X : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    [Nontrivial X] (h : Metric.IsStrictPNegativeType 1 X) :
    IsUnit (Metric.distMatrix X).det ∧
    Metric.quadMConstant X < ⊤ ∧
    Metric.finiteQuadMConstant X =
      (⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ)⁻¹ ∧
    Metric.quadMConstant X =
      (((⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ)⁻¹ : ℝ) : EReal) := by
  have hdet : IsUnit (Metric.distMatrix X).det := by
    simpa only [Metric.pDistMatrix_one] using h.isUnit_det_pDistMatrix
  have hlt : Metric.quadMConstant X < ⊤ := h.quadMConstant_lt_top
  have hfin : Metric.finiteQuadMConstant X =
      (⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ)⁻¹ :=
    h.finiteQuadMConstant_eq_inv_inner_inv_distMatrix
  refine ⟨hdet, hlt, hfin, ?_⟩
  rw [Metric.quadMConstant_eq_coe_finiteQuadMConstant hlt, hfin]

/-- Nickolas–Wolf diameter bound (`\label{NW4.7}`, Theorem 4.7 of `[NWF]`): for any nonempty
finite pseudometric space embedding isometrically into `(ℝ^ι, ‖·‖₁)`, `M(X) < ∞` and
`M(X) ≤ (|X| / 4) * diam(X)`. -/
theorem nickolasWolf_l1_diam_bound {X ι : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X]
    [Fintype ι] {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X ≤ (Fintype.card X : ℝ) / 4 * Metric.diam (Set.univ : Set X) :=
  ⟨Metric.quadMConstant_lt_top_of_isometry_piLp hf,
    Metric.finiteQuadMConstant_le_card_div_four_mul_diam hf⟩

/-- Theorem (`\label{DXInv-iff-strict}`): for a nontrivial finite metric space embedding
isometrically into `(ℝ^ι, ‖·‖₁)`, the distance matrix `D_X` is invertible if and only if `X` has
strict `1`-negative type. -/
theorem isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp {X ι : Type*} [MetricSpace X]
    [Fintype X] [DecidableEq X] [Nontrivial X] [Fintype ι]
    {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f) :
    IsUnit (Metric.distMatrix X).det ↔ Metric.IsStrictPNegativeType 1 X := by
  refine ⟨fun hdet ↦ ?_, fun hstrict ↦ (doustWolf_strict_inv_formula hstrict).1⟩
  by_contra hnot
  have hnt : Metric.IsPNegativeType 1 X := isPNegativeType_one_of_isometry_piLp hf
  have hle_wp : (1 : ℝ≥0∞) ≤ Metric.supremalPNegativeType X := by
    simpa only [ENNReal.ofReal_one] using Metric.le_supremalPNegativeType_of_isPNegativeType hnt
  have hwp_le : Metric.supremalPNegativeType X ≤ 1 := by
    by_contra! hlt
    exact hnot (Metric.isStrictPNegativeType_of_lt_supremalPNegativeType zero_le_one
      (by simpa only [ENNReal.ofReal_one] using hlt))
  have hwp_eq : Metric.supremalPNegativeType X = 1 := le_antisymm hwp_le hle_wp
  have hfin : Metric.supremalPNegativeType X ≠ ⊤ := by rw [hwp_eq]; exact ENNReal.one_ne_top
  have hdet1 : IsUnit (Metric.pDistMatrix (Metric.supremalPNegativeType X).toReal X).det := by
    simpa only [hwp_eq, ENNReal.toReal_one, Metric.pDistMatrix_one] using hdet
  obtain ⟨hmem, _, _⟩ := Metric.sanchez_matrix_inv_at_supremal hfin hdet1
  set b : EuclideanSpace ℝ X :=
    Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X)
  have hb_eq : Metric.pDistLin 1 X b = EuclideanSpace.allOnes X := by
    rw [Metric.pDistLin_eq_toEuclideanLin, Metric.pDistMatrix_one]
    ext x
    change ((Metric.distMatrix X).mulVec ((Metric.distMatrix X)⁻¹.mulVec
      (EuclideanSpace.allOnes X).ofLp)) x = (EuclideanSpace.allOnes X).ofLp x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Metric.distMatrix X) hdet,
      Matrix.one_mulVec]
  have hb_zero : ⟪b, EuclideanSpace.allOnes X⟫_ℝ = 0 := by
    rw [← EuclideanSpace.mem_zeroSumSubmodule_iff_inner_allOnes]
    simpa only [hwp_eq, ENNReal.toReal_one, Metric.pDistMatrix_one, b] using hmem
  have hM_lt : Metric.quadMConstant X < ⊤ := (nickolasWolf_l1_diam_bound hf).1
  have hpos : 0 < ⟪b, EuclideanSpace.allOnes X⟫_ℝ :=
    ((doustWolf_range_formula hnt).2.2 b hb_eq).1.mp hM_lt
  exact hpos.ne' hb_zero

/-- Subset version of `isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp`. -/
theorem isUnit_det_distMatrix_iff_isStrictPNegativeType_set_piLp {ι : Type*} [Fintype ι]
    (S : Set (PiLp 1 (fun _ : ι ↦ ℝ))) [Fintype S] [DecidableEq S] [Nontrivial S] :
    IsUnit (Metric.distMatrix S).det ↔ Metric.IsStrictPNegativeType 1 S :=
  isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp isometry_subtype_coe

/-- Finset version of `isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp`. -/
theorem isUnit_det_distMatrix_iff_isStrictPNegativeType_finset_piLp {ι : Type*} [Fintype ι]
    (s : Finset (PiLp 1 (fun _ : ι ↦ ℝ))) [Nontrivial s] :
    IsUnit (Metric.distMatrix s).det ↔ Metric.IsStrictPNegativeType 1 s :=
  isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp isometry_subtype_coe

/-- Theorem (`\label{Aff-impl-strict+DXInv}`): if a nontrivial finite metric space embeds
isometrically into `(ℝ^ι, ‖·‖₁)` with affinely independent image, then `X` is of strict
`1`-negative type and `D_X` is invertible. -/
theorem isStrictPNegativeType_and_isUnit_det_of_affineIndependent_piLp {X ι : Type*}
    [MetricSpace X] [Fintype X] [DecidableEq X] [Nontrivial X] [Fintype ι]
    {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f) (haff : AffineIndependent ℝ f) :
    Metric.IsStrictPNegativeType 1 X ∧ IsUnit (Metric.distMatrix X).det :=
  have hs := Metric.isStrictPNegativeType_one_of_affineIndependent_piLp hf haff
  ⟨hs, (isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp hf).mpr hs⟩

/-- Subset version of `isStrictPNegativeType_and_isUnit_det_of_affineIndependent_piLp`. -/
theorem isStrictPNegativeType_and_isUnit_det_of_affineIndependent_set_piLp {ι : Type*}
    [Fintype ι] (S : Set (PiLp 1 (fun _ : ι ↦ ℝ))) [Fintype S] [DecidableEq S] [Nontrivial S]
    (haff : AffineIndependent ℝ (Subtype.val : S → PiLp 1 (fun _ : ι ↦ ℝ))) :
    Metric.IsStrictPNegativeType 1 S ∧ IsUnit (Metric.distMatrix S).det :=
  isStrictPNegativeType_and_isUnit_det_of_affineIndependent_piLp isometry_subtype_coe haff

/-! ### 5. Polygonal Equalities and Interval Characterization -/

/-- Theorem (`\label{p-poly-equiv-form}`): a finite metric space admits a nontrivial
`p`-polygonal equality if and only if `⟪D_p ξ, ξ⟫_ℝ = 0` for some nonzero `ξ ∈ F₀(X)`. -/
theorem hasNontrivialPolygonalEquality_fintype_iff_paper {X : Type*} [MetricSpace X] [Fintype X]
    {p : ℝ} :
    Metric.HasNontrivialPolygonalEquality p X ↔
      ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 ∧ ⟪Metric.pDistLin p X ξ, ξ⟫_ℝ = 0 :=
  Metric.hasNontrivialPolygonalEquality_fintype_iff

/-- Theorem (`\label{3=7}`, Theorem 1.3 of `[DWe2]`): a metric space has strict `p`-negative type
if and only if it admits no nontrivial `p`-polygonal equalities. -/
theorem strictPNegativeType_iff_not_hasNontrivialPolygonalEquality {p : ℝ} {X : Type*}
    [PseudoMetricSpace X] :
    Metric.IsStrictPNegativeType p X ↔ ¬ Metric.HasNontrivialPolygonalEquality p X :=
  Metric.isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality

/-- Nonnegative polygonal-equality interval (`main.tex` line 516 / `\label{interval}`): on a
finite metric space with `wp(X) < ∞`, `{p ≥ 0 | X admits a nontrivial p-polygonal equality} =
[wp(X), ∞)`. -/
theorem setOf_hasNontrivialPolygonalEquality_nonneg_eq_Ici {X : Type*} [MetricSpace X] [Finite X]
    (h : Metric.supremalPNegativeType X ≠ ⊤) :
    {p : ℝ | 0 ≤ p ∧ Metric.HasNontrivialPolygonalEquality p X} =
      Set.Ici (Metric.supremalPNegativeType X).toReal := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hp, hpol⟩
    rw [Metric.mem_setOf_hasNontrivialPolygonalEquality_iff hp,
      ← Metric.ofReal_toReal_supremalPNegativeType h] at hpol
    by_contra! hlt
    have hpos_wp : 0 < (Metric.supremalPNegativeType X).toReal :=
      ENNReal.toReal_pos (Metric.supremalPNegativeType_pos_of_fintype X).ne' h
    exact hpol.not_gt ((ENNReal.ofReal_lt_ofReal_iff hpos_wp).mpr hlt)
  · intro hle
    have hpos_wp : 0 < (Metric.supremalPNegativeType X).toReal :=
      ENNReal.toReal_pos (Metric.supremalPNegativeType_pos_of_fintype X).ne' h
    have hp : 0 ≤ p := le_trans hpos_wp.le hle
    refine ⟨hp, (Metric.mem_setOf_hasNontrivialPolygonalEquality_iff hp).mpr ?_⟩
    rw [← Metric.ofReal_toReal_supremalPNegativeType h]
    exact ENNReal.ofReal_le_ofReal hle

/-- Positive polygonal-equality interval (`main.tex` line 516 / `\label{interval}`): on a finite
metric space with `wp(X) < ∞`, `{p > 0 | X admits a nontrivial p-polygonal equality} =
[wp(X), ∞)`. -/
theorem setOf_hasNontrivialPolygonalEquality_eq_Ici {X : Type*} [MetricSpace X] [Finite X]
    (h : Metric.supremalPNegativeType X ≠ ⊤) :
    {p : ℝ | 0 < p ∧ Metric.HasNontrivialPolygonalEquality p X} =
      Set.Ici (Metric.supremalPNegativeType X).toReal := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hp, hpol⟩
    have hmem : p ∈ {q : ℝ | 0 ≤ q ∧ Metric.HasNontrivialPolygonalEquality q X} := ⟨hp.le, hpol⟩
    rw [setOf_hasNontrivialPolygonalEquality_nonneg_eq_Ici h] at hmem
    exact hmem
  · intro hle
    have hpos_wp : 0 < (Metric.supremalPNegativeType X).toReal :=
      ENNReal.toReal_pos (Metric.supremalPNegativeType_pos_of_fintype X).ne' h
    have hmem : p ∈ Set.Ici (Metric.supremalPNegativeType X).toReal := hle
    rw [← setOf_hasNontrivialPolygonalEquality_nonneg_eq_Ici h] at hmem
    exact ⟨lt_of_lt_of_le hpos_wp hle, hmem.2⟩

/-- Remark (`main.tex` line 518): if a nontrivial finite metric space embeds isometrically into
`(ℝ^ι, ‖·‖₁)` with `wp(X) = 1`, then `D_X` is singular, `ker(D_X) ≤ F₀(X)`, and every nonzero
vector in `ker(D_X)` yields a nontrivial `1`-polygonal equality. -/
theorem remark_piLp_supremal_eq_one {X ι : Type*} [MetricSpace X] [Fintype X] [DecidableEq X]
    [Nontrivial X] [Fintype ι] {f : X → PiLp 1 (fun _ : ι ↦ ℝ)} (hf : Isometry f)
    (hwp : Metric.supremalPNegativeType X = 1) :
    ¬ IsUnit (Metric.distMatrix X).det ∧
    LinearMap.ker (Metric.pDistLin 1 X) ≤ EuclideanSpace.zeroSumSubmodule X ∧
    (∀ ξ ∈ LinearMap.ker (Metric.pDistLin 1 X), ξ ≠ 0 →
      ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧ ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0) ∧
    (∃ ξ ∈ LinearMap.ker (Metric.pDistLin 1 X), ξ ≠ 0) ∧
    Metric.HasNontrivialPolygonalEquality 1 X := by
  have hfin : Metric.supremalPNegativeType X ≠ ⊤ := by rw [hwp]; exact ENNReal.one_ne_top
  have htoReal : (Metric.supremalPNegativeType X).toReal = 1 := by rw [hwp, ENNReal.toReal_one]
  have hnot_strict : ¬ Metric.IsStrictPNegativeType 1 X := by
    have h := Metric.not_isStrictPNegativeType_supremalPNegativeType hfin
    rwa [htoReal] at h
  have hnot_unit : ¬ IsUnit (Metric.distMatrix X).det :=
    (isUnit_det_distMatrix_iff_isStrictPNegativeType_of_piLp hf).not.mpr hnot_strict
  have hker_le : LinearMap.ker (Metric.pDistLin 1 X) ≤ EuclideanSpace.zeroSumSubmodule X := by
    simpa only [htoReal] using Metric.ker_pDistLin_le_zeroSumSubmodule_at_supremal hfin
  have hker_iso : ∀ ξ ∈ LinearMap.ker (Metric.pDistLin 1 X), ξ ≠ 0 →
      ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧ ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0 := by
    intro ξ hker hne
    have hs := Metric.sanchez_singular_at_supremal hfin
      (by simpa only [htoReal] using hker) hne
    exact ⟨by simpa only [htoReal] using hs.1, by simpa only [htoReal] using hs.2.2⟩
  have hdet0 : (Metric.distMatrix X).det = 0 :=
    not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hnot_unit)
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let ξ : EuclideanSpace ℝ X := WithLp.toLp 2 v
  have hξ_ker : ξ ∈ LinearMap.ker (Metric.pDistLin 1 X) := by
    rw [LinearMap.mem_ker, Metric.pDistLin_eq_toEuclideanLin, Metric.pDistMatrix_one]
    ext x
    exact congrFun hv_mul x
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hv_ne (funext fun x ↦ by
    have hx : ξ.ofLp x = 0 := by rw [h0]; rfl
    exact hx)
  obtain ⟨hξ_mem, hξ_quad⟩ := hker_iso ξ hξ_ker hξ_ne
  refine ⟨hnot_unit, hker_le, hker_iso, ⟨ξ, hξ_ker, hξ_ne⟩, ?_⟩
  exact hasNontrivialPolygonalEquality_fintype_iff_paper.mpr ⟨ξ, hξ_mem, hξ_ne, hξ_quad⟩

end Papers.arxiv_2404_06684
