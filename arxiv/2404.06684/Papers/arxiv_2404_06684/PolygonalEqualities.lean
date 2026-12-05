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

public import Papers.arxiv_2404_06684.Defs
public import Papers.arxiv_2404_06684.Background

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import PaperLib.Topology.MetricSpace.NegativeType.Supremal

/-!
# Polygonal Equalities, Kernel Structure, and Distance Matrix Rank in Weighted Hamming Cubes

This module formalizes Section 6 (`\label{S:Poly-ineq}`, `main.tex` lines 849–1210) of Ian Doust
and Anthony Weston, *Beyond trees: the metric geometry of subsets of weighted Hamming cubes*,
`arXiv:2404.06684v2`, proved under standard Lean axioms:

1. **Inner-product `2`-polygonal quadratic form (`\label{ip-lem}`)**: on any real or complex
   inner-product space `Y`, `⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = -2 * ‖∑ x : X, ξ.ofLp x • x.1‖ ^ 2`
   for `ξ ∈ EuclideanSpace.zeroSumSubmodule X`, identifying `Metric.affineDepSubmodule` with the
   `2`-isotropic zero-sum locus (both subset and enumerated forms).
2. **Square-root embeddings (`\label{s-embed}`)**: for any square-root embedding `ι : X → Y` into
   a real or complex inner-product space, `⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = -2 * ‖∑ x, ξ x • ι x‖²`
   on `EuclideanSpace.zeroSumSubmodule X`.
3. **Affine dependence and `2`-polygonal equalities (`\label{ip-eq}`)**: `List.TFAE` equivalence
   between affine dependence over `ℝ`, nontrivial linear relations in `F₀(X)`, nontrivial
   `2`-polygonal equalities
   (`exists_zeroSum_inner_pDistLin_two_eq_zero_iff_hasNontrivialPolygonalEquality`), and
   nontriviality of `Metric.affineDepSubmodule`; plus the supremal separation `wp(X) = 2 < wp(Z)`
   for affinely dependent `X` and affinely independent `Z`.
4. **`1`-polygonal equalities and distance-matrix kernel (`\label{1-poly}`, `\label{s-san-i}`,
   `\label{s-san-ii}`)**: `List.TFAE` equivalence on `weightedHammingCube w` between
   `∑ x, ξ x • x = 0`, `⟪D_X ξ, ξ⟫_ℝ = 0`, and `D_X ξ = 0` for `ξ ∈ F₀(X)`, the equality
   `ker(D_X) = F₀(X) ∩ {∑ x, ξ x • x = 0}` for nontrivial `X`, and the `wp(X) = 1` singular
   kernel remark.
5. **Distance matrix rank (`\label{rank-thm}`, `\label{rank-ident}`)**: for nontrivial finite
   subsets `X ⊆ weightedHammingCube w`, `(Metric.distMatrix X).rank = finrank ℝ (vectorSpan ℝ X)
   + 1 ≤ n + 1`, proved via `coordReflect` and an explicit isomorphism `ker(D_X) ≃ₗ[ℝ] N`.
6. **Preservation under `S`-embeddings (`\label{affine-S}`, `\label{s-embedding}`)**: invariance
   of affine dependence and equality of the affine-dependence submodules of `ι(X)`, `X`, and
   `unweightVec w '' X` with `ker(D_X)` and `{ξ ∈ F₀(X) | ⟪D_X ξ, ξ⟫_ℝ = 0}`.
7. **Variational `2`-negative type gap**: generalization of `Metric.isLeast_pNegativeTypeGap_two`
   and `Metric.pNegativeTypeGap_two_eq_sInf` to real and complex inner-product spaces.

## Main declarations

* `Papers.«arxiv-2404.06684».inner_pDistLin_two_set_eq_neg_two_mul_norm_sum_sq_of_rclike`,
  `Papers.«arxiv-2404.06684».affineDepSubmodule_set_eq_ker_quad_two_of_rclike`,
  `Papers.«arxiv-2404.06684».inner_sqDistMatrix_enumerated_eq_neg_two_mul_norm_sum_sq_of_rclike`.
* `Papers.«arxiv-2404.06684».inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding`.
* `Papers.«arxiv-2404.06684».affineDependent_tfae_of_rclike`,
  `exists_zeroSum_inner_pDistLin_two_eq_zero_iff_hasNontrivialPolygonalEquality`,
  `Papers.«arxiv-2404.06684».supremal_eq_two_and_two_lt_of_affineDependent_independent`.
* `Papers.«arxiv-2404.06684».one_polygonal_equality_tfae_of_subset_weightedHammingCube`,
  `Papers.«arxiv-2404.06684».ker_pDistLin_one_eq_affineDepSubmodule_weightedHammingCube`,
  `Papers.«arxiv-2404.06684».remark_supremal_eq_one_weightedHammingCube`.
* `Papers.«arxiv-2404.06684».rank_distMatrix_enumerated_of_subset_weightedHammingCube`,
  `Papers.«arxiv-2404.06684».rank_distMatrix_eq_finrank_vectorSpan_add_one`.
* `Papers.«arxiv-2404.06684».affineDependent_iff_affineDependent_isSqrtEmbedding`,
  `Papers.«arxiv-2404.06684».affineDepSubmodule_isSqrtEmbedding_chain`.
* `Papers.«arxiv-2404.06684».isLeast_pNegativeTypeGap_two_of_rclike`,
  `Papers.«arxiv-2404.06684».pNegativeTypeGap_two_eq_sInf_of_rclike`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`), Section 6
(`\label{S:Poly-ineq}`, `main.tex` lines 849–1210):
* `main.tex` lines 858–903 (`\label{ip-lem}`), lines 905–927 (`\label{s-embed}`),
  lines 931–974 (`\label{ip-eq}` and corollary), lines 981–1073 (`\label{1-poly}`,
  `\label{s-san-i}`, `\label{s-san-ii}`), lines 1105–1129 (`\label{rank-thm}`,
  `\label{rank-ident}`), lines 1131–1189 (`\label{affine-S}`, `\label{s-embedding}`),
  and lines 1194–1209.
-/

public section

namespace Papers.arxiv_2404_06684

open scoped ENNReal InnerProductSpace Matrix

/-! ### 1. Inner-Product `2`-Polygonal Quadratic Form -/

private lemma sum_dist_sq_mul_eq_neg_two_mul_norm_sum_sq_of_rclike {ι 𝕜 Y : Type*}
    [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] (x : ι → Y) {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule ι) :
    ∑ i : ι, ∑ j : ι, dist (x i) (x j) ^ 2 * ξ.ofLp i * ξ.ofLp j =
      -2 * ‖∑ i : ι, ξ.ofLp i • x i‖ ^ 2 := by
  let instR : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  let sm : ι → Y := fun i ↦ algebraMap ℝ 𝕜 (ξ.ofLp i) • x i
  have hsum : ∑ i : ι, ξ.ofLp i = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have hdist : ∀ i j : ι,
      dist (x i) (x j) ^ 2 = ‖x i‖ ^ 2 - 2 * @inner ℝ Y _ (x i) (x j) + ‖x j‖ ^ 2 :=
    fun i j ↦ by
      rw [dist_eq_norm, @norm_sub_sq_real Y _ instR (x i) (x j)]
  have hterm : ∀ i j : ι,
      dist (x i) (x j) ^ 2 * ξ.ofLp i * ξ.ofLp j =
        (ξ.ofLp i * ‖x i‖ ^ 2) * ξ.ofLp j + ξ.ofLp i * (ξ.ofLp j * ‖x j‖ ^ 2) -
          2 * @inner ℝ Y _ (sm i) (sm j) := fun i j ↦ by
    have hin : @inner ℝ Y _ (sm i) (sm j) = ξ.ofLp i * ξ.ofLp j * @inner ℝ Y _ (x i) (x j) := by
      dsimp only [sm]
      change @inner ℝ Y _ (@HSMul.hSMul ℝ Y Y (@instHSMul ℝ Y instR.toSMul) (ξ.ofLp i) (x i))
          (@HSMul.hSMul ℝ Y Y (@instHSMul ℝ Y instR.toSMul) (ξ.ofLp j) (x j)) =
        ξ.ofLp i * ξ.ofLp j * @inner ℝ Y _ (x i) (x j)
      rw [@real_inner_smul_left Y _ instR, @real_inner_smul_right Y _ instR]
      ring
    rw [hdist i j, hin]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : ι, ∑ j : ι, (ξ.ofLp i * ‖x i‖ ^ 2) * ξ.ofLp j) = 0 := by
    simp_rw [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
  have h2 : (∑ i : ι, ∑ j : ι, ξ.ofLp i * (ξ.ofLp j * ‖x j‖ ^ 2)) = 0 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, zero_mul]
  have h3 : (∑ i : ι, ∑ j : ι, 2 * @inner ℝ Y _ (sm i) (sm j)) =
      2 * ‖∑ i : ι, sm i‖ ^ 2 := by
    simp_rw [← Finset.mul_sum, ← @inner_sum _ _ _ _ instR, ← @sum_inner _ _ _ _ instR,
      @real_inner_self_eq_norm_sq Y _ instR]
  have hsm : (∑ i : ι, sm i) = ∑ i : ι, ξ.ofLp i • x i :=
    Finset.sum_congr rfl fun i _ ↦ algebraMap_smul 𝕜 (ξ.ofLp i) (x i)
  rw [h1, h2, h3, hsm]
  ring

/-- Inner-product quadratic form identity (`\label{ip-lem}`): for a finite subset `X` of a real
or complex inner-product space `Y` and `ξ ∈ F₀(X)`,
`⟪D_{X,2} ξ, ξ⟫_ℝ = -2 * ‖∑ x : X, ξ_x x‖²`. -/
theorem inner_pDistLin_two_set_eq_neg_two_mul_norm_sum_sq_of_rclike (𝕜 : Type*) {Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (X : Set Y) [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = -2 * ‖∑ x : X, ξ.ofLp x • x.1‖ ^ 2 := by
  classical
  let s : Finset Y := X.toFinset
  let e : X ≃ s :=
    { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, Set.mem_toFinset.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let η : EuclideanSpace ℝ s := WithLp.toLp 2 (fun y : s ↦ ξ.ofLp (e.symm y))
  have hη : η ∈ EuclideanSpace.zeroSumSubmodule s := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
    change ∑ y : s, ξ.ofLp (e.symm y) = 0
    rw [e.symm.sum_comp (fun x ↦ ξ.ofLp x)]
    exact EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have hquad : ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = ⟪Metric.pDistLin 2 s η, η⟫_ℝ := by
    rw [Metric.inner_pDistLin_self, Metric.inner_pDistLin_self]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hd : Metric.distPow 2 (e.symm y) (e.symm z) = Metric.distPow 2 y z := by
      rw [Metric.distPow_def, Metric.distPow_def]
      rfl
    simp only [η, hd]
  have hlin : (∑ y : s, η.ofLp y • y.1) = ∑ x : X, ξ.ofLp x • x.1 := by
    change (∑ y : s, ξ.ofLp (e.symm y) • (e.symm y).1) = ∑ x : X, ξ.ofLp x • x.1
    exact e.symm.sum_comp (fun x ↦ ξ.ofLp x • x.1)
  rw [hquad, Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 s hη, hlin]

/-- Membership in `Metric.affineDepSubmodule` for a zero-sum vector `ξ ∈ F₀(X)` on a finite
subset `X` of a real or complex inner-product space is equivalent to `⟪D_{X,2} ξ, ξ⟫_ℝ = 0`. -/
theorem mem_affineDepSubmodule_set_iff_inner_pDistLin_two_of_rclike (𝕜 : Type*) {Y : Type*}
    [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (X : Set Y) [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ξ ∈ Metric.affineDepSubmodule (Subtype.val : X → Y) ↔ ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = 0 := by
  rw [Metric.mem_affineDepSubmodule,
    inner_pDistLin_two_set_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 X hξ]
  have hsum : ∑ x : X, ξ.ofLp x = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  simp only [hsum, true_and, mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or,
    sq_eq_zero_iff, norm_eq_zero]

/-- Set characterization (`\label{ip-lem}`): for a finite subset `X` of a real or complex
inner-product space `Y`,
`mathcal{F}_0(X) = {ξ ∈ F₀(X) | ⟪D_{X,2} ξ, ξ⟫_ℝ = 0}`. -/
theorem affineDepSubmodule_set_eq_ker_quad_two_of_rclike (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (X : Set Y) [Fintype X] :
    (Metric.affineDepSubmodule (Subtype.val : X → Y) : Set (EuclideanSpace ℝ X)) =
      {ξ ∈ EuclideanSpace.zeroSumSubmodule X | ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = 0} := by
  ext ξ
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hξ, hq⟩ ↦
    (mem_affineDepSubmodule_set_iff_inner_pDistLin_two_of_rclike 𝕜 X hξ).mpr hq⟩
  have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X :=
    Metric.affineDepSubmodule_le_zeroSumSubmodule (Subtype.val : X → Y) h
  exact ⟨hξ, (mem_affineDepSubmodule_set_iff_inner_pDistLin_two_of_rclike 𝕜 X hξ).mp h⟩

/-- Enumerated `Fin (m + 1) → Y` quadratic form identity (`\label{ip-lem}`): for any family
`x : Fin (m + 1) → Y` in a real or complex inner-product space and `ξ ∈ F₀(Fin (m + 1))`,
`⟪D_{x,2} ξ, ξ⟫_ℝ = -2 * ‖∑ i, ξ_i x_i‖²`. -/
theorem inner_sqDistMatrix_enumerated_eq_neg_two_mul_norm_sum_sq_of_rclike (𝕜 : Type*)
    {Y : Type*} {m : ℕ} [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] (x : Fin (m + 1) → Y)
    {ξ : EuclideanSpace ℝ (Fin (m + 1))}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1))) :
    ⟪Matrix.toEuclideanLin (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j) ^ 2) ξ, ξ⟫_ℝ =
      -2 * ‖∑ i : Fin (m + 1), ξ.ofLp i • x i‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  trans ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), dist (x i) (x j) ^ 2 * ξ.ofLp i * ξ.ofLp j
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ξ.ofLp i * ∑ j : Fin (m + 1), dist (x i) (x j) ^ 2 * ξ.ofLp j =
      ∑ j : Fin (m + 1), dist (x i) (x j) ^ 2 * ξ.ofLp i * ξ.ofLp j
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact sum_dist_sq_mul_eq_neg_two_mul_norm_sum_sq_of_rclike (𝕜 := 𝕜) x hξ

/-- Enumerated `Fin (m + 1) → Y` set characterization (`\label{ip-lem}`):
`mathcal{F}_0(x) = {ξ ∈ F₀(Fin (m + 1)) | ⟪D_{x,2} ξ, ξ⟫_ℝ = 0}`. -/
theorem affineDepSubmodule_enumerated_eq_ker_quad_two_of_rclike (𝕜 : Type*) {Y : Type*}
    {m : ℕ} [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (x : Fin (m + 1) → Y) :
    (Metric.affineDepSubmodule x : Set (EuclideanSpace ℝ (Fin (m + 1)))) =
      {ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)) |
        ⟪Matrix.toEuclideanLin (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j) ^ 2) ξ,
          ξ⟫_ℝ = 0} := by
  ext ξ
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Metric.mem_affineDepSubmodule,
    EuclideanSpace.mem_zeroSumSubmodule_iff]
  refine ⟨fun ⟨hz, hlin⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hquad⟩ ↦ ⟨hz, ?_⟩⟩
  · have hmem : ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)) :=
      EuclideanSpace.mem_zeroSumSubmodule_iff.mpr hz
    rw [inner_sqDistMatrix_enumerated_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 x hmem,
      hlin, norm_zero, sq, mul_zero, mul_zero]
  · have hmem : ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)) :=
      EuclideanSpace.mem_zeroSumSubmodule_iff.mpr hz
    rw [inner_sqDistMatrix_enumerated_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 x hmem]
      at hquad
    simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff,
      norm_eq_zero] using hquad

/-! ### 2. Square-Root Embeddings into Inner-Product Spaces -/

/-- `S`-embedding quadratic identity (`\label{s-embed}`): if a finite pseudometric space `X`
admits a square-root embedding `ι : X → Y` into a real or complex inner-product space `Y`, then
for all `ξ ∈ F₀(X)`, `⟪D_X ξ, ξ⟫_ℝ = -2 * ‖∑ x : X, ξ_x ι(x)‖²`. -/
theorem inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding (𝕜 : Type*)
    {X Y : Type*} [RCLike 𝕜] [PseudoMetricSpace X] [Fintype X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] {ι : X → Y}
    (hι : Metric.IsSqrtEmbedding ι) {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = -2 * ‖∑ x : X, ξ.ofLp x • ι x‖ ^ 2 := by
  rw [Metric.inner_pDistLin_self]
  have hrew : (∑ a : X, ∑ b : X, Metric.distPow 1 a b * ξ.ofLp a * ξ.ofLp b) =
      ∑ a : X, ∑ b : X, dist (ι a) (ι b) ^ 2 * ξ.ofLp a * ξ.ofLp b :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [Metric.distPow_one, ← hι.norm_sub_sq a b, dist_eq_norm]
  rw [hrew]
  exact sum_dist_sq_mul_eq_neg_two_mul_norm_sum_sq_of_rclike (𝕜 := 𝕜) ι hξ

/-- Enumerated `S`-embedding quadratic identity (`\label{s-embed}`): for `e : Fin (m + 1) ≃ X`
and a square-root embedding `ι : X → Y`,
`⟪D_{X} ξ, ξ⟫_ℝ = -2 * ‖∑ i, ξ_i ι(e i)‖²` for `ξ ∈ F₀(Fin (m + 1))`. -/
theorem inner_distMatrix_enumerated_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding
    (𝕜 : Type*) {X Y : Type*} {m : ℕ} [RCLike 𝕜] [PseudoMetricSpace X] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] (e : Fin (m + 1) ≃ X)
    {ι : X → Y} (hι : Metric.IsSqrtEmbedding ι) {ξ : EuclideanSpace ℝ (Fin (m + 1))}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1))) :
    ⟪Matrix.toEuclideanLin (Matrix.of fun i j : Fin (m + 1) ↦ dist (e i) (e j)) ξ, ξ⟫_ℝ =
      -2 * ‖∑ i : Fin (m + 1), ξ.ofLp i • ι (e i)‖ ^ 2 := by
  let _ : Fintype X := Fintype.ofEquiv (Fin (m + 1)) e
  let η : EuclideanSpace ℝ X := WithLp.toLp 2 (fun x ↦ ξ.ofLp (e.symm x))
  have hη : η ∈ EuclideanSpace.zeroSumSubmodule X := by
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
    change ∑ x : X, ξ.ofLp (e.symm x) = 0
    rw [e.symm.sum_comp (fun i ↦ ξ.ofLp i)]
    exact EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have hquad : ⟪Matrix.toEuclideanLin (Matrix.of fun i j : Fin (m + 1) ↦ dist (e i) (e j)) ξ,
        ξ⟫_ℝ =
      ⟪Metric.pDistLin 1 X η, η⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Metric.inner_pDistLin_self,
      ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ξ.ofLp i * ∑ j : Fin (m + 1), dist (e i) (e j) * ξ.ofLp j =
      ∑ y : X, Metric.distPow 1 (e i) y * η.ofLp (e i) * η.ofLp y
    rw [Finset.mul_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [η, Metric.distPow_one, Equiv.symm_apply_apply]
    ring
  have hlin : (∑ x : X, η.ofLp x • ι x) = ∑ i : Fin (m + 1), ξ.ofLp i • ι (e i) := by
    change (∑ x : X, ξ.ofLp (e.symm x) • ι x) = ∑ i : Fin (m + 1), ξ.ofLp i • ι (e i)
    rw [← e.sum_comp (fun x ↦ ξ.ofLp (e.symm x) • ι x)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hquad,
    inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding 𝕜 hι hη, hlin]

/-! ### 3. Affine Dependence, `2`-Polygonal Equalities, and Supremal Separation -/

/-- Characterization of affine dependence and nontrivial `2`-polygonal equalities
(`\label{ip-eq}`) for a finite subset `X` of a real or complex inner-product space `Y`. -/
theorem affineDependent_tfae_of_rclike (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y] (X : Set Y) [Fintype X] :
    List.TFAE
      [¬ AffineIndependent ℝ (Subtype.val : X → Y),
       ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 ∧ ∑ x : X, ξ.ofLp x • x.1 = 0,
       ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 ∧ ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = 0,
       Metric.affineDepSubmodule (Subtype.val : X → Y) ≠ ⊥] := by
  tfae_have 1 ↔ 4 := by
    rw [ne_eq, Metric.affineDepSubmodule_eq_bot_iff_affineIndependent]
  tfae_have 4 ↔ 2 := by
    rw [Submodule.ne_bot_iff]
    refine ⟨fun ⟨ξ, hmem, hne⟩ ↦ ?_, fun ⟨ξ, hξ, hne, hlin⟩ ↦ ?_⟩
    · exact ⟨ξ, Metric.affineDepSubmodule_le_zeroSumSubmodule _ hmem, hne,
        (Metric.mem_affineDepSubmodule _).mp hmem |>.2⟩
    · exact ⟨ξ, (Metric.mem_affineDepSubmodule _).mpr
        ⟨EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ, hlin⟩, hne⟩
  tfae_have 2 ↔ 3 := by
    refine exists_congr fun ξ ↦ and_congr_right fun hξ ↦ and_congr_right fun _ ↦ ?_
    rw [inner_pDistLin_two_set_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 X hξ]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff,
      norm_eq_zero]
  tfae_finish

/-- Equivalence between isotropic zero-sum vectors for `D_{X,2}` and nontrivial `2`-polygonal
equalities on a finite subset `X` of a metric space. -/
theorem exists_zeroSum_inner_pDistLin_two_eq_zero_iff_hasNontrivialPolygonalEquality
    {X : Type*} [MetricSpace X] [Fintype X] :
    (∃ ξ ∈ EuclideanSpace.zeroSumSubmodule X, ξ ≠ 0 ∧ ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ = 0) ↔
      Metric.HasNontrivialPolygonalEquality 2 X :=
  Metric.hasNontrivialPolygonalEquality_fintype_iff.symm

/-- A finite subset `X` of a real or complex inner-product space `Y` is affinely dependent over
`ℝ` if and only if it admits a nontrivial `2`-polygonal equality (`\label{ip-eq}`). -/
theorem affineDependent_iff_hasNontrivialPolygonalEquality_two_of_rclike (𝕜 : Type*)
    {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (X : Set Y) [Finite X] :
    ¬ AffineIndependent ℝ (Subtype.val : X → Y) ↔ Metric.HasNontrivialPolygonalEquality 2 X := by
  let _ := Fintype.ofFinite X
  exact ((affineDependent_tfae_of_rclike 𝕜 X).out 1 3).trans
    exists_zeroSum_inner_pDistLin_two_eq_zero_iff_hasNontrivialPolygonalEquality

/-- Enumerated `Fin (m + 1) → Y` version of the affine-dependence characterization
(`\label{ip-eq}`) in a real or complex inner-product space. -/
theorem affineDependent_enumerated_tfae_of_rclike (𝕜 : Type*) {Y : Type*} {m : ℕ} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (x : Fin (m + 1) → Y) :
    List.TFAE
      [¬ AffineIndependent ℝ x,
       ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)),
         ξ ≠ 0 ∧ ∑ i : Fin (m + 1), ξ.ofLp i • x i = 0,
       ∃ ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)),
         ξ ≠ 0 ∧ ⟪Matrix.toEuclideanLin
           (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j) ^ 2) ξ, ξ⟫_ℝ = 0,
       Metric.affineDepSubmodule x ≠ ⊥] := by
  tfae_have 1 ↔ 4 := by
    rw [ne_eq, Metric.affineDepSubmodule_eq_bot_iff_affineIndependent]
  tfae_have 4 ↔ 2 := by
    rw [Submodule.ne_bot_iff]
    refine ⟨fun ⟨ξ, hmem, hne⟩ ↦ ?_, fun ⟨ξ, hξ, hne, hlin⟩ ↦ ?_⟩
    · exact ⟨ξ, Metric.affineDepSubmodule_le_zeroSumSubmodule _ hmem, hne,
        (Metric.mem_affineDepSubmodule _).mp hmem |>.2⟩
    · exact ⟨ξ, (Metric.mem_affineDepSubmodule _).mpr
        ⟨EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ, hlin⟩, hne⟩
  tfae_have 2 ↔ 3 := by
    refine exists_congr fun ξ ↦ and_congr_right fun hξ ↦ and_congr_right fun _ ↦ ?_
    rw [inner_sqDistMatrix_enumerated_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 x hξ]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff,
      norm_eq_zero]
  tfae_finish

/-- Supremal `p`-negative type separation (`main.tex` lines 965–969) in a real or complex
inner-product space `Y`: if `X` is finite and affinely dependent and `Z` is finite and affinely
independent, then `wp(X) = 2 < wp(Z)`. -/
theorem supremal_eq_two_and_two_lt_of_affineDependent_independent_of_rclike (𝕜 : Type*)
    {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y]
    [IsScalarTower ℝ 𝕜 Y] (X Z : Set Y) [Finite X] [Finite Z]
    (hX : ¬ AffineIndependent ℝ (Subtype.val : X → Y))
    (hZ : AffineIndependent ℝ (Subtype.val : Z → Y)) :
    Metric.supremalPNegativeType X = 2 ∧ (2 : ℝ≥0∞) < Metric.supremalPNegativeType Z := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Z
  let instR : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  have h2Y : (2 : ℝ≥0∞) ≤ Metric.supremalPNegativeType Y :=
    @Metric.two_le_supremalPNegativeType_of_innerProductSpace Y _ instR
  have h2_le_X : (2 : ℝ≥0∞) ≤ Metric.supremalPNegativeType X :=
    h2Y.trans (isometry_subtype_coe : Isometry (Subtype.val : X → Y)).supremalPNegativeType_le
  have h2_le_Z : (2 : ℝ≥0∞) ≤ Metric.supremalPNegativeType Z :=
    h2Y.trans (isometry_subtype_coe : Isometry (Subtype.val : Z → Y)).supremalPNegativeType_le
  have hpol_X : Metric.HasNontrivialPolygonalEquality 2 X :=
    (affineDependent_iff_hasNontrivialPolygonalEquality_two_of_rclike 𝕜 X).mp hX
  have hnot_strict_X : ¬ Metric.IsStrictPNegativeType 2 X :=
    mt Metric.isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality.mp (not_not.mpr hpol_X)
  have hX_le : Metric.supremalPNegativeType X ≤ 2 := by
    by_contra! hlt
    exact hnot_strict_X (Metric.isStrictPNegativeType_of_lt_supremalPNegativeType (by norm_num)
      (by simpa only [ENNReal.ofReal_ofNat] using hlt))
  have hZ_gt : (2 : ℝ≥0∞) < Metric.supremalPNegativeType Z := by
    by_contra! hle
    have hZ_eq : Metric.supremalPNegativeType Z = 2 := le_antisymm hle h2_le_Z
    have hZ_ne : Metric.supremalPNegativeType Z ≠ ⊤ := by rw [hZ_eq]; exact ENNReal.ofNat_ne_top
    have hnot_strict_Z := Metric.not_isStrictPNegativeType_supremalPNegativeType hZ_ne
    have hZ_toReal : (Metric.supremalPNegativeType Z).toReal = 2 := by rw [hZ_eq]; norm_num
    rw [hZ_toReal] at hnot_strict_Z
    have hpol_Z : Metric.HasNontrivialPolygonalEquality 2 Z := by
      simpa only [Metric.isStrictPNegativeType_iff_not_hasNontrivialPolygonalEquality, not_not]
        using hnot_strict_Z
    exact ((affineDependent_iff_hasNontrivialPolygonalEquality_two_of_rclike 𝕜 Z).mpr
      hpol_Z) hZ
  exact ⟨le_antisymm hX_le h2_le_X, hZ_gt⟩

/-- Supremal `p`-negative type separation (`main.tex` lines 965–969): in a real inner-product
space `Y`, if `X` is finite and affinely dependent and `Z` is finite and affinely independent,
then `wp(X) = 2 < wp(Z)`. -/
theorem supremal_eq_two_and_two_lt_of_affineDependent_independent {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (X Z : Set Y) [Finite X] [Finite Z]
    (hX : ¬ AffineIndependent ℝ (Subtype.val : X → Y))
    (hZ : AffineIndependent ℝ (Subtype.val : Z → Y)) :
    Metric.supremalPNegativeType X = 2 ∧ (2 : ℝ≥0∞) < Metric.supremalPNegativeType Z :=
  supremal_eq_two_and_two_lt_of_affineDependent_independent_of_rclike ℝ X Z hX hZ

/-! ### 4. `1`-Polygonal Equalities and Distance-Matrix Kernel in Weighted Hamming Cubes -/

private lemma sum_dist_mul_eq_zero_of_sum_smul_eq_zero {n : ℕ} {ι : Type*} [Fintype ι]
    {w : Fin n → ℝ} (hw : IsPosWeight w) {f : ι → PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hf : ∀ i, f i ∈ weightedHammingCube w) {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule ι) (hlin : ∑ i : ι, ξ.ofLp i • f i = 0)
    (i : ι) :
    ∑ j : ι, dist (f i) (f j) * ξ.ofLp j = 0 := by
  have hsum_ξ : ∑ j : ι, ξ.ofLp j = 0 := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ
  have hcoord : ∀ k : Fin n, ∑ j : ι, w k * unweightVec w (f j) k * ξ.ofLp j = 0 := fun k ↦ by
    have hk := congrArg (fun v : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ v k) hlin
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hk
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hk
    rw [coord_eq_mul_unweightVec hw (f j) k, mul_comm]
  have hrew : (∑ j : ι, dist (f i) (f j) * ξ.ofLp j) =
      ∑ j : ι, ∑ k : Fin n,
        ((w k * unweightVec w (f i) k) * ξ.ofLp j +
          (w k * unweightVec w (f j) k * ξ.ofLp j) -
          2 * unweightVec w (f i) k * (w k * unweightVec w (f j) k * ξ.ofLp j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dist_eq_sum_weight_mul_abs_unweightVec hw (f i) (f j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_unweightVec_sub_coord hw (hf i) (hf j) k]
    ring
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ξ, mul_zero,
    hcoord k]
  ring

/-- Characterization of `1`-polygonal equalities in `weightedHammingCube w` (`\label{1-poly}`):
for `ξ ∈ F₀(X)`, `∑ x, ξ_x x = 0`, `⟪D_X ξ, ξ⟫_ℝ = 0`, and `D_X ξ = 0` are equivalent. -/
theorem one_polygonal_equality_tfae_of_subset_weightedHammingCube {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    List.TFAE
      [∑ x : X, ξ.ofLp x • x.1 = 0,
       ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0,
       Metric.pDistLin 1 X ξ = 0] := by
  have hι : Metric.IsSqrtEmbedding (fun p : X ↦ naturalSEmbedding w p.1) :=
    isSqrtEmbedding_naturalSEmbedding_of_subset hw hX
  tfae_have 2 ↔ 1 := by
    rw [inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding ℝ hι hξ]
    have hmap : (∑ x : X, ξ.ofLp x • naturalSEmbedding w x.1) =
        naturalSEmbedding w (∑ x : X, ξ.ofLp x • x.1) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ ↦ (map_smul (naturalSEmbedding w) (ξ.ofLp x) x.1).symm
    rw [hmap]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff,
      norm_eq_zero, naturalSEmbedding_eq_zero_iff hw]
  tfae_have 1 → 3 := fun hlin ↦ by
    ext p
    rw [Metric.ofLp_pDistLin_apply, PiLp.zero_apply]
    simp_rw [Metric.distPow_one, Subtype.dist_eq]
    exact sum_dist_mul_eq_zero_of_sum_smul_eq_zero hw (fun q : X ↦ hX q.2) hξ hlin p
  tfae_have 3 → 2 := fun hzero ↦ by rw [hzero, inner_zero_left]
  tfae_finish

/-- Membership in `Metric.affineDepSubmodule` on `X ⊆ weightedHammingCube w` is equivalent for
`ξ ∈ F₀(X)` to `⟪D_X ξ, ξ⟫_ℝ = 0`. -/
theorem mem_affineDepSubmodule_iff_inner_pDistLin_one_of_subset_weightedHammingCube {n : ℕ}
    {w : Fin n → ℝ} (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ξ ∈ Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0 := by
  rw [Metric.mem_affineDepSubmodule,
    and_iff_right (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ)]
  exact (one_polygonal_equality_tfae_of_subset_weightedHammingCube hw hX hξ).out 1 2

/-- Membership in `Metric.affineDepSubmodule` on `X ⊆ weightedHammingCube w` is equivalent for
`ξ ∈ F₀(X)` to `D_X ξ = 0`. -/
theorem mem_affineDepSubmodule_iff_pDistLin_one_eq_zero_of_subset_weightedHammingCube {n : ℕ}
    {w : Fin n → ℝ} (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] {ξ : EuclideanSpace ℝ X}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X) :
    ξ ∈ Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      Metric.pDistLin 1 X ξ = 0 := by
  rw [Metric.mem_affineDepSubmodule,
    and_iff_right (EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ)]
  exact (one_polygonal_equality_tfae_of_subset_weightedHammingCube hw hX hξ).out 1 3

/-- Enumerated `Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)` version of `\label{1-poly}`. -/
theorem one_polygonal_equality_tfae_enumerated_weightedHammingCube {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)}
    (hx : ∀ i, x i ∈ weightedHammingCube w) {ξ : EuclideanSpace ℝ (Fin (m + 1))}
    (hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1))) :
    List.TFAE
      [∑ i : Fin (m + 1), ξ.ofLp i • x i = 0,
       ⟪Matrix.toEuclideanLin (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)) ξ, ξ⟫_ℝ = 0,
       Matrix.toEuclideanLin (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)) ξ = 0] := by
  set D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ dist (x i) (x j)
  tfae_have 2 ↔ 1 := by
    have hquad : ⟪Matrix.toEuclideanLin D ξ, ξ⟫_ℝ =
        -2 * ‖∑ i : Fin (m + 1), ξ.ofLp i • naturalSEmbedding w (x i)‖ ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      trans ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          dist (naturalSEmbedding w (x i)) (naturalSEmbedding w (x j)) ^ 2 *
            ξ.ofLp i * ξ.ofLp j
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ξ.ofLp i * ∑ j : Fin (m + 1), dist (x i) (x j) * ξ.ofLp j =
          ∑ j : Fin (m + 1),
            dist (naturalSEmbedding w (x i)) (naturalSEmbedding w (x j)) ^ 2 *
              ξ.ofLp i * ξ.ofLp j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← norm_naturalSEmbedding_sub_sq hw (hx i) (hx j), ← dist_eq_norm]
        ring
      · exact sum_dist_sq_mul_eq_neg_two_mul_norm_sum_sq_of_rclike (𝕜 := ℝ)
          (fun i ↦ naturalSEmbedding w (x i)) hξ
    have hmap : (∑ i : Fin (m + 1), ξ.ofLp i • naturalSEmbedding w (x i)) =
        naturalSEmbedding w (∑ i : Fin (m + 1), ξ.ofLp i • x i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul (naturalSEmbedding w) (ξ.ofLp i) (x i)).symm
    rw [hquad, hmap]
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff,
      norm_eq_zero, naturalSEmbedding_eq_zero_iff hw]
  tfae_have 1 → 3 := fun hlin ↦ by
    ext i
    change (∑ j : Fin (m + 1), dist (x i) (x j) * ξ.ofLp j) = 0
    exact sum_dist_mul_eq_zero_of_sum_smul_eq_zero hw hx hξ hlin i
  tfae_have 3 → 2 := fun hzero ↦ by rw [hzero, inner_zero_left]
  tfae_finish

/-- Kernel characterization (`\label{s-san-i}`): for any nontrivial finite subset `X` of
`weightedHammingCube w`, `ker(D_X) = F₀(X) ∩ {ξ | ∑ x, ξ_x x = 0}`. -/
theorem ker_pDistLin_one_eq_affineDepSubmodule_weightedHammingCube {n : ℕ}
    {w : Fin n → ℝ} (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] [Nontrivial X] :
    LinearMap.ker (Metric.pDistLin 1 X) =
      Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  have hker_le : LinearMap.ker (Metric.pDistLin 1 X) ≤ EuclideanSpace.zeroSumSubmodule X :=
    Metric.ker_pDistLin_one_le_zeroSumSubmodule (isPNegativeType_one_subset_piLp X)
  ext ξ
  refine ⟨fun hker ↦ ?_, fun haff ↦ ?_⟩
  · have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X := hker_le hker
    exact (mem_affineDepSubmodule_iff_pDistLin_one_eq_zero_of_subset_weightedHammingCube hw hX
      hξ).mpr (LinearMap.mem_ker.mp hker)
  · have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X :=
      Metric.affineDepSubmodule_le_zeroSumSubmodule _ haff
    rw [LinearMap.mem_ker]
    exact (mem_affineDepSubmodule_iff_pDistLin_one_eq_zero_of_subset_weightedHammingCube hw hX
      hξ).mp haff

/-- Singular-kernel remark at `wp(X) = 1` (`\label{s-san-ii}`): if a nontrivial finite subset
`X ⊆ weightedHammingCube w` satisfies `wp(X) = 1`, then `det(D_X) = 0`, `ker(D_X)` is nontrivial,
and every nonzero `ξ ∈ ker(D_X)` satisfies `ξ ∈ F₀(X)`, `∑ x, ξ_x x = 0`, and `⟪D_X ξ, ξ⟫_ℝ = 0`.
-/
theorem remark_supremal_eq_one_weightedHammingCube {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] [DecidableEq X] [Nontrivial X]
    (hwp : Metric.supremalPNegativeType X = 1) :
    (Metric.distMatrix X).det = 0 ∧
    LinearMap.ker (Metric.pDistLin 1 X) ≠ ⊥ ∧
    (∀ ξ ∈ LinearMap.ker (Metric.pDistLin 1 X), ξ ≠ 0 →
      ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧
      ∑ x : X, ξ.ofLp x • x.1 = 0 ∧
      ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0) ∧
    Metric.HasNontrivialPolygonalEquality 1 X := by
  obtain ⟨hnot_unit, _, hker_iso, hex, hpol⟩ :=
    remark_piLp_supremal_eq_one (isometry_subtype_coe : Isometry (Subtype.val : X → _)) hwp
  refine ⟨not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hnot_unit),
    (Submodule.ne_bot_iff (LinearMap.ker (Metric.pDistLin 1 X))).mpr hex, fun ξ hker hne ↦ ?_,
    hpol⟩
  obtain ⟨hξ, hquad⟩ := hker_iso ξ hker hne
  have haff : ξ ∈ Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
    rwa [← ker_pDistLin_one_eq_affineDepSubmodule_weightedHammingCube hw hX]
  exact ⟨hξ, (Metric.mem_affineDepSubmodule _).mp haff |>.2, hquad⟩

/-! ### 5. Rank of the Distance Matrix in Weighted Hamming Cubes -/

private lemma ker_distMatrix_enumerated_le_zeroSum {n m : ℕ}
    {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hinj : Function.Injective x) (hm : 1 ≤ m)
    {ξ : Fin (m + 1) → ℝ}
    (hker : ξ ∈ LinearMap.ker (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).mulVecLin) :
    ∑ i : Fin (m + 1), ξ i = 0 := by
  classical
  let X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) := Set.range x
  let e : Fin (m + 1) ≃ X := Equiv.ofInjective x hinj
  let _ : Fintype X := Fintype.ofEquiv (Fin (m + 1)) e
  have hnt : Nontrivial X :=
    ⟨⟨e 0, e 1, e.injective.ne (Fin.ne_of_val_ne (by simp; omega))⟩⟩
  let η : EuclideanSpace ℝ X := WithLp.toLp 2 (fun p ↦ ξ (e.symm p))
  have hη_ker : η ∈ LinearMap.ker (Metric.pDistLin 1 X) := by
    rw [LinearMap.mem_ker]
    ext p
    rw [Metric.ofLp_pDistLin_apply, PiLp.zero_apply, ← e.sum_comp]
    have hrow := congrFun (LinearMap.mem_ker.mp hker) (e.symm p)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at hrow
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hrow
    have hpe : p.1 = x (e.symm p) := (congrArg Subtype.val (e.apply_symm_apply p)).symm
    simp only [η, Metric.distPow_one, Subtype.dist_eq, Equiv.symm_apply_apply]
    change dist p.1 (x j) * ξ j = dist (x (e.symm p)) (x j) * ξ j
    rw [hpe]
  have hle :=
    Metric.ker_pDistLin_one_le_zeroSumSubmodule (isPNegativeType_one_subset_piLp X) hη_ker
  have hsum := EuclideanSpace.mem_zeroSumSubmodule_iff.mp hle
  change ∑ p : X, ξ (e.symm p) = 0 at hsum
  rwa [e.symm.sum_comp] at hsum

private lemma rank_distMatrix_enumerated_of_zero {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : ∀ i, x i ∈ weightedHammingCube w)
    (hinj : Function.Injective x) (hm : 1 ≤ m) (hx0 : x 0 = 0) :
    (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).rank =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ x i.succ - x 0)) + 1 := by
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ dist (x i) (x j)
  let A : Matrix (Fin n) (Fin (m + 1)) ℝ := Matrix.of fun k j ↦ x j k
  have hA_mulVec : ∀ (ξ : Fin (m + 1) → ℝ) (k : Fin n),
      (A *ᵥ ξ) k = (∑ j : Fin (m + 1), ξ j • x j) k := fun ξ k ↦ by
    simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hA_ker_iff : ∀ ξ : Fin (m + 1) → ℝ,
      ξ ∈ LinearMap.ker A.mulVecLin ↔ ∑ j : Fin (m + 1), ξ j • x j = 0 := fun ξ ↦ by
    rw [LinearMap.mem_ker]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext k
      rw [PiLp.zero_apply, ← hA_mulVec ξ k]
      exact congrFun h k
    · ext k
      change (A *ᵥ ξ) k = 0
      rw [hA_mulVec ξ k, h, PiLp.zero_apply]
  have hD_rank_null : D.rank + Module.finrank ℝ (LinearMap.ker D.mulVecLin) = m + 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    simpa only [Matrix.rank, Module.finrank_fin_fun] using hr
  have hA_rank_null : A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = m + 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa only [Matrix.rank, Module.finrank_fin_fun] using hr
  let e0 : Fin (m + 1) → ℝ := Pi.single 0 1
  have he0_sum : ∑ j : Fin (m + 1), e0 j = 1 := by simp [e0]
  have he0_ker : e0 ∈ LinearMap.ker A.mulVecLin := by
    rw [hA_ker_iff]
    simp [e0, hx0]
  let N : Submodule ℝ (Fin (m + 1) → ℝ) :=
    LinearMap.ker A.mulVecLin ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) 0)
  have hN_fin : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Module.finrank ℝ N + 1 := by
    let φ : LinearMap.ker A.mulVecLin →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) 0).comp (LinearMap.ker A.mulVecLin).subtype
    have hφ_range : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨r • ⟨e0, he0_ker⟩, ?_⟩
      simp [φ, e0]
    have hφ_ker_equiv : N ≃ₗ[ℝ] LinearMap.ker φ :=
      { toFun := fun η ↦ ⟨⟨η.1, η.2.1⟩, η.2.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun η ↦ ⟨η.1.1, η.1.2, η.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_range, finrank_top, Module.finrank_self, ← hφ_ker_equiv.finrank_eq, add_comm] at hr
    exact hr.symm
  have hD_ker_equiv : LinearMap.ker D.mulVecLin ≃ₗ[ℝ] N := by
    have hD_mem_A : ∀ ξ ∈ LinearMap.ker D.mulVecLin, ξ ∈ LinearMap.ker A.mulVecLin := by
      intro ξ hξ
      have hsum : ∑ j : Fin (m + 1), ξ j = 0 := ker_distMatrix_enumerated_le_zeroSum hinj hm hξ
      let ξ' : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 ξ
      have hξ'_mem : ξ' ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)) :=
        EuclideanSpace.mem_zeroSumSubmodule_iff.mpr hsum
      have hDξ' : Matrix.toEuclideanLin D ξ' = 0 := by
        ext i
        have hrow := congrFun (LinearMap.mem_ker.mp hξ) i
        simpa [Matrix.toEuclideanLin, Matrix.mulVecLin_apply, ξ'] using hrow
      have hlin := ((one_polygonal_equality_tfae_enumerated_weightedHammingCube hw hx hξ'_mem).out
        3 1).mp hDξ'
      exact (hA_ker_iff ξ).mpr hlin
    have hN_mem_D :
        ∀ η ∈ N, (-(∑ j : Fin (m + 1), η j)) • e0 + η ∈ LinearMap.ker D.mulVecLin := by
      intro η hη
      let v : Fin (m + 1) → ℝ := (-(∑ j : Fin (m + 1), η j)) • e0 + η
      have hv_sum : ∑ j : Fin (m + 1), v j = 0 := by
        simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, he0_sum, mul_one, neg_add_cancel]
      have hv_A : v ∈ LinearMap.ker A.mulVecLin :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ he0_ker) hη.1
      have hv_lin : ∑ j : Fin (m + 1), v j • x j = 0 := (hA_ker_iff v).mp hv_A
      let v' : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
      have hv'_mem : v' ∈ EuclideanSpace.zeroSumSubmodule (Fin (m + 1)) :=
        EuclideanSpace.mem_zeroSumSubmodule_iff.mpr hv_sum
      have hDv' := ((one_polygonal_equality_tfae_enumerated_weightedHammingCube hw hx hv'_mem).out
        1 3).mp hv_lin
      rw [LinearMap.mem_ker]
      ext i
      have hrow := congrArg (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z.ofLp i) hDv'
      change (D *ᵥ v) i = 0
      simpa [D, Matrix.toEuclideanLin, Matrix.mulVecLin_apply, v'] using hrow
    refine
      { toFun := fun ξ ↦ ⟨ξ.1 - ξ.1 0 • e0, Submodule.sub_mem _ (hD_mem_A ξ.1 ξ.2)
          (Submodule.smul_mem _ _ he0_ker), by simp [e0]⟩
        map_add' := fun a b ↦ by ext i; simp; ring
        map_smul' := fun c a ↦ by ext i; simp; ring
        invFun := fun η ↦ ⟨(-(∑ j : Fin (m + 1), η.1 j)) • e0 + η.1, hN_mem_D η.1 η.2⟩
        left_inv := fun ξ ↦ by
          ext i
          have hsum : ∑ j : Fin (m + 1), ξ.1 j = 0 :=
            ker_distMatrix_enumerated_le_zeroSum hinj hm ξ.2
          have hsub_sum : (∑ j : Fin (m + 1), (ξ.1 - ξ.1 0 • e0) j) = -ξ.1 0 := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
              ← Finset.mul_sum, he0_sum, mul_one, hsum, zero_sub]
          dsimp only
          rw [hsub_sum]
          by_cases hi : i = 0 <;> simp [e0, hi]
        right_inv := fun η ↦ by
          ext i
          have h0 : η.1 0 = 0 := η.2.2
          dsimp only
          by_cases hi : i = 0 <;> simp [e0, hi, h0] }
  have hrank_D : D.rank = A.rank + 1 := by
    have hker_eq : Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker D.mulVecLin) + 1 := by
      rw [hN_fin, hD_ker_equiv.finrank_eq]
    omega
  have hspan_eq :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ x i.succ - x 0)) =
        A.rank := by
    let eLp : PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      WithLp.linearEquiv 1 ℝ (Fin n → ℝ)
    have hmap_eq :
        Submodule.map eLp.toLinearMap
            (Submodule.span ℝ (Set.range fun i : Fin m ↦ x i.succ - x 0)) =
          Submodule.span ℝ (Set.range A.col) := by
      rw [Submodule.map_span]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨i.succ, ?_⟩
        ext k
        simp [A, hx0, eLp]
      · rintro _ ⟨j, rfl⟩
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · have hcol0 : A.col 0 = 0 := by ext k; simp [A, hx0]
          rw [hcol0]
          exact Submodule.zero_mem _
        · refine Submodule.subset_span ⟨x i.succ - x 0, ⟨i, rfl⟩, ?_⟩
          ext k
          simp [A, hx0, eLp]
    rw [Matrix.rank, Matrix.range_mulVecLin, ← eLp.finrank_map_eq, hmap_eq]
  rw [← hspan_eq] at hrank_D
  exact hrank_D

/-- Enumerated distance-matrix rank identity (`\label{rank-thm}`, `\label{rank-ident}`): for
`X ⊆ weightedHammingCube w` enumerated by `e : Fin (m + 1) ≃ X` with `1 ≤ m`,
`rank(D_X) = dim span(e(1) - e(0), ..., e(m) - e(0)) + 1`. -/
theorem rank_distMatrix_enumerated_of_subset_weightedHammingCube {n m : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] (e : Fin (m + 1) ≃ X) (hm : 1 ≤ m) :
    (Metric.distMatrix X).rank =
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun i : Fin m ↦ (e i.succ).1 - (e 0).1)) + 1 := by
  let x₀ : PiLp 1 (fun _ : Fin n ↦ ℝ) := (e 0).1
  let S : Set (Fin n) := {k : Fin n | x₀ k ≠ 0}
  let y : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ) := fun i ↦ coordReflect w S (e i).1
  have hy_mem : ∀ i, y i ∈ weightedHammingCube w := fun i ↦
    (coordReflect_mem_weightedHammingCube_iff w S).mpr (hX (e i).2)
  have hy_inj : Function.Injective y :=
    (coordReflect w S).injective.comp (Subtype.val_injective.comp e.injective)
  have hy0 : y 0 = 0 := coordReflect_support_self (hX (e 0).2)
  have hD_eq : (Metric.distMatrix X).submatrix e e = Matrix.of fun i j ↦ dist (y i) (y j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Metric.distMatrix_apply, Matrix.of_apply, y]
    exact ((coordReflect w S).dist_eq (e i).1 (e j).1).symm
  have hrank_D : (Metric.distMatrix X).rank =
      (Matrix.of fun i j : Fin (m + 1) ↦ dist (y i) (y j)).rank := by
    rw [← Matrix.rank_submatrix (Metric.distMatrix X) e e, hD_eq]
  have hrank_y := rank_distMatrix_enumerated_of_zero hw hy_mem hy_inj hm hy0
  have hspan_eq := finrank_span_succ_sub_zero_coordReflect w S (fun i ↦ (e i).1)
  rw [hrank_D, hrank_y]
  simpa only [y] using congrArg (· + 1) hspan_eq

/-- Tuple form of the distance-matrix rank identity (`\label{rank-thm}`, `\label{rank-ident}`). -/
theorem rank_distMatrix_enumerated {n m : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {x : Fin (m + 1) → PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : ∀ i, x i ∈ weightedHammingCube w)
    (hinj : Function.Injective x) (hm : 1 ≤ m) :
    (Matrix.of fun i j : Fin (m + 1) ↦ dist (x i) (x j)).rank =
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin m ↦ x i.succ - x 0)) + 1 := by
  classical
  let X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) := Set.range x
  let e : Fin (m + 1) ≃ X := Equiv.ofInjective x hinj
  let _ : Fintype X := Fintype.ofEquiv (Fin (m + 1)) e
  have hX : X ⊆ weightedHammingCube w := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  have hD_eq : (Metric.distMatrix X).submatrix e e = Matrix.of fun i j ↦ dist (x i) (x j) := by
    ext i j
    simp only [Matrix.submatrix_apply, Metric.distMatrix_apply, Matrix.of_apply, Subtype.dist_eq]
    rfl
  rw [← hD_eq, Matrix.rank_submatrix]
  exact rank_distMatrix_enumerated_of_subset_weightedHammingCube hw hX e hm

/-- Subset form of the distance-matrix rank theorem (`\label{rank-thm}`, `\label{rank-ident}`):
for any nontrivial finite subset `X ⊆ weightedHammingCube w`,
`rank(D_X) = dim(vectorSpan ℝ X) + 1` and `rank(D_X) ≤ n + 1`. -/
theorem rank_distMatrix_eq_finrank_vectorSpan_add_one {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [Nontrivial X] :
    (Metric.distMatrix X).rank = Module.finrank ℝ (vectorSpan ℝ X) + 1 ∧
      (Metric.distMatrix X).rank ≤ n + 1 := by
  have hcard : 2 ≤ Fintype.card X := Fintype.one_lt_card
  let m : ℕ := Fintype.card X - 1
  have hcard_eq : Fintype.card X = m + 1 := by omega
  let e : Fin (m + 1) ≃ X := (Fintype.equivFinOfCardEq hcard_eq).symm
  have hm : 1 ≤ m := by omega
  have hspan_eq :
      Submodule.span ℝ (Set.range fun i : Fin m ↦ (e i.succ).1 - (e 0).1) = vectorSpan ℝ X := by
    rw [vectorSpan_def]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(e i.succ).1, (e i.succ).2, (e 0).1, (e 0).2, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, hab⟩
      have hmem : ∀ p : X, p.1 - (e 0).1 ∈
          Submodule.span ℝ (Set.range fun i : Fin m ↦ (e i.succ).1 - (e 0).1) := fun p ↦ by
        obtain ⟨j, hj⟩ := e.surjective p
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
        · rw [← hj, sub_self]
          exact Submodule.zero_mem _
        · rw [← hj]
          exact Submodule.subset_span ⟨i, rfl⟩
      have hsub : a - b = (a - (e 0).1) - (b - (e 0).1) := by abel
      dsimp only at hab
      rw [← hab, vsub_eq_sub, hsub]
      exact Submodule.sub_mem _ (hmem ⟨a, ha⟩) (hmem ⟨b, hb⟩)
  have hrank : (Metric.distMatrix X).rank = Module.finrank ℝ (vectorSpan ℝ X) + 1 := by
    rw [← hspan_eq]
    exact rank_distMatrix_enumerated_of_subset_weightedHammingCube hw hX e hm
  have hfin_ambient : Module.finrank ℝ (PiLp 1 (fun _ : Fin n ↦ ℝ)) = n := by
    rw [(WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).finrank_eq, Module.finrank_fin_fun]
  have hle : Module.finrank ℝ (vectorSpan ℝ X) ≤ n := by
    have hle' := Submodule.finrank_le (vectorSpan ℝ X)
    rwa [hfin_ambient] at hle'
  exact ⟨hrank, by omega⟩

/-- Dimension upper bound (`main.tex` line 1128): for any nontrivial finite subset
`X ⊆ weightedHammingCube w ⊆ ℝ^n`, `(Metric.distMatrix X).rank ≤ n + 1`. -/
theorem rank_distMatrix_le_dim_add_one {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [Nontrivial X] :
    (Metric.distMatrix X).rank ≤ n + 1 :=
  (rank_distMatrix_eq_finrank_vectorSpan_add_one hw hX).2

/-! ### 6. Affine Dependence and Kernels Under Arbitrary `S`-Embeddings -/

/-- Equality of affine-dependence submodules under any `S`-embedding into a real or complex
inner-product space (`\label{s-embedding}`). -/
theorem affineDepSubmodule_isSqrtEmbedding_eq_affineDepSubmodule {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    Metric.affineDepSubmodule (fun p : X ↦ ι ⟨p.1, hX p.2⟩) =
      Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  have hιX : Metric.IsSqrtEmbedding (fun p : X ↦ ι ⟨p.1, hX p.2⟩) :=
    hι.comp_isometry (Isometry.of_dist_eq fun _ _ ↦ rfl)
  ext ξ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X :=
      Metric.affineDepSubmodule_le_zeroSumSubmodule _ h
    have hlin : ∑ p : X, ξ.ofLp p • ι ⟨p.1, hX p.2⟩ = 0 :=
      (Metric.mem_affineDepSubmodule _).mp h |>.2
    have hquad : ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0 := by
      rw [inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding 𝕜 hιX hξ,
        hlin, norm_zero, sq, mul_zero, mul_zero]
    exact (mem_affineDepSubmodule_iff_inner_pDistLin_one_of_subset_weightedHammingCube hw hX
      hξ).mpr hquad
  · have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X :=
      Metric.affineDepSubmodule_le_zeroSumSubmodule _ h
    have hquad : ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0 :=
      (mem_affineDepSubmodule_iff_inner_pDistLin_one_of_subset_weightedHammingCube hw hX hξ).mp h
    rw [inner_pDistLin_one_eq_neg_two_mul_norm_sum_sq_of_isSqrtEmbedding 𝕜 hιX hξ] at hquad
    have hlin : ∑ p : X, ξ.ofLp p • ι ⟨p.1, hX p.2⟩ = 0 := by
      simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero, false_or, sq_eq_zero_iff,
        norm_eq_zero] using hquad
    exact (Metric.mem_affineDepSubmodule _).mpr
      ⟨EuclideanSpace.mem_zeroSumSubmodule_iff.mp hξ, hlin⟩

/-- Preservation of affine dependence under an arbitrary `S`-embedding (`\label{affine-S}`):
`X ⊆ weightedHammingCube w` is affinely dependent over `ℝ` if and only if `ι(X)` is. -/
theorem affineDependent_iff_affineDependent_isSqrtEmbedding {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    ¬ AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      ¬ AffineIndependent ℝ (fun p : X ↦ ι ⟨p.1, hX p.2⟩) := by
  let _ : Finite X := (finite_of_subset_weightedHammingCube hX).to_subtype
  let _ := Fintype.ofFinite X
  rw [← Metric.affineDepSubmodule_eq_bot_iff_affineIndependent,
    ← Metric.affineDepSubmodule_eq_bot_iff_affineIndependent,
    affineDepSubmodule_isSqrtEmbedding_eq_affineDepSubmodule hw hX 𝕜 hι]

/-- Preservation of affine independence under an arbitrary `S`-embedding (`\label{affine-S}`). -/
theorem affineIndependent_iff_affineIndependent_isSqrtEmbedding {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      AffineIndependent ℝ (fun p : X ↦ ι ⟨p.1, hX p.2⟩) :=
  not_iff_not.mp (affineDependent_iff_affineDependent_isSqrtEmbedding hw hX 𝕜 hι)

private noncomputable def equivImageOfIsSqrtEmbedding {n : ℕ} {w : Fin n → ℝ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) {Y : Type*}
    [NormedAddCommGroup Y] {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    X ≃ (ι '' {p : weightedHammingCube w | p.1 ∈ X}) :=
  Equiv.ofBijective
    (fun p : X ↦ ⟨ι ⟨p.1, hX p.2⟩, ⟨p.1, hX p.2⟩, p.2, rfl⟩)
    ⟨fun p q h ↦ by
      have hinj : ι ⟨p.1, hX p.2⟩ = ι ⟨q.1, hX q.2⟩ := congrArg Subtype.val h
      exact Subtype.ext (congrArg (Subtype.val : weightedHammingCube w → _) (hι.injective hinj)),
     fun ⟨_, q, hq, rfl⟩ ↦ ⟨⟨q.1, hq⟩, rfl⟩⟩

/-- Image-set form of `\label{affine-S}` for affine dependence. -/
theorem affineDependent_iff_affineDependent_image_isSqrtEmbedding {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    ¬ AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      ¬ AffineIndependent ℝ
        (Subtype.val : (ι '' {p : weightedHammingCube w | p.1 ∈ X}) → Y) := by
  let e := equivImageOfIsSqrtEmbedding hX hι
  have heq : AffineIndependent ℝ (fun p : X ↦ ι ⟨p.1, hX p.2⟩) ↔
      AffineIndependent ℝ (Subtype.val : (ι '' {p : weightedHammingCube w | p.1 ∈ X}) → Y) :=
    affineIndependent_equiv
      (p := (Subtype.val : (ι '' {p : weightedHammingCube w | p.1 ∈ X}) → Y)) e
  rw [← heq]
  exact affineDependent_iff_affineDependent_isSqrtEmbedding hw hX 𝕜 hι

/-- Image-set form of `\label{affine-S}` for affine independence. -/
theorem affineIndependent_iff_affineIndependent_image_isSqrtEmbedding {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ↔
      AffineIndependent ℝ
        (Subtype.val : (ι '' {p : weightedHammingCube w | p.1 ∈ X}) → Y) :=
  not_iff_not.mp (affineDependent_iff_affineDependent_image_isSqrtEmbedding hw hX 𝕜 hι)

/-- Full kernel and affine-dependence equality chain (`\label{s-embedding}`): for a nontrivial
finite subset `X ⊆ weightedHammingCube w` and any `S`-embedding `ι : weightedHammingCube w → Y`,
`mathcal{F}_0(ι(X)) = ker(D_X) = mathcal{F}_0(X) = mathcal{F}_0(unweightVec w X)` and this
equals `{ξ ∈ F₀(X) | ⟪D_X ξ, ξ⟫_ℝ = 0}`. -/
theorem affineDepSubmodule_isSqrtEmbedding_chain {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [Nontrivial X] (𝕜 : Type*) {Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    {ι : weightedHammingCube w → Y} (hι : Metric.IsSqrtEmbedding ι) :
    Metric.affineDepSubmodule (fun p : X ↦ ι ⟨p.1, hX p.2⟩) =
      LinearMap.ker (Metric.pDistLin 1 X) ∧
    LinearMap.ker (Metric.pDistLin 1 X) =
      Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) ∧
    Metric.affineDepSubmodule (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ)) =
      Metric.affineDepSubmodule (fun p : X ↦ unweightVec w p.1) ∧
    (LinearMap.ker (Metric.pDistLin 1 X) : Set (EuclideanSpace ℝ X)) =
      {ξ ∈ EuclideanSpace.zeroSumSubmodule X | ⟪Metric.pDistLin 1 X ξ, ξ⟫_ℝ = 0} := by
  have h1 := affineDepSubmodule_isSqrtEmbedding_eq_affineDepSubmodule hw hX 𝕜 hι
  have h2 := ker_pDistLin_one_eq_affineDepSubmodule_weightedHammingCube hw hX
  have h3 := (affineDepSubmodule_unweightVec_comp hw (Subtype.val : X → _)).symm
  refine ⟨h1.trans h2.symm, h2, h3, ?_⟩
  ext ξ
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun hker ↦ ?_, fun ⟨hξ, hquad⟩ ↦ ?_⟩
  · have hξ : ξ ∈ EuclideanSpace.zeroSumSubmodule X :=
      Metric.ker_pDistLin_one_le_zeroSumSubmodule (isPNegativeType_one_subset_piLp X) hker
    exact ⟨hξ, by rw [LinearMap.mem_ker.mp hker, inner_zero_left]⟩
  · rw [LinearMap.mem_ker]
    exact ((one_polygonal_equality_tfae_of_subset_weightedHammingCube hw hX hξ).out 2 3).mp hquad

/-! ### 7. Variational Formula for the `2`-Negative Type Gap -/

/-- Variational attainment of the `2`-negative type gap (`main.tex` lines 1194–1209): for a
nontrivial finite subset `X` of a real or complex inner-product space `Y`, `Γ₂(X)` is the least
value of `4 * ‖∑ x : X, ξ_x x‖²` over `{ξ ∈ F₀(X) | ∑ x, |ξ_x| = 1}`. -/
theorem isLeast_pNegativeTypeGap_two_of_rclike (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (X : Set Y) [Fintype X] [Nontrivial X] :
    IsLeast
      ((fun ξ : EuclideanSpace ℝ X ↦ 4 * ‖∑ x : X, ξ.ofLp x • x.1‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule X | ∑ x : X, |ξ.ofLp x| = 1})
      (Metric.pNegativeTypeGap 2 X) := by
  let instR : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  have hp2Y : Metric.IsPNegativeType 2 Y :=
    @Metric.isPNegativeType_two_of_innerProductSpace Y _ instR
  have hp2 : Metric.IsPNegativeType 2 X :=
    (isometry_subtype_coe : Isometry (Subtype.val : X → Y)).isPNegativeType hp2Y
  have hleast := Metric.isLeast_pNegativeTypeGap hp2
  have himg : ((fun ξ : EuclideanSpace ℝ X ↦ -2 * ⟪Metric.pDistLin 2 X ξ, ξ⟫_ℝ) ''
      {ξ : EuclideanSpace ℝ X |
        ξ ∈ EuclideanSpace.zeroSumSubmodule X ∧ ∑ x : X, |ξ.ofLp x| = 1}) =
      ((fun ξ : EuclideanSpace ℝ X ↦ 4 * ‖∑ x : X, ξ.ofLp x • x.1‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule X | ∑ x : X, |ξ.ofLp x| = 1}) := by
    refine Set.image_congr fun ξ hξ ↦ ?_
    rw [inner_pDistLin_two_set_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 X hξ.1]
    ring
  rwa [himg] at hleast

/-- Infimum form of the variational `2`-negative type gap formula (`main.tex` lines 1194–1209).
-/
theorem pNegativeTypeGap_two_eq_sInf_of_rclike (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (X : Set Y) [Fintype X] [Nontrivial X] :
    Metric.pNegativeTypeGap 2 X =
      sInf ((fun ξ : EuclideanSpace ℝ X ↦ 4 * ‖∑ x : X, ξ.ofLp x • x.1‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule X | ∑ x : X, |ξ.ofLp x| = 1}) :=
  (isLeast_pNegativeTypeGap_two_of_rclike 𝕜 X).csInf_eq.symm

/-- `Finset` form of `isLeast_pNegativeTypeGap_two_of_rclike`, generalizing
`Metric.isLeast_pNegativeTypeGap_two` to any `[RCLike 𝕜]` inner-product space. -/
theorem isLeast_pNegativeTypeGap_two_finset_of_rclike (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (s : Finset Y) [Nontrivial s] :
    IsLeast
      ((fun ξ : EuclideanSpace ℝ s ↦ 4 * ‖∑ x : s, ξ.ofLp x • x.1‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule s | ∑ x : s, |ξ.ofLp x| = 1})
      (Metric.pNegativeTypeGap 2 s) := by
  let instR : InnerProductSpace ℝ Y := InnerProductSpace.rclikeToReal 𝕜 Y
  have hp2Y : Metric.IsPNegativeType 2 Y :=
    @Metric.isPNegativeType_two_of_innerProductSpace Y _ instR
  have hp2 : Metric.IsPNegativeType 2 s :=
    (isometry_subtype_coe : Isometry (Subtype.val : s → Y)).isPNegativeType hp2Y
  have hleast := Metric.isLeast_pNegativeTypeGap hp2
  have himg : ((fun ξ : EuclideanSpace ℝ s ↦ -2 * ⟪Metric.pDistLin 2 s ξ, ξ⟫_ℝ) ''
      {ξ : EuclideanSpace ℝ s |
        ξ ∈ EuclideanSpace.zeroSumSubmodule s ∧ ∑ x : s, |ξ.ofLp x| = 1}) =
      ((fun ξ : EuclideanSpace ℝ s ↦ 4 * ‖∑ x : s, ξ.ofLp x • x.1‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule s | ∑ x : s, |ξ.ofLp x| = 1}) := by
    refine Set.image_congr fun ξ hξ ↦ ?_
    rw [Metric.inner_pDistLin_two_eq_neg_two_mul_norm_sum_sq_of_rclike 𝕜 s hξ.1]
    ring
  rwa [himg] at hleast

/-- `Finset` infimum form of the variational `2`-negative type gap formula over `[RCLike 𝕜]`. -/
theorem pNegativeTypeGap_two_finset_eq_sInf_of_rclike (𝕜 : Type*) {Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (s : Finset Y) [Nontrivial s] :
    Metric.pNegativeTypeGap 2 s =
      sInf ((fun ξ : EuclideanSpace ℝ s ↦ 4 * ‖∑ x : s, ξ.ofLp x • x.1‖ ^ 2) ''
        {ξ ∈ EuclideanSpace.zeroSumSubmodule s | ∑ x : s, |ξ.ofLp x| = 1}) :=
  (isLeast_pNegativeTypeGap_two_finset_of_rclike 𝕜 s).csInf_eq.symm

end Papers.arxiv_2404_06684
