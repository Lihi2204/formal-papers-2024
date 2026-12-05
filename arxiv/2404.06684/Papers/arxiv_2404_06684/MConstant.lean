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
public import Papers.arxiv_2404_06684.HammingDeterminants

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The $M$-Constant, Inverse Pairing Inequality, and Cofactor Sum Formulas

This module formalizes Section 5 (`\label{S:M-const}`) of Ian Doust and Anthony Weston, *Beyond
trees: the metric geometry of subsets of weighted Hamming cubes*, `arXiv:2404.06684v2`, proved
under standard Lean axioms:

1. **Circumsphere formula for `S`-embeddings** (`\label{min-sphere}`): Nickolas–Wolf formula
   `M(X) = 2 r ^ 2` when an `S`-embedding maps `X` onto a sphere whose center lies in the affine
   hull of the embedded image, both in a general real inner-product space and in `ℝ^n`.
2. **Natural `S`-embedding and the `M`-constant in weighted Hamming cubes** (`\label{M-in-HWS}`):
   the exact identity `M(X) = (1 / 2) ∑ w_k - 2 d₂(h, Z_X)²`, its equality criterion
   `h ∈ Z_X`, and the two sufficient conditions (antipodal pair in `X`, and full-dimensional
   affinely independent `(n + 1)`-point subsets where `Z_X = ℝ^n`).
3. **Inverse distance-matrix all-ones pairing inequality**: for a nontrivial affinely independent
   subset `X ⊆ H_W`, `⟪D_X⁻¹ 1, 1⟫_ℝ ≥ 2 (∑ w_k)⁻¹` with equality if and only if `h ∈ Z_X`,
   together with the full-dimensional equality and unweighted specialization.
4. **Cofactor sum formulas**: the vanishing of `cof(D_X)` for any singular distance matrix of
   `1`-negative type via `D_X * adj(D_X) = 0` and `ker(D_X) ≤ F₀(X)`, and the closed formula
   `cof(D_X) = (-1)^n 2^n (∏ w_k) det(B̂)^2` for `(n + 1)`-point subsets of `H_W` (with and
   without assuming `0 ∈ X`) and of `H_n`.

## Main declarations

* `Papers.«arxiv-2404.06684».quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding_ips`,
  `Papers.«arxiv-2404.06684».quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding`
* `Papers.«arxiv-2404.06684».image_naturalSEmbedding_weightedHammingCube`,
  `Papers.«arxiv-2404.06684».quadMConstant_weightedHammingCube_subset`,
  `Papers.«arxiv-2404.06684».finiteQuadMConstant_weightedHammingCube_subset`,
  `Papers.«arxiv-2404.06684».finiteQuadMConstant_eq_half_sum_iff_mem_sembeddingAffineHull`,
  `Papers.«arxiv-2404.06684».halfSqrtCenter_mem_sembeddingAffineHull_of_antipodal`,
  `Papers.«arxiv-2404.06684».quadMConstant_eq_half_sum_of_antipodal`,
  `Papers.«arxiv-2404.06684».sembeddingAffineHull_eq_top_of_affineIndependent`,
  `Papers.«arxiv-2404.06684».quadMConstant_eq_half_sum_of_affineIndependent_fullDim`
* `Papers.«arxiv-2404.06684».inner_inv_distMatrix_allOnes_ge`,
  `Papers.«arxiv-2404.06684».inner_inv_distMatrix_allOnes_eq_of_affineIndependent_fullDim`
* `Papers.«arxiv-2404.06684».cofSum_submatrix_equiv_self`,
  `Papers.«arxiv-2404.06684».cofSum_distMatrix_eq_zero_of_det_eq_zero`,
  `Papers.«arxiv-2404.06684».cofSum_distMatrix_weightedHammingCube_general`,
  `Papers.«arxiv-2404.06684».cofSum_distMatrix_weightedHammingCube`,
  `Papers.«arxiv-2404.06684».cofSum_distMatrix_hammingCube_general`,
  `Papers.«arxiv-2404.06684».cofSum_distMatrix_hammingCube`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.06684v2`), Section 5
(`\label{S:M-const}`, `main.tex` lines 737–843):
* `main.tex` lines 755–758 (`\label{min-sphere}`):
  `quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding_ips`,
  `quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding`.
* `main.tex` lines 760–798 (`\label{M-in-HWS}` and special cases):
  `image_naturalSEmbedding_weightedHammingCube`, `quadMConstant_weightedHammingCube_subset`,
  `quadMConstant_eq_half_sum_of_antipodal`, `sembeddingAffineHull_eq_top_of_affineIndependent`,
  `quadMConstant_eq_half_sum_of_affineIndependent_fullDim`.
* `main.tex` lines 802–815: `inner_inv_distMatrix_allOnes_ge`,
  `inner_inv_distMatrix_allOnes_eq_of_affineIndependent_fullDim`.
* `main.tex` lines 817–843: `cofSum_distMatrix_eq_zero_of_det_eq_zero`,
  `cofSum_distMatrix_weightedHammingCube_general`, `cofSum_distMatrix_weightedHammingCube`.

## Formalization notes

In the singular case of the proof of the cofactor-sum corollary (`arXiv:2404.06684v2`,
`main.tex` lines 838–841), the source writes
`0 = det(D_X) = ∑_{j=0}^n (-1)^{i+j} det((D_X)_{i|j})`, omitting the matrix entries
`(D_X)_{i,j}` from the Laplace expansion, and deduces `cof(D_X) = 0` by summing over `i`; in
general, a singular matrix need not have vanishing cofactor sum (for instance, `diag(1, 0)` has
determinant `0` and cofactor sum `1`). The corollary statement itself holds and is proved here in
the singular case (`1 ≤ n`) from `D_X * adj(D_X) = 0` together with Doust–Wolf kernel containment
`ker(D_X) ≤ F₀(X)` (`Metric.ker_pDistLin_one_le_zeroSumSubmodule`).
-/

public section

namespace Papers.arxiv_2404_06684

open scoped ENNReal InnerProductSpace Matrix

private lemma affineSpan_range_naturalSEmbedding {n : ℕ} (w : Fin n → ℝ)
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    affineSpan ℝ (Set.range fun p : X ↦ naturalSEmbedding w p.1) = sembeddingAffineHull w X := by
  rw [sembeddingAffineHull_def]
  congr 1
  ext z
  simp

/-! ### 1. Circumsphere Formula for `S`-Embeddings -/

/-- Nickolas–Wolf circumsphere formula (`\label{min-sphere}`) over any real inner-product space
`Y`: if `ι : X → Y` is an `S`-embedding mapping a nonempty finite pseudometric space `X` into a
sphere of radius `r` centered at `c ∈ affineSpan ℝ (Set.range ι)`, then `M(X) < ∞` and
`M(X) = 2 * r ^ 2`. -/
theorem quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding_ips {X Y : Type*}
    [PseudoMetricSpace X] [Fintype X] [Nonempty X] [SeminormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] {ι : X → Y} (hι : Metric.IsSqrtEmbedding ι) {c : Y} {r : ℝ}
    (hsphere : ∀ x : X, ‖ι x - c‖ = r) (hc : c ∈ affineSpan ℝ (Set.range ι)) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = 2 * r ^ 2 ∧
      Metric.quadMConstant X = (((2 * r ^ 2 : ℝ)) : EReal) := by
  have hlt : Metric.quadMConstant X < ⊤ :=
    Metric.quadMConstant_lt_top_of_isSqrtEmbedding_sphere hι hsphere
  have hfin : Metric.finiteQuadMConstant X = 2 * r ^ 2 :=
    Metric.finiteQuadMConstant_eq_two_mul_radius_sq hι hsphere hc
  refine ⟨hlt, hfin, ?_⟩
  rw [Metric.quadMConstant_eq_coe_finiteQuadMConstant hlt, hfin]

/-- Nickolas–Wolf circumsphere formula (`\label{min-sphere}`) in `EuclideanSpace ℝ (Fin n)`: if
`ι : X → EuclideanSpace ℝ (Fin n)` is an `S`-embedding of a nonempty finite pseudometric space `X`
into a sphere of radius `r` centered at `c ∈ affineSpan ℝ (Set.range ι)`, then `M(X) < ∞` and
`M(X) = 2 * r ^ 2`. -/
theorem quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding {X : Type*} [PseudoMetricSpace X]
    [Fintype X] [Nonempty X] {n : ℕ} {ι : X → EuclideanSpace ℝ (Fin n)}
    (hι : Metric.IsSqrtEmbedding ι) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hsphere : ∀ x : X, ‖ι x - c‖ = r) (hc : c ∈ affineSpan ℝ (Set.range ι)) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = 2 * r ^ 2 ∧
      Metric.quadMConstant X = (((2 * r ^ 2 : ℝ)) : EReal) :=
  quadMConstant_eq_two_mul_radius_sq_of_isSqrtEmbedding_ips hι hsphere hc

/-! ### 2. Natural `S`-Embedding and the `M`-Constant in Weighted Hamming Cubes -/

/-- Under `IsPosWeight w`, the image of `weightedHammingCube w` under `naturalSEmbedding w` is the
weighted Hamming cube with weights `√(w k)` in `EuclideanSpace ℝ (Fin n)`. -/
theorem image_naturalSEmbedding_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w) :
    naturalSEmbedding w '' weightedHammingCube w =
      {y : EuclideanSpace ℝ (Fin n) | ∀ k : Fin n, y k = 0 ∨ y k = Real.sqrt (w k)} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ k
    rw [naturalSEmbedding_apply_eq_sqrt_mul_unweightVec hw x k]
    rcases unweightVec_coord_eq_zero_or_one hw hx k with hk | hk
    · exact Or.inl (by rw [hk, mul_zero])
    · exact Or.inr (by rw [hk, mul_one])
  · intro hy
    refine ⟨(naturalSEmbeddingEquiv hw).symm y, mem_weightedHammingCube.mpr fun k ↦ ?_, ?_⟩
    · rw [naturalSEmbeddingEquiv_symm_apply]
      rcases hy k with hk | hk
      · exact Or.inl (by simp [hk])
      · exact Or.inr (by rw [hk, Real.mul_self_sqrt (hw.nonneg k)])
    · rw [← coe_naturalSEmbeddingEquiv hw]
      exact (naturalSEmbeddingEquiv hw).apply_symm_apply y

/-- The affine hull `sembeddingAffineHull w X` is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_sembeddingAffineHull {n : ℕ} (w : Fin n → ℝ)
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    IsClosed (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) :=
  (sembeddingAffineHull w X).isClosed_of_finiteDimensional

/-- When `X` is nonempty, `halfSqrtCenter w` has zero Euclidean distance to
`sembeddingAffineHull w X` if and only if `halfSqrtCenter w ∈ sembeddingAffineHull w X`. -/
theorem infDist_halfSqrtCenter_eq_zero_iff {n : ℕ} (w : Fin n → ℝ)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X.Nonempty) :
    Metric.infDist (halfSqrtCenter w)
        (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) = 0 ↔
      halfSqrtCenter w ∈ sembeddingAffineHull w X := by
  rw [← SetLike.mem_coe]
  exact ((isClosed_sembeddingAffineHull w X).mem_iff_infDist_zero
    (sembeddingAffineHull_nonempty w hX)).symm

/-- Exact formula for the quadratic `M`-constant of a nonempty `X ⊆ H_W` (`\label{M-in-HWS}`):
`M(X) = (1 / 2) ∑ k, w k - 2 d₂(h, Z_X)²`. -/
theorem quadMConstant_weightedHammingCube_subset {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    [Fintype X] [Nonempty X] :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X =
        (1 / 2 : ℝ) * ∑ k : Fin n, w k -
          2 * Metric.infDist (halfSqrtCenter w)
            (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) ^ 2 ∧
      Metric.quadMConstant X =
        ((((1 / 2 : ℝ) * ∑ k : Fin n, w k -
          2 * Metric.infDist (halfSqrtCenter w)
            (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) ^ 2 : ℝ)) : EReal) := by
  have hι := isSqrtEmbedding_naturalSEmbedding_of_subset hw hX
  have hsphere : ∀ p : X, ‖naturalSEmbedding w p.1 - halfSqrtCenter w‖ =
      Real.sqrt ((1 / 4 : ℝ) * ∑ k : Fin n, w k) :=
    fun p ↦ norm_naturalSEmbedding_sub_halfSqrtCenter hw (hX p.2)
  have hlt : Metric.quadMConstant X < ⊤ :=
    Metric.quadMConstant_lt_top_of_isSqrtEmbedding_sphere hι hsphere
  have hfin : Metric.finiteQuadMConstant X =
      (1 / 2 : ℝ) * ∑ k : Fin n, w k -
        2 * Metric.infDist (halfSqrtCenter w)
          (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) ^ 2 := by
    rw [Metric.finiteQuadMConstant_eq_two_mul_sq_sub_infDist_sq hι hsphere,
      affineSpan_range_naturalSEmbedding,
      Real.sq_sqrt (mul_nonneg (by norm_num) hw.sum_nonneg)]
    ring
  refine ⟨hlt, hfin, ?_⟩
  rw [Metric.quadMConstant_eq_coe_finiteQuadMConstant hlt, hfin]

/-- Real-valued equality form of `\label{M-in-HWS}` for nonempty `X ⊆ H_W`. -/
theorem finiteQuadMConstant_weightedHammingCube_subset {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    [Fintype X] [Nonempty X] :
    Metric.finiteQuadMConstant X =
      (1 / 2 : ℝ) * ∑ k : Fin n, w k -
        2 * Metric.infDist (halfSqrtCenter w)
          (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) ^ 2 :=
  (quadMConstant_weightedHammingCube_subset hw hX).2.1

/-- Universal upper bound `M_fin(X) ≤ (1 / 2) ∑ k, w k` for every nonempty `X ⊆ H_W`. -/
theorem finiteQuadMConstant_le_half_sum_of_subset {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    [Fintype X] [Nonempty X] :
    Metric.finiteQuadMConstant X ≤ (1 / 2 : ℝ) * ∑ k : Fin n, w k := by
  rw [finiteQuadMConstant_weightedHammingCube_subset hw hX]
  nlinarith [sq_nonneg (Metric.infDist (halfSqrtCenter w)
    (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))))]

/-- Attaining the upper bound `M_fin(X) = (1 / 2) ∑ k, w k` for nonempty `X ⊆ H_W` is equivalent
to `halfSqrtCenter w ∈ sembeddingAffineHull w X`. -/
theorem finiteQuadMConstant_eq_half_sum_iff_mem_sembeddingAffineHull {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] [Nonempty X] :
    Metric.finiteQuadMConstant X = (1 / 2 : ℝ) * ∑ k : Fin n, w k ↔
      halfSqrtCenter w ∈ sembeddingAffineHull w X := by
  have hne : X.Nonempty := Set.nonempty_coe_sort.mp ‹Nonempty X›
  rw [finiteQuadMConstant_weightedHammingCube_subset hw hX,
    ← infDist_halfSqrtCenter_eq_zero_iff w hne]
  constructor
  · intro h
    have hsq : Metric.infDist (halfSqrtCenter w)
        (sembeddingAffineHull w X : Set (EuclideanSpace ℝ (Fin n))) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro hd
    rw [hd]
    ring

/-- If `halfSqrtCenter w ∈ sembeddingAffineHull w X` for a nonempty `X ⊆ H_W`, then
`M(X) = (1 / 2) ∑ k, w k`. -/
theorem quadMConstant_eq_half_sum_of_mem_sembeddingAffineHull {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] [Nonempty X]
    (hh : halfSqrtCenter w ∈ sembeddingAffineHull w X) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = (1 / 2 : ℝ) * ∑ k : Fin n, w k ∧
      Metric.quadMConstant X = ((((1 / 2 : ℝ) * ∑ k : Fin n, w k : ℝ)) : EReal) := by
  obtain ⟨hlt, _, _⟩ := quadMConstant_weightedHammingCube_subset hw hX
  have hfin := (finiteQuadMConstant_eq_half_sum_iff_mem_sembeddingAffineHull hw hX).mpr hh
  refine ⟨hlt, hfin, ?_⟩
  rw [Metric.quadMConstant_eq_coe_finiteQuadMConstant hlt, hfin]

/-- If `X` contains two antipodal points `x` and `y` satisfying `x k + y k = w k` for every `k`,
then `halfSqrtCenter w` is the midpoint of their `naturalSEmbedding w` images and lies in
`sembeddingAffineHull w X`. -/
theorem halfSqrtCenter_mem_sembeddingAffineHull_of_antipodal {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ X) (hy : y ∈ X)
    (hant : ∀ k : Fin n, x k + y k = w k) :
    halfSqrtCenter w ∈ sembeddingAffineHull w X := by
  have hmid : AffineMap.lineMap (naturalSEmbedding w x) (naturalSEmbedding w y) (1 / 2 : ℝ) =
      halfSqrtCenter w := by
    ext k
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      naturalSEmbedding_apply, halfSqrtCenter_apply]
    have hsq : w k = Real.sqrt (w k) * Real.sqrt (w k) := (Real.mul_self_sqrt (hw.nonneg k)).symm
    have hsne : Real.sqrt (w k) ≠ 0 := hw.sqrt_ne_zero k
    calc
      (1 - (1 / 2 : ℝ)) * ((Real.sqrt (w k))⁻¹ * x k) +
          (1 / 2 : ℝ) * ((Real.sqrt (w k))⁻¹ * y k)
        = (1 / 2 : ℝ) * ((Real.sqrt (w k))⁻¹ * (x k + y k)) := by ring
      _ = (1 / 2 : ℝ) * ((Real.sqrt (w k))⁻¹ * w k) := by rw [hant k]
      _ = (1 / 2 : ℝ) * ((Real.sqrt (w k))⁻¹ * (Real.sqrt (w k) * Real.sqrt (w k))) := by
            rw [← hsq]
      _ = (1 / 2 : ℝ) * Real.sqrt (w k) := by rw [inv_mul_cancel_left₀ hsne]
  rw [← hmid]
  exact AffineMap.lineMap_mem (1 / 2 : ℝ)
    (naturalSEmbedding_mem_sembeddingAffineHull w hx)
    (naturalSEmbedding_mem_sembeddingAffineHull w hy)

/-- Antipodal special case: if `X ⊆ H_W` contains two points `x` and `y` with `x k + y k = w k`
for all `k`, then `M(X) = (1 / 2) ∑ k, w k`. -/
theorem quadMConstant_eq_half_sum_of_antipodal {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    {x y : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ X) (hy : y ∈ X)
    (hant : ∀ k : Fin n, x k + y k = w k) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = (1 / 2 : ℝ) * ∑ k : Fin n, w k ∧
      Metric.quadMConstant X = ((((1 / 2 : ℝ) * ∑ k : Fin n, w k : ℝ)) : EReal) := by
  have : Nonempty X := ⟨⟨x, hx⟩⟩
  exact quadMConstant_eq_half_sum_of_mem_sembeddingAffineHull hw hX
    (halfSqrtCenter_mem_sembeddingAffineHull_of_antipodal hw hx hy hant)

/-- Antipodal reflection special case: if `x ∈ X` and `coordReflect w Set.univ x ∈ X` for
`X ⊆ H_W`, then `M(X) = (1 / 2) ∑ k, w k`. -/
theorem quadMConstant_eq_half_sum_of_coordReflect_univ_mem {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    [Fintype X] {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} (hx : x ∈ X)
    (href : coordReflect w Set.univ x ∈ X) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = (1 / 2 : ℝ) * ∑ k : Fin n, w k ∧
      Metric.quadMConstant X = ((((1 / 2 : ℝ) * ∑ k : Fin n, w k : ℝ)) : EReal) :=
  quadMConstant_eq_half_sum_of_antipodal hw hX hx href fun k ↦ by
    rw [coordReflect_apply_of_mem w x (Set.mem_univ k)]
    ring

/-- For an `(n + 1)`-point affinely independent subset `X ⊆ ℝ^n`, the affine hull
`sembeddingAffineHull w X` is all of `EuclideanSpace ℝ (Fin n)`. -/
theorem sembeddingAffineHull_eq_top_of_affineIndependent {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} [Fintype X]
    (hcard : Fintype.card X = n + 1)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    sembeddingAffineHull w X = ⊤ := by
  have haff_ι : AffineIndependent ℝ (naturalSEmbedding w ∘ (Subtype.val : X → _)) :=
    (affineIndependent_naturalSEmbedding_comp_iff hw (Subtype.val : X → _)).mpr haff
  rw [← affineSpan_range_naturalSEmbedding]
  exact (haff_ι.affineSpan_eq_top_iff_card_eq_finrank_add_one
    (V := EuclideanSpace ℝ (Fin n))).mpr (by rw [hcard, finrank_euclideanSpace_fin])

/-- Under full-dimensional affine independence (`|X| = n + 1`), `halfSqrtCenter w` lies in
`sembeddingAffineHull w X`. -/
theorem halfSqrtCenter_mem_sembeddingAffineHull_of_affineIndependent_fullDim {n : ℕ}
    {w : Fin n → ℝ} (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} [Fintype X]
    (hcard : Fintype.card X = n + 1)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    halfSqrtCenter w ∈ sembeddingAffineHull w X := by
  rw [sembeddingAffineHull_eq_top_of_affineIndependent hw hcard haff]
  simp

/-- Full-dimensional affinely independent special case: for any affinely independent
`(n + 1)`-point subset `X ⊆ H_W`, `M(X) = (1 / 2) ∑ k, w k`, independent of the positions of the
points in `X`. -/
theorem quadMConstant_eq_half_sum_of_affineIndependent_fullDim {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w)
    [Fintype X] (hcard : Fintype.card X = n + 1)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = (1 / 2 : ℝ) * ∑ k : Fin n, w k ∧
      Metric.quadMConstant X = ((((1 / 2 : ℝ) * ∑ k : Fin n, w k : ℝ)) : EReal) := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  exact quadMConstant_eq_half_sum_of_mem_sembeddingAffineHull hw hX
    (halfSqrtCenter_mem_sembeddingAffineHull_of_affineIndependent_fullDim hw hcard haff)

/-- Unweighted specialization to `hammingCube n`: any affinely independent `(n + 1)`-point subset
`X ⊆ H_n` satisfies `M(X) = n / 2`. -/
theorem quadMConstant_eq_half_dim_of_affineIndependent_hammingCube {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCube n) [Fintype X]
    (hcard : Fintype.card X = n + 1)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    Metric.quadMConstant X < ⊤ ∧
      Metric.finiteQuadMConstant X = (n : ℝ) / 2 ∧
      Metric.quadMConstant X = ((((n : ℝ) / 2 : ℝ)) : EReal) := by
  rw [hammingCube_def] at hX
  have h := quadMConstant_eq_half_sum_of_affineIndependent_fullDim
    (isPosWeight_one n) hX hcard haff
  have hsum : (1 / 2 : ℝ) * ∑ _ : Fin n, (1 : ℝ) = (n : ℝ) / 2 := by
    simp [div_eq_mul_inv, mul_comm]
  simpa only [hsum] using h

/-! ### 3. Inverse Distance-Matrix All-Ones Pairing Inequality -/

/-- Any nontrivial subset of `PiLp 1 (fun _ : Fin n ↦ ℝ)` forces `1 ≤ n`. -/
theorem one_le_dim_of_nontrivial_subset_piLp {n : ℕ}
    (X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))) [Nontrivial X] : 1 ≤ n := by
  by_contra! hlt
  have hn0 : n = 0 := Nat.lt_one_iff.mp hlt
  subst hn0
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab (Subtype.ext (by ext k; exact k.elim0))

/-- For any nontrivial affinely independent subset `X ⊆ H_W`,
`⟪D_X⁻¹ 1, 1⟫_ℝ ≥ 2 (∑ k, w k)⁻¹`, with equality if and only if
`halfSqrtCenter w ∈ sembeddingAffineHull w X`. -/
theorem inner_inv_distMatrix_allOnes_ge {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [DecidableEq X] [Nontrivial X]
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    2 * (∑ k : Fin n, w k)⁻¹ ≤
        ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
          EuclideanSpace.allOnes X⟫_ℝ ∧
      (⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
          EuclideanSpace.allOnes X⟫_ℝ = 2 * (∑ k : Fin n, w k)⁻¹ ↔
        halfSqrtCenter w ∈ sembeddingAffineHull w X) := by
  have hn : 1 ≤ n := one_le_dim_of_nontrivial_subset_piLp X
  have hsum_pos : 0 < ∑ k : Fin n, w k := hw.sum_pos hn
  have hstrict : Metric.IsStrictPNegativeType 1 X :=
    (isStrictPNegativeType_one_iff_affineIndependent hw hX).mpr haff
  have hfin_eq : Metric.finiteQuadMConstant X =
      (⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
        EuclideanSpace.allOnes X⟫_ℝ)⁻¹ :=
    (doustWolf_strict_inv_formula hstrict).2.2.1
  have hinner_pos : 0 < ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
      EuclideanSpace.allOnes X⟫_ℝ := by
    simpa only [Metric.pDistMatrix_one] using hstrict.inner_inv_pDistMatrix_allOnes_pos
  have hM_pos : 0 < Metric.finiteQuadMConstant X := by
    rw [hfin_eq]
    exact inv_pos.mpr hinner_pos
  have hinner_eq : ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
      EuclideanSpace.allOnes X⟫_ℝ = (Metric.finiteQuadMConstant X)⁻¹ := by
    rw [hfin_eq, inv_inv]
  have hM_le : Metric.finiteQuadMConstant X ≤ (1 / 2 : ℝ) * ∑ k : Fin n, w k :=
    finiteQuadMConstant_le_half_sum_of_subset hw hX
  have hhalf_inv : ((1 / 2 : ℝ) * ∑ k : Fin n, w k)⁻¹ = 2 * (∑ k : Fin n, w k)⁻¹ := by
    rw [mul_inv]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hinner_eq, ← hhalf_inv]
    exact inv_anti₀ hM_pos hM_le
  · rw [hinner_eq, ← hhalf_inv, inv_inj]
    exact finiteQuadMConstant_eq_half_sum_iff_mem_sembeddingAffineHull hw hX

/-- In the full-dimensional case (`1 ≤ n`, `|X| = n + 1`, affinely independent `X ⊆ H_W`),
equality holds: `⟪D_X⁻¹ 1, 1⟫_ℝ = 2 (∑ k, w k)⁻¹`. -/
theorem inner_inv_distMatrix_allOnes_eq_of_affineIndependent_fullDim {n : ℕ} (hn : 1 ≤ n)
    {w : Fin n → ℝ} (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] [DecidableEq X] (hcard : Fintype.card X = n + 1)
    (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
      EuclideanSpace.allOnes X⟫_ℝ = 2 * (∑ k : Fin n, w k)⁻¹ := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact (inner_inv_distMatrix_allOnes_ge hw hX haff).2.mpr
    (halfSqrtCenter_mem_sembeddingAffineHull_of_affineIndependent_fullDim hw hcard haff)

/-- Unweighted `hammingCube n` specialization of the inverse distance-matrix pairing
inequality. -/
theorem inner_inv_distMatrix_allOnes_ge_hammingCube {n : ℕ}
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ hammingCube n) [Fintype X] [DecidableEq X]
    [Nontrivial X] (haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin n ↦ ℝ))) :
    (2 : ℝ) / n ≤
        ⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
          EuclideanSpace.allOnes X⟫_ℝ ∧
      (⟪Matrix.toEuclideanLin (Metric.distMatrix X)⁻¹ (EuclideanSpace.allOnes X),
          EuclideanSpace.allOnes X⟫_ℝ = (2 : ℝ) / n ↔
        halfSqrtCenter (fun _ : Fin n ↦ 1) ∈ sembeddingAffineHull (fun _ : Fin n ↦ 1) X) := by
  rw [hammingCube_def] at hX
  have h := inner_inv_distMatrix_allOnes_ge (isPosWeight_one n) hX haff
  have hsum : (2 : ℝ) * (∑ _ : Fin n, (1 : ℝ))⁻¹ = (2 : ℝ) / n := by
    simp [div_eq_mul_inv]
  simpa only [hsum] using h

/-! ### 4. Cofactor Sum Formulas -/

/-- Reindexing rows and columns by the same equivalence preserves `cofSum`. -/
theorem cofSum_submatrix_equiv_self {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [CommRing R] (e : α ≃ β) (A : Matrix β β R) :
    cofSum (A.submatrix e e) = cofSum A := by
  rw [cofSum_def, cofSum_def, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.cofactor_submatrix_equiv_self, Matrix.submatrix_apply]

/-- On any nontrivial finite metric space of `1`-negative type with singular distance matrix
(`det(D_X) = 0`), the cofactor sum vanishes (`cof(D_X) = 0`). -/
theorem cofSum_distMatrix_eq_zero_of_det_eq_zero {X : Type*} [MetricSpace X] [Fintype X]
    [DecidableEq X] [Nontrivial X] (hnt : Metric.IsPNegativeType 1 X)
    (hdet : (Metric.distMatrix X).det = 0) :
    cofSum (Metric.distMatrix X) = 0 := by
  have hcol_sum : ∀ i : X, ∑ j : X, (Metric.distMatrix X).adjugate j i = 0 := by
    intro i
    let v : EuclideanSpace ℝ X := WithLp.toLp 2 fun j : X ↦ (Metric.distMatrix X).adjugate j i
    have hv_ker : v ∈ LinearMap.ker (Metric.pDistLin 1 X) := by
      rw [LinearMap.mem_ker, Metric.pDistLin_eq_toEuclideanLin, Metric.pDistMatrix_one]
      ext k
      have hmul : ((Metric.distMatrix X) * (Metric.distMatrix X).adjugate) k i = 0 := by
        rw [Matrix.mul_adjugate, hdet, zero_smul, Matrix.zero_apply]
      change ((Metric.distMatrix X).mulVec v.ofLp) k = 0
      rw [Matrix.mulVec, dotProduct]
      simpa [v, Matrix.mul_apply] using hmul
    have hv_zeroSum : v ∈ EuclideanSpace.zeroSumSubmodule X :=
      Metric.ker_pDistLin_one_le_zeroSumSubmodule hnt hv_ker
    simpa [v] using EuclideanSpace.mem_zeroSumSubmodule_iff.mp hv_zeroSum
  rw [cofSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [Matrix.cofactor_apply]
  exact hcol_sum i

/-- General cofactor sum formula for any `(n + 1)`-point subset `X ⊆ H_W`, without requiring the
origin to belong to `X`:
`cof(D_X) = (-1)^n 2^n (∏ k, w k) det((w k⁻¹ (x_{i+1,k} - x_{0,k}))_{i,k})²`. -/
theorem cofSum_distMatrix_weightedHammingCube_general {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosWeight w) {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ weightedHammingCube w) [Fintype X] [DecidableEq X] (e : Fin (n + 1) ≃ X) :
    cofSum (Metric.distMatrix X) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (∏ k : Fin n, w k) *
        (Matrix.of fun i k : Fin n ↦ (w k)⁻¹ * ((e i.succ).1 k - (e 0).1 k)).det ^ 2 := by
  let Bdiff : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i k : Fin n ↦ (w k)⁻¹ * ((e i.succ).1 k - (e 0).1 k)
  change cofSum (Metric.distMatrix X) =
    (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (∏ k : Fin n, w k) * Bdiff.det ^ 2
  rcases n with _ | m
  · have hD_cof : cofSum (Metric.distMatrix X) = 1 := by
      rw [← cofSum_submatrix_equiv_self e (Metric.distMatrix X), cofSum_eq_sum_submatrix_det,
        Fin.sum_univ_one, Fin.sum_univ_one]
      simp [Matrix.det_fin_zero]
    have hB_det : Bdiff.det = 1 := Matrix.det_fin_zero
    rw [hD_cof, hB_det]
    norm_num
  · have : Nontrivial X := ⟨⟨e 0, e 1, e.injective.ne Fin.zero_ne_one⟩⟩
    by_cases haff : AffineIndependent ℝ (Subtype.val : X → PiLp 1 (fun _ : Fin (m + 1) ↦ ℝ))
    · have hstrict : Metric.IsStrictPNegativeType 1 X :=
        (isStrictPNegativeType_one_iff_affineIndependent hw hX).mpr haff
      have hdet_unit : IsUnit (Metric.distMatrix X).det :=
        (doustWolf_strict_inv_formula hstrict).1
      have hdet_eq : (Metric.distMatrix X).det =
          (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1 - 1) * (∏ k : Fin (m + 1), w k) *
            (∑ k : Fin (m + 1), w k) * Bdiff.det ^ 2 := by
        convert det_distMatrix_full_dim_set_general hw hX e haff
      have hcard : Fintype.card X = (m + 1) + 1 := by
        rw [Fintype.card_congr e.symm, Fintype.card_fin]
      have hinner_eq := inner_inv_distMatrix_allOnes_eq_of_affineIndependent_fullDim
        (Nat.succ_pos m) hw hX hcard haff
      have hsum_ne : (∑ k : Fin (m + 1), w k) ≠ 0 := (hw.sum_pos (Nat.succ_pos m)).ne'
      rw [← det_mul_inner_inv_allOnes_eq_cofSum (Metric.distMatrix X) hdet_unit, hdet_eq,
        hinner_eq]
      change (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1 - 1) * (∏ k : Fin (m + 1), w k) *
          (∑ k : Fin (m + 1), w k) * Bdiff.det ^ 2 * (2 * (∑ k : Fin (m + 1), w k)⁻¹) =
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) * (∏ k : Fin (m + 1), w k) * Bdiff.det ^ 2
      rw [Nat.add_sub_cancel, pow_succ (2 : ℝ) m]
      field_simp [hsum_ne]
    · have hdet0 : (Metric.distMatrix X).det = 0 :=
        not_ne_iff.mp (mt (affineIndependent_iff_det_distMatrix_ne_zero hw hX).mpr haff)
      have hlhs : cofSum (Metric.distMatrix X) = 0 :=
        cofSum_distMatrix_eq_zero_of_det_eq_zero (isPNegativeType_one_subset_piLp X) hdet0
      let x : Fin (m + 1 + 1) → PiLp 1 (fun _ : Fin (m + 1) ↦ ℝ) := fun i ↦ (e i).1
      have hnot_x : ¬ AffineIndependent ℝ x := fun hx ↦ haff ((affineIndependent_equiv e).mp hx)
      let S : Set (Fin (m + 1)) := {k : Fin (m + 1) | x 0 k ≠ 0}
      let y : Fin (m + 1 + 1) → PiLp 1 (fun _ : Fin (m + 1) ↦ ℝ) := coordReflect w S ∘ x
      have hy0 : y 0 = 0 := coordReflect_support_self (hX (e 0).2)
      have hnot_y : ¬ AffineIndependent ℝ y := by
        rwa [affineIndependent_coordReflect_comp_iff]
      have hnot_lin : ¬ LinearIndependent ℝ (fun i : Fin (m + 1) ↦ y i.succ) :=
        fun hlin ↦ hnot_y ((affineIndependent_iff_linearIndependent_vsub ℝ y 0).mpr <| by
          let e' : Fin (m + 1) ≃ {i : Fin (m + 1 + 1) // i ≠ 0} :=
            { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
              invFun := fun i ↦ i.1.pred i.2
              left_inv := fun i ↦ Fin.pred_succ i
              right_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.succ_pred i hi) }
          have hcomp : (fun i : Fin (m + 1) ↦ y i.succ) =
              (fun i : {i : Fin (m + 1 + 1) // i ≠ 0} ↦ y i -ᵥ y 0) ∘ e' :=
            funext fun i ↦ by simp [e', hy0, vsub_eq_sub]
          rw [hcomp] at hlin
          exact (linearIndependent_equiv e').mp hlin)
      have hGhat0 : (unweightedGramMatrix w y).det = 0 :=
        ((tfae_det_weightedGramMatrix_eq_zero hw y).out 2 4).mpr hnot_lin
      have hBy_det0 : (unweightedRowMatrix w y).det = 0 := by
        rw [unweightedGramMatrix_eq_mul_transpose w y, Matrix.det_mul, Matrix.det_transpose,
          ← sq, sq_eq_zero_iff] at hGhat0
        exact hGhat0
      let Dsgn : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.diagonal (fun k : Fin (m + 1) ↦ if k ∈ S then (-1 : ℝ) else 1)
      have hBy : unweightedRowMatrix w y = Bdiff * Dsgn := by
        ext i k
        rw [unweightedRowMatrix_apply, unweightVec_apply, Matrix.mul_diagonal]
        by_cases hk : k ∈ S
        · have hx0k : x 0 k = w k :=
            (mem_weightedHammingCube.mp (hX (e 0).2) k).resolve_left hk
          simp only [y, Function.comp_apply, coordReflect_apply_of_mem w (x i.succ) hk, hk,
            ↓reduceIte, Bdiff, Matrix.of_apply, x, hx0k]
          ring
        · have hx0k : x 0 k = 0 := not_ne_iff.mp hk
          simp only [y, Function.comp_apply, coordReflect_apply_of_notMem w (x i.succ) hk, hk,
            ↓reduceIte, Bdiff, Matrix.of_apply, x, hx0k, sub_zero, mul_one]
      have hBdiff_sq : Bdiff.det ^ 2 = 0 := by
        have hsq : (unweightedRowMatrix w y).det ^ 2 = Bdiff.det ^ 2 := by
          rw [hBy, Matrix.det_mul, mul_pow, Matrix.det_diagonal, ← Finset.prod_pow]
          have h1 : (∏ k : Fin (m + 1), (if k ∈ S then (-1 : ℝ) else 1) ^ 2) = 1 :=
            Finset.prod_eq_one fun k _ ↦ by split_ifs <;> norm_num
          rw [h1, mul_one]
        rw [← hsq, hBy_det0, zero_pow two_ne_zero]
      rw [hlhs, hBdiff_sq, mul_zero]

/-- Enumerated `(e 0).1 = 0` cofactor sum formula for an `(n + 1)`-point subset `X ⊆ H_W`:
`cof(D_X) = (-1)^n 2^n (∏ k, w k) det(B̂)^2`. -/
theorem cofSum_distMatrix_weightedHammingCube {n : ℕ} {w : Fin n → ℝ} (hw : IsPosWeight w)
    {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))} (hX : X ⊆ weightedHammingCube w) [Fintype X]
    [DecidableEq X] (e : Fin (n + 1) ≃ X) (he0 : (e 0).1 = 0) :
    cofSum (Metric.distMatrix X) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (∏ k : Fin n, w k) *
        (unweightedRowMatrix w fun i ↦ (e i).1).det ^ 2 := by
  have hB : (Matrix.of fun i k : Fin n ↦ (w k)⁻¹ * ((e i.succ).1 k - (e 0).1 k)) =
      unweightedRowMatrix w fun i ↦ (e i).1 := by
    ext i k
    simp [he0, unweightedRowMatrix_apply, unweightVec_apply]
  rw [← hB]
  exact cofSum_distMatrix_weightedHammingCube_general hw hX e

/-- General cofactor sum formula for any `(n + 1)`-point subset `X ⊆ H_n` of the unweighted
Hamming cube, without requiring `0 ∈ X`. -/
theorem cofSum_distMatrix_hammingCube_general {n : ℕ} {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ hammingCube n) [Fintype X] [DecidableEq X] (e : Fin (n + 1) ≃ X) :
    cofSum (Metric.distMatrix X) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n *
        (Matrix.of fun i k : Fin n ↦ (e i.succ).1 k - (e 0).1 k).det ^ 2 := by
  rw [hammingCube_def] at hX
  have h := cofSum_distMatrix_weightedHammingCube_general (isPosWeight_one n) hX e
  simpa only [Finset.prod_const_one, mul_one, inv_one, one_mul] using h

/-- Enumerated `(e 0).1 = 0` cofactor sum formula for an `(n + 1)`-point subset `X ⊆ H_n`:
`cof(D_X) = (-1)^n 2^n det(B)^2`. -/
theorem cofSum_distMatrix_hammingCube {n : ℕ} {X : Set (PiLp 1 (fun _ : Fin n ↦ ℝ))}
    (hX : X ⊆ hammingCube n) [Fintype X] [DecidableEq X] (e : Fin (n + 1) ≃ X)
    (he0 : (e 0).1 = 0) :
    cofSum (Metric.distMatrix X) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (rowMatrix fun i ↦ (e i).1).det ^ 2 := by
  rw [hammingCube_def] at hX
  have h := cofSum_distMatrix_weightedHammingCube (isPosWeight_one n) hX e he0
  have hrow : (unweightedRowMatrix (fun _ : Fin n ↦ 1) fun i ↦ (e i).1) =
      rowMatrix fun i ↦ (e i).1 := by
    ext i k
    simp [unweightedRowMatrix_apply, unweightVec_apply, rowMatrix_apply]
  simpa only [Finset.prod_const_one, mul_one, hrow] using h

end Papers.arxiv_2404_06684
