module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Pop, Iuliana Teodorescu, Razvan
   Teodorescu, "Restricted isometric compression of sparse datasets into low-dimensional
   varieties", arXiv:2405.06200 (v1), https://arxiv.org/abs/2405.06200. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SparseRecovery.NullSpaceProperty
public import PaperLib.Statistics.HighDimensional.SparseMaximalCovering
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sparsity, Compressibility, and Null Space Properties

Formalizes the foundational compressed-sensing definitions from Section 1.1 and Section 1.2
(Definitions 1.1–1.5 and the basis pursuit equivalence) of Vasile Pop, Iuliana Teodorescu,
and Razvan Teodorescu, *"Restricted isometric compression of sparse datasets into low-dimensional
varieties"* (`arXiv:2405.06200v1`).

## Main declarations

- `Papers.arxiv_2405_06200.l0Norm`, `Papers.arxiv_2405_06200.IsSparseVec`:
  `ℓ₀`-support cardinality and `s`-sparse vectors in `𝕜^N`, bridged to
  `Matrix.IsComplexSparseVec`.
- `Papers.arxiv_2405_06200.vecLpNorm`, `Papers.arxiv_2405_06200.vecL1Norm`,
  `Papers.arxiv_2405_06200.vecL2Norm`, `Papers.arxiv_2405_06200.vecL2Seminorm`,
  `Papers.arxiv_2405_06200.restrictVec`:
  `ℓ_p`, `ℓ₁`, and `ℓ₂` vector norms/seminorms and coordinate support restrictions on `Fin N → 𝕜`.
- `Papers.arxiv_2405_06200.bestSparseApproxErr`:
  `ℓ_p`-error `σ_s(x)_p` of best `s`-term approximation for `p > 0`, with nonnegativity,
  exact-sparsity vanishing, and `ℓ₁` complement-restriction attainment.
- `Papers.arxiv_2405_06200.HasNullSpaceProperty`,
  `Papers.arxiv_2405_06200.HasStableNullSpaceProperty`,
  `Papers.arxiv_2405_06200.HasRobustNullSpaceProperty`:
  null space property, stable null space property, and robust null space property of order `s`
  (with respect to `q : Seminorm 𝕜 (Fin m → 𝕜)`), bridged to `NormedSpace.HasNullSpaceProperty`.
- `Papers.arxiv_2405_06200.IsUniqueL1Minimizer`, `Papers.arxiv_2405_06200.IsNoisyL1Minimizer`,
  `Papers.arxiv_2405_06200.hasNullSpaceProperty_iff_forall_isUniqueL1Minimizer`,
  `Papers.arxiv_2405_06200.hasStableNullSpaceProperty_iff_l1_stability`,
  `Papers.arxiv_2405_06200.hasRobustNullSpaceProperty_iff_l1_robustness`:
  noiseless and noisy basis pursuit minimizers and necessary-and-sufficient recovery
  characterizations for the standard, stable, and robust null space properties.

## Source correspondence

- `main.tex` (`arXiv:2405.06200v1`, compiled body before
  `\end{document}`):
  - Equation `(P_1)` (`main.tex:150`): `IsUniqueL1Minimizer`,
    `isUniqueL1Minimizer_iff_isUniqueL1Solution`.
  - Definition 1.1 (`main.tex:155`): `l0Norm`, `IsSparseVec`, `isSparseVec_iff_isComplexSparseVec`.
  - Definition 1.2 (`main.tex:160`): `vecLpNorm`, `bestSparseApproxErr`,
    `exists_finset_card_le_vecL1Norm_compl_eq`.
  - Definition 1.3 (`main.tex:172`): `HasNullSpacePropertyRel`, `HasNullSpaceProperty`.
  - Definition 1.4 (`main.tex:177`): `HasStableNullSpacePropertyRel`,
    `HasStableNullSpaceProperty`.
  - Definition 1.5 (`main.tex:182`): `HasRobustNullSpacePropertyRel`,
    `HasRobustNullSpaceProperty`.
  - Section 1.2 basis pursuit characterizations (`main.tex:189`):
    `hasNullSpaceProperty_iff_forall_isUniqueL1Minimizer`,
    `hasStableNullSpaceProperty_iff_l1_stability`,
    `hasRobustNullSpaceProperty_iff_l1_robustness`,
    `noisy_l1_recovery_of_hasRobustNullSpaceProperty`.

## Formalization Notes

None for Definitions 1.1–1.5.
-/

public section

open Finset Real PaperLib
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2405_06200

section SparsityAndNorms

variable {𝕜 : Type*} {N : ℕ}

/-- The `ℓ₀`-cardinality `‖x‖₀ := #{j : x_j ≠ 0}` of a vector `x : Fin N → 𝕜`. -/
noncomputable def l0Norm [Zero 𝕜] (x : Fin N → 𝕜) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card

/-- Definitional equation for `l0Norm`. -/
lemma l0Norm_def [Zero 𝕜] (x : Fin N → 𝕜) :
    l0Norm x = by classical exact (Finset.univ.filter fun j : Fin N ↦ x j ≠ 0).card := by
  rfl

@[simp, grind =]
lemma l0Norm_zero [Zero 𝕜] : l0Norm (0 : Fin N → 𝕜) = 0 := by
  classical
  simp [l0Norm_def]

@[simp, grind =]
lemma l0Norm_neg [InvolutiveNeg 𝕜] [Zero 𝕜] (hneg : (-0 : 𝕜) = 0) (x : Fin N → 𝕜) :
    l0Norm (-x) = l0Norm x := by
  classical
  simp only [l0Norm_def, Pi.neg_apply, ne_eq]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h h0 ↦ h (by rw [h0, hneg]), fun h h0 ↦ h (neg_injective (h0.trans hneg.symm))⟩

/-- `l0Norm x = 0` if and only if `x = 0`. -/
@[simp, grind =]
lemma l0Norm_eq_zero_iff [Zero 𝕜] {x : Fin N → 𝕜} : l0Norm x = 0 ↔ x = 0 := by
  classical
  simp only [l0Norm_def, card_eq_zero, filter_eq_empty_iff, mem_univ, not_not, true_implies,
    funext_iff, Pi.zero_apply]

/-- Bridge between `l0Norm` and `Matrix.complexSparseSupport` on `Fin N → ℂ`. -/
lemma l0Norm_eq_card_complexSparseSupport (x : Fin N → ℂ) :
    l0Norm x = (Matrix.complexSparseSupport x).card := by
  classical
  rw [l0Norm_def]
  congr 1
  ext j
  simp

/-- Bridge between `l0Norm` and `NormedSpace.l0Encard`. -/
lemma coe_l0Norm_eq_l0Encard [Zero 𝕜] (x : Fin N → 𝕜) :
    (l0Norm x : ℕ∞) = NormedSpace.l0Encard x := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ x j ≠ 0
  have hS : (S : Set (Fin N)) = Function.support x := by
    ext j
    simp [S]
  rw [l0Norm_def, NormedSpace.l0Encard_def, ← hS, Set.encard_coe_eq_coe_finsetCard]

/-- A vector `x : Fin N → 𝕜` is `s`-sparse if `‖x‖₀ ≤ s`. -/
def IsSparseVec [Zero 𝕜] (s : ℕ) (x : Fin N → 𝕜) : Prop :=
  l0Norm x ≤ s

/-- Definitional equation for `IsSparseVec`. -/
lemma isSparseVec_def [Zero 𝕜] (s : ℕ) (x : Fin N → 𝕜) :
    IsSparseVec s x = (l0Norm x ≤ s) := by rfl

@[simp, grind =]
lemma isSparseVec_iff [Zero 𝕜] {s : ℕ} {x : Fin N → 𝕜} :
    IsSparseVec s x ↔ l0Norm x ≤ s := Iff.rfl

/-- The zero vector is `s`-sparse for every `s`. -/
lemma isSparseVec_zero [Zero 𝕜] (s : ℕ) : IsSparseVec s (0 : Fin N → 𝕜) := by
  simp [IsSparseVec]

/-- Monotonicity of `IsSparseVec` in the sparsity level. -/
lemma IsSparseVec.mono [Zero 𝕜] {s₁ s₂ : ℕ} {x : Fin N → 𝕜}
    (h : IsSparseVec s₁ x) (hs : s₁ ≤ s₂) : IsSparseVec s₂ x :=
  h.trans hs

/-- Negation preserves `s`-sparsity. -/
lemma IsSparseVec.neg [InvolutiveNeg 𝕜] [Zero 𝕜] (hneg : (-0 : 𝕜) = 0) {s : ℕ}
    {x : Fin N → 𝕜} (h : IsSparseVec s x) : IsSparseVec s (-x) := by
  rwa [isSparseVec_iff, l0Norm_neg hneg]

/-- Scalar multiplication preserves `s`-sparsity. -/
lemma IsSparseVec.smul [Ring 𝕜] {s : ℕ} (c : 𝕜) {x : Fin N → 𝕜} (h : IsSparseVec s x) :
    IsSparseVec s (c • x) := by
  classical
  refine le_trans (card_le_card ?_) h
  intro j hj
  simp only [mem_filter, mem_univ, Pi.smul_apply, smul_eq_mul, ne_eq, true_and] at hj ⊢
  exact fun hxj ↦ hj (by rw [hxj, mul_zero])

/-- Subadditivity of `l0Norm`. -/
lemma l0Norm_add_le [AddZeroClass 𝕜] (x y : Fin N → 𝕜) :
    l0Norm (x + y) ≤ l0Norm x + l0Norm y := by
  classical
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro j hj
  simp only [mem_filter, mem_univ, Pi.add_apply, ne_eq, true_and, mem_union] at hj ⊢
  by_contra hxy
  push Not at hxy
  exact hj (by rw [hxy.1, hxy.2, add_zero])

/-- Sum of an `s₁`-sparse vector and an `s₂`-sparse vector is `(s₁ + s₂)`-sparse. -/
lemma IsSparseVec.add [AddZeroClass 𝕜] {s₁ s₂ : ℕ} {x y : Fin N → 𝕜}
    (hx : IsSparseVec s₁ x) (hy : IsSparseVec s₂ y) : IsSparseVec (s₁ + s₂) (x + y) :=
  (l0Norm_add_le x y).trans (add_le_add hx hy)

/-- Bridge between `IsSparseVec` and `Matrix.IsComplexSparseVec`. -/
lemma isSparseVec_iff_isComplexSparseVec {s : ℕ} {x : Fin N → ℂ} :
    IsSparseVec s x ↔ Matrix.IsComplexSparseVec s x := by
  rw [isSparseVec_iff, Matrix.isComplexSparseVec_iff, l0Norm_eq_card_complexSparseSupport]

section NormedField

variable [RCLike 𝕜]

/-- The `ℓ_p` quasi-norm/norm `(∑ j, ‖x j‖ ^ p) ^ (1 / p)` on `Fin N → 𝕜` for `p > 0`. -/
noncomputable def vecLpNorm (p : ℝ) (x : Fin N → 𝕜) : ℝ :=
  (∑ j : Fin N, ‖x j‖ ^ p) ^ (1 / p)

/-- Definitional equation for `vecLpNorm`. -/
lemma vecLpNorm_def (p : ℝ) (x : Fin N → 𝕜) :
    vecLpNorm p x = (∑ j : Fin N, ‖x j‖ ^ p) ^ (1 / p) := by rfl

/-- Nonnegativity of `vecLpNorm`. -/
lemma vecLpNorm_nonneg (p : ℝ) (x : Fin N → 𝕜) : 0 ≤ vecLpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg (x j)) p) _

/-- The `ℓ₁` norm `∑ j, ‖x j‖` on `Fin N → 𝕜`. -/
noncomputable def vecL1Norm (x : Fin N → 𝕜) : ℝ :=
  ∑ j : Fin N, ‖x j‖

/-- Definitional equation for `vecL1Norm`. -/
lemma vecL1Norm_def (x : Fin N → 𝕜) : vecL1Norm x = ∑ j : Fin N, ‖x j‖ := by rfl

@[simp, grind =]
lemma vecL1Norm_zero : vecL1Norm (0 : Fin N → 𝕜) = 0 := by
  simp [vecL1Norm_def]

@[simp, grind =]
lemma vecL1Norm_neg (x : Fin N → 𝕜) : vecL1Norm (-x) = vecL1Norm x := by
  simp [vecL1Norm_def]

lemma vecL1Norm_nonneg (x : Fin N → 𝕜) : 0 ≤ vecL1Norm x :=
  Finset.sum_nonneg fun j _ ↦ norm_nonneg (x j)

lemma vecL1Norm_add_le (x y : Fin N → 𝕜) :
    vecL1Norm (x + y) ≤ vecL1Norm x + vecL1Norm y := by
  simp only [vecL1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_add_le (x j) (y j)

lemma vecL1Norm_smul (c : 𝕜) (x : Fin N → 𝕜) :
    vecL1Norm (c • x) = ‖c‖ * vecL1Norm x := by
  simp [vecL1Norm_def, Finset.mul_sum]

@[simp, grind =]
lemma vecL1Norm_eq_zero_iff {x : Fin N → 𝕜} : vecL1Norm x = 0 ↔ x = 0 := by
  simp [vecL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg, funext_iff]

lemma vecLpNorm_one_eq_vecL1Norm (x : Fin N → 𝕜) : vecLpNorm 1 x = vecL1Norm x := by
  simp [vecLpNorm_def, vecL1Norm_def]

/-- The Euclidean `ℓ₂` norm `√(∑ j, ‖x j‖ ^ 2)` on `Fin N → 𝕜`. -/
noncomputable def vecL2Norm (x : Fin N → 𝕜) : ℝ :=
  Real.sqrt (∑ j : Fin N, ‖x j‖ ^ 2)

/-- Definitional equation for `vecL2Norm`. -/
lemma vecL2Norm_def (x : Fin N → 𝕜) :
    vecL2Norm x = Real.sqrt (∑ j : Fin N, ‖x j‖ ^ 2) := by rfl

@[simp, grind =]
lemma vecL2Norm_zero : vecL2Norm (0 : Fin N → 𝕜) = 0 := by
  simp [vecL2Norm_def]

@[simp, grind =]
lemma vecL2Norm_neg (x : Fin N → 𝕜) : vecL2Norm (-x) = vecL2Norm x := by
  simp [vecL2Norm_def]

lemma vecL2Norm_nonneg (x : Fin N → 𝕜) : 0 ≤ vecL2Norm x :=
  Real.sqrt_nonneg _

lemma sq_vecL2Norm (x : Fin N → 𝕜) : vecL2Norm x ^ 2 = ∑ j : Fin N, ‖x j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (‖x j‖))

lemma vecL2Norm_smul (c : 𝕜) (x : Fin N → 𝕜) :
    vecL2Norm (c • x) = ‖c‖ * vecL2Norm x := by
  rw [vecL2Norm_def, vecL2Norm_def]
  have h : (∑ j : Fin N, ‖(c • x) j‖ ^ 2) = ‖c‖ ^ 2 * ∑ j : Fin N, ‖x j‖ ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma vecL2Norm_eq_norm_euclideanSpace (x : Fin N → 𝕜) :
    vecL2Norm x = ‖WithLp.toLp 2 x‖ := by
  rw [vecL2Norm_def, EuclideanSpace.norm_eq]

lemma vecL2Norm_add_le (x y : Fin N → 𝕜) :
    vecL2Norm (x + y) ≤ vecL2Norm x + vecL2Norm y := by
  rw [vecL2Norm_eq_norm_euclideanSpace, vecL2Norm_eq_norm_euclideanSpace,
    vecL2Norm_eq_norm_euclideanSpace]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma vecL2Norm_sub_le (x y : Fin N → 𝕜) :
    vecL2Norm (x - y) ≤ vecL2Norm x + vecL2Norm y := by
  rw [sub_eq_add_neg, ← vecL2Norm_neg y]
  exact vecL2Norm_add_le x (-y)

lemma vecLpNorm_two_eq_vecL2Norm (x : Fin N → 𝕜) : vecLpNorm 2 x = vecL2Norm x := by
  rw [vecLpNorm_def, vecL2Norm_def, Real.sqrt_eq_rpow]
  refine congrArg (· ^ (1 / 2 : ℝ)) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  norm_cast

lemma vecLpNorm_zero_of_pos {p : ℝ} (hp : 0 < p) : vecLpNorm p (0 : Fin N → 𝕜) = 0 := by
  rw [vecLpNorm_def]
  simp only [Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', sum_const_zero, one_div]
  exact Real.zero_rpow (inv_pos.mpr hp).ne'

/-- The Euclidean `ℓ₂` norm on `Fin N → 𝕜` bundled as a `𝕜`-seminorm. -/
noncomputable def vecL2Seminorm : Seminorm 𝕜 (Fin N → 𝕜) :=
  (normSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin N))).comp
    (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap

lemma vecL2Seminorm_def :
    (vecL2Seminorm : Seminorm 𝕜 (Fin N → 𝕜)) =
      (normSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin N))).comp
        (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap := by rfl

@[simp, grind =]
lemma vecL2Seminorm_apply (x : Fin N → 𝕜) : vecL2Seminorm x = vecL2Norm x := by
  simp [vecL2Seminorm_def, vecL2Norm_eq_norm_euclideanSpace]

/-- Restriction `x_S` of a vector `x : Fin N → 𝕜` to a coordinate subset `S : Finset (Fin N)`. -/
def restrictVec (S : Finset (Fin N)) (x : Fin N → 𝕜) : Fin N → 𝕜 :=
  fun j ↦ if j ∈ S then x j else 0

lemma restrictVec_def (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    restrictVec S x = fun j ↦ if j ∈ S then x j else 0 := by rfl

@[simp, grind =]
lemma restrictVec_apply (S : Finset (Fin N)) (x : Fin N → 𝕜) (j : Fin N) :
    restrictVec S x j = if j ∈ S then x j else 0 := by rfl

@[simp, grind =]
lemma restrictVec_zero (S : Finset (Fin N)) : restrictVec S (0 : Fin N → 𝕜) = 0 := by
  ext j
  simp

@[simp, grind =]
lemma restrictVec_neg (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    restrictVec S (-x) = -restrictVec S x := by
  ext j
  simp only [restrictVec_apply, Pi.neg_apply]
  split_ifs <;> simp

lemma restrictVec_add (S : Finset (Fin N)) (x y : Fin N → 𝕜) :
    restrictVec S (x + y) = restrictVec S x + restrictVec S y := by
  ext j
  simp only [restrictVec_apply, Pi.add_apply]
  split_ifs <;> simp

lemma restrictVec_sub (S : Finset (Fin N)) (x y : Fin N → 𝕜) :
    restrictVec S (x - y) = restrictVec S x - restrictVec S y := by
  ext j
  simp only [restrictVec_apply, Pi.sub_apply]
  split_ifs <;> simp

lemma restrictVec_smul (S : Finset (Fin N)) (c : 𝕜) (x : Fin N → 𝕜) :
    restrictVec S (c • x) = c • restrictVec S x := by
  ext j
  simp only [restrictVec_apply, Pi.smul_apply]
  split_ifs <;> simp

lemma restrictVec_add_compl (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    restrictVec S x + restrictVec Sᶜ x = x := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

lemma isSparseVec_restrictVec (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    IsSparseVec S.card (restrictVec S x) := by
  classical
  refine le_trans (card_le_card ?_) le_rfl
  intro j hj
  simp only [mem_filter, mem_univ, restrictVec_apply, ne_eq, ite_eq_right_iff, not_forall,
    true_and] at hj
  exact hj.1

private lemma sum_norm_restrictVec (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    vecL1Norm (restrictVec S x) = ∑ j ∈ S, ‖x j‖ := by
  simp only [vecL1Norm_def, restrictVec_apply]
  have hite : ∀ j : Fin N, ‖if j ∈ S then x j else 0‖ = if j ∈ S then ‖x j‖ else 0 := by
    intro j
    split_ifs <;> simp
  simp_rw [hite]
  simp

private lemma sum_norm_sq_restrictVec (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    vecL2Norm (restrictVec S x) ^ 2 = ∑ j ∈ S, ‖x j‖ ^ 2 := by
  simp only [sq_vecL2Norm, restrictVec_apply]
  have hite : ∀ j : Fin N, ‖if j ∈ S then x j else 0‖ ^ 2 = if j ∈ S then ‖x j‖ ^ 2 else 0 := by
    intro j
    split_ifs <;> simp
  simp_rw [hite]
  simp

lemma vecL1Norm_restrictVec_add_compl (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    vecL1Norm (restrictVec S x) + vecL1Norm (restrictVec Sᶜ x) = vecL1Norm x := by
  rw [sum_norm_restrictVec S x, sum_norm_restrictVec Sᶜ x, Finset.sum_add_sum_compl, vecL1Norm_def]

lemma vecL2Norm_sq_restrictVec_add_compl (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    vecL2Norm (restrictVec S x) ^ 2 + vecL2Norm (restrictVec Sᶜ x) ^ 2 = vecL2Norm x ^ 2 := by
  rw [sum_norm_sq_restrictVec S x, sum_norm_sq_restrictVec Sᶜ x, Finset.sum_add_sum_compl,
    sq_vecL2Norm]

/-- Cauchy–Schwarz `ℓ₁`–`ℓ₂` comparison on a support `S`: `‖x_S‖₁ ≤ √|S| · ‖x_S‖₂`. -/
lemma vecL1Norm_restrictVec_le_sqrt_card_mul_vecL2Norm (S : Finset (Fin N)) (x : Fin N → 𝕜) :
    vecL1Norm (restrictVec S x) ≤ Real.sqrt S.card * vecL2Norm (restrictVec S x) := by
  have hsum1 : vecL1Norm (restrictVec S x) = ∑ j ∈ S, 1 * ‖x j‖ := by
    rw [sum_norm_restrictVec]
    simp
  have hsum2 : vecL2Norm (restrictVec S x) ^ 2 = ∑ j ∈ S, ‖x j‖ ^ 2 :=
    sum_norm_sq_restrictVec S x
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j‖)
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← hsum1, ← hsum2] at hcs
  calc vecL1Norm (restrictVec S x)
      = Real.sqrt (vecL1Norm (restrictVec S x) ^ 2) :=
        (Real.sqrt_sq (vecL1Norm_nonneg _)).symm
    _ ≤ Real.sqrt ((S.card : ℝ) * vecL2Norm (restrictVec S x) ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt S.card * vecL2Norm (restrictVec S x) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (vecL2Norm_nonneg _)]

/-- Euclidean `ℓ₂` norm is bounded above by `ℓ₁` norm: `‖x‖₂ ≤ ‖x‖₁`. -/
lemma vecL2Norm_le_vecL1Norm (x : Fin N → 𝕜) : vecL2Norm x ≤ vecL1Norm x := by
  rw [vecL2Norm_def]
  refine Real.sqrt_le_iff.mpr ⟨vecL1Norm_nonneg x, ?_⟩
  rw [vecL1Norm_def]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ norm_nonneg (x j)

/-- Best `s`-term `ℓ_p`-approximation error
`σ_s(x)_p := inf {‖x - z‖_p | z is s-sparse}` for `p > 0`. -/
noncomputable def bestSparseApproxErr (x : Fin N → 𝕜) (s : ℕ) (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ z : Fin N → 𝕜, IsSparseVec s z ∧ r = vecLpNorm p (x - z)}

lemma bestSparseApproxErr_def (x : Fin N → 𝕜) (s : ℕ) (p : ℝ) :
    bestSparseApproxErr x s p =
      sInf {r : ℝ | ∃ z : Fin N → 𝕜, IsSparseVec s z ∧ r = vecLpNorm p (x - z)} := by rfl

lemma bestSparseApproxErr_nonneg (x : Fin N → 𝕜) (s : ℕ) (p : ℝ) :
    0 ≤ bestSparseApproxErr x s p := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨z, _, rfl⟩
  exact vecLpNorm_nonneg p (x - z)

lemma bestSparseApproxErr_le (x : Fin N → 𝕜) (s : ℕ) (p : ℝ) {z : Fin N → 𝕜}
    (hz : IsSparseVec s z) :
    bestSparseApproxErr x s p ≤ vecLpNorm p (x - z) := by
  refine csInf_le ⟨0, ?_⟩ ⟨z, hz, rfl⟩
  rintro r ⟨w, _, rfl⟩
  exact vecLpNorm_nonneg p (x - w)

lemma bestSparseApproxErr_eq_zero_of_isSparseVec {x : Fin N → 𝕜} {s : ℕ}
    (hx : IsSparseVec s x) {p : ℝ} (hp : 0 < p) :
    bestSparseApproxErr x s p = 0 := by
  refine le_antisymm ?_ (bestSparseApproxErr_nonneg x s p)
  calc bestSparseApproxErr x s p
      ≤ vecLpNorm p (x - x) := bestSparseApproxErr_le x s p hx
    _ = 0 := by
      rw [vecLpNorm_def]
      simp only [sub_self, Pi.zero_apply, norm_zero, Real.zero_rpow hp.ne', sum_const_zero,
        one_div]
      exact Real.zero_rpow (inv_pos.mpr hp).ne'

/-- For every `x` and `s`, there exists a coordinate set `S` of cardinality at most `s` whose
complement restriction achieves `‖x_{Sᶜ}‖₁ = σ_s(x)_1`. -/
lemma exists_finset_card_le_vecL1Norm_compl_eq (x : Fin N → 𝕜) (s : ℕ) :
    ∃ S : Finset (Fin N), S.card ≤ s ∧
      vecL1Norm (restrictVec Sᶜ x) = bestSparseApproxErr x s 1 := by
  classical
  let ℱ : Finset (Finset (Fin N)) := Finset.univ.filter fun S : Finset (Fin N) ↦ S.card ≤ s
  have hℱ : ℱ.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, Nat.zero_le s⟩⟩
  obtain ⟨S, hSℱ, hSmin⟩ := ℱ.exists_min_image (fun S ↦ vecL1Norm (restrictVec Sᶜ x)) hℱ
  have hScard : S.card ≤ s := (mem_filter.mp hSℱ).2
  refine ⟨S, hScard, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨vecLpNorm 1 (x - 0), ⟨0, isSparseVec_zero s, rfl⟩⟩ ?_
    rintro r ⟨z, hz, rfl⟩
    rw [vecLpNorm_one_eq_vecL1Norm]
    let Sz : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ z j ≠ 0
    have hSzcard : Sz.card ≤ s := by simpa [Sz, l0Norm_def] using hz
    have hSzℱ : Sz ∈ ℱ := mem_filter.mpr ⟨mem_univ _, hSzcard⟩
    have hle1 : vecL1Norm (restrictVec Sᶜ x) ≤ vecL1Norm (restrictVec Szᶜ x) := hSmin Sz hSzℱ
    refine hle1.trans ?_
    simp only [vecL1Norm_def, restrictVec_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ Sz
    · simp [hj]
    · have hzj : z j = 0 := by
        by_contra hne
        exact hj (mem_filter.mpr ⟨mem_univ _, hne⟩)
      simp [hj, hzj]
  · calc bestSparseApproxErr x s 1
        ≤ vecLpNorm 1 (x - restrictVec S x) :=
          bestSparseApproxErr_le x s 1 ((isSparseVec_restrictVec S x).mono hScard)
      _ = vecL1Norm (restrictVec Sᶜ x) := by
          rw [vecLpNorm_one_eq_vecL1Norm]
          congr 1
          ext j
          by_cases hj : j ∈ S <;> simp [hj]

end NormedField

end SparsityAndNorms

section NullSpaceProperties

variable {𝕜 : Type*} [RCLike 𝕜] {m N : ℕ}

/-- Null space property relative to `S`: `‖v_S‖₁ < ‖v_{Sᶜ}‖₁` for all `v ∈ ker A \ {0}`. -/
def HasNullSpacePropertyRel (A : Matrix (Fin m) (Fin N) 𝕜) (S : Finset (Fin N)) : Prop :=
  ∀ v : Fin N → 𝕜, A *ᵥ v = 0 → v ≠ 0 →
    vecL1Norm (restrictVec S v) < vecL1Norm (restrictVec Sᶜ v)

lemma hasNullSpacePropertyRel_def (A : Matrix (Fin m) (Fin N) 𝕜) (S : Finset (Fin N)) :
    HasNullSpacePropertyRel A S =
      (∀ v : Fin N → 𝕜, A *ᵥ v = 0 → v ≠ 0 →
        vecL1Norm (restrictVec S v) < vecL1Norm (restrictVec Sᶜ v)) := by rfl

@[simp, grind =]
lemma hasNullSpacePropertyRel_iff {A : Matrix (Fin m) (Fin N) 𝕜} {S : Finset (Fin N)} :
    HasNullSpacePropertyRel A S ↔
      ∀ v : Fin N → 𝕜, A *ᵥ v = 0 → v ≠ 0 →
        vecL1Norm (restrictVec S v) < vecL1Norm (restrictVec Sᶜ v) := Iff.rfl

/-- Null space property of order `s`: relative to every `S` with `S.card ≤ s`. -/
def HasNullSpaceProperty (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ s → HasNullSpacePropertyRel A S

lemma hasNullSpaceProperty_def (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) :
    HasNullSpaceProperty A s =
      (∀ S : Finset (Fin N), S.card ≤ s → HasNullSpacePropertyRel A S) := by rfl

@[simp, grind =]
lemma hasNullSpaceProperty_iff {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} :
    HasNullSpaceProperty A s ↔
      ∀ S : Finset (Fin N), S.card ≤ s → HasNullSpacePropertyRel A S := Iff.rfl

lemma HasNullSpaceProperty.mono {A : Matrix (Fin m) (Fin N) 𝕜} {s₁ s₂ : ℕ}
    (h : HasNullSpaceProperty A s₂) (hs : s₁ ≤ s₂) : HasNullSpaceProperty A s₁ :=
  fun S hS ↦ h S (hS.trans hs)

/-- Stable null space property relative to `S` with constant `0 < ρ < 1`:
`‖v_S‖₁ ≤ ρ ‖v_{Sᶜ}‖₁` for all `v ∈ ker A`. -/
def HasStableNullSpacePropertyRel (A : Matrix (Fin m) (Fin N) 𝕜) (ρ : ℝ)
    (S : Finset (Fin N)) : Prop :=
  0 < ρ ∧ ρ < 1 ∧
    ∀ v : Fin N → 𝕜, A *ᵥ v = 0 →
      vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v)

lemma hasStableNullSpacePropertyRel_def (A : Matrix (Fin m) (Fin N) 𝕜) (ρ : ℝ)
    (S : Finset (Fin N)) :
    HasStableNullSpacePropertyRel A ρ S =
      (0 < ρ ∧ ρ < 1 ∧
        ∀ v : Fin N → 𝕜, A *ᵥ v = 0 →
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v)) := by rfl

@[simp, grind =]
lemma hasStableNullSpacePropertyRel_iff {A : Matrix (Fin m) (Fin N) 𝕜} {ρ : ℝ}
    {S : Finset (Fin N)} :
    HasStableNullSpacePropertyRel A ρ S ↔
      0 < ρ ∧ ρ < 1 ∧
        ∀ v : Fin N → 𝕜, A *ᵥ v = 0 →
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) := Iff.rfl

/-- Stable null space property of order `s` with constant `0 < ρ < 1`. -/
def HasStableNullSpaceProperty (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧
    ∀ S : Finset (Fin N), S.card ≤ s → ∀ v : Fin N → 𝕜, A *ᵥ v = 0 →
      vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v)

lemma hasStableNullSpaceProperty_def (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ : ℝ) :
    HasStableNullSpaceProperty A s ρ =
      (0 < ρ ∧ ρ < 1 ∧
        ∀ S : Finset (Fin N), S.card ≤ s → ∀ v : Fin N → 𝕜, A *ᵥ v = 0 →
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v)) := by rfl

@[simp, grind =]
lemma hasStableNullSpaceProperty_iff {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {ρ : ℝ} :
    HasStableNullSpaceProperty A s ρ ↔
      0 < ρ ∧ ρ < 1 ∧
        ∀ S : Finset (Fin N), S.card ≤ s → ∀ v : Fin N → 𝕜, A *ᵥ v = 0 →
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) := Iff.rfl

/-- Equivalence between `HasStableNullSpaceProperty` and `HasStableNullSpacePropertyRel` across
subsets of cardinality at most `s`. -/
lemma hasStableNullSpaceProperty_iff_rel (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ : ℝ) :
    HasStableNullSpaceProperty A s ρ ↔
      0 < ρ ∧ ρ < 1 ∧ ∀ S : Finset (Fin N), S.card ≤ s → HasStableNullSpacePropertyRel A ρ S := by
  simp only [hasStableNullSpaceProperty_iff, hasStableNullSpacePropertyRel_iff]
  constructor
  · rintro ⟨h0, h1, hS⟩
    exact ⟨h0, h1, fun S hSc ↦ ⟨h0, h1, hS S hSc⟩⟩
  · rintro ⟨h0, h1, hS⟩
    exact ⟨h0, h1, fun S hSc ↦ (hS S hSc).2.2⟩

/-- Stable null space property implies the null space property of the same order. -/
lemma HasStableNullSpaceProperty.hasNullSpaceProperty {A : Matrix (Fin m) (Fin N) 𝕜}
    {s : ℕ} {ρ : ℝ} (h : HasStableNullSpaceProperty A s ρ) :
    HasNullSpaceProperty A s := by
  obtain ⟨_, hρ1, hrel⟩ := h
  intro S hS v hv0 hvne
  have hle := hrel S hS v hv0
  have hcomp_pos : 0 < vecL1Norm (restrictVec Sᶜ v) := by
    by_contra hle0
    push Not at hle0
    have hcomp0 : vecL1Norm (restrictVec Sᶜ v) = 0 :=
      le_antisymm hle0 (vecL1Norm_nonneg _)
    have hS0 : vecL1Norm (restrictVec S v) = 0 := by
      have h1 : vecL1Norm (restrictVec S v) ≤ 0 := by
        simpa [hcomp0] using hle
      exact le_antisymm h1 (vecL1Norm_nonneg _)
    have hv0' : vecL1Norm v = 0 := by
      rw [← vecL1Norm_restrictVec_add_compl S v, hS0, hcomp0, add_zero]
    exact hvne (vecL1Norm_eq_zero_iff.mp hv0')
  exact hle.trans_lt (mul_lt_of_lt_one_left hcomp_pos hρ1)

/-- Robust null space property relative to `S` with respect to a `𝕜`-seminorm/norm `q` on
`Fin m → 𝕜` and constants `0 < ρ < 1, τ > 0`. -/
def HasRobustNullSpacePropertyRel (q : Seminorm 𝕜 (Fin m → 𝕜))
    (A : Matrix (Fin m) (Fin N) 𝕜) (ρ τ : ℝ) (S : Finset (Fin N)) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
    ∀ v : Fin N → 𝕜,
      vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) + τ * q (A *ᵥ v)

lemma hasRobustNullSpacePropertyRel_def (q : Seminorm 𝕜 (Fin m → 𝕜))
    (A : Matrix (Fin m) (Fin N) 𝕜) (ρ τ : ℝ) (S : Finset (Fin N)) :
    HasRobustNullSpacePropertyRel q A ρ τ S =
      (0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
        ∀ v : Fin N → 𝕜,
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) + τ * q (A *ᵥ v)) := by
  rfl

@[simp, grind =]
lemma hasRobustNullSpacePropertyRel_iff {q : Seminorm 𝕜 (Fin m → 𝕜)}
    {A : Matrix (Fin m) (Fin N) 𝕜} {ρ τ : ℝ} {S : Finset (Fin N)} :
    HasRobustNullSpacePropertyRel q A ρ τ S ↔
      0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
        ∀ v : Fin N → 𝕜,
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) + τ * q (A *ᵥ v) :=
  Iff.rfl

/-- Robust null space property of order `s` with respect to `q : Seminorm 𝕜 (Fin m → 𝕜)` and
constants `0 < ρ < 1, τ > 0`. -/
def HasRobustNullSpaceProperty (q : Seminorm 𝕜 (Fin m → 𝕜))
    (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ τ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
    ∀ S : Finset (Fin N), S.card ≤ s → ∀ v : Fin N → 𝕜,
      vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) + τ * q (A *ᵥ v)

lemma hasRobustNullSpaceProperty_def (q : Seminorm 𝕜 (Fin m → 𝕜))
    (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ τ : ℝ) :
    HasRobustNullSpaceProperty q A s ρ τ =
      (0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
        ∀ S : Finset (Fin N), S.card ≤ s → ∀ v : Fin N → 𝕜,
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) + τ * q (A *ᵥ v)) := by
  rfl

@[simp, grind =]
lemma hasRobustNullSpaceProperty_iff {q : Seminorm 𝕜 (Fin m → 𝕜)}
    {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {ρ τ : ℝ} :
    HasRobustNullSpaceProperty q A s ρ τ ↔
      0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
        ∀ S : Finset (Fin N), S.card ≤ s → ∀ v : Fin N → 𝕜,
          vecL1Norm (restrictVec S v) ≤ ρ * vecL1Norm (restrictVec Sᶜ v) + τ * q (A *ᵥ v) :=
  Iff.rfl

/-- Equivalence between `HasRobustNullSpaceProperty` and `HasRobustNullSpacePropertyRel` across
subsets of cardinality at most `s`. -/
lemma hasRobustNullSpaceProperty_iff_rel (q : Seminorm 𝕜 (Fin m → 𝕜))
    (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ τ : ℝ) :
    HasRobustNullSpaceProperty q A s ρ τ ↔
      0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
        ∀ S : Finset (Fin N), S.card ≤ s → HasRobustNullSpacePropertyRel q A ρ τ S := by
  simp only [hasRobustNullSpaceProperty_iff, hasRobustNullSpacePropertyRel_iff]
  constructor
  · rintro ⟨h0, h1, hτ, hS⟩
    exact ⟨h0, h1, hτ, fun S hSc ↦ ⟨h0, h1, hτ, hS S hSc⟩⟩
  · rintro ⟨h0, h1, hτ, hS⟩
    exact ⟨h0, h1, hτ, fun S hSc ↦ (hS S hSc).2.2.2⟩

/-- Robust null space property implies the stable null space property of the same order. -/
lemma HasRobustNullSpaceProperty.hasStableNullSpaceProperty {q : Seminorm 𝕜 (Fin m → 𝕜)}
    {A : Matrix (Fin m) (Fin N) 𝕜} {s : ℕ} {ρ τ : ℝ}
    (h : HasRobustNullSpaceProperty q A s ρ τ) :
    HasStableNullSpaceProperty A s ρ := by
  obtain ⟨hρ0, hρ1, _, hrel⟩ := h
  refine ⟨hρ0, hρ1, fun S hS v hv ↦ ?_⟩
  have hle := hrel S hS v
  rwa [hv, map_zero, mul_zero, add_zero] at hle

/-- Unique `ℓ₁`-minimization property for `x` under `A *ᵥ z = A *ᵥ x`. -/
def IsUniqueL1Minimizer (A : Matrix (Fin m) (Fin N) 𝕜) (x : Fin N → 𝕜) : Prop :=
  ∀ z : Fin N → 𝕜, A *ᵥ z = A *ᵥ x → z ≠ x → vecL1Norm x < vecL1Norm z

lemma isUniqueL1Minimizer_def (A : Matrix (Fin m) (Fin N) 𝕜) (x : Fin N → 𝕜) :
    IsUniqueL1Minimizer A x =
      (∀ z : Fin N → 𝕜, A *ᵥ z = A *ᵥ x → z ≠ x → vecL1Norm x < vecL1Norm z) := by rfl

@[simp, grind =]
lemma isUniqueL1Minimizer_iff {A : Matrix (Fin m) (Fin N) 𝕜} {x : Fin N → 𝕜} :
    IsUniqueL1Minimizer A x ↔
      ∀ z : Fin N → 𝕜, A *ᵥ z = A *ᵥ x → z ≠ x → vecL1Norm x < vecL1Norm z := Iff.rfl

/-- Noisy basis pursuit minimizer: `x#` minimizes `‖z‖₁` subject to `‖A z - y‖₂ ≤ η`. -/
def IsNoisyL1Minimizer (A : Matrix (Fin m) (Fin N) 𝕜) (y : Fin m → 𝕜) (η : ℝ)
    (xHash : Fin N → 𝕜) : Prop :=
  vecL2Norm (A *ᵥ xHash - y) ≤ η ∧
    ∀ z : Fin N → 𝕜, vecL2Norm (A *ᵥ z - y) ≤ η → vecL1Norm xHash ≤ vecL1Norm z

lemma isNoisyL1Minimizer_def (A : Matrix (Fin m) (Fin N) 𝕜) (y : Fin m → 𝕜) (η : ℝ)
    (xHash : Fin N → 𝕜) :
    IsNoisyL1Minimizer A y η xHash =
      (vecL2Norm (A *ᵥ xHash - y) ≤ η ∧
        ∀ z : Fin N → 𝕜, vecL2Norm (A *ᵥ z - y) ≤ η → vecL1Norm xHash ≤ vecL1Norm z) := by
  rfl

@[simp, grind =]
lemma isNoisyL1Minimizer_iff {A : Matrix (Fin m) (Fin N) 𝕜} {y : Fin m → 𝕜} {η : ℝ}
    {xHash : Fin N → 𝕜} :
    IsNoisyL1Minimizer A y η xHash ↔
      vecL2Norm (A *ᵥ xHash - y) ≤ η ∧
        ∀ z : Fin N → 𝕜, vecL2Norm (A *ᵥ z - y) ≤ η → vecL1Norm xHash ≤ vecL1Norm z := Iff.rfl

private lemma compl_sub_restrictVec_le (S : Finset (Fin N)) (x z : Fin N → 𝕜) :
    vecL1Norm (restrictVec Sᶜ (z - x)) - vecL1Norm (restrictVec S (z - x)) ≤
      vecL1Norm z - vecL1Norm x + 2 * vecL1Norm (restrictVec Sᶜ x) := by
  have h1 : vecL1Norm (restrictVec S x) - vecL1Norm (restrictVec S (z - x)) ≤
      vecL1Norm (restrictVec S z) := by
    have heq : restrictVec S x = restrictVec S z + restrictVec S (-(z - x)) := by
      rw [restrictVec_neg, ← sub_eq_add_neg, ← restrictVec_sub, sub_sub_cancel]
    have htri := vecL1Norm_add_le (restrictVec S z) (restrictVec S (-(z - x)))
    rw [← heq, restrictVec_neg, vecL1Norm_neg] at htri
    linarith
  have h2 : vecL1Norm (restrictVec Sᶜ (z - x)) - vecL1Norm (restrictVec Sᶜ x) ≤
      vecL1Norm (restrictVec Sᶜ z) := by
    have heq : restrictVec Sᶜ (z - x) = restrictVec Sᶜ z + restrictVec Sᶜ (-x) := by
      rw [restrictVec_neg, ← sub_eq_add_neg, ← restrictVec_sub]
    have htri := vecL1Norm_add_le (restrictVec Sᶜ z) (restrictVec Sᶜ (-x))
    rw [← heq, restrictVec_neg, vecL1Norm_neg] at htri
    linarith
  linarith [vecL1Norm_restrictVec_add_compl S x, vecL1Norm_restrictVec_add_compl S z]

/-- Null space property of order `s` implies unique `ℓ₁`-minimization recovery of every `s`-sparse
vector, and conversely. -/
theorem hasNullSpaceProperty_iff_forall_isUniqueL1Minimizer (A : Matrix (Fin m) (Fin N) 𝕜)
    (s : ℕ) :
    HasNullSpaceProperty A s ↔
      ∀ x : Fin N → 𝕜, IsSparseVec s x → IsUniqueL1Minimizer A x := by
  classical
  constructor
  · intro hnsp x hx z hAz hzx
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ x j ≠ 0
    have hS : S.card ≤ s := by simpa [S, l0Norm_def] using hx
    let v : Fin N → 𝕜 := z - x
    have hv0 : A *ᵥ v = 0 := by
      rw [Matrix.mulVec_sub, hAz, sub_self]
    have hvne : v ≠ 0 := sub_ne_zero.mpr hzx
    have hnsp_v : vecL1Norm (restrictVec S v) < vecL1Norm (restrictVec Sᶜ v) :=
      hnsp S hS v hv0 hvne
    have hrestrict_x_compl : restrictVec Sᶜ x = 0 := by
      ext j
      simp only [restrictVec_apply, Pi.zero_apply]
      split_ifs with h
      · simp only [S, mem_compl, mem_filter, mem_univ, not_not, true_and] at h
        exact h
      · rfl
    have hle := compl_sub_restrictVec_le S x z
    rw [hrestrict_x_compl, vecL1Norm_zero, mul_zero, add_zero] at hle
    linarith
  · intro hrec S hS v hv0 hvne
    have hrec_S := hrec (restrictVec S v) ((isSparseVec_restrictVec S v).mono hS)
      (-restrictVec Sᶜ v)
    have hmul : A *ᵥ (-restrictVec Sᶜ v) = A *ᵥ (restrictVec S v) := by
      have hadd : A *ᵥ restrictVec Sᶜ v + A *ᵥ restrictVec S v = 0 := by
        rw [add_comm, ← Matrix.mulVec_add, restrictVec_add_compl, hv0]
      rw [Matrix.mulVec_neg]
      exact neg_eq_of_add_eq_zero_right hadd
    have hne : -restrictVec Sᶜ v ≠ restrictVec S v := by
      intro heq
      have hsum : restrictVec Sᶜ v + restrictVec S v = 0 := by
        rw [add_comm, ← heq, neg_add_cancel]
      rw [add_comm, restrictVec_add_compl] at hsum
      exact hvne hsum
    have hlt := hrec_S hmul hne
    rwa [vecL1Norm_neg] at hlt

/-- **Necessary and sufficient characterization of the robust null space property**:
`A` satisfies `HasRobustNullSpaceProperty q A s ρ τ` if and only if `0 < ρ < 1`, `0 < τ`, and
every pair `x, z : Fin N → 𝕜` satisfies the quantitative `ℓ₁` robustness estimate
`‖z - x‖₁ ≤ ((1 + ρ) / (1 - ρ)) (‖z‖₁ - ‖x‖₁ + 2 σ_s(x)₁) + (2 τ / (1 - ρ)) q(A(z - x))`. -/
theorem hasRobustNullSpaceProperty_iff_l1_robustness (q : Seminorm 𝕜 (Fin m → 𝕜))
    (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) (ρ τ : ℝ) :
    HasRobustNullSpaceProperty q A s ρ τ ↔
      0 < ρ ∧ ρ < 1 ∧ 0 < τ ∧
        ∀ x z : Fin N → 𝕜,
          vecL1Norm (z - x) ≤
            ((1 + ρ) / (1 - ρ)) * (vecL1Norm z - vecL1Norm x + 2 * bestSparseApproxErr x s 1) +
              (2 * τ / (1 - ρ)) * q (A *ᵥ (z - x)) := by
  constructor
  · rintro ⟨hρ0, hρ1, hτ, hrel⟩
    refine ⟨hρ0, hρ1, hτ, fun x z ↦ ?_⟩
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    obtain ⟨S, hScard, hSerr⟩ := exists_finset_card_le_vecL1Norm_compl_eq x s
    let v : Fin N → 𝕜 := z - x
    have hv_rel := hrel S hScard v
    have hdiff := compl_sub_restrictVec_le S x z
    rw [hSerr] at hdiff
    have hsplit : vecL1Norm v = vecL1Norm (restrictVec S v) + vecL1Norm (restrictVec Sᶜ v) :=
      (vecL1Norm_restrictVec_add_compl S v).symm
    have hmul : (1 - ρ) * vecL1Norm v ≤
        (1 + ρ) * (vecL1Norm z - vecL1Norm x + 2 * bestSparseApproxErr x s 1) +
          2 * τ * q (A *ᵥ v) := by
      nlinarith
    rw [← le_div_iff₀' h1ρ] at hmul
    refine hmul.trans_eq ?_
    dsimp only [v]
    field_simp [h1ρ.ne']
  · rintro ⟨hρ0, hρ1, hτ, hbound⟩
    refine ⟨hρ0, hρ1, hτ, fun S hScard v ↦ ?_⟩
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    let x : Fin N → 𝕜 := restrictVec S v
    let z : Fin N → 𝕜 := -restrictVec Sᶜ v
    have hx_sp : IsSparseVec s x := (isSparseVec_restrictVec S v).mono hScard
    have hσ0 : bestSparseApproxErr x s 1 = 0 :=
      bestSparseApproxErr_eq_zero_of_isSparseVec hx_sp zero_lt_one
    have hzx : z - x = -v := by
      dsimp only [x, z]
      rw [sub_eq_add_neg, ← neg_add, add_comm, restrictVec_add_compl]
    have hnorm_zx : vecL1Norm (z - x) =
        vecL1Norm (restrictVec S v) + vecL1Norm (restrictVec Sᶜ v) := by
      rw [hzx, vecL1Norm_neg, ← vecL1Norm_restrictVec_add_compl S v]
    have hnorm_z : vecL1Norm z = vecL1Norm (restrictVec Sᶜ v) := vecL1Norm_neg _
    have hq_zx : q (A *ᵥ (z - x)) = q (A *ᵥ v) := by
      rw [hzx, Matrix.mulVec_neg, map_neg_eq_map]
    have hb := hbound x z
    rw [hnorm_zx, hnorm_z, hσ0, hq_zx, mul_zero, add_zero] at hb
    have hmul : (1 - ρ) * (vecL1Norm (restrictVec S v) + vecL1Norm (restrictVec Sᶜ v)) ≤
        (1 + ρ) * (vecL1Norm (restrictVec Sᶜ v) - vecL1Norm (restrictVec S v)) +
          2 * τ * q (A *ᵥ v) := by
      have hb' := mul_le_mul_of_nonneg_left hb h1ρ.le
      have hrhs : (1 - ρ) * (((1 + ρ) / (1 - ρ)) *
            (vecL1Norm (restrictVec Sᶜ v) - vecL1Norm (restrictVec S v)) +
            (2 * τ / (1 - ρ)) * q (A *ᵥ v)) =
          (1 + ρ) * (vecL1Norm (restrictVec Sᶜ v) - vecL1Norm (restrictVec S v)) +
            2 * τ * q (A *ᵥ v) := by
        field_simp [h1ρ.ne']
      rwa [hrhs] at hb'
    linarith

/-- **Necessary and sufficient characterization of the stable null space property**:
`A` satisfies `HasStableNullSpaceProperty A s ρ` if and only if `0 < ρ < 1` and every pair
`x, z : Fin N → 𝕜` with `A *ᵥ z = A *ᵥ x` satisfies
`‖z - x‖₁ ≤ ((1 + ρ) / (1 - ρ)) (‖z‖₁ - ‖x‖₁ + 2 σ_s(x)₁)`. -/
theorem hasStableNullSpaceProperty_iff_l1_stability (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ)
    (ρ : ℝ) :
    HasStableNullSpaceProperty A s ρ ↔
      0 < ρ ∧ ρ < 1 ∧
        ∀ x z : Fin N → 𝕜, A *ᵥ z = A *ᵥ x →
          vecL1Norm (z - x) ≤
            ((1 + ρ) / (1 - ρ)) * (vecL1Norm z - vecL1Norm x + 2 * bestSparseApproxErr x s 1) := by
  constructor
  · rintro ⟨hρ0, hρ1, hrel⟩
    refine ⟨hρ0, hρ1, fun x z hAz ↦ ?_⟩
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    obtain ⟨S, hScard, hSerr⟩ := exists_finset_card_le_vecL1Norm_compl_eq x s
    let v : Fin N → 𝕜 := z - x
    have hv0 : A *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hAz, sub_self]
    have hv_rel := hrel S hScard v hv0
    have hdiff := compl_sub_restrictVec_le S x z
    rw [hSerr] at hdiff
    have hsplit : vecL1Norm v = vecL1Norm (restrictVec S v) + vecL1Norm (restrictVec Sᶜ v) :=
      (vecL1Norm_restrictVec_add_compl S v).symm
    have hmul : (1 - ρ) * vecL1Norm v ≤
        (1 + ρ) * (vecL1Norm z - vecL1Norm x + 2 * bestSparseApproxErr x s 1) := by
      nlinarith
    rw [← le_div_iff₀' h1ρ] at hmul
    refine hmul.trans_eq ?_
    field_simp [h1ρ.ne']
  · rintro ⟨hρ0, hρ1, hbound⟩
    refine ⟨hρ0, hρ1, fun S hScard v hv0 ↦ ?_⟩
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    let x : Fin N → 𝕜 := restrictVec S v
    let z : Fin N → 𝕜 := -restrictVec Sᶜ v
    have hAz : A *ᵥ z = A *ᵥ x := by
      have hadd : A *ᵥ restrictVec Sᶜ v + A *ᵥ restrictVec S v = 0 := by
        rw [add_comm, ← Matrix.mulVec_add, restrictVec_add_compl, hv0]
      rw [Matrix.mulVec_neg]
      exact neg_eq_of_add_eq_zero_right hadd
    have hσ0 : bestSparseApproxErr x s 1 = 0 :=
      bestSparseApproxErr_eq_zero_of_isSparseVec
        ((isSparseVec_restrictVec S v).mono hScard) zero_lt_one
    have hzx : z - x = -v := by
      dsimp only [x, z]
      rw [sub_eq_add_neg, ← neg_add, add_comm, restrictVec_add_compl]
    have hnorm_zx : vecL1Norm (z - x) =
        vecL1Norm (restrictVec S v) + vecL1Norm (restrictVec Sᶜ v) := by
      rw [hzx, vecL1Norm_neg, ← vecL1Norm_restrictVec_add_compl S v]
    have hb := hbound x z hAz
    rw [hnorm_zx, vecL1Norm_neg, hσ0, mul_zero, add_zero] at hb
    have hb' := mul_le_mul_of_nonneg_left hb h1ρ.le
    have hrhs : (1 - ρ) * (((1 + ρ) / (1 - ρ)) *
          (vecL1Norm (restrictVec Sᶜ v) - vecL1Norm (restrictVec S v))) =
        (1 + ρ) * (vecL1Norm (restrictVec Sᶜ v) - vecL1Norm (restrictVec S v)) := by
      field_simp [h1ρ.ne']
    rw [hrhs] at hb'
    linarith

/-- Noisy basis pursuit `ℓ₁`-error bound from the `ℓ₂`-robust null space property: if
`HasRobustNullSpaceProperty vecL2Seminorm A s ρ τ`, `‖A x - y‖₂ ≤ η`, and `xHash` is a noisy
`ℓ₁`-minimizer, then `‖x - xHash‖₁ ≤ (2 (1 + ρ) / (1 - ρ)) σ_s(x)₁ + (4 τ / (1 - ρ)) η`. -/
theorem noisy_l1_recovery_of_hasRobustNullSpaceProperty {A : Matrix (Fin m) (Fin N) 𝕜}
    {s : ℕ} {ρ τ : ℝ} (hA : HasRobustNullSpaceProperty vecL2Seminorm A s ρ τ)
    {x : Fin N → 𝕜} {y : Fin m → 𝕜} {η : ℝ} (hx : vecL2Norm (A *ᵥ x - y) ≤ η)
    {xHash : Fin N → 𝕜} (hmin : IsNoisyL1Minimizer A y η xHash) :
    vecL1Norm (x - xHash) ≤
      (2 * (1 + ρ) / (1 - ρ)) * bestSparseApproxErr x s 1 + (4 * τ / (1 - ρ)) * η := by
  obtain ⟨hρ0, hρ1, hτ, hbound⟩ :=
    (hasRobustNullSpaceProperty_iff_l1_robustness vecL2Seminorm A s ρ τ).mp hA
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨hz_feas, hz_min⟩ := isNoisyL1Minimizer_iff.mp hmin
  have hl1 : vecL1Norm xHash ≤ vecL1Norm x := hz_min x hx
  have hAv : vecL2Norm (A *ᵥ (xHash - x)) ≤ 2 * η := by
    have hdiff : A *ᵥ (xHash - x) = (A *ᵥ xHash - y) - (A *ᵥ x - y) := by
      rw [Matrix.mulVec_sub]
      abel
    rw [hdiff]
    linarith [vecL2Norm_sub_le (A *ᵥ xHash - y) (A *ᵥ x - y)]
  have hb := hbound x xHash
  rw [vecL2Seminorm_apply] at hb
  have hsymm : vecL1Norm (x - xHash) = vecL1Norm (xHash - x) := by
    rw [← neg_sub xHash x, vecL1Norm_neg]
  have hcoef1_pos : 0 < (1 + ρ) / (1 - ρ) := div_pos (by linarith) h1ρ
  have hcoef2_pos : 0 < 2 * τ / (1 - ρ) := div_pos (by linarith) h1ρ
  have h1 : ((1 + ρ) / (1 - ρ)) * (vecL1Norm xHash - vecL1Norm x + 2 * bestSparseApproxErr x s 1) ≤
      (2 * (1 + ρ) / (1 - ρ)) * bestSparseApproxErr x s 1 := by
    have hsub : vecL1Norm xHash - vecL1Norm x + 2 * bestSparseApproxErr x s 1 ≤
        2 * bestSparseApproxErr x s 1 := by linarith
    calc ((1 + ρ) / (1 - ρ)) * (vecL1Norm xHash - vecL1Norm x + 2 * bestSparseApproxErr x s 1)
        ≤ ((1 + ρ) / (1 - ρ)) * (2 * bestSparseApproxErr x s 1) :=
          mul_le_mul_of_nonneg_left hsub hcoef1_pos.le
      _ = (2 * (1 + ρ) / (1 - ρ)) * bestSparseApproxErr x s 1 := by ring
  have h2 : (2 * τ / (1 - ρ)) * vecL2Norm (A *ᵥ (xHash - x)) ≤ (4 * τ / (1 - ρ)) * η := by
    calc (2 * τ / (1 - ρ)) * vecL2Norm (A *ᵥ (xHash - x))
        ≤ (2 * τ / (1 - ρ)) * (2 * η) := mul_le_mul_of_nonneg_left hAv hcoef2_pos.le
      _ = (4 * τ / (1 - ρ)) * η := by ring
  linarith

/-- Linear equivalence between `lp (fun _ : Fin N ↦ 𝕜) 1` and `Fin N → 𝕜`. -/
noncomputable def lpOneLinearEquiv (N : ℕ) :
    lp (fun _ : Fin N ↦ 𝕜) 1 ≃ₗ[𝕜] (Fin N → 𝕜) where
  toFun d j := d j
  invFun v := ⟨v, Memℓp.all v⟩
  left_inv _ := lp.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bridge between `IsUniqueL1Minimizer` and `NormedSpace.IsUniqueL1Solution`. -/
theorem isUniqueL1Minimizer_iff_isUniqueL1Solution (A : Matrix (Fin m) (Fin N) 𝕜)
    (x : Fin N → 𝕜) :
    IsUniqueL1Minimizer A x ↔
      NormedSpace.IsUniqueL1Solution
        (A.mulVecLin.comp (lpOneLinearEquiv (𝕜 := 𝕜) N).toLinearMap)
        (A *ᵥ x) ((lpOneLinearEquiv (𝕜 := 𝕜) N).symm x) := by
  let e := lpOneLinearEquiv (𝕜 := 𝕜) N
  have hnorm : ∀ d : lp (fun _ : Fin N ↦ 𝕜) 1, ‖d‖ = vecL1Norm (e d) := fun d ↦ by
    rw [← (lp.hasSum_norm_one d).tsum_eq, tsum_fintype, vecL1Norm_def]
    rfl
  rw [isUniqueL1Minimizer_iff, NormedSpace.isUniqueL1Solution_iff]
  constructor
  · intro h
    refine ⟨by simp, fun d hd hdne ↦ ?_⟩
    rw [hnorm (e.symm x), hnorm d, e.apply_symm_apply]
    refine h (e d) (by simpa [e] using hd) ?_
    exact fun heq ↦ hdne (e.injective (by simpa [e] using heq))
  · rintro ⟨_, h⟩ z hAz hzx
    have hlt := h (e.symm z) (by simpa [e] using hAz)
      (fun heq ↦ hzx (by simpa [e] using congrArg e heq))
    rwa [hnorm (e.symm x), hnorm (e.symm z), e.apply_symm_apply, e.apply_symm_apply] at hlt

/-- Bridge between `HasNullSpaceProperty` and `NormedSpace.HasNullSpaceProperty`. -/
theorem hasNullSpaceProperty_iff_normedSpace (A : Matrix (Fin m) (Fin N) 𝕜) (s : ℕ) :
    HasNullSpaceProperty A s ↔
      NormedSpace.HasNullSpaceProperty
        (A.mulVecLin.comp (lpOneLinearEquiv (𝕜 := 𝕜) N).toLinearMap) s := by
  let e := lpOneLinearEquiv (𝕜 := 𝕜) N
  rw [NormedSpace.hasNullSpaceProperty_iff_finset]
  constructor
  · intro h M hM d hd hdne
    have hed : e d ≠ 0 := fun h0 ↦ hdne (e.injective (h0.trans (map_zero e).symm))
    have hlt := h M hM (e d) hd hed
    have h1 : (∑ i ∈ M, ‖d i‖) = vecL1Norm (restrictVec M (e d)) := by
      rw [sum_norm_restrictVec]
      rfl
    have h2 : ‖d‖ = vecL1Norm (e d) := by
      rw [← (lp.hasSum_norm_one d).tsum_eq, tsum_fintype, vecL1Norm_def]
      rfl
    rw [h1, h2, ← vecL1Norm_restrictVec_add_compl M (e d)]
    linarith
  · intro h S hS v hv0 hvne
    let d : lp (fun _ : Fin N ↦ 𝕜) 1 := e.symm v
    have hd : d ∈ LinearMap.ker (A.mulVecLin.comp e.toLinearMap) := by
      simp [d, e, hv0]
    have hdne : d ≠ 0 := fun h0 ↦ hvne (by simpa [d, e] using congrArg e h0)
    have hlt := h S hS d hd hdne
    have h1 : (∑ i ∈ S, ‖d i‖) = vecL1Norm (restrictVec S v) := by
      rw [sum_norm_restrictVec]
      rfl
    have h2 : ‖d‖ = vecL1Norm v := by
      rw [← (lp.hasSum_norm_one d).tsum_eq, tsum_fintype, vecL1Norm_def]
      rfl
    rw [h1, h2, ← vecL1Norm_restrictVec_add_compl S v] at hlt
    linarith

end NullSpaceProperties

end Papers.arxiv_2405_06200
