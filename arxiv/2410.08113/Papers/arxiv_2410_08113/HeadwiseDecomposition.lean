module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristian Kuznetsov, Eduard Tulchinskii,
   Laida Kushnareva, German Magai, Serguei Barannikov, Sergey Nikolenko, Irina Piontkovskaya,
   "Robust AI-Generated Text Detection by Restricted Embeddings", arXiv:2410.08113 (v1),
   https://arxiv.org/abs/2410.08113v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centering Projection and Head-Wise Linear Decomposition of Post-LayerNorm Transformers

This module formalizes the centering operator $\Pi = I - \frac{1}{d}\mathbf{1}$, the
post-LayerNorm operator
$\mathrm{LN}(\mathbf{x}) = (\mathbf{x} - \bar{\mathbf{x}}) / \|\mathbf{x} - \bar{\mathbf{x}}\|^2$,
and the head-wise linear decomposition of post-LayerNorm Transformer representations from
Section 3.1, Section 3.2, Section 5, and Appendix A.2 of Kuznetsov et al.,
*Robust AI-Generated Text Detection by Restricted Embeddings* (`arXiv:2410.08113v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_08113.centeringMatrix`: the $d \times d$ centering matrix
  $I - \frac{1}{d}\mathbf{1}$.
- `Papers.arxiv_2410_08113.centeringProj`: the centering continuous linear operator $\Pi$
  on $\mathbb{R}^d$.
- `Papers.arxiv_2410_08113.centeringProj_idempotent`: idempotence
  $\Pi(\Pi(\mathbf{x})) = \Pi(\mathbf{x})$.
- `Papers.arxiv_2410_08113.centeringProj_eq_starProjection`: $\Pi$ equals the orthogonal
  projection onto the zero-sum hyperplane $\{ \mathbf{y} \in \mathbb{R}^d \mid \sum_i y_i = 0 \}$.
- `Papers.arxiv_2410_08113.postLayerNormScale` and `Papers.arxiv_2410_08113.postLayerNorm`:
  the post-LayerNorm operator
  $\mathrm{LN}(\mathbf{x}) = (\mathbf{x} - \bar{\mathbf{x}}) / \|\mathbf{x} - \bar{\mathbf{x}}\|^2$
  and its inverse-squared-norm scale factor.
- `Papers.arxiv_2410_08113.postLnLayer`, `Papers.arxiv_2410_08113.stdPostLnLayer`,
  `Papers.arxiv_2410_08113.postLnLayer_headwise_decomposition`,
  `Papers.arxiv_2410_08113.stdPostLnLayer_headwise_decomposition`,
  `Papers.arxiv_2410_08113.postLnLayer_layerwise_mha_decomposition`,
  `Papers.arxiv_2410_08113.postLnLayer_headwise_decomposition_outer`, and
  `Papers.arxiv_2410_08113.stdPostLnLayer_headwise_decomposition_outer`: recursive post-LayerNorm
  Transformer hidden states and their exact $L$-layer head-wise linear decompositions (both for
  general scalar normalization factors and specialized to `postLayerNormScale`).
- `Papers.arxiv_2410_08113.headPruning_sub_eq` and
  `Papers.arxiv_2410_08113.postLnLayer_headPruning_sub_eq`: exact additive effect of zeroing a
  subset of attention heads under fixed normalization scales.
- `Papers.arxiv_2410_08113.eq_diagonal_of_isUpperTriangular_of_mem_orthogonalGroup`: every
  upper-triangular orthogonal matrix is diagonal with $\pm 1$ entries.
- `Papers.arxiv_2410_08113.exists_nontrivial_postLnLayer_decomposition`: non-degenerate 2-layer,
  2-head witness in $\mathbb{R}^2$ using the nonlinear `postLayerNormScale` operator.

## Source correspondence

- `arXiv:2410.08113v1`, Section 3.1 Equation `(1)`, Section 3.2
  (head pruning), Section 5 (triangular attention masks and orthogonal transforms), and Appendix A.2
  (`\label{sec:appendix-headwise-decomposition}`, Equations `(9)`–`(14)`: `\label{eq:post-ln}`
  for `(9)`–`(10)`, `\label{eq:LN}` for `(11)`, `\label{eq:LN_projection}` for `(12)`,
  `\label{eq:Pi}` for `(13)`, and `\label{eq:layer-post-ln}` for `(14)`).
-/

public section

namespace Papers.arxiv_2410_08113

open scoped InnerProductSpace Matrix BigOperators

section CenteringProjection

variable {d : ℕ}

/-- The $d \times d$ centering matrix $\Pi = \mathbf{I} - \frac{1}{d}\mathbf{1}$, where
$\mathbf{1}$ is the all-ones matrix. -/
noncomputable def centeringMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - ((d : ℝ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Unfolding lemma for `centeringMatrix`. -/
theorem centeringMatrix_def (d : ℕ) :
    centeringMatrix d = 1 - ((d : ℝ)⁻¹) • Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

/-- Entrywise evaluation of `centeringMatrix`. -/
@[simp, grind =]
theorem centeringMatrix_apply (d : ℕ) (i j : Fin d) :
    centeringMatrix d i j = (if i = j then 1 else 0) - (d : ℝ)⁻¹ := by
  simp [centeringMatrix, Matrix.one_apply]

/-- The centering matrix is symmetric. -/
theorem isSymm_centeringMatrix (d : ℕ) : (centeringMatrix d).IsSymm := by
  ext i j
  simp [eq_comm]

/-- The centering matrix is Hermitian over `ℝ`. -/
theorem isHermitian_centeringMatrix (d : ℕ) : (centeringMatrix d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_centeringMatrix d

/-- The centering continuous linear operator $\Pi : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def centeringProj (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (centeringMatrix d).toEuclideanLin.toContinuousLinearMap

/-- Unfolding lemma for `centeringProj`. -/
theorem centeringProj_def (d : ℕ) :
    centeringProj d = (centeringMatrix d).toEuclideanLin.toContinuousLinearMap := by rfl

/-- Coordinate formula $\Pi(\mathbf{x})_i = x_i - \frac{1}{d}\sum_{j=1}^d x_j$. -/
theorem centeringProj_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (centeringProj d x).ofLp i = x.ofLp i - ((d : ℝ)⁻¹) * ∑ j : Fin d, x.ofLp j := by
  simp only [centeringProj, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, centeringMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i (fun k ↦ x.ofLp k),
    Finset.mul_sum]
  simp

/-- The sum of the coordinates of $\Pi(\mathbf{x})$ vanishes for every `d ≥ 1`. -/
theorem sum_centeringProj [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, (centeringProj d x).ofLp i = 0 := by
  simp_rw [centeringProj_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp [hd]
  ring

/-- Idempotence of the centering matrix $\Pi^2 = \Pi$ for `d ≥ 1`. -/
theorem centeringMatrix_mul_self [NeZero d] :
    centeringMatrix d * centeringMatrix d = centeringMatrix d := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext i j
  simp only [Matrix.mul_apply, centeringMatrix_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have h2 : (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (d : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have h3 : (∑ k : Fin d, (d : ℝ)⁻¹ * (if k = j then (1 : ℝ) else 0)) = (d : ℝ)⁻¹ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have h4 : (∑ _k : Fin d, (d : ℝ)⁻¹ * (d : ℝ)⁻¹) = (d : ℝ) * ((d : ℝ)⁻¹ * (d : ℝ)⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2, h3, h4]
  field_simp [hd]
  ring

/-- Idempotence of the centering projection $\Pi(\Pi(\mathbf{x})) = \Pi(\mathbf{x})$ for `d ≥ 1`. -/
@[simp]
theorem centeringProj_idempotent [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    centeringProj d (centeringProj d x) = centeringProj d x := by
  ext i
  rw [centeringProj_apply, sum_centeringProj, mul_zero, sub_zero]

/-- The zero-sum hyperplane $\{ \mathbf{y} \in \mathbb{R}^d \mid \sum_{i=1}^d y_i = 0 \}$. -/
def zeroSumSubspace (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := { y | ∑ i : Fin d, y.ofLp i = 0 }
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply] at ha hb ⊢
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at ha ⊢
    rw [← Finset.mul_sum, ha, mul_zero]

/-- Membership characterization for `zeroSumSubspace`. -/
@[simp, grind =]
theorem mem_zeroSumSubspace_iff (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ zeroSumSubspace d ↔ ∑ i : Fin d, y.ofLp i = 0 := Iff.rfl

/-- The centering operator $\Pi$ equals the orthogonal projection `Submodule.starProjection`
onto `zeroSumSubspace d`. -/
theorem centeringProj_eq_starProjection [NeZero d] :
    centeringProj d = (zeroSumSubspace d).starProjection := by
  ext x : 1
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((mem_zeroSumSubspace_iff d _).mpr (sum_centeringProj x)) ?_).symm
  intro w hw
  rw [mem_zeroSumSubspace_iff] at hw
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.ofLp_sub, Pi.sub_apply]
  simp_rw [centeringProj_apply, sub_sub_cancel, mul_comm (w.ofLp _) _]
  rw [← Finset.mul_sum, hw, mul_zero]

/-- Inverse-squared-norm scalar factor $(\|\Pi(\mathbf{x})\|^2)^{-1}$ of post-LayerNorm. -/
noncomputable def postLayerNormScale (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖centeringProj d x‖ ^ 2)⁻¹

/-- Unfolding lemma for `postLayerNormScale`. -/
theorem postLayerNormScale_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    postLayerNormScale d x = (‖centeringProj d x‖ ^ 2)⁻¹ := by rfl

/-- Post-LayerNorm operator
$\mathrm{LN}(\mathbf{x}) = (\mathbf{x} - \bar{\mathbf{x}}) / \|\mathbf{x} - \bar{\mathbf{x}}\|^2 =
(\|\Pi(\mathbf{x})\|^2)^{-1} \Pi(\mathbf{x})$. -/
noncomputable def postLayerNorm (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  postLayerNormScale d x • centeringProj d x

/-- Unfolding lemma for `postLayerNorm`. -/
theorem postLayerNorm_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    postLayerNorm d x = postLayerNormScale d x • centeringProj d x := by rfl

/-- Coordinate evaluation
$\mathrm{LN}(\mathbf{x})_i = \frac{x_i - \frac{1}{d}\sum_j x_j}{\|\Pi(\mathbf{x})\|^2}$. -/
theorem postLayerNorm_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (postLayerNorm d x).ofLp i =
      (x.ofLp i - ((d : ℝ)⁻¹) * ∑ j : Fin d, x.ofLp j) / ‖centeringProj d x‖ ^ 2 := by
  rw [postLayerNorm_def, postLayerNormScale_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    centeringProj_apply, inv_mul_eq_div]

end CenteringProjection

section PostLayerNormDecomposition

variable {d H : ℕ}

/-- Single post-LayerNorm attention sublayer update
$\hat{\mathbf{z}}_l = c_{\mathrm{attn}}(\mathbf{u}_l) \cdot \Pi(\mathbf{u}_l)$, where
$\mathbf{u}_l = \mathbf{z}_l + \sum_{h=1}^H A^{l, h}(\mathbf{z}_l)$. -/
noncomputable def postLnAttnSublayer (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (lnScaleAttn : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let u := z + ∑ h : Fin H, attnHead h z
  lnScaleAttn u • centeringProj d u

/-- Unfolding lemma for `postLnAttnSublayer`. -/
theorem postLnAttnSublayer_def (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (lnScaleAttn : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    postLnAttnSublayer attnHead lnScaleAttn z =
      lnScaleAttn (z + ∑ h : Fin H, attnHead h z) •
        centeringProj d (z + ∑ h : Fin H, attnHead h z) := by rfl

/-- Standard post-LayerNorm attention sublayer
$\hat{\mathbf{z}}_l = \mathrm{LN}(\mathbf{z}_l + \sum_h A^{l, h}(\mathbf{z}_l))$. -/
noncomputable def stdPostLnAttnSublayer (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  postLnAttnSublayer attnHead (postLayerNormScale d) z

/-- Unfolding lemma for `stdPostLnAttnSublayer`. -/
theorem stdPostLnAttnSublayer_def (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    stdPostLnAttnSublayer attnHead z =
      postLnAttnSublayer attnHead (postLayerNormScale d) z := by rfl

/-- Identification of `stdPostLnAttnSublayer` with `postLayerNorm`. -/
theorem stdPostLnAttnSublayer_eq_postLayerNorm (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    stdPostLnAttnSublayer attnHead z =
      postLayerNorm d (z + ∑ h : Fin H, attnHead h z) := by rfl

/-- Single post-LayerNorm full Transformer layer update
$\mathbf{z}_{l+1} = c_{\mathrm{mlp}}(\mathbf{v}_l) \cdot \Pi(\mathbf{v}_l)$, where
$\mathbf{v}_l = \hat{\mathbf{z}}_l + \mathrm{MLP}_l(\hat{\mathbf{z}}_l)$. -/
noncomputable def postLnBlock (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let zHat := postLnAttnSublayer attnHead lnScaleAttn z
  let v := zHat + mlp zHat
  lnScaleMlp v • centeringProj d v

/-- Unfolding lemma for `postLnBlock`. -/
theorem postLnBlock_def (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    postLnBlock attnHead mlp lnScaleAttn lnScaleMlp z =
      let zHat := postLnAttnSublayer attnHead lnScaleAttn z
      lnScaleMlp (zHat + mlp zHat) • centeringProj d (zHat + mlp zHat) := by rfl

/-- Standard post-LayerNorm Transformer block
$\mathbf{z}_{l+1} = \mathrm{LN}(\hat{\mathbf{z}}_l + \mathrm{MLP}(\hat{\mathbf{z}}_l))$. -/
noncomputable def stdPostLnBlock (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  postLnBlock attnHead mlp (postLayerNormScale d) (postLayerNormScale d) z

/-- Unfolding lemma for `stdPostLnBlock`. -/
theorem stdPostLnBlock_def (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    stdPostLnBlock attnHead mlp z =
      postLnBlock attnHead mlp (postLayerNormScale d) (postLayerNormScale d) z := by rfl

/-- Identification of `stdPostLnBlock` with `postLayerNorm`. -/
theorem stdPostLnBlock_eq_postLayerNorm (attnHead : Fin H → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d)) :
    stdPostLnBlock attnHead mlp z =
      let zHat := stdPostLnAttnSublayer attnHead z
      postLayerNorm d (zHat + mlp zHat) := by rfl

/-- Single-block expansion of `postLnBlock` in terms of centered input, centered MLP output,
and centered attention-head outputs. -/
theorem postLnBlock_eq_sum [NeZero d]
    (attnHead : Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    let zHat := postLnAttnSublayer attnHead lnScaleAttn z
    let a := lnScaleAttn (z + ∑ h : Fin H, attnHead h z)
    let b := lnScaleMlp (zHat + mlp zHat)
    postLnBlock attnHead mlp lnScaleAttn lnScaleMlp z =
      (b * a) • centeringProj d z + b • centeringProj d (mlp zHat) +
        ∑ h : Fin H, (b * a) • centeringProj d (attnHead h z) := by
  dsimp only [postLnBlock, postLnAttnSublayer]
  set u := z + ∑ h : Fin H, attnHead h z
  set zHat := lnScaleAttn u • centeringProj d u
  set v := zHat + mlp zHat
  have hzHat_center : centeringProj d zHat = zHat := by
    simp [zHat, map_smul, centeringProj_idempotent]
  have hv : centeringProj d v = zHat + centeringProj d (mlp zHat) := by
    simp [v, map_add, hzHat_center]
  rw [hv, smul_add]
  have hu :
      centeringProj d u =
        centeringProj d z + ∑ h : Fin H, centeringProj d (attnHead h z) := by
    simp [u, map_add, map_sum]
  simp only [zHat, hu, smul_add, smul_smul, Finset.smul_sum]
  abel

/-- Hidden state $\mathbf{z}_l$ after `l` post-LayerNorm Transformer blocks (`0 ≤ l ≤ L`). -/
noncomputable def postLnLayer {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => z₀
  | l + 1 =>
    if hl : l < L then
      postLnBlock (attnHead ⟨l, hl⟩) (mlp ⟨l, hl⟩) (lnScaleAttn ⟨l, hl⟩) (lnScaleMlp ⟨l, hl⟩)
        (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l)
    else
      postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l

/-- Base-case evaluation of `postLnLayer` at `0`. -/
theorem postLnLayer_zero {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ 0 = z₀ := by rfl

/-- Step evaluation of `postLnLayer` at `l + 1`. -/
theorem postLnLayer_succ {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (l + 1) =
      if hl : l < L then
        postLnBlock (attnHead ⟨l, hl⟩) (mlp ⟨l, hl⟩) (lnScaleAttn ⟨l, hl⟩) (lnScaleMlp ⟨l, hl⟩)
          (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l)
      else
        postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l := by rfl

/-- Hidden state after `l` standard post-LayerNorm Transformer blocks using `postLayerNormScale`. -/
noncomputable def stdPostLnLayer {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : ℕ) : EuclideanSpace ℝ (Fin d) :=
  postLnLayer attnHead mlp (fun _ ↦ postLayerNormScale d) (fun _ ↦ postLayerNormScale d) z₀ l

/-- Unfolding lemma for `stdPostLnLayer`. -/
theorem stdPostLnLayer_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    stdPostLnLayer attnHead mlp z₀ l =
      postLnLayer attnHead mlp (fun _ ↦ postLayerNormScale d) (fun _ ↦ postLayerNormScale d)
        z₀ l := by rfl

/-- Pre-MLP post-LayerNorm intermediate state $\hat{\mathbf{z}}_l$ at layer `l : Fin L`. -/
noncomputable def postLnPreMlp {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) : EuclideanSpace ℝ (Fin d) :=
  postLnAttnSublayer (attnHead l) (lnScaleAttn l)
    (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1)

/-- Unfolding lemma for `postLnPreMlp`. -/
theorem postLnPreMlp_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l =
      postLnAttnSublayer (attnHead l) (lnScaleAttn l)
        (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1) := by rfl

/-- Step scalar multiplier
$s_l = c_{\mathrm{mlp}, l}(\mathbf{v}_l) \cdot c_{\mathrm{attn}, l}(\mathbf{u}_l)$
for block `l : Fin L`. -/
noncomputable def postLnStepScale {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) : ℝ :=
  let z := postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1
  let zHat := postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l
  lnScaleMlp l (zHat + mlp l zHat) * lnScaleAttn l (z + ∑ h : Fin H, attnHead l h z)

/-- Unfolding lemma for `postLnStepScale`. -/
theorem postLnStepScale_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l =
      let z := postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1
      let zHat := postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l
      lnScaleMlp l (zHat + mlp l zHat) * lnScaleAttn l (z + ∑ h : Fin H, attnHead l h z) := by rfl

/-- MLP scalar multiplier $m_l = c_{\mathrm{mlp}, l}(\mathbf{v}_l)$ for block `l : Fin L`. -/
noncomputable def postLnMlpScale {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) : ℝ :=
  let zHat := postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l
  lnScaleMlp l (zHat + mlp l zHat)

/-- Unfolding lemma for `postLnMlpScale`. -/
theorem postLnMlpScale_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    postLnMlpScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l =
      let zHat := postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l
      lnScaleMlp l (zHat + mlp l zHat) := by rfl

/-- Input-dependent residual coefficient $\alpha(\mathbf{z}_0)$ multiplying $\Pi(\mathbf{z}_0)$
in the $L$-layer head-wise decomposition. -/
noncomputable def headwiseAlpha {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ l : Fin L, postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l

/-- Unfolding lemma for `headwiseAlpha`. -/
theorem headwiseAlpha_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ =
      ∏ l : Fin L, postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l := by rfl

/-- Input-dependent coefficient $\beta_l(\mathbf{z}_0)$ multiplying
$\Pi(\mathrm{MLP}_l(\hat{\mathbf{z}}_l))$ in the $L$-layer head-wise decomposition. -/
noncomputable def headwiseBeta {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) : ℝ :=
  postLnMlpScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l *
    ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ l < j),
      postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ j

/-- Unfolding lemma for `headwiseBeta`. -/
theorem headwiseBeta_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l =
      postLnMlpScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ l < j),
          postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ j := by rfl

/-- Input-dependent coefficient $\gamma_l(\mathbf{z}_0)$ multiplying
$\Pi(A^{l, h}(\mathbf{z}_l))$ in the $L$-layer head-wise decomposition. -/
noncomputable def headwiseGamma {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) : ℝ :=
  postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l *
    ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ l < j),
      postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ j

/-- Unfolding lemma for `headwiseGamma`. -/
theorem headwiseGamma_def {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l =
      postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L ↦ l < j),
          postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ j := by rfl

/-- Every post-LayerNorm layer output $\mathbf{z}_{l+1}$ (`l < L`) is invariant under the
centering projection $\Pi$. -/
theorem centeringProj_postLnLayer_succ [NeZero d] {L : ℕ}
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (l : Fin L) :
    centeringProj d (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (l.1 + 1)) =
      postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (l.1 + 1) := by
  simp [postLnLayer, l.2, postLnBlock, map_smul, centeringProj_idempotent]

private theorem postLnLayer_headwise_decomposition_aux [NeZero d] :
    ∀ {L : ℕ} (_hL : 1 ≤ L)
      (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
      (z₀ : EuclideanSpace ℝ (Fin d)),
      postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ L =
        headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ • centeringProj d z₀ +
          ∑ l : Fin L,
            headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
              centeringProj d (mlp l (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l)) +
          ∑ l : Fin L, ∑ h : Fin H,
            headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
              centeringProj d
                (attnHead l h (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1))
  | 0, hL, _, _, _, _, _ => by omega
  | 1, _, attnHead, mlp, lnScaleAttn, lnScaleMlp, z₀ => by
    have hstep := postLnBlock_eq_sum (attnHead 0) (mlp 0) (lnScaleAttn 0) (lnScaleMlp 0) z₀
    have hlayer : postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ 1 =
        postLnBlock (attnHead 0) (mlp 0) (lnScaleAttn 0) (lnScaleMlp 0) z₀ := by
      simp [postLnLayer]
    rw [hlayer, hstep]
    simp [headwiseAlpha, headwiseBeta, headwiseGamma, postLnStepScale, postLnMlpScale,
      postLnPreMlp, postLnLayer, Fin.eq_zero]
  | k + 2, _, attnHead, mlp, lnScaleAttn, lnScaleMlp, z₀ => by
    let attnInit : Fin (k + 1) → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun l ↦ attnHead l.castSucc
    let mlpInit : Fin (k + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun l ↦ mlp l.castSucc
    let scaleAInit : Fin (k + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun l ↦ lnScaleAttn l.castSucc
    let scaleMInit : Fin (k + 1) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun l ↦ lnScaleMlp l.castSucc
    have hprefix (m : ℕ) (hm : m ≤ k + 1) :
        postLnLayer attnInit mlpInit scaleAInit scaleMInit z₀ m =
          postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ m := by
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hm' : m < k + 1 := Nat.lt_of_succ_le hm
        have hm'' : m < k + 2 := Nat.lt_succ_of_lt hm'
        simp [postLnLayer, hm', hm'', ihm (Nat.le_of_lt hm'), attnInit, mlpInit,
          scaleAInit, scaleMInit]
    have ih := postLnLayer_headwise_decomposition_aux (Nat.le_add_left 1 k)
      attnInit mlpInit scaleAInit scaleMInit z₀
    let last : Fin (k + 2) := Fin.last (k + 1)
    have hzk1 : postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1) =
        postLnLayer attnInit mlpInit scaleAInit scaleMInit z₀ (k + 1) :=
      (hprefix (k + 1) le_rfl).symm
    have hzk2 : postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 2) =
        postLnBlock (attnHead last) (mlp last) (lnScaleAttn last) (lnScaleMlp last)
          (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1)) := by
      have hlast_eq : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) = last := rfl
      simp [postLnLayer, hlast_eq]
    have hcenter_zk1 :
        centeringProj d (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1)) =
          postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1) :=
      centeringProj_postLnLayer_succ attnHead mlp lnScaleAttn lnScaleMlp z₀
        ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩
    have hstep := postLnBlock_eq_sum (attnHead last) (mlp last) (lnScaleAttn last) (lnScaleMlp last)
      (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1))
    set sLast := postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ last
    have hsLast_eq :
        lnScaleMlp last
          (postLnAttnSublayer (attnHead last) (lnScaleAttn last)
              (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1)) +
            mlp last
              (postLnAttnSublayer (attnHead last) (lnScaleAttn last)
                (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1)))) *
          lnScaleAttn last
            (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1) +
              ∑ h : Fin H,
                attnHead last h
                  (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1))) = sLast := by
      simp [sLast, postLnStepScale, postLnPreMlp, last]
    have hpreInit (l : Fin (k + 1)) :
        postLnPreMlp attnInit mlpInit scaleAInit scaleMInit z₀ l =
          postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc := by
      simp [postLnPreMlp, attnInit, scaleAInit, hprefix l.1 (Nat.le_of_lt l.2)]
    have hstepInit (l : Fin (k + 1)) :
        postLnStepScale attnInit mlpInit scaleAInit scaleMInit z₀ l =
          postLnStepScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc := by
      simp [postLnStepScale, hpreInit, hprefix l.1 (Nat.le_of_lt l.2), mlpInit, attnInit,
        scaleAInit, scaleMInit]
    have hmlpInit (l : Fin (k + 1)) :
        postLnMlpScale attnInit mlpInit scaleAInit scaleMInit z₀ l =
          postLnMlpScale attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc := by
      simp [postLnMlpScale, hpreInit, mlpInit, scaleMInit]
    have halpha :
        sLast * headwiseAlpha attnInit mlpInit scaleAInit scaleMInit z₀ =
          headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ := by
      rw [headwiseAlpha, headwiseAlpha, Fin.prod_univ_castSucc (n := k + 1), mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun l _ ↦ hstepInit l
    have hfilt_cast (l : Fin (k + 1)) :
        (Finset.univ.filter (fun j : Fin (k + 2) ↦ l.castSucc < j)) =
          insert last ((Finset.univ.filter (fun j : Fin (k + 1) ↦ l < j)).map
            Fin.castSuccEmb) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [last, Fin.castSucc_lt_last]
      · simp [last, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
    have hfilt_last : (Finset.univ.filter (fun j : Fin (k + 2) ↦ last < j)) = ∅ := by
      ext j
      simp [last, not_lt_of_ge (Fin.le_last j)]
    have hbeta_cast (l : Fin (k + 1)) :
        sLast * headwiseBeta attnInit mlpInit scaleAInit scaleMInit z₀ l =
          headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc := by
      rw [headwiseBeta, headwiseBeta, hfilt_cast,
        Finset.prod_insert (by simp [last, Fin.castSucc_ne_last]), Finset.prod_map]
      simp only [Fin.coe_castSuccEmb, hmlpInit, hstepInit]
      ring
    have hgamma_cast (l : Fin (k + 1)) :
        sLast * headwiseGamma attnInit mlpInit scaleAInit scaleMInit z₀ l =
          headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc := by
      rw [headwiseGamma, headwiseGamma, hfilt_cast,
        Finset.prod_insert (by simp [last, Fin.castSucc_ne_last]), Finset.prod_map]
      simp only [Fin.coe_castSuccEmb, hstepInit]
      ring
    have hbeta_last :
        lnScaleMlp last
          (postLnAttnSublayer (attnHead last) (lnScaleAttn last)
              (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1)) +
            mlp last
              (postLnAttnSublayer (attnHead last) (lnScaleAttn last)
                (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ (k + 1)))) =
          headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ last := by
      simp [headwiseBeta, postLnMlpScale, postLnPreMlp, hfilt_last, last]
    have hgamma_last :
        sLast = headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ last := by
      simp [headwiseGamma, sLast, hfilt_last]
    rw [hzk2, hstep, hcenter_zk1, hsLast_eq, hbeta_last, hzk1, ih]
    simp only [smul_add, smul_smul, Finset.smul_sum]
    rw [halpha, Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_castSucc (n := k + 1)]
    have hsum_mlp :
        ∑ l : Fin (k + 1),
          (sLast * headwiseBeta attnInit mlpInit scaleAInit scaleMInit z₀ l) •
            centeringProj d (mlpInit l (postLnPreMlp attnInit mlpInit scaleAInit scaleMInit z₀ l)) =
        ∑ l : Fin (k + 1),
          headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc •
            centeringProj d
              (mlp l.castSucc
                (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hbeta_cast, hpreInit]
    have hsum_attn :
        ∑ l : Fin (k + 1), ∑ h : Fin H,
          (sLast * headwiseGamma attnInit mlpInit scaleAInit scaleMInit z₀ l) •
            centeringProj d
              (attnInit l h (postLnLayer attnInit mlpInit scaleAInit scaleMInit z₀ l.1)) =
        ∑ l : Fin (k + 1), ∑ h : Fin H,
          headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc •
            centeringProj d
              (attnHead l.castSucc h
                (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.castSucc.1)) := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hgamma_cast, hprefix l.1 (Nat.le_of_lt l.2)]
      rfl
    rw [hsum_mlp, hsum_attn, hgamma_last, ← ih, ← hzk1]
    simp only [postLnPreMlp, last]
    abel

/-- **Head-wise linear decomposition of a post-LayerNorm Transformer**: for any `L ≥ 1` and
`d ≥ 1`, the layer-`L` output $\mathbf{z}_L$ decomposes as
$$\mathbf{z}_L = \alpha(\mathbf{z}_0)\,\Pi(\mathbf{z}_0) +
\sum_{l=0}^{L-1} \beta_l(\mathbf{z}_0)\,\Pi(\mathrm{MLP}_l(\hat{\mathbf{z}}_l)) +
\sum_{l=0}^{L-1} \sum_{h=0}^{H-1} \gamma_l(\mathbf{z}_0)\,\Pi(A^{l, h}(\mathbf{z}_l)).$$ -/
theorem postLnLayer_headwise_decomposition [NeZero d] {L : ℕ} (hL : 1 ≤ L)
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ L =
      headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ • centeringProj d z₀ +
        ∑ l : Fin L,
          headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
            centeringProj d (mlp l (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l)) +
        ∑ l : Fin L, ∑ h : Fin H,
          headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
            centeringProj d
              (attnHead l h (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1)) :=
  postLnLayer_headwise_decomposition_aux hL attnHead mlp lnScaleAttn lnScaleMlp z₀

/-- Head-wise linear decomposition specialized to the exact post-LayerNorm operator
`postLayerNormScale d`. -/
theorem stdPostLnLayer_headwise_decomposition [NeZero d] {L : ℕ} (hL : 1 ≤ L)
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    let scale : Fin L → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ postLayerNormScale d
    stdPostLnLayer attnHead mlp z₀ L =
      headwiseAlpha attnHead mlp scale scale z₀ • centeringProj d z₀ +
        ∑ l : Fin L,
          headwiseBeta attnHead mlp scale scale z₀ l •
            centeringProj d (mlp l (postLnPreMlp attnHead mlp scale scale z₀ l)) +
        ∑ l : Fin L, ∑ h : Fin H,
          headwiseGamma attnHead mlp scale scale z₀ l •
            centeringProj d (attnHead l h (stdPostLnLayer attnHead mlp z₀ l.1)) :=
  postLnLayer_headwise_decomposition hL attnHead mlp _ _ z₀

/-- Intermediate layer-wise multi-head attention decomposition grouping all heads in layer `l`
together into $\Pi(\mathrm{MHA}_l(\mathbf{z}_l))$. -/
theorem postLnLayer_layerwise_mha_decomposition [NeZero d] {L : ℕ} (hL : 1 ≤ L)
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ L =
      headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ • centeringProj d z₀ +
        ∑ l : Fin L,
          headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
            centeringProj d (mlp l (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l)) +
        ∑ l : Fin L,
          headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
            centeringProj d
              (∑ h : Fin H,
                attnHead l h (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1)) := by
  rw [postLnLayer_headwise_decomposition hL]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_sum, Finset.smul_sum]

/-- Outer-$\Pi$ form of the head-wise linear decomposition:
$$\mathbf{z}_L = \Pi\left[\alpha(\mathbf{z}_0)\,\mathbf{z}_0 +
\sum_{l=0}^{L-1} \beta_l(\mathbf{z}_0)\,\mathrm{MLP}_l(\hat{\mathbf{z}}_l) +
\sum_{l=0}^{L-1} \sum_{h=0}^{H-1} \gamma_l(\mathbf{z}_0)\,A^{l, h}(\mathbf{z}_l)\right].$$ -/
theorem postLnLayer_headwise_decomposition_outer [NeZero d] {L : ℕ} (hL : 1 ≤ L)
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ L =
      centeringProj d
        (headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ • z₀ +
          ∑ l : Fin L,
            headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
              mlp l (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l) +
          ∑ l : Fin L, ∑ h : Fin H,
            headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
              attnHead l h (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1)) := by
  rw [postLnLayer_headwise_decomposition hL, map_add, map_add, map_smul]
  simp only [map_sum, map_smul]

/-- Outer-$\Pi$ head-wise linear decomposition specialized to `postLayerNormScale d`. -/
theorem stdPostLnLayer_headwise_decomposition_outer [NeZero d] {L : ℕ} (hL : 1 ≤ L)
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    let scale : Fin L → EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ postLayerNormScale d
    stdPostLnLayer attnHead mlp z₀ L =
      centeringProj d
        (headwiseAlpha attnHead mlp scale scale z₀ • z₀ +
          ∑ l : Fin L,
            headwiseBeta attnHead mlp scale scale z₀ l •
              mlp l (postLnPreMlp attnHead mlp scale scale z₀ l) +
          ∑ l : Fin L, ∑ h : Fin H,
            headwiseGamma attnHead mlp scale scale z₀ l •
              attnHead l h (stdPostLnLayer attnHead mlp z₀ l.1)) :=
  postLnLayer_headwise_decomposition_outer hL attnHead mlp _ _ z₀

/-- Effect of head pruning under fixed normalization scales: replacing the outputs of a subset
`S : Finset (Fin L × Fin H)` of attention heads by `0` in the head-wise linear decomposition
subtracts the exact linear contribution of those heads. -/
theorem headPruning_sub_eq {L : ℕ}
    (alpha : ℝ) (beta gamma : Fin L → ℝ)
    (mlpOut : Fin L → EuclideanSpace ℝ (Fin d))
    (headOut : Fin L → Fin H → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin L × Fin H)) :
    let decomp (hOut : Fin L → Fin H → EuclideanSpace ℝ (Fin d)) :=
      alpha • centeringProj d z₀ +
        ∑ l : Fin L, beta l • centeringProj d (mlpOut l) +
        ∑ l : Fin L, ∑ h : Fin H, gamma l • centeringProj d (hOut l h)
    let prunedOut (l : Fin L) (h : Fin H) : EuclideanSpace ℝ (Fin d) :=
      if (l, h) ∈ S then 0 else headOut l h
    decomp headOut - decomp prunedOut =
      ∑ p ∈ S, gamma p.1 • centeringProj d (headOut p.1 p.2) := by
  dsimp only
  have hcancel :
      (alpha • centeringProj d z₀ + ∑ l : Fin L, beta l • centeringProj d (mlpOut l) +
        ∑ l : Fin L, ∑ h : Fin H, gamma l • centeringProj d (headOut l h)) -
      (alpha • centeringProj d z₀ + ∑ l : Fin L, beta l • centeringProj d (mlpOut l) +
        ∑ l : Fin L, ∑ h : Fin H,
          gamma l • centeringProj d (if (l, h) ∈ S then 0 else headOut l h)) =
      (∑ l : Fin L, ∑ h : Fin H, gamma l • centeringProj d (headOut l h)) -
      (∑ l : Fin L, ∑ h : Fin H,
        gamma l • centeringProj d (if (l, h) ∈ S then 0 else headOut l h)) := by
    abel
  rw [hcancel, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [← Fintype.sum_prod_type']
  have hterm (p : Fin L × Fin H) :
      gamma p.1 • centeringProj d (headOut p.1 p.2) -
        gamma p.1 • centeringProj d (if p ∈ S then 0 else headOut p.1 p.2) =
      if p ∈ S then gamma p.1 • centeringProj d (headOut p.1 p.2) else 0 := by
    split_ifs with hp <;> simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Direct head-pruning residual identity for `postLnLayer`: comparing `postLnLayer` against the
head-wise decomposition with heads in `S` zeroed (holding fixed the hidden states and
normalization scales `headwiseAlpha`, `headwiseBeta`, `headwiseGamma`) isolates the exact linear
contribution of `S`. -/
theorem postLnLayer_headPruning_sub_eq [NeZero d] {L : ℕ} (hL : 1 ≤ L)
    (attnHead : Fin L → Fin H → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (mlp : Fin L → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lnScaleAttn lnScaleMlp : Fin L → EuclideanSpace ℝ (Fin d) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin L × Fin H)) :
    let headOut (l : Fin L) (h : Fin H) :=
      attnHead l h (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1)
    let prunedDecomp :=
      headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀ • centeringProj d z₀ +
        ∑ l : Fin L,
          headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
            centeringProj d (mlp l (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l)) +
        ∑ l : Fin L, ∑ h : Fin H,
          headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ l •
            centeringProj d (if (l, h) ∈ S then 0 else headOut l h)
    postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ L - prunedDecomp =
      ∑ p ∈ S,
        headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀ p.1 •
          centeringProj d (headOut p.1 p.2) := by
  dsimp only
  rw [postLnLayer_headwise_decomposition hL]
  exact headPruning_sub_eq
    (headwiseAlpha attnHead mlp lnScaleAttn lnScaleMlp z₀)
    (headwiseBeta attnHead mlp lnScaleAttn lnScaleMlp z₀)
    (headwiseGamma attnHead mlp lnScaleAttn lnScaleMlp z₀)
    (fun l ↦ mlp l (postLnPreMlp attnHead mlp lnScaleAttn lnScaleMlp z₀ l))
    (fun l h ↦ attnHead l h (postLnLayer attnHead mlp lnScaleAttn lnScaleMlp z₀ l.1))
    z₀ S

/-- Upper-triangular orthogonal rigidity: any matrix over `ℝ` that is both upper triangular and in
the orthogonal group `Matrix.orthogonalGroup (Fin d) ℝ` is diagonal, with diagonal entries in
`{-1, 1}` (hence contains no nontrivial off-diagonal rotations). -/
theorem eq_diagonal_of_isUpperTriangular_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (htri : Q.IsUpperTriangular) (horth : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (∀ i j : Fin d, i ≠ j → Q i j = 0) ∧ (∀ i : Fin d, Q i i = 1 ∨ Q i i = -1) := by
  have hqtq : Qᵀ * Q = 1 := horth.1
  have hqqt : Q * Qᵀ = 1 := horth.2
  have hcol_diag : ∀ k : ℕ, ∀ i j : Fin d, i.1 < k → i ≠ j → Q i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i _ hi
      omega
    | succ k ih =>
      intro i j hik hij
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hi_lt | hi_eq
      · exact ih i j hi_lt hij
      · rcases lt_trichotomy j i with hji | rfl | hij'
        · exact htri hji
        · exact False.elim (hij rfl)
        · have hdiag_col : (Qᵀ * Q) i i = 1 := by
            simpa using congrFun (congrFun hqtq i) i
          have hcol_sum : (Qᵀ * Q) i i = Q i i ^ 2 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp [sq]
            · intro r _ hri
              rcases lt_trichotomy r i with hri_lt | rfl | hri_gt
              · have hzero : Q r i = 0 := ih r i (hi_eq ▸ hri_lt) hri
                simp [hzero]
              · exact False.elim (hri rfl)
              · have hzero : Q r i = 0 := htri hri_gt
                simp [hzero]
            · intro hi_mem
              exact False.elim (hi_mem (Finset.mem_univ i))
          have hdiag_sq : Q i i ^ 2 = 1 := hcol_sum.symm.trans hdiag_col
          have hrow_diag : (Q * Qᵀ) i i = 1 := by
            simpa using congrFun (congrFun hqqt i) i
          have hrow_sum :
              ∑ r : Fin d, Q i r ^ 2 = Q i i ^ 2 +
                ∑ r ∈ Finset.univ.erase i, Q i r ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ (fun r ↦ Q i r ^ 2) (Finset.mem_univ i)]
          have hmul_row : (Q * Qᵀ) i i = ∑ r : Fin d, Q i r ^ 2 := by
            simp [Matrix.mul_apply, sq]
          have hrest_zero : ∑ r ∈ Finset.univ.erase i, Q i r ^ 2 = 0 := by
            linarith [hrow_diag, hmul_row, hrow_sum, hdiag_sq]
          have hterm_zero : Q i j ^ 2 = 0 := by
            have hle := Finset.single_le_sum (f := fun r ↦ Q i r ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            linarith [sq_nonneg (Q i j)]
          exact sq_eq_zero_iff.mp hterm_zero
  have hoff : ∀ i j : Fin d, i ≠ j → Q i j = 0 :=
    fun i j hij ↦ hcol_diag d i j i.2 hij
  refine ⟨hoff, fun i ↦ ?_⟩
  have hdiag : (Qᵀ * Q) i i = 1 := by
    simpa using congrFun (congrFun hqtq i) i
  have hsq : Q i i ^ 2 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hdiag
    · simpa [sq] using hdiag
    · intro r _ hri
      simp [hoff r i hri]
    · intro hi_mem
      exact False.elim (hi_mem (Finset.mem_univ i))
  exact sq_eq_one_iff.mp hsq

/-- Non-degenerate 2-layer, 2-head concrete witness in `ℝ²` using the nonlinear
`postLayerNormScale 2` operator, verifying strictly positive sublayer normalization norms and
joint consistency of `stdPostLnLayer`, `stdPostLnLayer_headwise_decomposition`, and
`postLnLayer_headPruning_sub_eq`. -/
theorem exists_nontrivial_postLnLayer_decomposition :
    ∃ (attnHead : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (mlp : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (z₀ : EuclideanSpace ℝ (Fin 2)),
      let scale : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ postLayerNormScale 2
      stdPostLnLayer attnHead mlp z₀ 2 ≠ 0 ∧
      headwiseAlpha attnHead mlp scale scale z₀ ≠ 0 ∧
      (∀ l, headwiseGamma attnHead mlp scale scale z₀ l ≠ 0) ∧
      stdPostLnLayer attnHead mlp z₀ 2 =
        headwiseAlpha attnHead mlp scale scale z₀ • centeringProj 2 z₀ +
          ∑ l : Fin 2,
            headwiseBeta attnHead mlp scale scale z₀ l •
              centeringProj 2 (mlp l (postLnPreMlp attnHead mlp scale scale z₀ l)) +
          ∑ l : Fin 2, ∑ h : Fin 2,
            headwiseGamma attnHead mlp scale scale z₀ l •
              centeringProj 2 (attnHead l h (stdPostLnLayer attnHead mlp z₀ l.1)) := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let attnHead : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ h z ↦ if h = 0 then z else e
  let mlp : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e
  let scale : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ postLayerNormScale 2
  have hce : centeringProj 2 e = e := by
    ext i
    rw [centeringProj_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [e]
  have he_norm_sq : ‖e‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e]
    norm_num
  have hscale_smul (c : ℝ) (hc : c ≠ 0) :
      postLayerNormScale 2 (c • e) • (c • e) = (2 * c)⁻¹ • e := by
    rw [postLayerNormScale_def, map_smul, hce, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      he_norm_sq, smul_smul]
    congr 1
    field_simp [hc]
  have hstep (k : Fin 2) (c : ℝ) (hc1 : 2 * c + 1 ≠ 0) (hc2 : (2 * (2 * c + 1))⁻¹ + 1 ≠ 0) :
      stdPostLnBlock (attnHead k) (mlp k) (c • e) =
        (2 * ((2 * (2 * c + 1))⁻¹ + 1))⁻¹ • e := by
    have hu : c • e + ∑ h : Fin 2, attnHead k h (c • e) = (2 * c + 1) • e := by
      rw [Fin.sum_univ_two]
      simp only [attnHead, ↓reduceIte, one_ne_zero]
      module
    have hzHat : stdPostLnAttnSublayer (attnHead k) (c • e) = (2 * (2 * c + 1))⁻¹ • e := by
      rw [stdPostLnAttnSublayer_def, postLnAttnSublayer_def, hu, map_smul, hce]
      exact hscale_smul (2 * c + 1) hc1
    have hv :
        stdPostLnAttnSublayer (attnHead k) (c • e) +
          mlp k (stdPostLnAttnSublayer (attnHead k) (c • e)) =
          ((2 * (2 * c + 1))⁻¹ + 1) • e := by
      rw [hzHat]
      simp only [mlp]
      module
    rw [stdPostLnBlock_def, postLnBlock_def]
    change postLayerNormScale 2
        (stdPostLnAttnSublayer (attnHead k) (c • e) +
          mlp k (stdPostLnAttnSublayer (attnHead k) (c • e))) •
      centeringProj 2
        (stdPostLnAttnSublayer (attnHead k) (c • e) +
          mlp k (stdPostLnAttnSublayer (attnHead k) (c • e))) = _
    rw [hv, map_smul, hce]
    exact hscale_smul ((2 * (2 * c + 1))⁻¹ + 1) hc2
  have h1 : stdPostLnLayer attnHead mlp e 1 = (3 / 7 : ℝ) • e := by
    rw [stdPostLnLayer_def, postLnLayer_succ]
    split_ifs
    · rw [postLnLayer_zero]
      have h0 : stdPostLnBlock (attnHead 0) (mlp 0) ((1 : ℝ) • e) = (3 / 7 : ℝ) • e := by
        rw [hstep 0 1 (by norm_num) (by norm_num)]
        norm_num
      simpa [stdPostLnBlock_def] using h0
    · omega
  have h2 : stdPostLnLayer attnHead mlp e 2 = (13 / 33 : ℝ) • e := by
    rw [stdPostLnLayer_def, postLnLayer_succ]
    split_ifs
    · have h1' : stdPostLnBlock (attnHead 1) (mlp 1) (stdPostLnLayer attnHead mlp e 1) =
          (13 / 33 : ℝ) • e := by
        rw [h1, hstep 1 (3 / 7) (by norm_num) (by norm_num)]
        norm_num
      simpa [stdPostLnBlock_def, stdPostLnLayer_def] using h1'
    · omega
  have h2_ne : stdPostLnLayer attnHead mlp e 2 ≠ 0 := by
    intro h0
    rw [h2] at h0
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    simp [e] at h00
  have hscale_ne (c : ℝ) (hc : c ≠ 0) : postLayerNormScale 2 (c • e) ≠ 0 := by
    intro h0
    have hmul := hscale_smul c hc
    rw [h0, zero_smul] at hmul
    have h00 := congrFun (congrArg WithLp.ofLp hmul) 0
    have h00' : c = 0 := by simpa [e] using h00
    exact hc h00'
  have hzl0 : postLnLayer attnHead mlp scale scale e 0 = (1 : ℝ) • e := by
    simp [postLnLayer_zero]
  have hzl1 : postLnLayer attnHead mlp scale scale e 1 = (3 / 7 : ℝ) • e := by
    simpa [stdPostLnLayer_def, scale] using h1
  have hstep_ne (l : Fin 2) : postLnStepScale attnHead mlp scale scale e l ≠ 0 := by
    fin_cases l
    · change postLnStepScale attnHead mlp scale scale e 0 ≠ 0
      rw [postLnStepScale_def, postLnPreMlp_def, postLnAttnSublayer_def, Fin.val_zero, hzl0]
      have hu0 : (1 : ℝ) • e + ∑ h : Fin 2, attnHead 0 h ((1 : ℝ) • e) = (3 : ℝ) • e := by
        rw [Fin.sum_univ_two]
        simp only [attnHead, ↓reduceIte, one_ne_zero]
        module
      have hce3 : centeringProj 2 ((3 : ℝ) • e) = (3 : ℝ) • e := by rw [map_smul, hce]
      have hz0 : postLayerNormScale 2 ((3 : ℝ) • e) • ((3 : ℝ) • e) = (1 / 6 : ℝ) • e := by
        rw [hscale_smul 3 (by norm_num)]
        norm_num
      have hv0 : (1 / 6 : ℝ) • e + mlp 0 ((1 / 6 : ℝ) • e) = (7 / 6 : ℝ) • e := by
        simp only [mlp]
        module
      dsimp only [scale]
      simp only [hu0, hce3, hz0, hv0]
      exact mul_ne_zero (hscale_ne (7 / 6) (by norm_num)) (hscale_ne 3 (by norm_num))
    · change postLnStepScale attnHead mlp scale scale e 1 ≠ 0
      rw [postLnStepScale_def, postLnPreMlp_def, postLnAttnSublayer_def, Fin.val_one, hzl1]
      have hu1 :
          (3 / 7 : ℝ) • e + ∑ h : Fin 2, attnHead 1 h ((3 / 7 : ℝ) • e) = (13 / 7 : ℝ) • e := by
        rw [Fin.sum_univ_two]
        simp only [attnHead, ↓reduceIte, one_ne_zero]
        module
      have hce13 : centeringProj 2 ((13 / 7 : ℝ) • e) = (13 / 7 : ℝ) • e := by
        rw [map_smul, hce]
      have hz1 : postLayerNormScale 2 ((13 / 7 : ℝ) • e) • ((13 / 7 : ℝ) • e) =
          (7 / 26 : ℝ) • e := by
        rw [hscale_smul (13 / 7) (by norm_num)]
        norm_num
      have hv1 : (7 / 26 : ℝ) • e + mlp 1 ((7 / 26 : ℝ) • e) = (33 / 26 : ℝ) • e := by
        simp only [mlp]
        module
      dsimp only [scale]
      simp only [hu1, hce13, hz1, hv1]
      exact mul_ne_zero (hscale_ne (33 / 26) (by norm_num)) (hscale_ne (13 / 7) (by norm_num))
  refine ⟨attnHead, mlp, e, h2_ne, ?_, ?_,
    stdPostLnLayer_headwise_decomposition (by decide) attnHead mlp e⟩
  · rw [headwiseAlpha_def, Fin.prod_univ_two]
    exact mul_ne_zero (hstep_ne 0) (hstep_ne 1)
  · intro l
    fin_cases l <;> dsimp only
    · rw [headwiseGamma_def]
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ (⟨0, by decide⟩ : Fin 2) < j) = {1} := by
        ext j; fin_cases j <;> simp
      rw [hfilt, Finset.prod_singleton]
      exact mul_ne_zero (hstep_ne 0) (hstep_ne 1)
    · rw [headwiseGamma_def]
      have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ (⟨1, by decide⟩ : Fin 2) < j) = ∅ := by
        ext j; fin_cases j <;> simp
      rw [hfilt, Finset.prod_empty, mul_one]
      exact hstep_ne 1

end PostLayerNormDecomposition

end Papers.arxiv_2410_08113
