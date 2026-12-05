module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Gorbunov, Nikolay Yudin, Vera
   Soboleva, Aibek Alanov, Alexey Naumov, Maxim Rakhuba, "Group and Shuffle: Efficient
   Structured Orthogonal Parametrization", arXiv:2406.10019 (v1),
   https://arxiv.org/abs/2406.10019. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2406_10019.Defs
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# $\mathcal{GS}$ Orthogonal Convolutions and Skew Convolution Exponential

This module formalizes 2D multichannel zero-padded convolution, its doubly Toeplitz block-matrix
representation, transposed and skew-symmetric kernel parameterizations, the convolution
exponential $\star_e$, grouped convolutions, channel shuffles, and the $\mathcal{GS}$
orthogonal convolutional layer for `arXiv:2406.10019v1`.

## Main declarations

- `Papers.«arxiv-2406.10019».ConvTensor`, `Papers.«arxiv-2406.10019».tensorEquiv`,
  `Papers.«arxiv-2406.10019».vecTensor`, `Papers.«arxiv-2406.10019».unvecTensor`:
  row-major vectorization of `c × h × w` feature tensors.
- `Papers.«arxiv-2406.10019».conv2d`, `Papers.«arxiv-2406.10019».IsDoublyToeplitz`,
  `Papers.«arxiv-2406.10019».toeplitz2dBlock`, `Papers.«arxiv-2406.10019».convMatrix`:
  centered odd-kernel 2D multichannel convolution and its doubly Toeplitz block matrix.
- `Papers.«arxiv-2406.10019».convTranspose`, `Papers.«arxiv-2406.10019».skewConvKernel`:
  adjoint kernel reversal and skew-symmetric parameterization $L = M - \mathrm{ConvTranspose}(M)$.
- `Papers.«arxiv-2406.10019».convIter`, `Papers.«arxiv-2406.10019».convExp`:
  iterated convolution and the convolution exponential, equal to its Taylor series and having an
  orthogonal Jacobian of determinant `1` for skew-symmetric kernels.
- `Papers.«arxiv-2406.10019».grConv`, `Papers.«arxiv-2406.10019».chShuffle`,
  `Papers.«arxiv-2406.10019».gsConvLayer`, `Papers.«arxiv-2406.10019».grExpConv`,
  `Papers.«arxiv-2406.10019».gsExpConvLayer`:
  grouped convolutions, channel shuffles, $\mathcal{GS}$ membership of grouped-shuffle layers,
  and orthogonality / norm preservation of $\mathcal{GS}$ convolution exponentials (including the
  $1 \times 1$ second convolution specialization).

## Source correspondence

- Section 6.3 (`\label{sec:ortho_conv}`, `arxiv.tex:440-494`):
  - Equation (`eq:convmat`, `arxiv.tex:443-450`): `vecTensor_conv2d`, `extractBlock_convMatrix`,
    `isDoublyToeplitz_toeplitz2dBlock`.
  - Equation (`eq:gs_conv`, `arxiv.tex:457-462`): `gsConvLayer`, `gsConvLayer_mem_inGSClassDim`,
    `gsConvLayer_mem_inGSClass`.
  - Skew-symmetric kernel (`arxiv.tex:471-479`): `convTranspose`, `convMatrix_convTranspose`,
    `skewConvKernel`, `convMatrix_skewConvKernel_isSkewSymm`.
  - Convolution exponential (`arxiv.tex:480-488`): `convExp`, `convExp_eq_tsum`,
    `convExp_jacobian_mem_orthogonalGroup`, `convExp_norm_sq_eq`.
  - Grouped convolution exponential layer (`arxiv.tex:489-493`): `grExpConv`, `gsExpConvLayer`,
    `gsExpConvLayer_jacobian_mem_orthogonalGroup`, `gsExpConvLayer_oneByOne_norm_sq_eq`.
-/

public section

namespace Papers.arxiv_2406_10019

open scoped Matrix

/-! ### Tensor Vectorization in Row-Major Block Order -/

section TensorVectorization

/-- Real-valued feature tensor of shape `c × h × w` (channels, height, width). -/
abbrev ConvTensor (c h w : ℕ) : Type := Fin c → Fin h → Fin w → ℝ

/-- Equivalence `(Fin c × Fin h × Fin w) ≃ Fin (c * (h * w))` in row-major block order. -/
def tensorEquiv (c h w : ℕ) : (Fin c × Fin h × Fin w) ≃ Fin (c * (h * w)) :=
  (Equiv.prodComm (Fin c) (Fin h × Fin w)).trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin c))).trans (blockProdEquiv c (h * w)))

theorem tensorEquiv_def (c h w : ℕ) :
    tensorEquiv c h w =
      (Equiv.prodComm (Fin c) (Fin h × Fin w)).trans
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin c))).trans
          (blockProdEquiv c (h * w))) := by rfl

theorem tensorEquiv_apply (c h w : ℕ) (p : Fin c × Fin h × Fin w) :
    tensorEquiv c h w p = blockProdEquiv c (h * w) (finProdFinEquiv p.2, p.1) := by rfl

@[simp]
theorem tensorEquiv_apply_val (c h w : ℕ) (i : Fin c) (y : Fin h) (x : Fin w) :
    (tensorEquiv c h w (i, y, x)).1 = i.1 * (h * w) + (y.1 * w + x.1) := by
  simp [tensorEquiv_apply, finProdFinEquiv]
  ring

/-- Row-major vectorization `vec(X) : Fin (c * (h * w)) → ℝ` of a feature tensor `X`. -/
def vecTensor {c h w : ℕ} (X : ConvTensor c h w) : Fin (c * (h * w)) → ℝ :=
  fun idx ↦ let p := (tensorEquiv c h w).symm idx; X p.1 p.2.1 p.2.2

theorem vecTensor_def {c h w : ℕ} (X : ConvTensor c h w) :
    vecTensor X = fun idx ↦ let p := (tensorEquiv c h w).symm idx; X p.1 p.2.1 p.2.2 := by rfl

@[simp]
theorem vecTensor_apply {c h w : ℕ} (X : ConvTensor c h w) (i : Fin c) (y : Fin h) (x : Fin w) :
    vecTensor X (tensorEquiv c h w (i, y, x)) = X i y x := by simp [vecTensor]

theorem vecTensor_blockProdEquiv {c h w : ℕ} (X : ConvTensor c h w)
    (i : Fin c) (y : Fin h) (x : Fin w) :
    vecTensor X (blockProdEquiv c (h * w) (finProdFinEquiv (y, x), i)) = X i y x :=
  vecTensor_apply X i y x

/-- Inverse of `vecTensor`, reshaping `Fin (c * (h * w)) → ℝ` back to `ConvTensor c h w`. -/
def unvecTensor {c h w : ℕ} (v : Fin (c * (h * w)) → ℝ) : ConvTensor c h w :=
  fun i y x ↦ v (tensorEquiv c h w (i, y, x))

theorem unvecTensor_def {c h w : ℕ} (v : Fin (c * (h * w)) → ℝ) :
    unvecTensor v = fun i y x ↦ v (tensorEquiv c h w (i, y, x)) := by rfl

@[simp]
theorem unvecTensor_apply {c h w : ℕ} (v : Fin (c * (h * w)) → ℝ)
    (i : Fin c) (y : Fin h) (x : Fin w) :
    unvecTensor v i y x = v (tensorEquiv c h w (i, y, x)) := by rfl

@[simp]
theorem unvecTensor_vecTensor {c h w : ℕ} (X : ConvTensor c h w) :
    unvecTensor (vecTensor X) = X := by ext i y x; simp

@[simp]
theorem vecTensor_unvecTensor {c h w : ℕ} (v : Fin (c * (h * w)) → ℝ) :
    vecTensor (unvecTensor v) = v := by ext idx; simp [vecTensor, unvecTensor]

@[simp]
theorem vecTensor_sub {c h w : ℕ} (X Y : ConvTensor c h w) :
    vecTensor (X - Y) = vecTensor X - vecTensor Y := by rfl

private lemma vecTensor_injective {c h w : ℕ} :
    Function.Injective (vecTensor (c := c) (h := h) (w := w)) := by
  intro A B hAB; rw [← unvecTensor_vecTensor A, ← unvecTensor_vecTensor B, hAB]

/-- Casts the channel dimension of a `ConvTensor` along `c₁ = c₂`. -/
def castTensor {c₁ c₂ h w : ℕ} (hc : c₁ = c₂) (X : ConvTensor c₁ h w) : ConvTensor c₂ h w :=
  fun i y x ↦ X (Fin.cast hc.symm i) y x

theorem castTensor_def {c₁ c₂ h w : ℕ} (hc : c₁ = c₂) (X : ConvTensor c₁ h w) :
    castTensor hc X = fun i y x ↦ X (Fin.cast hc.symm i) y x := by rfl

@[simp]
theorem castTensor_apply {c₁ c₂ h w : ℕ} (hc : c₁ = c₂) (X : ConvTensor c₁ h w)
    (i : Fin c₂) (y : Fin h) (x : Fin w) :
    castTensor hc X i y x = X (Fin.cast hc.symm i) y x := by rfl

private lemma vecTensor_castTensor {c₁ c₂ h w : ℕ} (hc : c₁ = c₂) (X : ConvTensor c₁ h w) :
    vecTensor (castTensor hc X) =
      fun idx ↦ vecTensor X ((finCongr (congrArg (· * (h * w)) hc)).symm idx) := by
  subst hc; rfl

/-- The dot product of `vecTensor X` with itself equals the sum of squared entries of `X`. -/
theorem dotProduct_vecTensor_self {c h w : ℕ} (X : ConvTensor c h w) :
    vecTensor X ⬝ᵥ vecTensor X =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [dotProduct, ← (tensorEquiv c h w).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [vecTensor_apply, sq]

private lemma mulVec_dotProduct_self_of_mem_orthogonalGroup {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU, Matrix.one_mulVec]

/-- Any orthogonal matrix acting on `vecTensor X` preserves the tensor squared $\ell_2$ norm. -/
theorem norm_sq_unvecTensor_mulVec_of_mem_orthogonalGroup {c h w : ℕ}
    {U : Matrix (Fin (c * (h * w))) (Fin (c * (h * w))) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin (c * (h * w))) ℝ) (X : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (unvecTensor (U *ᵥ vecTensor X) i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [← dotProduct_vecTensor_self, vecTensor_unvecTensor,
    mulVec_dotProduct_self_of_mem_orthogonalGroup hU, dotProduct_vecTensor_self]

end TensorVectorization

/-! ### 2D Multichannel Convolution and Doubly Toeplitz Matrix Representation -/

section Conv2D

/-- Real convolution kernel of shape `cOut × cIn × r × s`. -/
abbrev ConvKernel (cOut cIn r s : ℕ) : Type := Fin cOut → Fin cIn → Fin r → Fin s → ℝ

/-- Zero-padded 2D multichannel convolution `K ⋆ X` for an odd kernel `(2*p+1) × (2*q+1)`. -/
def conv2d {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor cIn h w) :
    ConvTensor cOut h w :=
  fun i y x ↦ ∑ j : Fin cIn, ∑ a : Fin (2 * p + 1), ∑ b : Fin (2 * q + 1),
    if hbd : (0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h) ∧
        (0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w) then
      K i j a b * X j ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
        ⟨((x.1 : ℤ) + b.1 - q).toNat, by omega⟩
    else 0

theorem conv2d_def {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor cIn h w) :
    conv2d K X = fun i y x ↦ ∑ j : Fin cIn, ∑ a : Fin (2 * p + 1), ∑ b : Fin (2 * q + 1),
      if hbd : (0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h) ∧
          (0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w) then
        K i j a b * X j ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
          ⟨((x.1 : ℤ) + b.1 - q).toNat, by omega⟩
      else 0 := by rfl

@[simp]
theorem conv2d_apply {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor cIn h w)
    (i : Fin cOut) (y : Fin h) (x : Fin w) :
    conv2d K X i y x = ∑ j : Fin cIn, ∑ a : Fin (2 * p + 1), ∑ b : Fin (2 * q + 1),
      if hbd : (0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h) ∧
          (0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w) then
        K i j a b * X j ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
          ⟨((x.1 : ℤ) + b.1 - q).toNat, by omega⟩
      else 0 := by rfl

/-- Specialization of `conv2d` to a $1 \times 1$ spatial kernel (`p = 0, q = 0`). -/
theorem conv2d_oneByOne_eq {cOut cIn h w : ℕ}
    (K : ConvKernel cOut cIn (2 * 0 + 1) (2 * 0 + 1)) (X : ConvTensor cIn h w)
    (i : Fin cOut) (y : Fin h) (x : Fin w) :
    conv2d K X i y x = ∑ j : Fin cIn, K i j 0 0 * X j y x := by
  rw [conv2d_apply]; refine Finset.sum_congr rfl fun j _ ↦ by simp

/-- A `(h * w) × (h * w)` matrix in row-major order is doubly Toeplitz if entry
`((y, x), (y', x'))` depends only on the signed displacements `(y' - y, x' - x)`. -/
def IsDoublyToeplitz {h w : ℕ} (A : Matrix (Fin (h * w)) (Fin (h * w)) ℝ) : Prop :=
  ∀ (y₁ y₂ y₁' y₂' : Fin h) (x₁ x₂ x₁' x₂' : Fin w),
    (y₁'.1 : ℤ) - y₁.1 = (y₂'.1 : ℤ) - y₂.1 →
    (x₁'.1 : ℤ) - x₁.1 = (x₂'.1 : ℤ) - x₂.1 →
    A (finProdFinEquiv (y₁, x₁)) (finProdFinEquiv (y₁', x₁')) =
      A (finProdFinEquiv (y₂, x₂)) (finProdFinEquiv (y₂', x₂'))

theorem isDoublyToeplitz_def {h w : ℕ} (A : Matrix (Fin (h * w)) (Fin (h * w)) ℝ) :
    IsDoublyToeplitz A =
      ∀ (y₁ y₂ y₁' y₂' : Fin h) (x₁ x₂ x₁' x₂' : Fin w),
        (y₁'.1 : ℤ) - y₁.1 = (y₂'.1 : ℤ) - y₂.1 →
        (x₁'.1 : ℤ) - x₁.1 = (x₂'.1 : ℤ) - x₂.1 →
        A (finProdFinEquiv (y₁, x₁)) (finProdFinEquiv (y₁', x₁')) =
          A (finProdFinEquiv (y₂, x₂)) (finProdFinEquiv (y₂', x₂')) := by rfl

/-- Doubly Toeplitz `(h * w) × (h * w)` matrix for a single-channel-pair filter `B`. -/
def toeplitz2dBlock {p q h w : ℕ} (B : Fin (2 * p + 1) → Fin (2 * q + 1) → ℝ) :
    Matrix (Fin (h * w)) (Fin (h * w)) ℝ :=
  Matrix.of fun r c ↦
    let dy : ℤ := ((finProdFinEquiv.symm c).1.1 : ℤ) - (finProdFinEquiv.symm r).1.1
    let dx : ℤ := ((finProdFinEquiv.symm c).2.1 : ℤ) - (finProdFinEquiv.symm r).2.1
    if h : (-(p : ℤ) ≤ dy ∧ dy ≤ p) ∧ (-(q : ℤ) ≤ dx ∧ dx ≤ q) then
      B ⟨(dy + p).toNat, by omega⟩ ⟨(dx + q).toNat, by omega⟩
    else 0

theorem toeplitz2dBlock_def {p q h w : ℕ} (B : Fin (2 * p + 1) → Fin (2 * q + 1) → ℝ) :
    toeplitz2dBlock (h := h) (w := w) B =
      Matrix.of fun r c ↦
        let dy : ℤ := ((finProdFinEquiv.symm c).1.1 : ℤ) - (finProdFinEquiv.symm r).1.1
        let dx : ℤ := ((finProdFinEquiv.symm c).2.1 : ℤ) - (finProdFinEquiv.symm r).2.1
        if h : (-(p : ℤ) ≤ dy ∧ dy ≤ p) ∧ (-(q : ℤ) ≤ dx ∧ dx ≤ q) then
          B ⟨(dy + p).toNat, by omega⟩ ⟨(dx + q).toNat, by omega⟩
        else 0 := by rfl

@[simp]
theorem toeplitz2dBlock_apply {p q h w : ℕ} (B : Fin (2 * p + 1) → Fin (2 * q + 1) → ℝ)
    (y y' : Fin h) (x x' : Fin w) :
    toeplitz2dBlock B (finProdFinEquiv (y, x)) (finProdFinEquiv (y', x')) =
      if h : (-(p : ℤ) ≤ (y'.1 : ℤ) - y.1 ∧ (y'.1 : ℤ) - y.1 ≤ p) ∧
          (-(q : ℤ) ≤ (x'.1 : ℤ) - x.1 ∧ (x'.1 : ℤ) - x.1 ≤ q) then
        B ⟨((y'.1 : ℤ) - y.1 + p).toNat, by omega⟩ ⟨((x'.1 : ℤ) - x.1 + q).toNat, by omega⟩
      else 0 := by
  simp only [toeplitz2dBlock_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Every `toeplitz2dBlock B` satisfies `IsDoublyToeplitz`. -/
theorem isDoublyToeplitz_toeplitz2dBlock {p q h w : ℕ}
    (B : Fin (2 * p + 1) → Fin (2 * q + 1) → ℝ) :
    IsDoublyToeplitz (toeplitz2dBlock (h := h) (w := w) B) := by
  intro y₁ y₂ y₁' y₂' x₁ x₂ x₁' x₂' hy hx
  simp only [toeplitz2dBlock_apply, hy, hx]

/-- Block matrix of `conv2d K` in row-major tensor coordinates
(`extractBlock` = `toeplitz2dBlock`). -/
def convMatrix {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) :
    Matrix (Fin (cOut * (h * w))) (Fin (cIn * (h * w))) ℝ :=
  Matrix.of fun r c ↦
    let pr := (blockProdEquiv cOut (h * w)).symm r
    let pc := (blockProdEquiv cIn (h * w)).symm c
    toeplitz2dBlock (K pr.2 pc.2) pr.1 pc.1

theorem convMatrix_def {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) :
    convMatrix (h := h) (w := w) K =
      Matrix.of fun r c ↦
        let pr := (blockProdEquiv cOut (h * w)).symm r
        let pc := (blockProdEquiv cIn (h * w)).symm c
        toeplitz2dBlock (K pr.2 pc.2) pr.1 pc.1 := by rfl

@[simp]
theorem convMatrix_apply {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1))
    (r : Fin (cOut * (h * w))) (c : Fin (cIn * (h * w))) :
    convMatrix K r c =
      toeplitz2dBlock (K ((blockProdEquiv cOut (h * w)).symm r).2
        ((blockProdEquiv cIn (h * w)).symm c).2)
        ((blockProdEquiv cOut (h * w)).symm r).1
        ((blockProdEquiv cIn (h * w)).symm c).1 := by rfl

@[simp]
theorem extractBlock_convMatrix {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) (i : Fin cOut) (j : Fin cIn) :
    extractBlock (convMatrix (h := h) (w := w) K) i j = toeplitz2dBlock (K i j) := by
  ext r c; simp [extractBlock_apply]

private lemma sum_shift_swap {p h : ℕ} (y : Fin h) (g : Fin (2 * p + 1) → Fin h → ℝ) :
    (∑ a : Fin (2 * p + 1),
      if hy : 0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h then
        g a ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
      else 0) =
    ∑ y' : Fin h,
      if hd : -(p : ℤ) ≤ (y'.1 : ℤ) - y.1 ∧ (y'.1 : ℤ) - y.1 ≤ p then
        g ⟨((y'.1 : ℤ) - y.1 + p).toNat, by omega⟩ y'
      else 0 := by
  have hlhs : (∑ a : Fin (2 * p + 1),
      if hy : 0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h then
        g a ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
      else 0) = ∑ a : Fin (2 * p + 1), ∑ y' : Fin h,
        if (y'.1 : ℤ) = (y.1 : ℤ) + a.1 - p then g a y' else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with hy
    · let y₀ : Fin h := ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
      rw [Finset.sum_eq_single y₀]
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by dsimp [y₀]; omega) hne]
      · intro y' _ hne
        rw [ite_eq_right_iff.mpr fun hq ↦ absurd (Fin.ext (by dsimp [y₀]; omega)) hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · symm; refine Finset.sum_eq_zero fun y' _ ↦ ite_eq_right_iff.mpr fun hq ↦ by omega
  have hrhs : (∑ y' : Fin h,
      if hd : -(p : ℤ) ≤ (y'.1 : ℤ) - y.1 ∧ (y'.1 : ℤ) - y.1 ≤ p then
        g ⟨((y'.1 : ℤ) - y.1 + p).toNat, by omega⟩ y'
      else 0) = ∑ y' : Fin h, ∑ a : Fin (2 * p + 1),
        if (y'.1 : ℤ) = (y.1 : ℤ) + a.1 - p then g a y' else 0 := by
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    split_ifs with hd
    · let a₀ : Fin (2 * p + 1) := ⟨((y'.1 : ℤ) - y.1 + p).toNat, by omega⟩
      rw [Finset.sum_eq_single a₀]
      · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by dsimp [a₀]; omega) hne]
      · intro a _ hne
        rw [ite_eq_right_iff.mpr fun hq ↦ absurd (Fin.ext (by dsimp [a₀]; omega)) hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · symm; refine Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun hq ↦ by omega
  rw [hlhs, hrhs, Finset.sum_comm]

/-- Matrix representation of 2D convolution (`eq:convmat`):
$\mathrm{vec}(K \star X) = \mathrm{convMatrix}(K)\,\mathrm{vec}(X)$. -/
theorem vecTensor_conv2d {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor cIn h w) :
    vecTensor (conv2d K X) = convMatrix K *ᵥ vecTensor X := by
  ext idx
  rcases (tensorEquiv cOut h w).surjective idx with ⟨⟨i, y, x⟩, rfl⟩
  rw [vecTensor_apply, conv2d_apply, Matrix.mulVec, dotProduct,
    ← (tensorEquiv cIn h w).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hrhs : (∑ y' : Fin h, ∑ x' : Fin w,
      convMatrix K (tensorEquiv cOut h w (i, y, x)) (tensorEquiv cIn h w (j, y', x')) *
        vecTensor X (tensorEquiv cIn h w (j, y', x'))) =
      ∑ y' : Fin h, ∑ x' : Fin w,
        if hdy : -(p : ℤ) ≤ (y'.1 : ℤ) - y.1 ∧ (y'.1 : ℤ) - y.1 ≤ p then
          if hdx : -(q : ℤ) ≤ (x'.1 : ℤ) - x.1 ∧ (x'.1 : ℤ) - x.1 ≤ q then
            K i j ⟨((y'.1 : ℤ) - y.1 + p).toNat, by omega⟩
              ⟨((x'.1 : ℤ) - x.1 + q).toNat, by omega⟩ * X j y' x'
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [tensorEquiv_apply, tensorEquiv_apply, convMatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, toeplitz2dBlock_apply, vecTensor_blockProdEquiv]
    by_cases hdy : -(p : ℤ) ≤ (y'.1 : ℤ) - y.1 ∧ (y'.1 : ℤ) - y.1 ≤ p
    · by_cases hdx : -(q : ℤ) ≤ (x'.1 : ℤ) - x.1 ∧ (x'.1 : ℤ) - x.1 ≤ q
      · rw [dite_eq_left_of_eq_true (eq_true ⟨hdy, hdx⟩), dite_eq_left_of_eq_true (eq_true hdy),
          dite_eq_left_of_eq_true (eq_true hdx)]
      · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hdx h.2),
          dite_eq_left_of_eq_true (eq_true hdy), dite_eq_right_of_eq_false (eq_false hdx),
          zero_mul]
    · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hdy h.1),
        dite_eq_right_of_eq_false (eq_false hdy), zero_mul]
  rw [hrhs]
  have hrow : ∀ a : Fin (2 * p + 1), (∑ b : Fin (2 * q + 1),
      if hbd : (0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h) ∧
          (0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w) then
        K i j a b * X j ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
          ⟨((x.1 : ℤ) + b.1 - q).toNat, by omega⟩
      else 0) = if hy : 0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h then
        ∑ b : Fin (2 * q + 1), if hx : 0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w then
          K i j a b * X j ⟨((y.1 : ℤ) + a.1 - p).toNat, by omega⟩
            ⟨((x.1 : ℤ) + b.1 - q).toNat, by omega⟩
        else 0 else 0 := by
    intro a; by_cases hy : 0 ≤ (y.1 : ℤ) + a.1 - p ∧ (y.1 : ℤ) + a.1 - p < h
    · rw [dite_eq_left_of_eq_true (eq_true hy)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hx : 0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w
      · rw [dite_eq_left_of_eq_true (eq_true ⟨hy, hx⟩), dite_eq_left_of_eq_true (eq_true hx)]
      · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hx h.2),
          dite_eq_right_of_eq_false (eq_false hx)]
    · rw [dite_eq_right_of_eq_false (eq_false hy)]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hy h.1)]
  simp_rw [hrow]
  rw [sum_shift_swap y fun a y' ↦ ∑ b : Fin (2 * q + 1),
    if hx : 0 ≤ (x.1 : ℤ) + b.1 - q ∧ (x.1 : ℤ) + b.1 - q < w then
      K i j a b * X j y' ⟨((x.1 : ℤ) + b.1 - q).toNat, by omega⟩ else 0]
  refine Finset.sum_congr rfl fun y' _ ↦ ?_
  split_ifs with hdy
  · exact sum_shift_swap x fun b x' ↦ K i j ⟨((y'.1 : ℤ) - y.1 + p).toNat, by omega⟩ b * X j y' x'
  · symm; exact Finset.sum_eq_zero fun _ _ ↦ rfl

theorem conv2d_eq_unvecTensor_mulVec {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor cIn h w) :
    conv2d K X = unvecTensor (convMatrix K *ᵥ vecTensor X) := by
  rw [← vecTensor_conv2d, unvecTensor_vecTensor]

/-- Equivalence form of `eq:convmat`: $Y = K \star X \iff \mathrm{vec}(Y) = \mathrm{convMatrix}(K)
\mathrm{vec}(X)$. -/
theorem conv2d_iff_vecTensor {cOut cIn p q h w : ℕ}
    (K : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1))
    (X : ConvTensor cIn h w) (Y : ConvTensor cOut h w) :
    Y = conv2d K X ↔ vecTensor Y = convMatrix K *ᵥ vecTensor X := by
  constructor
  · rintro rfl; exact vecTensor_conv2d K X
  · intro hvec; apply vecTensor_injective; rw [hvec, vecTensor_conv2d]

@[simp]
theorem convMatrix_sub {cOut cIn p q h w : ℕ}
    (K₁ K₂ : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) :
    convMatrix (h := h) (w := w) (K₁ - K₂) = convMatrix K₁ - convMatrix K₂ := by
  ext r c
  simp only [convMatrix_apply, Matrix.sub_apply, toeplitz2dBlock_def, Matrix.of_apply]
  split_ifs <;> simp

end Conv2D

/-! ### Transposed Convolution Kernel and Skew-Symmetric Parameterization -/

section ConvTransposeAndSkew

/-- Adjoint kernel reversal $\mathrm{ConvTranspose}(M)_{j, i, k, l} = M_{i, j, r-k-1, s-l-1}$. -/
def convTranspose {cOut cIn r s : ℕ} (M : ConvKernel cOut cIn r s) : ConvKernel cIn cOut r s :=
  fun j i a b ↦ M i j (Fin.rev a) (Fin.rev b)

theorem convTranspose_def {cOut cIn r s : ℕ} (M : ConvKernel cOut cIn r s) :
    convTranspose M = fun j i a b ↦ M i j (Fin.rev a) (Fin.rev b) := by rfl

@[simp]
theorem convTranspose_apply {cOut cIn r s : ℕ} (M : ConvKernel cOut cIn r s)
    (j : Fin cIn) (i : Fin cOut) (a : Fin r) (b : Fin s) :
    convTranspose M j i a b = M i j (Fin.rev a) (Fin.rev b) := by rfl

theorem convTranspose_apply_val {cOut cIn r s : ℕ} (M : ConvKernel cOut cIn r s)
    (j : Fin cIn) (i : Fin cOut) (a : Fin r) (b : Fin s) :
    convTranspose M j i a b =
      M i j ⟨r - 1 - a.1, by omega⟩ ⟨s - 1 - b.1, by omega⟩ := by
  rw [convTranspose_apply]
  congr 1 <;> ext <;> simp [Fin.val_rev] <;> omega

private lemma toeplitz2dBlock_rev {p q h w : ℕ}
    (B : Fin (2 * p + 1) → Fin (2 * q + 1) → ℝ) :
    toeplitz2dBlock (h := h) (w := w) (fun a b ↦ B (Fin.rev a) (Fin.rev b)) =
      (toeplitz2dBlock (h := h) (w := w) B)ᵀ := by
  ext r c
  rcases finProdFinEquiv.surjective r with ⟨⟨y, x⟩, rfl⟩
  rcases finProdFinEquiv.surjective c with ⟨⟨y', x'⟩, rfl⟩
  rw [Matrix.transpose_apply, toeplitz2dBlock_apply, toeplitz2dBlock_apply]
  split_ifs with h₁ h₂ h₂
  · congr 1 <;> ext <;> simp [Fin.val_rev] <;> omega
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- `convMatrix` intertwines `convTranspose` with matrix transposition. -/
theorem convMatrix_convTranspose {cOut cIn p q h w : ℕ}
    (M : ConvKernel cOut cIn (2 * p + 1) (2 * q + 1)) :
    convMatrix (h := h) (w := w) (convTranspose M) =
      (convMatrix (h := h) (w := w) M)ᵀ := by
  rw [extractBlock_ext_iff]; intro j i
  rw [extractBlock_convMatrix, extractBlock_transpose, extractBlock_convMatrix]
  exact toeplitz2dBlock_rev (M i j)

/-- Skew-symmetric kernel $L = M - \mathrm{ConvTranspose}(M)$ (`arxiv.tex:473`). -/
def skewConvKernel {c r s : ℕ} (M : ConvKernel c c r s) : ConvKernel c c r s :=
  fun i j a b ↦ M i j a b - convTranspose M i j a b

theorem skewConvKernel_def {c r s : ℕ} (M : ConvKernel c c r s) :
    skewConvKernel M = fun i j a b ↦ M i j a b - convTranspose M i j a b := by rfl

@[simp]
theorem skewConvKernel_apply {c r s : ℕ} (M : ConvKernel c c r s)
    (i j : Fin c) (a : Fin r) (b : Fin s) :
    skewConvKernel M i j a b = M i j a b - convTranspose M i j a b := by rfl

theorem convMatrix_skewConvKernel {c p q h w : ℕ}
    (M : ConvKernel c c (2 * p + 1) (2 * q + 1)) :
    convMatrix (h := h) (w := w) (skewConvKernel M) = convMatrix M - (convMatrix M)ᵀ := by
  rw [show skewConvKernel M = M - convTranspose M from rfl, convMatrix_sub,
    convMatrix_convTranspose]

/-- The matrix representation of `skewConvKernel M` is skew-symmetric (`Ωᵀ = -Ω`). -/
theorem convMatrix_skewConvKernel_isSkewSymm {c p q h w : ℕ}
    (M : ConvKernel c c (2 * p + 1) (2 * q + 1)) :
    (convMatrix (h := h) (w := w) (skewConvKernel M))ᵀ =
      -convMatrix (h := h) (w := w) (skewConvKernel M) := by
  rw [convMatrix_skewConvKernel, Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]

end ConvTransposeAndSkew

/-! ### Convolution Exponential (`convExp`) -/

section ConvExp

/-- Iterated 2D convolution $L \star^n X$. -/
def convIter {c p q h w : ℕ} (L : ConvKernel c c (2 * p + 1) (2 * q + 1)) :
    ℕ → ConvTensor c h w → ConvTensor c h w
  | 0, X => X
  | n + 1, X => conv2d L (convIter L n X)

@[simp]
theorem convIter_zero {c p q h w : ℕ} (L : ConvKernel c c (2 * p + 1) (2 * q + 1))
    (X : ConvTensor c h w) : convIter L 0 X = X := by rfl

@[simp]
theorem convIter_succ {c p q h w : ℕ} (L : ConvKernel c c (2 * p + 1) (2 * q + 1))
    (n : ℕ) (X : ConvTensor c h w) :
    convIter L (n + 1) X = conv2d L (convIter L n X) := by rfl

theorem vecTensor_convIter {c p q h w : ℕ}
    (L : ConvKernel c c (2 * p + 1) (2 * q + 1)) (n : ℕ) (X : ConvTensor c h w) :
    vecTensor (convIter L n X) = convMatrix L ^ n *ᵥ vecTensor X := by
  induction n with
  | zero => simp
  | succ n ih => rw [convIter_succ, vecTensor_conv2d, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- Convolution exponential $L \star_e X$ defined via the matrix exponential of `convMatrix L`. -/
noncomputable def convExp {c p q h w : ℕ}
    (L : ConvKernel c c (2 * p + 1) (2 * q + 1)) (X : ConvTensor c h w) : ConvTensor c h w :=
  unvecTensor (NormedSpace.exp (convMatrix L) *ᵥ vecTensor X)

theorem convExp_def {c p q h w : ℕ} (L : ConvKernel c c (2 * p + 1) (2 * q + 1))
    (X : ConvTensor c h w) :
    convExp L X = unvecTensor (NormedSpace.exp (convMatrix L) *ᵥ vecTensor X) := by rfl

@[simp]
theorem vecTensor_convExp {c p q h w : ℕ}
    (L : ConvKernel c c (2 * p + 1) (2 * q + 1)) (X : ConvTensor c h w) :
    vecTensor (convExp L X) = NormedSpace.exp (convMatrix L) *ᵥ vecTensor X := by
  rw [convExp_def, vecTensor_unvecTensor]

private lemma matrix_expSeries_summable {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) :
    Summable (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • A ^ k) := by
  have hnorm : Summable (fun k : ℕ ↦
      open scoped Matrix.Norms.Operator in ‖(k.factorial : ℚ)⁻¹ • A ^ k‖) := by
    open scoped Matrix.Norms.Operator in exact NormedSpace.norm_expSeries_summable' (𝕂 := ℚ) A
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
  refine Summable.of_norm_bounded hnorm fun k ↦ ?_
  open scoped Matrix.Norms.Operator in
  exact Matrix.norm_apply_le_linfty_opNorm ((k.factorial : ℚ)⁻¹ • A ^ k) i j

/-- The convolution exponential equals the Taylor series $\sum_{n=0}^{\infty} \frac{1}{n!}
L \star^n X$ (`arxiv.tex:481-487`). -/
theorem convExp_eq_tsum {c p q h w : ℕ}
    (L : ConvKernel c c (2 * p + 1) (2 * q + 1)) (X : ConvTensor c h w) :
    convExp L X = ∑' n : ℕ, (1 / (n.factorial : ℝ)) • convIter L n X := by
  let N := c * (h * w)
  let A : Matrix (Fin N) (Fin N) ℝ := convMatrix L
  have hsum : HasSum (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • A ^ n) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum_rat]; exact (matrix_expSeries_summable A).hasSum
  let Φ : Matrix (Fin N) (Fin N) ℝ →+ ConvTensor c h w :=
    { toFun := fun M ↦ unvecTensor (M *ᵥ vecTensor X)
      map_zero' := by ext i y x; simp
      map_add' := fun M₁ M₂ ↦ by ext i y x; simp [Matrix.add_mulVec] }
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i ↦ continuous_pi fun y ↦ continuous_pi fun x ↦ ?_
    exact (continuous_apply (tensorEquiv c h w (i, y, x))).comp
      (Continuous.matrix_mulVec continuous_id continuous_const)
  have hhas : HasSum (fun n : ℕ ↦ (1 / (n.factorial : ℝ)) • convIter L n X) (convExp L X) := by
    rw [show convExp L X = Φ (NormedSpace.exp A) from rfl]
    convert hsum.map Φ hΦ_cont using 1
    ext n i y x
    simp only [Function.comp_apply, Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_div,
      Pi.smul_apply, smul_eq_mul, unvecTensor_apply, Matrix.smul_mulVec]
    rw [← vecTensor_convIter, vecTensor_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  exact hhas.tsum_eq.symm

/-- For a skew-symmetric kernel `skewConvKernel M`, the Jacobian `NormedSpace.exp (convMatrix L)`
lies in `Matrix.orthogonalGroup`. -/
theorem convExp_jacobian_mem_orthogonalGroup {c p q h w : ℕ}
    (M : ConvKernel c c (2 * p + 1) (2 * q + 1)) :
    NormedSpace.exp (convMatrix (h := h) (w := w) (skewConvKernel M)) ∈
      Matrix.orthogonalGroup (Fin (c * (h * w))) ℝ :=
  Matrix.exp_mem_orthogonalGroup_of_mem_so _
    ((LieAlgebra.Orthogonal.mem_so _ ℝ _).mpr (convMatrix_skewConvKernel_isSkewSymm M))

/-- For a skew-symmetric kernel `skewConvKernel M`, the Jacobian has determinant `1`. -/
theorem convExp_jacobian_det_eq_one {c p q h w : ℕ}
    (M : ConvKernel c c (2 * p + 1) (2 * q + 1)) :
    (NormedSpace.exp (convMatrix (h := h) (w := w) (skewConvKernel M))).det = 1 :=
  Matrix.det_exp_eq_one_of_transpose_eq_neg _ (convMatrix_skewConvKernel_isSkewSymm M)

/-- Convolution exponential of a skew-symmetric kernel preserves the squared $\ell_2$ norm. -/
theorem convExp_norm_sq_eq {c p q h w : ℕ}
    (M : ConvKernel c c (2 * p + 1) (2 * q + 1)) (X : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (convExp (skewConvKernel M) X i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 :=
  norm_sq_unvecTensor_mulVec_of_mem_orthogonalGroup (convExp_jacobian_mem_orthogonalGroup M) X

/-- Convolution exponential of a skew-symmetric kernel is an $\ell_2$ isometry (`1`-Lipschitz). -/
theorem convExp_one_lipschitz {c p q h w : ℕ}
    (M : ConvKernel c c (2 * p + 1) (2 * q + 1)) (X₁ X₂ : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w,
        (convExp (skewConvKernel M) X₁ i y x - convExp (skewConvKernel M) X₂ i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X₁ i y x - X₂ i y x) ^ 2 := by
  have hdiff : convExp (skewConvKernel M) X₁ - convExp (skewConvKernel M) X₂ =
      convExp (skewConvKernel M) (X₁ - X₂) := by
    apply vecTensor_injective; simp [Matrix.mulVec_sub]
  simpa only [← Pi.sub_apply, hdiff] using convExp_norm_sq_eq M (X₁ - X₂)

end ConvExp

/-! ### Grouped Convolutions, Channel Shuffles, and $\mathcal{GS}$ Orthogonal Convolutions -/

section GroupedConvAndShuffle

/-- Extracts the `blk`-th channel group slice of size `g × h × w` from a `(k * g) × h × w`
tensor. -/
def groupSlice {k g h w : ℕ} (X : ConvTensor (k * g) h w) (blk : Fin k) : ConvTensor g h w :=
  fun loc y x ↦ X (blockProdEquiv k g (loc, blk)) y x

theorem groupSlice_def {k g h w : ℕ} (X : ConvTensor (k * g) h w) (blk : Fin k) :
    groupSlice X blk = fun loc y x ↦ X (blockProdEquiv k g (loc, blk)) y x := by rfl

@[simp]
theorem groupSlice_apply {k g h w : ℕ} (X : ConvTensor (k * g) h w)
    (blk : Fin k) (loc : Fin g) (y : Fin h) (x : Fin w) :
    groupSlice X blk loc y x = X (blockProdEquiv k g (loc, blk)) y x := by rfl

/-- Reassembles `k` group tensors of shape `g × h × w` into a `(k * g) × h × w` tensor. -/
def assembleGroups {k g h w : ℕ} (Ys : Fin k → ConvTensor g h w) : ConvTensor (k * g) h w :=
  fun c y x ↦ let p := (blockProdEquiv k g).symm c; Ys p.2 p.1 y x

theorem assembleGroups_def {k g h w : ℕ} (Ys : Fin k → ConvTensor g h w) :
    assembleGroups Ys = fun c y x ↦ let p := (blockProdEquiv k g).symm c; Ys p.2 p.1 y x := by
  rfl

@[simp]
theorem assembleGroups_apply {k g h w : ℕ} (Ys : Fin k → ConvTensor g h w)
    (blk : Fin k) (loc : Fin g) (y : Fin h) (x : Fin w) :
    assembleGroups Ys (blockProdEquiv k g (loc, blk)) y x = Ys blk loc y x := by
  simp [assembleGroups]

private lemma tensorEquiv_block_cast {k g h w : ℕ}
    (blk : Fin k) (loc : Fin g) (y : Fin h) (x : Fin w) :
    finCongr (Nat.mul_assoc k g (h * w))
        (tensorEquiv (k * g) h w (blockProdEquiv k g (loc, blk), y, x)) =
      blockProdEquiv k (g * (h * w)) (tensorEquiv g h w (loc, y, x), blk) := by
  ext; simp only [finCongr_apply, Fin.val_cast, tensorEquiv_apply_val, blockProdEquiv_apply_val]
  ring

private lemma blockDiagMatrix_reindex_mulVec_vecTensor {k gOut gIn h w : ℕ}
    (Bs : Fin k → Matrix (Fin (gOut * (h * w))) (Fin (gIn * (h * w))) ℝ)
    (X : ConvTensor (k * gIn) h w) :
    (blockDiagMatrix Bs).reindex
        (finCongr (Nat.mul_assoc k gOut (h * w))).symm
        (finCongr (Nat.mul_assoc k gIn (h * w))).symm *ᵥ vecTensor X =
      vecTensor (assembleGroups fun blk ↦
        unvecTensor (Bs blk *ᵥ vecTensor (groupSlice X blk))) := by
  ext idx
  rcases (tensorEquiv (k * gOut) h w).surjective idx with ⟨⟨c, y, x⟩, rfl⟩
  rcases (blockProdEquiv k gOut).surjective c with ⟨⟨loc, blk⟩, rfl⟩
  rw [vecTensor_apply, assembleGroups_apply, unvecTensor_apply, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  have hcast : finCongr (Nat.mul_assoc k gOut (h * w))
        (tensorEquiv (k * gOut) h w (blockProdEquiv k gOut (loc, blk), y, x)) =
      blockProdEquiv k (gOut * (h * w)) (tensorEquiv gOut h w (loc, y, x), blk) :=
    tensorEquiv_block_cast blk loc y x
  rw [← (finCongr (Nat.mul_assoc k gIn (h * w))).symm.sum_comp,
    ← (blockProdEquiv k (gIn * (h * w))).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single blk]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, hcast]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases (tensorEquiv gIn h w).surjective s with ⟨⟨loc', y', x'⟩, rfl⟩
    rw [blockDiagMatrix_apply_eq]
    have hsl : (finCongr (Nat.mul_assoc k gIn (h * w))).symm
          (blockProdEquiv k (gIn * (h * w)) (tensorEquiv gIn h w (loc', y', x'), blk)) =
        tensorEquiv (k * gIn) h w (blockProdEquiv k gIn (loc', blk), y', x') := by
      rw [← tensorEquiv_block_cast, Equiv.symm_apply_apply]
    rw [hsl, vecTensor_apply, vecTensor_apply, groupSlice_apply]
  · intro blk' _ hne
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, hcast]
    rw [blockDiagMatrix_apply_ne _ _ _ _ _ hne.symm, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Grouped 2D convolution applying `k` independent convolutions `Ks blk` to `k` channel groups. -/
def grConv {k gOut gIn p q h w : ℕ}
    (Ks : Fin k → ConvKernel gOut gIn (2 * p + 1) (2 * q + 1))
    (X : ConvTensor (k * gIn) h w) : ConvTensor (k * gOut) h w :=
  assembleGroups fun blk ↦ conv2d (Ks blk) (groupSlice X blk)

theorem grConv_def {k gOut gIn p q h w : ℕ}
    (Ks : Fin k → ConvKernel gOut gIn (2 * p + 1) (2 * q + 1))
    (X : ConvTensor (k * gIn) h w) :
    grConv Ks X = assembleGroups fun blk ↦ conv2d (Ks blk) (groupSlice X blk) := by rfl

@[simp]
theorem grConv_apply {k gOut gIn p q h w : ℕ}
    (Ks : Fin k → ConvKernel gOut gIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor (k * gIn) h w)
    (blk : Fin k) (loc : Fin gOut) (y : Fin h) (x : Fin w) :
    grConv Ks X (blockProdEquiv k gOut (loc, blk)) y x =
      conv2d (Ks blk) (groupSlice X blk) loc y x := by simp [grConv]

/-- Block-diagonal matrix of `grConv Ks` in `Fin ((k * g) * (h * w))` tensor coordinates. -/
def grConvMatrix {k gOut gIn p q h w : ℕ}
    (Ks : Fin k → ConvKernel gOut gIn (2 * p + 1) (2 * q + 1)) :
    Matrix (Fin ((k * gOut) * (h * w))) (Fin ((k * gIn) * (h * w))) ℝ :=
  (blockDiagMatrix fun blk ↦ convMatrix (Ks blk)).reindex
    (finCongr (Nat.mul_assoc k gOut (h * w))).symm
    (finCongr (Nat.mul_assoc k gIn (h * w))).symm

theorem grConvMatrix_def {k gOut gIn p q h w : ℕ}
    (Ks : Fin k → ConvKernel gOut gIn (2 * p + 1) (2 * q + 1)) :
    grConvMatrix (h := h) (w := w) Ks =
      (blockDiagMatrix fun blk ↦ convMatrix (Ks blk)).reindex
        (finCongr (Nat.mul_assoc k gOut (h * w))).symm
        (finCongr (Nat.mul_assoc k gIn (h * w))).symm := by rfl

/-- Vectorization identity for grouped convolution. -/
theorem vecTensor_grConv {k gOut gIn p q h w : ℕ}
    (Ks : Fin k → ConvKernel gOut gIn (2 * p + 1) (2 * q + 1)) (X : ConvTensor (k * gIn) h w) :
    vecTensor (grConv Ks X) = grConvMatrix Ks *ᵥ vecTensor X := by
  rw [grConvMatrix_def, blockDiagMatrix_reindex_mulVec_vecTensor]
  congr 1; ext c y x; simp only [grConv_def, assembleGroups, ← conv2d_eq_unvecTensor_mulVec]

/-- Channel shuffle permuting channels by `σ` (sending channel `j` to `σ j`). -/
def chShuffle {c h w : ℕ} (σ : Equiv.Perm (Fin c)) (X : ConvTensor c h w) :
    ConvTensor c h w :=
  fun i y x ↦ X (σ⁻¹ i) y x

theorem chShuffle_def {c h w : ℕ} (σ : Equiv.Perm (Fin c)) (X : ConvTensor c h w) :
    chShuffle σ X = fun i y x ↦ X (σ⁻¹ i) y x := by rfl

@[simp]
theorem chShuffle_apply {c h w : ℕ} (σ : Equiv.Perm (Fin c)) (X : ConvTensor c h w)
    (i : Fin c) (y : Fin h) (x : Fin w) :
    chShuffle σ X i y x = X (σ⁻¹ i) y x := by rfl

/-- Lifts a channel permutation `σ : Equiv.Perm (Fin c)` to `Fin (c * (h * w))`. -/
def channelPerm {c : ℕ} (σ : Equiv.Perm (Fin c)) (h w : ℕ) : Equiv.Perm (Fin (c * (h * w))) :=
  Equiv.permCongr (tensorEquiv c h w) (Equiv.prodCongr σ (Equiv.refl (Fin h × Fin w)))

theorem channelPerm_def {c : ℕ} (σ : Equiv.Perm (Fin c)) (h w : ℕ) :
    channelPerm σ h w =
      Equiv.permCongr (tensorEquiv c h w) (Equiv.prodCongr σ (Equiv.refl (Fin h × Fin w))) := by
  rfl

@[simp]
theorem channelPerm_apply {c : ℕ} (σ : Equiv.Perm (Fin c)) (h w : ℕ)
    (i : Fin c) (y : Fin h) (x : Fin w) :
    channelPerm σ h w (tensorEquiv c h w (i, y, x)) = tensorEquiv c h w (σ i, y, x) := by
  simp [channelPerm]

@[simp]
theorem channelPerm_symm_apply {c : ℕ} (σ : Equiv.Perm (Fin c)) (h w : ℕ)
    (i : Fin c) (y : Fin h) (x : Fin w) :
    (channelPerm σ h w)⁻¹ (tensorEquiv c h w (i, y, x)) = tensorEquiv c h w (σ⁻¹ i, y, x) := by
  apply (channelPerm σ h w).injective
  simp

/-- Vectorization identity for channel shuffle: `vec(ChShuffle σ X) = P_σ vec(X)`. -/
theorem vecTensor_chShuffle {c h w : ℕ} (σ : Equiv.Perm (Fin c)) (X : ConvTensor c h w) :
    vecTensor (chShuffle σ X) = permMat (channelPerm σ h w) *ᵥ vecTensor X := by
  ext idx; rcases (tensorEquiv c h w).surjective idx with ⟨⟨i, y, x⟩, rfl⟩
  rw [permMat_mulVec, channelPerm_symm_apply, vecTensor_apply, vecTensor_apply, chShuffle_apply]

/-- Channel shuffle preserves the squared tensor $\ell_2$ norm. -/
theorem chShuffle_norm_sq_eq {c h w : ℕ} (σ : Equiv.Perm (Fin c)) (X : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (chShuffle σ X i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [← dotProduct_vecTensor_self, vecTensor_chShuffle,
    mulVec_dotProduct_self_of_mem_orthogonalGroup (permMat_mem_orthogonalGroup _),
    dotProduct_vecTensor_self]

private lemma permMat_reindex {m n : ℕ} (σ : Equiv.Perm (Fin m)) (e : Fin m ≃ Fin n) :
    (permMat σ).reindex e e = permMat (Equiv.permCongr e σ) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, permMat_apply, permMat_apply,
    Equiv.permCongr_apply]
  have hiff : e.symm i = σ (e.symm j) ↔ i = e (σ (e.symm j)) :=
    ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩
  by_cases h : e.symm i = σ (e.symm j)
  · simp [hiff.mp h]
  · simp [h, mt hiff.mpr h]

private lemma reindex_mul {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (e₃ : Fin m₃ ≃ Fin n₃)
    (A : Matrix (Fin m₁) (Fin m₂) ℝ) (B : Matrix (Fin m₂) (Fin m₃) ℝ) :
    (A * B).reindex e₁ e₃ = A.reindex e₁ e₂ * B.reindex e₂ e₃ := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (e₂.symm.sum_comp _).symm

private lemma reindex_fst_refl_mulVec {m₁ m₂ n : ℕ} (e : Fin m₁ ≃ Fin m₂)
    (A : Matrix (Fin m₁) (Fin n) ℝ) (v : Fin n → ℝ) :
    A.reindex e (Equiv.refl (Fin n)) *ᵥ v = fun idx ↦ (A *ᵥ v) (e.symm idx) := by
  ext idx; simp [Matrix.mulVec, dotProduct, Matrix.reindex_apply]

private lemma reindex_mulVec_comp {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin m → ℝ) :
    A.reindex e.symm e.symm *ᵥ v = fun idx ↦ (A *ᵥ (fun j ↦ v (e.symm j))) (e idx) := by
  ext idx; rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.reindex_apply]

/-- Two-layer grouped-and-shuffled convolution (`eq:gs_conv`, `arxiv.tex:458`). -/
def gsConvLayer {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) (X : ConvTensor (k₁ * g₁In) h w) :
    ConvTensor (k₂ * g₂Out) h w :=
  grConv Ks₂ (chShuffle σ₂ (castTensor hmid (grConv Ks₁ (chShuffle σ₁ X))))

theorem gsConvLayer_def {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) (X : ConvTensor (k₁ * g₁In) h w) :
    gsConvLayer hmid Ks₂ σ₂ Ks₁ σ₁ X =
      grConv Ks₂ (chShuffle σ₂ (castTensor hmid (grConv Ks₁ (chShuffle σ₁ X)))) := by rfl

/-- Matrix representation of `gsConvLayer`. -/
def gsConvLayerMatrix {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) :
    Matrix (Fin ((k₂ * g₂Out) * (h * w))) (Fin ((k₁ * g₁In) * (h * w))) ℝ :=
  grConvMatrix Ks₂ * permMat (channelPerm σ₂ h w) *
    (grConvMatrix (h := h) (w := w) Ks₁).reindex
      (finCongr (congrArg (· * (h * w)) hmid)) (Equiv.refl _) *
    permMat (channelPerm σ₁ h w)

theorem gsConvLayerMatrix_def {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) :
    gsConvLayerMatrix hmid Ks₂ σ₂ Ks₁ σ₁ =
      grConvMatrix Ks₂ * permMat (channelPerm σ₂ h w) *
        (grConvMatrix (h := h) (w := w) Ks₁).reindex
          (finCongr (congrArg (· * (h * w)) hmid)) (Equiv.refl _) *
        permMat (channelPerm σ₁ h w) := by rfl

/-- Vectorized linear map identity for `gsConvLayer`. -/
theorem vecTensor_gsConvLayer {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) (X : ConvTensor (k₁ * g₁In) h w) :
    vecTensor (gsConvLayer hmid Ks₂ σ₂ Ks₁ σ₁ X) =
      gsConvLayerMatrix hmid Ks₂ σ₂ Ks₁ σ₁ *ᵥ vecTensor X := by
  rw [gsConvLayer_def, gsConvLayerMatrix_def, vecTensor_grConv, vecTensor_chShuffle,
    vecTensor_castTensor, vecTensor_grConv, vecTensor_chShuffle]
  simp only [← Matrix.mulVec_mulVec, reindex_fst_refl_mulVec]

private lemma gs_reindex_factor {k₁ k₂ g₁In g₁Out g₂In g₂Out h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (L : Fin k₂ → Matrix (Fin (g₂Out * (h * w))) (Fin (g₂In * (h * w))) ℝ)
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (R : Fin k₁ → Matrix (Fin (g₁Out * (h * w))) (Fin (g₁In * (h * w))) ℝ)
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) :
    let eOut := finCongr (Nat.mul_assoc k₂ g₂Out (h * w))
    let eMid := finCongr (Nat.mul_assoc k₂ g₂In (h * w))
    let eIn := finCongr (Nat.mul_assoc k₁ g₁In (h * w))
    let hs : k₂ * (g₂In * (h * w)) = k₁ * (g₁Out * (h * w)) := by
      rw [← Nat.mul_assoc, ← hmid, Nat.mul_assoc]
    ((blockDiagMatrix L).reindex eOut.symm eMid.symm * permMat (channelPerm σ₂ h w) *
      ((blockDiagMatrix R).reindex (finCongr (Nat.mul_assoc k₁ g₁Out (h * w))).symm
        eIn.symm).reindex (finCongr (congrArg (· * (h * w)) hmid)) (Equiv.refl _) *
      permMat (channelPerm σ₁ h w)).reindex eOut eIn =
    gsMatrix hs 1 (Equiv.permCongr eMid (channelPerm σ₂ h w))
      (Equiv.permCongr eIn (channelPerm σ₁ h w)) L R := by
  dsimp only
  set eMid := finCongr (Nat.mul_assoc k₂ g₂In (h * w))
  set eIn := finCongr (Nat.mul_assoc k₁ g₁In (h * w))
  rw [gsMatrix_def, permMat_one, Matrix.one_mul]
  rw [reindex_mul _ eIn, reindex_mul _ eMid, reindex_mul _ eMid, permMat_reindex, permMat_reindex]
  refine congrArg (· * _) (congr_arg₂ (· * ·) (congrArg (· * _) ?_) ?_)
  · ext i j; simp [Matrix.reindex_apply]
  · ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
    exact congrArg₂ (blockDiagMatrix R) (Fin.ext (by simp [eMid])) (Fin.ext (by simp))

/-- The matrix of `gsConvLayer` belongs to `InGSClassDim` (`eq:gs_conv`, `arxiv.tex:458`). -/
theorem gsConvLayer_mem_inGSClassDim {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) :
    let m := (k₂ * g₂Out) * (h * w)
    let s := (k₂ * g₂In) * (h * w)
    let n := (k₁ * g₁In) * (h * w)
    InGSClassDim m n s k₂ k₁ (g₂Out * (h * w)) (g₂In * (h * w))
      (g₁Out * (h * w)) (g₁In * (h * w))
      (by ring) (by ring) (by rw [mul_comm, ← Nat.mul_assoc, hmid]) (by ring)
      1 (permMat (channelPerm σ₂ h w)) (permMat (channelPerm σ₁ h w))
      (gsConvLayerMatrix hmid Ks₂ σ₂ Ks₁ σ₁) := by
  rw [inGSClassDim_def, inGSClass_def]
  refine ⟨?_, ?_, ?_, fun blk ↦ convMatrix (Ks₂ blk), fun blk ↦ convMatrix (Ks₁ blk), ?_⟩
  · rw [← permMat_one, permMat_reindex]; exact permMat_isPermutationMatrix _
  · rw [permMat_reindex]; exact permMat_isPermutationMatrix _
  · rw [permMat_reindex]; exact permMat_isPermutationMatrix _
  · have hcast_one :
        (1 : Matrix (Fin ((k₂ * g₂Out) * (h * w))) (Fin ((k₂ * g₂Out) * (h * w))) ℝ).reindex
          (finCongr (Nat.mul_assoc k₂ g₂Out (h * w)))
          (finCongr (Nat.mul_assoc k₂ g₂Out (h * w))) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [hcast_one, Matrix.one_mul, permMat_reindex, permMat_reindex]
    have hres := gs_reindex_factor (h := h) (w := w) hmid
      (fun blk ↦ convMatrix (Ks₂ blk)) σ₂ (fun blk ↦ convMatrix (Ks₁ blk)) σ₁
    simpa [gsConvLayerMatrix_def, grConvMatrix_def, gsMatrix_def, permMat_one, Matrix.one_mul]
      using hres

/-- Reindexed `InGSClass` membership for `gsConvLayerMatrix`. -/
theorem gsConvLayer_mem_inGSClass {k₁ k₂ g₁In g₁Out g₂In g₂Out p₁ q₁ p₂ q₂ h w : ℕ}
    (hmid : k₁ * g₁Out = k₂ * g₂In)
    (Ks₂ : Fin k₂ → ConvKernel g₂Out g₂In (2 * p₂ + 1) (2 * q₂ + 1))
    (σ₂ : Equiv.Perm (Fin (k₂ * g₂In)))
    (Ks₁ : Fin k₁ → ConvKernel g₁Out g₁In (2 * p₁ + 1) (2 * q₁ + 1))
    (σ₁ : Equiv.Perm (Fin (k₁ * g₁In))) :
    let eOut := finCongr (Nat.mul_assoc k₂ g₂Out (h * w))
    let eMid := finCongr (Nat.mul_assoc k₂ g₂In (h * w))
    let eIn := finCongr (Nat.mul_assoc k₁ g₁In (h * w))
    let hs : k₂ * (g₂In * (h * w)) = k₁ * (g₁Out * (h * w)) := by
      rw [← Nat.mul_assoc, ← hmid, Nat.mul_assoc]
    InGSClass k₂ k₁ (g₂Out * (h * w)) (g₂In * (h * w)) (g₁Out * (h * w)) (g₁In * (h * w)) hs
      1 (permMat (Equiv.permCongr eMid (channelPerm σ₂ h w)))
      (permMat (Equiv.permCongr eIn (channelPerm σ₁ h w)))
      ((gsConvLayerMatrix hmid Ks₂ σ₂ Ks₁ σ₁).reindex eOut eIn) := by
  dsimp only; rw [inGSClass_def]
  have hone : (1 : Matrix (Fin (k₂ * (g₂Out * (h * w))))
      (Fin (k₂ * (g₂Out * (h * w)))) ℝ).IsPermutationMatrix := by
    rw [← permMat_one]; exact permMat_isPermutationMatrix 1
  refine ⟨hone, permMat_isPermutationMatrix _, permMat_isPermutationMatrix _,
    fun blk ↦ convMatrix (Ks₂ blk), fun blk ↦ convMatrix (Ks₁ blk), ?_⟩
  have hres := gs_reindex_factor (h := h) (w := w) hmid
    (fun blk ↦ convMatrix (Ks₂ blk)) σ₂ (fun blk ↦ convMatrix (Ks₁ blk)) σ₁
  simpa [gsConvLayerMatrix_def, grConvMatrix_def, gsMatrix_def, permMat_one, Matrix.one_mul]
    using hres

private lemma matrix_tsum_apply {m : Type*} (f : ℕ → Matrix m m ℝ) (hf : Summable f)
    (i j : m) : (∑' k : ℕ, f k) i j = ∑' k : ℕ, f k i j := by
  let ev : Matrix m m ℝ →+ ℝ :=
    { toFun := fun M ↦ M i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous ev := (continuous_apply j).comp (continuous_apply i)
  exact (hf.hasSum.map ev hcont).tsum_eq.symm

private lemma exp_reindex {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (A : Matrix m m ℝ) :
    NormedSpace.exp (A.reindex e e) = (NormedSpace.exp A).reindex e e := by
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  dsimp only
  have hpow : ∀ k : ℕ, (A.submatrix e.symm e.symm) ^ k = (A ^ k).submatrix e.symm e.symm := by
    intro k; induction k with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.symm.sum_comp (fun x ↦ (A ^ k) (e.symm i) x * A x (e.symm j))
  ext i j
  have hsumA := matrix_expSeries_summable A
  have hsumB := matrix_expSeries_summable (A.reindex e e)
  rw [matrix_tsum_apply _ hsumB]
  conv_rhs => rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [matrix_tsum_apply _ hsumA]
  refine tsum_congr fun k ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.reindex_apply, hpow, Matrix.submatrix_apply]

private lemma exp_blockDiagMatrix {k b : ℕ} (B : Fin k → Matrix (Fin b) (Fin b) ℝ) :
    NormedSpace.exp (blockDiagMatrix B) = blockDiagMatrix fun i ↦ NormedSpace.exp (B i) := by
  rw [blockDiagMatrix_def, blockDiagMatrix_def, exp_reindex, Matrix.exp_blockDiagonal]
  congr 2; ext i
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • B ^ n) :=
    Pi.summable.mpr fun j ↦ matrix_expSeries_summable (B j)
  dsimp only
  rw [Pi.tsum_apply hsum]
  rfl

/-- Grouped convolution exponential `GrExpConv` applying `convExp` to each of `k` groups. -/
noncomputable def grExpConv {k g p q h w : ℕ}
    (Ls : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) (X : ConvTensor (k * g) h w) :
    ConvTensor (k * g) h w :=
  assembleGroups fun blk ↦ convExp (Ls blk) (groupSlice X blk)

theorem grExpConv_def {k g p q h w : ℕ}
    (Ls : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) (X : ConvTensor (k * g) h w) :
    grExpConv Ls X = assembleGroups fun blk ↦ convExp (Ls blk) (groupSlice X blk) := by rfl

/-- Jacobian matrix of `grExpConv Ls` in `Fin ((k * g) * (h * w))` tensor coordinates. -/
noncomputable def grExpConvMatrix {k g p q h w : ℕ}
    (Ls : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) :
    Matrix (Fin ((k * g) * (h * w))) (Fin ((k * g) * (h * w))) ℝ :=
  (blockDiagMatrix fun blk ↦ NormedSpace.exp (convMatrix (Ls blk))).reindex
    (finCongr (Nat.mul_assoc k g (h * w))).symm
    (finCongr (Nat.mul_assoc k g (h * w))).symm

theorem grExpConvMatrix_def {k g p q h w : ℕ}
    (Ls : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) :
    grExpConvMatrix (h := h) (w := w) Ls =
      (blockDiagMatrix fun blk ↦ NormedSpace.exp (convMatrix (Ls blk))).reindex
        (finCongr (Nat.mul_assoc k g (h * w))).symm
        (finCongr (Nat.mul_assoc k g (h * w))).symm := by rfl

theorem grExpConvMatrix_eq_exp_grConvMatrix {k g p q h w : ℕ}
    (Ls : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) :
    grExpConvMatrix (h := h) (w := w) Ls =
      NormedSpace.exp (grConvMatrix (h := h) (w := w) Ls) := by
  rw [grExpConvMatrix_def, grConvMatrix_def, exp_reindex, exp_blockDiagMatrix]

/-- Vectorization identity for grouped convolution exponential. -/
theorem vecTensor_grExpConv {k g p q h w : ℕ}
    (Ls : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) (X : ConvTensor (k * g) h w) :
    vecTensor (grExpConv Ls X) = grExpConvMatrix Ls *ᵥ vecTensor X := by
  rw [grExpConvMatrix_def, blockDiagMatrix_reindex_mulVec_vecTensor]; rfl

private lemma reindex_mem_orthogonalGroup {m n : ℕ} (e : Fin m ≃ Fin n)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    A.reindex e e ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hA ⊢
  have ht : (A.reindex e e)ᵀ = Aᵀ.reindex e e := by ext i j; rfl
  rw [ht, ← reindex_mul e e e A Aᵀ, hA]
  ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

/-- For groupwise skew-symmetric kernels, `grExpConvMatrix` is orthogonal. -/
theorem grExpConv_jacobian_mem_orthogonalGroup {k g p q h w : ℕ}
    (Ms : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) :
    grExpConvMatrix (h := h) (w := w) (fun blk ↦ skewConvKernel (Ms blk)) ∈
      Matrix.orthogonalGroup (Fin ((k * g) * (h * w))) ℝ := by
  rw [grExpConvMatrix_def]
  exact reindex_mem_orthogonalGroup _
    (blockDiagMatrix_mem_orthogonalGroup fun blk ↦ convExp_jacobian_mem_orthogonalGroup (Ms blk))

/-- Grouped convolution exponential of skew-symmetric kernels preserves the squared $\ell_2$
norm. -/
theorem grExpConv_norm_sq_eq {k g p q h w : ℕ}
    (Ms : Fin k → ConvKernel g g (2 * p + 1) (2 * q + 1)) (X : ConvTensor (k * g) h w) :
    ∑ i : Fin (k * g), ∑ y : Fin h, ∑ x : Fin w,
        (grExpConv (fun blk ↦ skewConvKernel (Ms blk)) X i y x) ^ 2 =
      ∑ i : Fin (k * g), ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [← dotProduct_vecTensor_self, vecTensor_grExpConv,
    mulVec_dotProduct_self_of_mem_orthogonalGroup (grExpConv_jacobian_mem_orthogonalGroup Ms),
    dotProduct_vecTensor_self]

/-- Two-layer $\mathcal{GS}$ orthogonal convolutional layer (`arxiv.tex:491`):
`GrExpConv₂ (ChShuffle₂ (GrExpConv₁ (ChShuffle₁ X)))`. -/
noncomputable def gsExpConvLayer {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ls₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ls₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c))
    (X : ConvTensor c h w) : ConvTensor c h w :=
  castTensor h₂.symm (grExpConv Ls₂ (castTensor h₂ (chShuffle σ₂
    (castTensor h₁.symm (grExpConv Ls₁ (castTensor h₁ (chShuffle σ₁ X)))))))

theorem gsExpConvLayer_def {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ls₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ls₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c))
    (X : ConvTensor c h w) :
    gsExpConvLayer h₁ h₂ Ls₂ σ₂ Ls₁ σ₁ X =
      castTensor h₂.symm (grExpConv Ls₂ (castTensor h₂ (chShuffle σ₂
        (castTensor h₁.symm (grExpConv Ls₁ (castTensor h₁ (chShuffle σ₁ X))))))) := by rfl

/-- Jacobian matrix of `gsExpConvLayer` in `Fin (c * (h * w))` tensor coordinates. -/
noncomputable def gsExpConvMatrix {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ls₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ls₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c)) :
    Matrix (Fin (c * (h * w))) (Fin (c * (h * w))) ℝ :=
  let e₁ := finCongr (congrArg (· * (h * w)) h₁)
  let e₂ := finCongr (congrArg (· * (h * w)) h₂)
  (grExpConvMatrix (h := h) (w := w) Ls₂).reindex e₂.symm e₂.symm *
    permMat (channelPerm σ₂ h w) *
    (grExpConvMatrix (h := h) (w := w) Ls₁).reindex e₁.symm e₁.symm *
    permMat (channelPerm σ₁ h w)

theorem gsExpConvMatrix_def {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ls₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ls₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c)) :
    gsExpConvMatrix (h := h) (w := w) h₁ h₂ Ls₂ σ₂ Ls₁ σ₁ =
      let e₁ := finCongr (congrArg (· * (h * w)) h₁)
      let e₂ := finCongr (congrArg (· * (h * w)) h₂)
      (grExpConvMatrix (h := h) (w := w) Ls₂).reindex e₂.symm e₂.symm *
        permMat (channelPerm σ₂ h w) *
        (grExpConvMatrix (h := h) (w := w) Ls₁).reindex e₁.symm e₁.symm *
        permMat (channelPerm σ₁ h w) := by rfl

/-- Vectorized linear map identity for `gsExpConvLayer`. -/
theorem vecTensor_gsExpConvLayer {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ls₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ls₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c))
    (X : ConvTensor c h w) :
    vecTensor (gsExpConvLayer h₁ h₂ Ls₂ σ₂ Ls₁ σ₁ X) =
      gsExpConvMatrix (h := h) (w := w) h₁ h₂ Ls₂ σ₂ Ls₁ σ₁ *ᵥ vecTensor X := by
  rw [gsExpConvLayer_def, gsExpConvMatrix_def, vecTensor_castTensor, vecTensor_grExpConv,
    vecTensor_castTensor, vecTensor_chShuffle, vecTensor_castTensor, vecTensor_grExpConv,
    vecTensor_castTensor, vecTensor_chShuffle]
  simp only [← Matrix.mulVec_mulVec, reindex_mulVec_comp]
  rfl

/-- `gsExpConvMatrix` belongs to `InGSClassDim` (`arxiv.tex:491`). -/
theorem gsExpConvLayer_mem_inGSClassDim {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ls₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ls₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c)) :
    let N := c * (h * w)
    InGSClassDim N N N k₂ k₁ (g₂ * (h * w)) (g₂ * (h * w)) (g₁ * (h * w)) (g₁ * (h * w))
      (by change (g₂ * (h * w)) * k₂ = c * (h * w); rw [mul_comm, h₂, Nat.mul_assoc])
      (by change (g₂ * (h * w)) * k₂ = c * (h * w); rw [mul_comm, h₂, Nat.mul_assoc])
      (by change (g₁ * (h * w)) * k₁ = c * (h * w); rw [mul_comm, h₁, Nat.mul_assoc])
      (by change (g₁ * (h * w)) * k₁ = c * (h * w); rw [mul_comm, h₁, Nat.mul_assoc])
      1 (permMat (channelPerm σ₂ h w)) (permMat (channelPerm σ₁ h w))
      (gsExpConvMatrix (h := h) (w := w) h₁ h₂ Ls₂ σ₂ Ls₁ σ₁) := by
  rw [inGSClassDim_def, inGSClass_def]
  refine ⟨?_, ?_, ?_, fun blk ↦ NormedSpace.exp (convMatrix (Ls₂ blk)),
    fun blk ↦ NormedSpace.exp (convMatrix (Ls₁ blk)), ?_⟩
  · rw [← permMat_one, permMat_reindex]; exact permMat_isPermutationMatrix _
  · rw [permMat_reindex]; exact permMat_isPermutationMatrix _
  · rw [permMat_reindex]; exact permMat_isPermutationMatrix _
  · let f₂ : Fin (c * (h * w)) ≃ Fin (k₂ * (g₂ * (h * w))) :=
      finCongr (by rw [h₂, Nat.mul_assoc])
    let f₁ : Fin (c * (h * w)) ≃ Fin (k₁ * (g₁ * (h * w))) :=
      finCongr (by rw [h₁, Nat.mul_assoc])
    have hcast_one :
        (1 : Matrix (Fin (c * (h * w))) (Fin (c * (h * w))) ℝ).reindex f₂ f₂ = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [hcast_one, Matrix.one_mul, gsExpConvMatrix_def]
    dsimp only
    rw [reindex_mul _ f₁, reindex_mul _ f₂, reindex_mul _ f₂, permMat_reindex, permMat_reindex]
    refine congrArg (· * _) (congr_arg₂ (· * ·) (congrArg (· * _) ?_) ?_)
    · rw [grExpConvMatrix_def]; ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      exact congrArg₂ (blockDiagMatrix _) (Fin.ext (by simp)) (Fin.ext (by simp [f₂]))
    · rw [grExpConvMatrix_def]; ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
      exact congrArg₂ (blockDiagMatrix _) (Fin.ext (by simp [f₂])) (Fin.ext (by simp [f₁]))

/-- For groupwise skew-symmetric kernels, `gsExpConvMatrix` belongs to `Matrix.orthogonalGroup`. -/
theorem gsExpConvLayer_jacobian_mem_orthogonalGroup {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c)) :
    gsExpConvMatrix (h := h) (w := w) h₁ h₂
      (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
      (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ ∈
      Matrix.orthogonalGroup (Fin (c * (h * w))) ℝ := by
  rw [gsExpConvMatrix_def]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _
    (reindex_mem_orthogonalGroup _ (grExpConv_jacobian_mem_orthogonalGroup Ms₂))
    (permMat_mem_orthogonalGroup _))
    (reindex_mem_orthogonalGroup _ (grExpConv_jacobian_mem_orthogonalGroup Ms₁)))
    (permMat_mem_orthogonalGroup _)

/-- The $\mathcal{GS}$ orthogonal convolutional layer preserves the squared tensor $\ell_2$ norm. -/
theorem gsExpConvLayer_norm_sq_eq {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c))
    (X : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w,
        (gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
          (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 := by
  rw [← dotProduct_vecTensor_self, vecTensor_gsExpConvLayer,
    mulVec_dotProduct_self_of_mem_orthogonalGroup
      (gsExpConvLayer_jacobian_mem_orthogonalGroup h₁ h₂ Ms₂ σ₂ Ms₁ σ₁),
    dotProduct_vecTensor_self]

/-- The $\mathcal{GS}$ orthogonal convolutional layer is an $\ell_2$ isometry (`1`-Lipschitz). -/
theorem gsExpConvLayer_one_lipschitz {c k₁ k₂ g₁ g₂ p₁ q₁ p₂ q₂ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * p₂ + 1) (2 * q₂ + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c))
    (X₁ X₂ : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w,
        (gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
          (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X₁ i y x -
         gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
          (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X₂ i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X₁ i y x - X₂ i y x) ^ 2 := by
  have hdiff :
      gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
        (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X₁ -
      gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
        (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X₂ =
      gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
        (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ (X₁ - X₂) := by
    apply vecTensor_injective
    simp only [vecTensor_sub, vecTensor_gsExpConvLayer, Matrix.mulVec_sub]
  simpa only [← Pi.sub_apply, hdiff] using
    gsExpConvLayer_norm_sq_eq h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ (X₁ - X₂)

/-- Specialization of `gsExpConvLayer_jacobian_mem_orthogonalGroup` when the second convolution
has $1 \times 1$ kernel (`p₂ = 0, q₂ = 0`, `arxiv.tex:493`). -/
theorem gsExpConvLayer_oneByOne_jacobian_mem_orthogonalGroup {c k₁ k₂ g₁ g₂ p₁ q₁ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * 0 + 1) (2 * 0 + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c)) :
    gsExpConvMatrix (h := h) (w := w) h₁ h₂
      (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
      (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ ∈
      Matrix.orthogonalGroup (Fin (c * (h * w))) ℝ :=
  gsExpConvLayer_jacobian_mem_orthogonalGroup h₁ h₂ Ms₂ σ₂ Ms₁ σ₁

/-- Specialization of `gsExpConvLayer_norm_sq_eq` when the second convolution has $1 \times 1$
kernel (`p₂ = 0, q₂ = 0`, `arxiv.tex:493`). -/
theorem gsExpConvLayer_oneByOne_norm_sq_eq {c k₁ k₂ g₁ g₂ p₁ q₁ h w : ℕ}
    (h₁ : c = k₁ * g₁) (h₂ : c = k₂ * g₂)
    (Ms₂ : Fin k₂ → ConvKernel g₂ g₂ (2 * 0 + 1) (2 * 0 + 1)) (σ₂ : Equiv.Perm (Fin c))
    (Ms₁ : Fin k₁ → ConvKernel g₁ g₁ (2 * p₁ + 1) (2 * q₁ + 1)) (σ₁ : Equiv.Perm (Fin c))
    (X : ConvTensor c h w) :
    ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w,
        (gsExpConvLayer h₁ h₂ (fun blk ↦ skewConvKernel (Ms₂ blk)) σ₂
          (fun blk ↦ skewConvKernel (Ms₁ blk)) σ₁ X i y x) ^ 2 =
      ∑ i : Fin c, ∑ y : Fin h, ∑ x : Fin w, (X i y x) ^ 2 :=
  gsExpConvLayer_norm_sq_eq h₁ h₂ Ms₂ σ₂ Ms₁ σ₁ X

end GroupedConvAndShuffle

end Papers.arxiv_2406_10019
