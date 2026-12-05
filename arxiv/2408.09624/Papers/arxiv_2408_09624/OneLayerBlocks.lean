module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Yucong Liu,
   "Attention is a smoothed cubic spline", arXiv:2408.09624 (v1),
   https://arxiv.org/abs/2408.09624v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09624.TransformerDefs

import Mathlib.Basic.Real.Basic

/-!
# One-Layer Neural Networks as Encoder and Decoder Blocks (`arXiv:2408.09624v1`, §4.3)

This module formalizes the attention selector gadgets and Lemma `\label{lem:1layer}` from
Section 4.3 of Lai, Lim, and Liu (*Attention is a smoothed cubic spline*, `arXiv:2408.09624v1`):

- **Affine realization (`oneLayerLinearNN`)**: any affine map `x ↦ M *ᵥ x + b` is realized by a
  one-hidden-layer ReLU network via `x_r = ReLU(x_r) - ReLU(-x_r)`.
- **Attention selector heads (`entrySelectorHead`, `constOneSelectorHead`,
  `quadReluSelectorHead`)**: single-head ReLU and masked ReLU attention modules extracting
  individual matrix entries, constant `1` columns, and quadratic ReLU products.
- **Lemma `\label{lem:1layer}` (`oneLayerNN_is_encoderBlock`, `oneLayerNN_is_decoderBlock`,
  `ann_is_encoder`, `ann_is_decoder`)**: every one-hidden-layer ReLU neural network applied
  columnwise is realized by a single-block ReLU encoder (and decoder) whose feed-forward network
  is one-hidden-layer; inductively, every `L`-layer ReLU neural network is realized by an
  `L`-layer ReLU encoder (and decoder) with one-hidden-layer feed-forward networks.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NeuralNetwork NeuralNetwork.ANN

/-! ### One-Hidden-Layer Affine Realization and Composition -/

section OneLayerGadgets

/-- Realize an affine map `x ↦ M *ᵥ x + b` as a one-hidden-layer ReLU network using
`x_r = relu(x_r) - relu(-x_r)`. -/
def oneLayerLinearNN {d_in d_out : ℕ} (M : Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) : NeuralNetwork.ANN :=
  let W₁ : Matrix (Fin (2 * d_in)) (Fin d_in) ℝ :=
    Matrix.of fun idx r ↦
      let s := finProdFinEquiv.symm idx
      if s.2 = r then (if s.1 = 0 then 1 else -1) else 0
  let W₂ : Matrix (Fin d_out) (Fin (2 * d_in)) ℝ :=
    Matrix.of fun i idx ↦
      let s := finProdFinEquiv.symm idx
      if s.1 = 0 then M i s.2 else -M i s.2
  oneLayerNN W₁ 0 W₂ b

lemma isOneLayerNN_oneLayerLinearNN {d_in d_out : ℕ} (M : Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) :
    IsOneLayerNN (oneLayerLinearNN M b) :=
  rfl

lemma realize_oneLayerLinearNN {d_in d_out : ℕ} (M : Matrix (Fin d_out) (Fin d_in) ℝ)
    (b : Fin d_out → ℝ) (x : Fin d_in → ℝ) (i : Fin d_out) :
    (oneLayerLinearNN M b).realize relu x i = (M.mulVec x + b) i := by
  dsimp only [oneLayerLinearNN]
  simp only [realize_oneLayerNN, Pi.add_apply, add_zero,
    Matrix.mulVec, dotProduct, multidimAct_apply, Matrix.of_apply]
  congr 1
  have hsum : ∀ idx : Fin (2 * d_in),
      (∑ r : Fin d_in,
        (if (finProdFinEquiv.symm idx).2 = r then
          if (finProdFinEquiv.symm idx).1 = 0 then (1 : ℝ) else -1
        else 0) * x r) =
      if (finProdFinEquiv.symm idx).1 = 0 then x (finProdFinEquiv.symm idx).2
      else -x (finProdFinEquiv.symm idx).2 := by
    intro idx
    rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).2]
    · by_cases h1 : (finProdFinEquiv.symm idx).1 = 0 <;> simp
    · intro r _ hr
      have hne : (finProdFinEquiv.symm idx).2 ≠ r := Ne.symm hr
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp_rw [hsum]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun s : Fin 2 × Fin d_in ↦
      (if s.1 = 0 then M i s.2 else -M i s.2) * relu (if s.1 = 0 then x s.2 else -x s.2))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type (f := fun s : Fin 2 × Fin d_in ↦
      (if s.1 = 0 then M i s.2 else -M i s.2) * relu (if s.1 = 0 then x s.2 else -x s.2)),
    Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [one_ne_zero, ↓reduceIte, neg_mul, relu_def]
  by_cases hr : 0 ≤ x r
  · have hr' : -x r ≤ 0 := neg_nonpos.mpr hr
    rw [max_eq_left hr, max_eq_right hr']; ring
  · push Not at hr
    have hr' : 0 ≤ -x r := neg_nonneg.mpr hr.le
    rw [max_eq_right hr.le, max_eq_left hr']; ring

/-- Coordinatewise `realizeAt` evaluation of `oneLayerLinearNN M b`. -/
lemma realizeAt_oneLayerLinearNN {d_in d_out : ℕ}
    (M : Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ)
    (x : Fin d_in → ℝ) (i : Fin d_out)
    (hin : (oneLayerLinearNN M b).inDim = d_in := rfl)
    (hout : (oneLayerLinearNN M b).outDim = d_out := rfl) :
    (oneLayerLinearNN M b).realizeAt relu hin hout x i = (M.mulVec x + b) i := by
  have h1 : castVec hin x = x := by ext k; rfl
  have h2 : castVec hout.symm ((oneLayerLinearNN M b).realize relu x) =
      (oneLayerLinearNN M b).realize relu x := by ext k; rfl
  rw [realizeAt_def, h1, h2]
  exact realize_oneLayerLinearNN M b x i

/-- Precompose a one-hidden-layer network `oneLayerNN W₁ b₁ W₂ b₂` with an affine map
`x ↦ M *ᵥ x + b`, yielding a one-hidden-layer network. -/
def oneLayerCompAffine {d_in d_mid h d_out : ℕ}
    (W₁ : Matrix (Fin h) (Fin d_mid) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin d_out) (Fin h) ℝ) (b₂ : Fin d_out → ℝ)
    (M : Matrix (Fin d_mid) (Fin d_in) ℝ) (b : Fin d_mid → ℝ) : NeuralNetwork.ANN :=
  oneLayerNN (W₁ * M) (W₁.mulVec b + b₁) W₂ b₂

lemma isOneLayerNN_oneLayerCompAffine {d_in d_mid h d_out : ℕ}
    (W₁ : Matrix (Fin h) (Fin d_mid) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin d_out) (Fin h) ℝ) (b₂ : Fin d_out → ℝ)
    (M : Matrix (Fin d_mid) (Fin d_in) ℝ) (b : Fin d_mid → ℝ) :
    IsOneLayerNN (oneLayerCompAffine W₁ b₁ W₂ b₂ M b) :=
  rfl

lemma realize_oneLayerCompAffine {d_in d_mid h d_out : ℕ}
    (W₁ : Matrix (Fin h) (Fin d_mid) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin d_out) (Fin h) ℝ) (b₂ : Fin d_out → ℝ)
    (M : Matrix (Fin d_mid) (Fin d_in) ℝ) (b : Fin d_mid → ℝ) (x : Fin d_in → ℝ) :
    (oneLayerCompAffine W₁ b₁ W₂ b₂ M b).realize relu x =
      (oneLayerNN W₁ b₁ W₂ b₂).realize relu (M.mulVec x + b) := by
  simp only [oneLayerCompAffine, realize_oneLayerNN]
  congr 2
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Unpack any network satisfying `IsOneLayerNN Φ` into explicit `(W₁, b₁, W₂, b₂)` parameters. -/
lemma exists_oneLayerNN_params {Φ : NeuralNetwork.ANN} (hΦ : IsOneLayerNN Φ) :
    ∃ (h : ℕ) (W₁ : Matrix (Fin h) (Fin Φ.inDim) ℝ) (b₁ : Fin h → ℝ)
      (W₂ : Matrix (Fin Φ.outDim) (Fin h) ℝ) (b₂ : Fin Φ.outDim → ℝ),
      Φ.realize relu = (oneLayerNN W₁ b₁ W₂ b₂).realize relu := by
  rcases Φ with ⟨d_in, d_out, c⟩
  cases c with
  | single L =>
    simp [isOneLayerNN_def, ANN.hiddenLength_def] at hΦ
  | @cons _ h _ L₁ tail =>
    cases tail with
    | single L₂ =>
      exact ⟨h, L₁.weight, L₁.bias, L₂.weight, L₂.bias, rfl⟩
    | cons _ tail2 =>
      cases tail2 with
      | single _ => simp [isOneLayerNN_def, ANN.hiddenLength_def] at hΦ
      | cons _ _ =>
        simp [isOneLayerNN_def, ANN.hiddenLength_def] at hΦ

end OneLayerGadgets

/-! ### Attention Selector Heads -/

section AttentionHeads

/-- Single-head attention selecting entry `(i₀, j₀)` of `X` into entry `(0, j₁)` and `0` in all
other columns of row `0`. -/
def entrySelectorHead (n p : ℕ) (i₀ : Fin n) (j₀ j₁ : Fin p) : AttentionHead n p p 1 where
  qLayer := ⟨0, Matrix.of fun r c ↦ if r = ⟨0, Nat.zero_lt_of_lt j₀.isLt⟩ ∧ c = j₁ then 1 else 0⟩
  kLayer := ⟨0, Matrix.of fun r c ↦ if r = ⟨0, Nat.zero_lt_of_lt j₀.isLt⟩ ∧ c = j₀ then 1 else 0⟩
  vLayer := ⟨Matrix.of fun _ i ↦ if i = i₀ then 1 else 0, 0⟩

lemma evalRelu_entrySelectorHead (n p : ℕ) (i₀ : Fin n) (j₀ j₁ : Fin p)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    (entrySelectorHead n p i₀ j₀ j₁).evalRelu X (0 : Fin 1) j =
      if j = j₁ then X i₀ j₀ else 0 := by
  have hp : 0 < p := Nat.zero_lt_of_lt j₀.isLt
  simp only [AttentionHead.evalRelu_def, AffineMatLayer.eval_def, entrySelectorHead,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_apply, reluMat_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hv : ∀ r : Fin p, (∑ i : Fin n, (if i = i₀ then (1 : ℝ) else 0) * X i r) = X i₀ r := by
    intro r
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkq : ∀ r : Fin p,
      (∑ a : Fin p,
        (if a = ⟨0, hp⟩ ∧ r = j₀ then (1 : ℝ) else 0) *
          (if a = ⟨0, hp⟩ ∧ j = j₁ then (1 : ℝ) else 0)) =
      if r = j₀ ∧ j = j₁ then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · by_cases hr : r = j₀ <;> by_cases hj : j = j₁ <;> simp [hr, hj]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hv, hkq]
  by_cases hj : j = j₁
  · subst hj
    rw [Finset.sum_eq_single j₀]
    · simp [relu_def]
    · intro r _ hr; simp [hr, relu_def]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hj, relu_def]

lemma evalMaskedRelu_entrySelectorHead (n p : ℕ) (i₀ : Fin n) (j₀ j₁ : Fin p)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    (entrySelectorHead n p i₀ j₀ j₁).evalMaskedRelu X (0 : Fin 1) j =
      if j₀ ≤ j₁ ∧ j = j₁ then X i₀ j₀ else 0 := by
  have hp : 0 < p := Nat.zero_lt_of_lt j₀.isLt
  simp only [AttentionHead.evalMaskedRelu_def, AffineMatLayer.eval_def, entrySelectorHead,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_apply, maskedReluMat_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hv : ∀ r : Fin p, (∑ i : Fin n, (if i = i₀ then (1 : ℝ) else 0) * X i r) = X i₀ r := by
    intro r
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkq : ∀ r : Fin p,
      (∑ a : Fin p,
        (if a = ⟨0, hp⟩ ∧ r = j₀ then (1 : ℝ) else 0) *
          (if a = ⟨0, hp⟩ ∧ j = j₁ then (1 : ℝ) else 0)) =
      if r = j₀ ∧ j = j₁ then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · by_cases hr : r = j₀ <;> by_cases hj : j = j₁ <;> simp [hr, hj]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hv, hkq]
  by_cases hj : j = j₁
  · subst hj
    rw [Finset.sum_eq_single j₀]
    · by_cases hle : j₀ ≤ j
      · simp [hle, relu_def]
      · simp [hle]
    · intro r _ hr; simp [hr, relu_def]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hj, relu_def]

/-- Single-head attention producing `1` in entry `(0, j₁)` and `0` in all other columns of
row `0`. -/
def constOneSelectorHead (n p : ℕ) (j₁ : Fin p) : AttentionHead n p p 1 where
  qLayer := ⟨0, Matrix.of fun r c ↦ if r = ⟨0, Nat.zero_lt_of_lt j₁.isLt⟩ ∧ c = j₁ then 1 else 0⟩
  kLayer := ⟨0, Matrix.of fun r c ↦
    if r = ⟨0, Nat.zero_lt_of_lt j₁.isLt⟩ ∧ c = ⟨0, Nat.zero_lt_of_lt j₁.isLt⟩ then 1 else 0⟩
  vLayer := ⟨0, Matrix.of fun _ c ↦ if c = ⟨0, Nat.zero_lt_of_lt j₁.isLt⟩ then 1 else 0⟩

lemma evalRelu_constOneSelectorHead (n p : ℕ) (j₁ : Fin p)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    (constOneSelectorHead n p j₁).evalRelu X (0 : Fin 1) j =
      if j = j₁ then 1 else 0 := by
  have hp : 0 < p := Nat.zero_lt_of_lt j₁.isLt
  simp only [AttentionHead.evalRelu_def, AffineMatLayer.eval_def, constOneSelectorHead,
    Matrix.zero_mul, zero_add, Matrix.mul_apply, reluMat_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hkq : ∀ r : Fin p,
      (∑ a : Fin p,
        (if a = ⟨0, hp⟩ ∧ r = ⟨0, hp⟩ then (1 : ℝ) else 0) *
          (if a = ⟨0, hp⟩ ∧ j = j₁ then (1 : ℝ) else 0)) =
      if r = ⟨0, hp⟩ ∧ j = j₁ then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · by_cases hr : r = ⟨0, hp⟩ <;> by_cases hj : j = j₁ <;> simp [hr, hj]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hkq]
  by_cases hj : j = j₁
  · subst hj
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · simp [relu_def]
    · intro r _ hr; simp [hr, relu_def]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hj, relu_def]

lemma evalMaskedRelu_constOneSelectorHead (n p : ℕ) (j₁ : Fin p)
    (X : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    (constOneSelectorHead n p j₁).evalMaskedRelu X (0 : Fin 1) j =
      if j = j₁ then 1 else 0 := by
  have hp : 0 < p := Nat.zero_lt_of_lt j₁.isLt
  simp only [AttentionHead.evalMaskedRelu_def, AffineMatLayer.eval_def, constOneSelectorHead,
    Matrix.zero_mul, zero_add, Matrix.mul_apply, maskedReluMat_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hkq : ∀ r : Fin p,
      (∑ a : Fin p,
        (if a = ⟨0, hp⟩ ∧ r = ⟨0, hp⟩ then (1 : ℝ) else 0) *
          (if a = ⟨0, hp⟩ ∧ j = j₁ then (1 : ℝ) else 0)) =
      if r = ⟨0, hp⟩ ∧ j = j₁ then 1 else 0 := by
    intro r
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · by_cases hr : r = ⟨0, hp⟩ <;> by_cases hj : j = j₁ <;> simp [hr, hj]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hkq]
  by_cases hj : j = j₁
  · subst hj
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · have h0le : (⟨0, hp⟩ : Fin p) ≤ j := Nat.zero_le _
      simp [h0le, relu_def]
    · intro r _ hr; simp [hr, relu_def]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hj, relu_def]

/-- Single-head attention computing `Z i₁ j₁ * relu(Z i₂ j)` in entry `(0, j)`. -/
def quadReluSelectorHead (m p : ℕ) (i₁ i₂ : Fin m) (j₁ : Fin p) : AttentionHead m p p 1 where
  qLayer := ⟨Matrix.of fun r i ↦ if r = ⟨0, Nat.zero_lt_of_lt j₁.isLt⟩ ∧ i = i₂ then 1 else 0, 0⟩
  kLayer := ⟨0, Matrix.of fun r c ↦ if r = ⟨0, Nat.zero_lt_of_lt j₁.isLt⟩ ∧ c = j₁ then 1 else 0⟩
  vLayer := ⟨Matrix.of fun _ i ↦ if i = i₁ then 1 else 0, 0⟩

lemma evalRelu_quadReluSelectorHead (m p : ℕ) (i₁ i₂ : Fin m) (j₁ : Fin p)
    (Z : Matrix (Fin m) (Fin p) ℝ) (j : Fin p) :
    (quadReluSelectorHead m p i₁ i₂ j₁).evalRelu Z (0 : Fin 1) j =
      Z i₁ j₁ * relu (Z i₂ j) := by
  have hp : 0 < p := Nat.zero_lt_of_lt j₁.isLt
  simp only [AttentionHead.evalRelu_def, AffineMatLayer.eval_def, quadReluSelectorHead,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_apply, reluMat_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hv : ∀ r : Fin p, (∑ i : Fin m, (if i = i₁ then (1 : ℝ) else 0) * Z i r) = Z i₁ r := by
    intro r
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq : ∀ a : Fin p,
      (∑ i : Fin m, (if a = ⟨0, hp⟩ ∧ i = i₂ then (1 : ℝ) else 0) * Z i j) =
      if a = ⟨0, hp⟩ then Z i₂ j else 0 := by
    intro a
    by_cases ha : a = ⟨0, hp⟩
    · subst ha
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [ha]
  simp_rw [hv, hq]
  have hkq : ∀ r : Fin p,
      (∑ a : Fin p,
        (if a = ⟨0, hp⟩ ∧ r = j₁ then (1 : ℝ) else 0) *
          (if a = ⟨0, hp⟩ then Z i₂ j else 0)) =
      if r = j₁ then Z i₂ j else 0 := by
    intro r
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · by_cases hr : r = j₁ <;> simp [hr]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hkq]
  rw [Finset.sum_eq_single j₁]
  · simp
  · intro r _ hr; simp [hr, relu_def]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma evalMaskedRelu_quadReluSelectorHead (m p : ℕ) (i₁ i₂ : Fin m) (j₁ : Fin p)
    (Z : Matrix (Fin m) (Fin p) ℝ) (j : Fin p) :
    (quadReluSelectorHead m p i₁ i₂ j₁).evalMaskedRelu Z (0 : Fin 1) j =
      if j₁ ≤ j then Z i₁ j₁ * relu (Z i₂ j) else 0 := by
  have hp : 0 < p := Nat.zero_lt_of_lt j₁.isLt
  simp only [AttentionHead.evalMaskedRelu_def, AffineMatLayer.eval_def, quadReluSelectorHead,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_apply, maskedReluMat_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hv : ∀ r : Fin p, (∑ i : Fin m, (if i = i₁ then (1 : ℝ) else 0) * Z i r) = Z i₁ r := by
    intro r
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq : ∀ a : Fin p,
      (∑ i : Fin m, (if a = ⟨0, hp⟩ ∧ i = i₂ then (1 : ℝ) else 0) * Z i j) =
      if a = ⟨0, hp⟩ then Z i₂ j else 0 := by
    intro a
    by_cases ha : a = ⟨0, hp⟩
    · subst ha
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [ha]
  simp_rw [hv, hq]
  have hkq : ∀ r : Fin p,
      (∑ a : Fin p,
        (if a = ⟨0, hp⟩ ∧ r = j₁ then (1 : ℝ) else 0) *
          (if a = ⟨0, hp⟩ then Z i₂ j else 0)) =
      if r = j₁ then Z i₂ j else 0 := by
    intro r
    rw [Finset.sum_eq_single ⟨0, hp⟩]
    · by_cases hr : r = j₁ <;> simp [hr]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hkq]
  rw [Finset.sum_eq_single j₁]
  · by_cases hle : j₁ ≤ j <;> simp [hle]
  · intro r _ hr; simp [hr, relu_def]
  · intro h; exact absurd (Finset.mem_univ _) h

end AttentionHeads

/-! ### Lemma `lem:1layer`: One-Layer Neural Networks as Encoder and Decoder Blocks -/

section OneLayerAsBlocks

/-- Lemma `\label{lem:1layer}`: any one-hidden-layer ReLU neural network
`Φ : ℝ^n → ℝ^{n'}` applied columnwise is realized by a single ReLU encoder block `φ₁ ∘ α₁`
whose feed-forward network `φ₁` is one-hidden-layer. -/
theorem oneLayerNN_is_encoderBlock (p n n' : ℕ) {Φ : NeuralNetwork.ANN}
    (hΦ : IsOneLayerNN Φ) (hin : Φ.inDim = n) (hout : Φ.outDim = n') :
    ∃ B : ReluEncoderBlock p n n',
      B.HasOneLayerFFN ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ,
        B.eval X = Matrix.of fun i j ↦ Φ.realizeAt relu hin hout (fun r ↦ X r j) i := by
  rcases exists_oneLayerNN_params hΦ with ⟨h, W₁, b₁, W₂, b₂, hreal⟩
  let attn : MultiHeadAttention (n * p) n p p 1 :=
    ⟨fun idx ↦
      let ij := finProdFinEquiv.symm idx
      entrySelectorHead n p ij.1 ij.2 ij.2⟩
  let M : Matrix (Fin n) (Fin (n * p * 1)) ℝ :=
    Matrix.of fun i k ↦
      let idx := (finProdFinEquiv.symm k).1
      let ij := finProdFinEquiv.symm idx
      if ij.1 = i then 1 else 0
  let W₁' : Matrix (Fin h) (Fin n) ℝ :=
    Matrix.of fun a (i : Fin n) ↦ W₁ a (i.cast hin.symm)
  let W₂' : Matrix (Fin n') (Fin h) ℝ :=
    Matrix.of fun (i : Fin n') a ↦ W₂ (i.cast hout.symm) a
  let b₂' : Fin n' → ℝ := fun i ↦ b₂ (i.cast hout.symm)
  let ffn := oneLayerCompAffine W₁' b₁ W₂' b₂' M 0
  have hffn_in : ffn.inDim = n * p * 1 := rfl
  have hffn_out : ffn.outDim = n' := rfl
  refine ⟨⟨n * p, p, 1, attn, ffn, hffn_in, hffn_out⟩,
    isOneLayerNN_oneLayerCompAffine _ _ _ _ _ _, fun X ↦ ?_⟩
  ext i j
  simp only [ReluEncoderBlock.eval_def, Matrix.of_apply]
  change (ffn.realize relu (fun k : Fin (n * p * 1) ↦ attn.evalRelu X k j))
    (i.cast (Eq.symm hffn_out)) = _
  rw [realize_oneLayerCompAffine]
  simp only [add_zero]
  have hcol : M.mulVec (fun k : Fin (n * p * 1) ↦ attn.evalRelu X k j) =
      fun r : Fin n ↦ X r j := by
    ext r
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum_eq : (∑ k : Fin (n * p * 1),
        (if (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 = r then (1 : ℝ) else 0) *
          attn.evalRelu X k j) =
        ∑ idx : Fin (n * p),
          (if (finProdFinEquiv.symm idx).1 = r then (1 : ℝ) else 0) *
            (attn.heads idx).evalRelu X (0 : Fin 1) j := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm
        (fun k : Fin (n * p * 1) ↦
          (if (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 = r then (1 : ℝ) else 0) *
            attn.evalRelu X k j)
        (fun s : Fin (n * p) × Fin 1 ↦
          (if (finProdFinEquiv.symm s.1).1 = r then (1 : ℝ) else 0) *
            attn.evalRelu X (finProdFinEquiv s) j)
        (fun k ↦ by simp only [Equiv.apply_symm_apply])]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [MultiHeadAttention.evalRelu_apply]
    rw [hsum_eq]
    rw [Finset.sum_eq_single (finProdFinEquiv (r, j))]
    · simp only [attn, Equiv.symm_apply_apply, ↓reduceIte, one_mul, evalRelu_entrySelectorHead]
    · intro idx _ hne
      have hne' : finProdFinEquiv.symm idx ≠ (r, j) := fun h ↦
        hne (finProdFinEquiv.symm.injective (by simpa using h))
      by_cases h1 : (finProdFinEquiv.symm idx).1 = r
      · have h2 : (finProdFinEquiv.symm idx).2 ≠ j := fun h ↦ hne' (Prod.ext h1 h)
        have hne2 : j ≠ (finProdFinEquiv.symm idx).2 := Ne.symm h2
        simp only [attn, h1, ↓reduceIte, one_mul, evalRelu_entrySelectorHead, hne2]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hcol]
  have hΦ_eval := congrFun (congrFun hreal (castVec hin (fun r ↦ X r j))) (i.cast hout.symm)
  simp only [realizeAt_def, realize_oneLayerNN] at hΦ_eval ⊢
  rw [castVec_apply, hΦ_eval, Pi.add_apply]
  refine @congrArg₂ ℝ ℝ ℝ (· + ·) _ _ _ _ ?_ rfl
  unfold Matrix.mulVec dotProduct W₁' W₂'
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 3
  ext a
  symm
  exact Fintype.sum_equiv (Fin.castOrderIso hin).toEquiv _ _
    (fun s : Fin Φ.inDim ↦ by simp [castVec_apply])

/-- Masked counterpart of `oneLayerNN_is_encoderBlock`: any one-hidden-layer
ReLU neural network `Φ : ℝ^n → ℝ^{n'}` applied columnwise is realized by a single ReLU decoder
block `φ₁ ∘ β₁` whose feed-forward network `φ₁` is one-hidden-layer. -/
theorem oneLayerNN_is_decoderBlock (p n n' : ℕ) {Φ : NeuralNetwork.ANN}
    (hΦ : IsOneLayerNN Φ) (hin : Φ.inDim = n) (hout : Φ.outDim = n') :
    ∃ B : ReluDecoderBlock p n n',
      B.HasOneLayerFFN ∧
      ∀ X : Matrix (Fin n) (Fin p) ℝ,
        B.eval X = Matrix.of fun i j ↦ Φ.realizeAt relu hin hout (fun r ↦ X r j) i := by
  rcases exists_oneLayerNN_params hΦ with ⟨h, W₁, b₁, W₂, b₂, hreal⟩
  let attn : MultiHeadAttention (n * p) n p p 1 :=
    ⟨fun idx ↦
      let ij := finProdFinEquiv.symm idx
      entrySelectorHead n p ij.1 ij.2 ij.2⟩
  let M : Matrix (Fin n) (Fin (n * p * 1)) ℝ :=
    Matrix.of fun i k ↦
      let idx := (finProdFinEquiv.symm k).1
      let ij := finProdFinEquiv.symm idx
      if ij.1 = i then 1 else 0
  let W₁' : Matrix (Fin h) (Fin n) ℝ :=
    Matrix.of fun a (i : Fin n) ↦ W₁ a (i.cast hin.symm)
  let W₂' : Matrix (Fin n') (Fin h) ℝ :=
    Matrix.of fun (i : Fin n') a ↦ W₂ (i.cast hout.symm) a
  let b₂' : Fin n' → ℝ := fun i ↦ b₂ (i.cast hout.symm)
  let ffn := oneLayerCompAffine W₁' b₁ W₂' b₂' M 0
  have hffn_in : ffn.inDim = n * p * 1 := rfl
  have hffn_out : ffn.outDim = n' := rfl
  refine ⟨⟨n * p, p, 1, attn, ffn, hffn_in, hffn_out⟩,
    isOneLayerNN_oneLayerCompAffine _ _ _ _ _ _, fun X ↦ ?_⟩
  ext i j
  simp only [ReluDecoderBlock.eval_def, Matrix.of_apply]
  change (ffn.realize relu (fun k : Fin (n * p * 1) ↦ attn.evalMaskedRelu X k j))
    (i.cast (Eq.symm hffn_out)) = _
  rw [realize_oneLayerCompAffine]
  simp only [add_zero]
  have hcol : M.mulVec (fun k : Fin (n * p * 1) ↦ attn.evalMaskedRelu X k j) =
      fun r : Fin n ↦ X r j := by
    ext r
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hsum_eq : (∑ k : Fin (n * p * 1),
        (if (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 = r then (1 : ℝ) else 0) *
          attn.evalMaskedRelu X k j) =
        ∑ idx : Fin (n * p),
          (if (finProdFinEquiv.symm idx).1 = r then (1 : ℝ) else 0) *
            (attn.heads idx).evalMaskedRelu X (0 : Fin 1) j := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm
        (fun k : Fin (n * p * 1) ↦
          (if (finProdFinEquiv.symm (finProdFinEquiv.symm k).1).1 = r then (1 : ℝ) else 0) *
            attn.evalMaskedRelu X k j)
        (fun s : Fin (n * p) × Fin 1 ↦
          (if (finProdFinEquiv.symm s.1).1 = r then (1 : ℝ) else 0) *
            attn.evalMaskedRelu X (finProdFinEquiv s) j)
        (fun k ↦ by simp only [Equiv.apply_symm_apply])]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [MultiHeadAttention.evalMaskedRelu_apply]
    rw [hsum_eq]
    rw [Finset.sum_eq_single (finProdFinEquiv (r, j))]
    · simp only [attn, Equiv.symm_apply_apply, ↓reduceIte, one_mul,
        evalMaskedRelu_entrySelectorHead, le_refl, and_self]
    · intro idx _ hne
      have hne' : finProdFinEquiv.symm idx ≠ (r, j) := fun h ↦
        hne (finProdFinEquiv.symm.injective (by simpa using h))
      by_cases h1 : (finProdFinEquiv.symm idx).1 = r
      · have h2 : (finProdFinEquiv.symm idx).2 ≠ j := fun h ↦ hne' (Prod.ext h1 h)
        have hne2 : j ≠ (finProdFinEquiv.symm idx).2 := Ne.symm h2
        simp only [attn, h1, ↓reduceIte, one_mul, evalMaskedRelu_entrySelectorHead, hne2,
          and_false]
      · simp only [h1, ↓reduceIte, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hcol]
  have hΦ_eval := congrFun (congrFun hreal (castVec hin (fun r ↦ X r j))) (i.cast hout.symm)
  simp only [realizeAt_def, realize_oneLayerNN] at hΦ_eval ⊢
  rw [castVec_apply, hΦ_eval, Pi.add_apply]
  refine @congrArg₂ ℝ ℝ ℝ (· + ·) _ _ _ _ ?_ rfl
  unfold Matrix.mulVec dotProduct W₁' W₂'
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 3
  ext a
  symm
  exact Fintype.sum_equiv (Fin.castOrderIso hin).toEquiv _ _
    (fun s : Fin Φ.inDim ↦ by simp [castVec_apply])

private lemma snoc_relEncoder {t p d_in k m_out : ℕ}
    (B₁ : ReluEncoderBlock p d_in k) (hB₁ : B₁.HasOneLayerFFN)
    (E : ReluEncoder t p k m_out) (hE : E.HasOneLayerFFNs) :
    ∃ E' : ReluEncoder (t + 1) p d_in m_out,
      E'.HasOneLayerFFNs ∧ ∀ X, E'.eval X = E.eval (B₁.eval X) := by
  revert B₁ hB₁
  induction E with
  | nil =>
    intro B₁ hB₁
    exact ⟨ReluEncoder.cons B₁ ReluEncoder.nil, And.intro hB₁ trivial, fun _ ↦ rfl⟩
  | cons blk rest ih =>
    intro B₁ hB₁
    rcases ih hE.2 B₁ hB₁ with ⟨rest', hrest'1, hrest'eval⟩
    exact ⟨ReluEncoder.cons blk rest', And.intro hE.1 hrest'1, fun X ↦ by
      simp [hrest'eval X]⟩

private lemma snoc_relDecoder {t p d_in k m_out : ℕ}
    (B₁ : ReluDecoderBlock p d_in k) (hB₁ : B₁.HasOneLayerFFN)
    (D : ReluDecoder t p k m_out) (hD : D.HasOneLayerFFNs) :
    ∃ D' : ReluDecoder (t + 1) p d_in m_out,
      D'.HasOneLayerFFNs ∧ ∀ X, D'.eval X = D.eval (B₁.eval X) := by
  revert B₁ hB₁
  induction D with
  | nil =>
    intro B₁ hB₁
    exact ⟨ReluDecoder.cons B₁ ReluDecoder.nil, And.intro hB₁ trivial, fun _ ↦ rfl⟩
  | cons blk rest ih =>
    intro B₁ hB₁
    rcases ih hD.2 B₁ hB₁ with ⟨rest', hrest'1, hrest'eval⟩
    exact ⟨ReluDecoder.cons blk rest', And.intro hD.1 hrest'1, fun X ↦ by
      simp [hrest'eval X]⟩

private lemma cast_relEncoder_len_hasOneLayerFFNs {t₁ t₂ p d_in d_out : ℕ} (h : t₁ = t₂)
    (E : ReluEncoder t₁ p d_in d_out) (hE : E.HasOneLayerFFNs) :
    (h ▸ E).HasOneLayerFFNs := by
  subst h; exact hE

private lemma cast_relEncoder_len_eval {t₁ t₂ p d_in d_out : ℕ} (h : t₁ = t₂)
    (E : ReluEncoder t₁ p d_in d_out) (X : Matrix (Fin d_in) (Fin p) ℝ) :
    (h ▸ E).eval X = E.eval X := by
  subst h; rfl

private lemma cast_relDecoder_len_hasOneLayerFFNs {t₁ t₂ p d_in d_out : ℕ} (h : t₁ = t₂)
    (D : ReluDecoder t₁ p d_in d_out) (hD : D.HasOneLayerFFNs) :
    (h ▸ D).HasOneLayerFFNs := by
  subst h; exact hD

private lemma cast_relDecoder_len_eval {t₁ t₂ p d_in d_out : ℕ} (h : t₁ = t₂)
    (D : ReluDecoder t₁ p d_in d_out) (X : Matrix (Fin d_in) (Fin p) ℝ) :
    (h ▸ D).eval X = D.eval X := by
  subst h; rfl

private lemma annChain_is_encoder (p : ℕ) :
    {d_in d_out : ℕ} → (c : ANNChain d_in d_out) →
    ∃ E : ReluEncoder c.length p d_in d_out,
      E.HasOneLayerFFNs ∧
      ∀ X : Matrix (Fin d_in) (Fin p) ℝ,
        E.eval X = Matrix.of fun i j ↦ c.realize relu (fun r ↦ X r j) i
  | d_in, d_out, .single L => by
    rcases oneLayerNN_is_encoderBlock p d_in d_out
      (isOneLayerNN_oneLayerLinearNN L.weight L.bias) rfl rfl with ⟨B, hB1, hBeval⟩
    refine ⟨ReluEncoder.cons B ReluEncoder.nil, And.intro hB1 trivial, fun X ↦ ?_⟩
    change B.eval X = Matrix.of fun i j ↦ L.eval (fun r ↦ X r j) i
    rw [hBeval X]
    ext i j
    simp only [Matrix.of_apply]
    exact (realizeAt_oneLayerLinearNN L.weight L.bias (fun r ↦ X r j) i).trans rfl
  | d_in, d_out, @ANNChain.cons _ k _ head tail => by
    let Φ₁ : NeuralNetwork.ANN :=
      oneLayerNN head.weight head.bias (1 : Matrix (Fin k) (Fin k) ℝ) 0
    rcases oneLayerNN_is_encoderBlock p d_in k (Φ := Φ₁) rfl rfl rfl with ⟨B₁, hB₁1, hB₁eval⟩
    rcases annChain_is_encoder p tail with ⟨E_tail, hE_tail1, hE_taileval⟩
    rcases snoc_relEncoder B₁ hB₁1 E_tail hE_tail1 with ⟨E_res, hE_res1, hE_reseval⟩
    have hlen : tail.length + 1 = (ANNChain.cons head tail).length :=
      (ANNChain.length_cons head tail).symm
    refine ⟨hlen ▸ E_res, cast_relEncoder_len_hasOneLayerFFNs hlen E_res hE_res1, fun X ↦ ?_⟩
    rw [cast_relEncoder_len_eval hlen E_res X, hE_reseval X, hE_taileval (B₁.eval X)]
    ext i j
    simp only [Matrix.of_apply, ANNChain.realize_cons]
    congr 1
    funext r
    have hr := congrFun (congrFun (hB₁eval X) r) j
    dsimp only [Matrix.of_apply] at hr
    rw [hr]
    have h1 : Φ₁.realizeAt relu rfl rfl (fun s ↦ X s j) r =
        multidimAct relu (head.eval fun s ↦ X s j) r := by
      change ((1 : Matrix (Fin k) (Fin k) ℝ).mulVec
        (multidimAct relu (head.weight.mulVec (fun s ↦ X s j) + head.bias)) + 0) r =
        multidimAct relu (head.weight.mulVec (fun s ↦ X s j) + head.bias) r
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.one_mulVec]
    exact h1

/-- Multi-layer neural networks as ReLU encoders
(`\label{sec:enc}`, remark after `\label{lem:1layer}`):
every multi-layer ReLU neural network `Φ` applied columnwise is realized by a `Φ.length`-layer
ReLU encoder whose feed-forward networks are all one-hidden-layer. -/
theorem ann_is_encoder (p : ℕ) (Φ : NeuralNetwork.ANN) :
    ∃ E : ReluEncoder Φ.length p Φ.inDim Φ.outDim,
      E.HasOneLayerFFNs ∧
      ∀ X : Matrix (Fin Φ.inDim) (Fin p) ℝ,
        E.eval X = matRealizeANN Φ X :=
  annChain_is_encoder p Φ.chain

private lemma annChain_is_decoder (p : ℕ) :
    {d_in d_out : ℕ} → (c : ANNChain d_in d_out) →
    ∃ D : ReluDecoder c.length p d_in d_out,
      D.HasOneLayerFFNs ∧
      ∀ X : Matrix (Fin d_in) (Fin p) ℝ,
        D.eval X = Matrix.of fun i j ↦ c.realize relu (fun r ↦ X r j) i
  | d_in, d_out, .single L => by
    rcases oneLayerNN_is_decoderBlock p d_in d_out
      (isOneLayerNN_oneLayerLinearNN L.weight L.bias) rfl rfl with ⟨B, hB1, hBeval⟩
    refine ⟨ReluDecoder.cons B ReluDecoder.nil, And.intro hB1 trivial, fun X ↦ ?_⟩
    change B.eval X = Matrix.of fun i j ↦ L.eval (fun r ↦ X r j) i
    rw [hBeval X]
    ext i j
    simp only [Matrix.of_apply]
    exact (realizeAt_oneLayerLinearNN L.weight L.bias (fun r ↦ X r j) i).trans rfl
  | d_in, d_out, @ANNChain.cons _ k _ head tail => by
    let Φ₁ : NeuralNetwork.ANN :=
      oneLayerNN head.weight head.bias (1 : Matrix (Fin k) (Fin k) ℝ) 0
    rcases oneLayerNN_is_decoderBlock p d_in k (Φ := Φ₁) rfl rfl rfl with ⟨B₁, hB₁1, hB₁eval⟩
    rcases annChain_is_decoder p tail with ⟨D_tail, hD_tail1, hD_taileval⟩
    rcases snoc_relDecoder B₁ hB₁1 D_tail hD_tail1 with ⟨D_res, hD_res1, hD_reseval⟩
    have hlen : tail.length + 1 = (ANNChain.cons head tail).length :=
      (ANNChain.length_cons head tail).symm
    refine ⟨hlen ▸ D_res, cast_relDecoder_len_hasOneLayerFFNs hlen D_res hD_res1, fun X ↦ ?_⟩
    rw [cast_relDecoder_len_eval hlen D_res X, hD_reseval X, hD_taileval (B₁.eval X)]
    ext i j
    simp only [Matrix.of_apply, ANNChain.realize_cons]
    congr 1
    funext r
    have hr := congrFun (congrFun (hB₁eval X) r) j
    dsimp only [Matrix.of_apply] at hr
    rw [hr]
    have h1 : Φ₁.realizeAt relu rfl rfl (fun s ↦ X s j) r =
        multidimAct relu (head.eval fun s ↦ X s j) r := by
      change ((1 : Matrix (Fin k) (Fin k) ℝ).mulVec
        (multidimAct relu (head.weight.mulVec (fun s ↦ X s j) + head.bias)) + 0) r =
        multidimAct relu (head.weight.mulVec (fun s ↦ X s j) + head.bias) r
      simp only [Pi.add_apply, Pi.zero_apply, add_zero, Matrix.one_mulVec]
    exact h1

/-- Multi-layer neural networks as ReLU decoders: every multi-layer ReLU
neural network `Φ` applied columnwise is realized by a `Φ.length`-layer ReLU decoder whose
feed-forward networks are all one-hidden-layer. -/
theorem ann_is_decoder (p : ℕ) (Φ : NeuralNetwork.ANN) :
    ∃ D : ReluDecoder Φ.length p Φ.inDim Φ.outDim,
      D.HasOneLayerFFNs ∧
      ∀ X : Matrix (Fin Φ.inDim) (Fin p) ℝ,
        D.eval X = matRealizeANN Φ X :=
  annChain_is_decoder p Φ.chain

end OneLayerAsBlocks

end Papers.arxiv_2408_09624
