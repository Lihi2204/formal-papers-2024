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

public import Papers.arxiv_2408_09624.LatticeReduction
public import Papers.arxiv_2408_09624.TransformerDefs

import Mathlib.Data.Nat.Log

/-!
# Equivalence Between ReLU Neural Networks and Degree-1 Splines (`arXiv:2408.09624v1`, Section 4.1)

This module formalizes Theorem `thm:relulinear` of Lai, Lim, and Liu
(*Attention is a smoothed cubic spline*, `arXiv:2408.09624v1`), attributed to Arora, Basu,
Mianjy, and Mukherjee (2018):

1. **Forward direction (`reluANN_isSemialgebraicSpline`, `isSemialgebraicSpline_matRealizeANN`)**:
   Every coordinate of the realization of any feed-forward ReLU neural network
   `Φ : NeuralNetwork.ANN` is a degree-`1` semialgebraic spline
   (`NumericalAnalysis.IsSemialgebraicSpline 1`).
2. **Converse with depth bound (`isSemialgebraicSpline_one_exists_reluANN`)**:
   Every degree-`1` semialgebraic spline `ℓ : (Fin n → ℝ) → ℝ` is realized by a ReLU neural
   network `Φ : NeuralNetwork.ANN` of depth `Φ.length ≤ Nat.clog 2 (n + 1) + 1`, proved via
   Ovchinnikov's max-min affine representation, `(n + 1)`-ary lattice reduction
   (`isSemialgebraicSpline_one_isLinCombSmallMax`), balanced binary-tree `max` networks, and
   `ANN.linearCombRelu`.
3. **Full equivalence (`isSemialgebraicSpline_one_iff_exists_reluANN`)**:
   A function `ℓ : (Fin n → ℝ) → ℝ` is a degree-`1` semialgebraic spline if and only if it is
   realized by a ReLU neural network (equivalently, one of depth at most `Nat.clog 2 (n + 1) + 1`).

## Source correspondence

- `\label{thm:relulinear}`: `reluANN_isSemialgebraicSpline`,
  `isSemialgebraicSpline_one_exists_reluANN`, `isSemialgebraicSpline_one_iff_exists_reluANN`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NeuralNetwork NeuralNetwork.ANN NumericalAnalysis

/-! ### Forward Direction: ReLU Networks Are Degree-1 Semialgebraic Splines -/

section Forward

private lemma affineLayer_eval_isSemialgebraicSpline {d_in d_out : ℕ}
    (L : AffineLayer d_in d_out) (i : Fin d_out) :
    IsSemialgebraicSpline 1 (fun x : Fin d_in → ℝ ↦ L.eval x i) := by
  have hsum : IsSemialgebraicSpline 1
      (fun x : Fin d_in → ℝ ↦ ∑ j : Fin d_in, L.weight i j * x j) := by
    have hfin : ∀ S : Finset (Fin d_in),
        IsSemialgebraicSpline 1 (fun x : Fin d_in → ℝ ↦ ∑ j ∈ S, L.weight i j * x j) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using IsSemialgebraicSpline.of_totalDegree_le
          (0 : MvPolynomial (Fin d_in) ℝ) (by simp)
      | @insert a S' ha ih =>
        have hcoord : IsSemialgebraicSpline 1 (fun x : Fin d_in → ℝ ↦ x a) := by
          simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X a)
            (MvPolynomial.totalDegree_X a).le
        have hterm : IsSemialgebraicSpline 1 (fun x : Fin d_in → ℝ ↦ L.weight i a * x a) :=
          hcoord.smul (L.weight i a)
        have hrew : (fun x : Fin d_in → ℝ ↦ ∑ j ∈ insert a S', L.weight i j * x j) =
            fun x : Fin d_in → ℝ ↦
              L.weight i a * x a + ∑ j ∈ S', L.weight i j * x j := by
          funext x
          exact Finset.sum_insert ha
        rw [hrew]
        exact hterm.add ih
    exact hfin Finset.univ
  have hconst : IsSemialgebraicSpline 1 (fun _ : Fin d_in → ℝ ↦ L.bias i) := by
    simpa using IsSemialgebraicSpline.of_totalDegree_le
      (MvPolynomial.C (L.bias i) : MvPolynomial (Fin d_in) ℝ) (by simp)
  have hrew : (fun x : Fin d_in → ℝ ↦ L.eval x i) =
      fun x : Fin d_in → ℝ ↦ (∑ j : Fin d_in, L.weight i j * x j) + L.bias i := by
    funext x
    simp [AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  rw [hrew]
  exact hsum.add hconst

private lemma annChain_realize_isSemialgebraicSpline :
    {d_in d_out : ℕ} → (c : ANNChain d_in d_out) → (i : Fin d_out) →
    IsSemialgebraicSpline 1 (fun x : Fin d_in → ℝ ↦ c.realize relu x i)
  | _, _, .single L, i => affineLayer_eval_isSemialgebraicSpline L i
  | d_in, _, .cons head tail, i => by
    have htail := annChain_realize_isSemialgebraicSpline tail i
    have hzero : IsSemialgebraicSpline 1 (fun _ : Fin d_in → ℝ ↦ (0 : ℝ)) := by
      simpa using IsSemialgebraicSpline.of_totalDegree_le
        (0 : MvPolynomial (Fin d_in) ℝ) (by simp)
    have hhead : ∀ k, IsSemialgebraicSpline 1
        (fun x : Fin d_in → ℝ ↦ relu (head.weight.mulVec x k + head.bias k)) := fun k ↦ by
      have hk := (affineLayer_eval_isSemialgebraicSpline head k).max hzero
      simpa [AffineLayer.eval_def, relu_def] using hk
    have hrew : (fun x : Fin d_in → ℝ ↦ (ANNChain.cons head tail).realize relu x i) =
        fun x : Fin d_in → ℝ ↦
          tail.realize relu (fun k ↦ relu (head.weight.mulVec x k + head.bias k)) i := rfl
    rw [hrew]
    exact (htail.comp hhead).mono (by omega)

/-- Every coordinate of the realization of a feed-forward ReLU neural network `Φ` is a degree-`1`
semialgebraic spline (`\label{thm:relulinear}`, forward direction). -/
theorem reluANN_isSemialgebraicSpline (Φ : NeuralNetwork.ANN) (i : Fin Φ.outDim) :
    IsSemialgebraicSpline 1 (fun x : Fin Φ.inDim → ℝ ↦ Φ.realize relu x i) :=
  annChain_realize_isSemialgebraicSpline Φ.chain i

/-- Every `(i, j)` matrix entry of a columnwise ReLU neural network `matRealizeANN Φ` is a
degree-`1` semialgebraic spline in the matrix entries `v : Fin Φ.inDim × Fin p → ℝ`. -/
theorem isSemialgebraicSpline_matRealizeANN (Φ : NeuralNetwork.ANN) (p : ℕ)
    (i : Fin Φ.outDim) (j : Fin p) :
    IsSemialgebraicSpline 1
      (fun v : Fin Φ.inDim × Fin p → ℝ ↦
        matRealizeANN Φ (Matrix.of fun r c ↦ v (r, c)) i j) := by
  have hcomp : (fun v : Fin Φ.inDim × Fin p → ℝ ↦
      matRealizeANN Φ (Matrix.of fun r c ↦ v (r, c)) i j) =
      fun v ↦ Φ.realize relu (fun r ↦ v (r, j)) i := rfl
  rw [hcomp]
  have h1 := (reluANN_isSemialgebraicSpline Φ i).comp
    (g := fun (r : Fin Φ.inDim) (v : Fin Φ.inDim × Fin p → ℝ) ↦ v (r, j))
    (fun r ↦ by
      simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X (r, j))
        (MvPolynomial.totalDegree_X (r, j)).le)
  simpa using h1

end Forward

/-! ### Balanced Binary-Tree ReLU Maximization Networks and Depth Bound -/

section BinaryTreeMax

/-- Two-layer ReLU gadget `(u, v) ↦ max u v = relu(u - v) + relu(v) - relu(-v)` of input
dimension `2`, output dimension `1`, hidden width `3`, and depth `2`. -/
private def maxTwoLayerANN : NeuralNetwork.ANN :=
  let W₁ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else -1)
      else if i = 1 then (if j = 0 then 0 else 1)
      else (if j = 0 then 0 else -1)
  let W₂ : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun _ i ↦ if i = 2 then -1 else 1
  oneLayerNN W₁ 0 W₂ 0

private lemma inDim_maxTwoLayerANN : maxTwoLayerANN.inDim = 2 := rfl
private lemma outDim_maxTwoLayerANN : maxTwoLayerANN.outDim = 1 := rfl
private lemma length_maxTwoLayerANN : maxTwoLayerANN.length = 2 := rfl

private lemma realize_maxTwoLayerANN (u v : ℝ) :
    maxTwoLayerANN.realize relu
      (fun b : Fin 2 ↦ if b.val = 0 then u else v) (0 : Fin 1) = max u v := by
  have hformula :
      maxTwoLayerANN.realize relu
        (fun b : Fin 2 ↦ if b.val = 0 then u else v) (0 : Fin 1) =
      relu (u - v) + relu v - relu (-v) := by
    have h02 : (0 : Fin 3) = 2 ↔ False := by decide
    have h10 : (1 : Fin 3) = 0 ↔ False := by decide
    have h12 : (1 : Fin 3) = 2 ↔ False := by decide
    have h20 : (2 : Fin 3) = 0 ↔ False := by decide
    have h21 : (2 : Fin 3) = 1 ↔ False := by decide
    have hf10 : (1 : Fin 2) = 0 ↔ False := by decide
    simp only [maxTwoLayerANN, realize_oneLayerNN, multidimAct_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
      Fin.val_zero, Fin.val_one, Nat.one_ne_zero, h02, h10, h12, h20, h21, hf10, ↓reduceIte,
      relu_def]
    ring_nf
  rw [hformula, relu_def, relu_def, relu_def]
  by_cases huv : v ≤ u
  · have h1 : 0 ≤ u - v := sub_nonneg.mpr huv
    rw [max_eq_left huv, max_eq_left h1]
    by_cases hv : 0 ≤ v
    · have hv' : -v ≤ 0 := neg_nonpos.mpr hv
      rw [max_eq_left hv, max_eq_right hv']; ring
    · push Not at hv
      have hv' : 0 ≤ -v := neg_nonneg.mpr hv.le
      rw [max_eq_right hv.le, max_eq_left hv']; ring
  · push Not at huv
    have h1 : u - v ≤ 0 := sub_nonpos.mpr huv.le
    rw [max_eq_right huv.le, max_eq_right h1]
    by_cases hv : 0 ≤ v
    · have hv' : -v ≤ 0 := neg_nonpos.mpr hv
      rw [max_eq_left hv, max_eq_right hv']; ring
    · push Not at hv
      have hv' : 0 ≤ -v := neg_nonneg.mpr hv.le
      rw [max_eq_right hv.le, max_eq_left hv']; ring

private def pairBranch (Φ₁ Φ₂ : NeuralNetwork.ANN) (b : Fin 2) : NeuralNetwork.ANN :=
  if b = 0 then Φ₁ else Φ₂

private lemma pairBranch_length {L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L) (b : Fin 2) :
    (pairBranch Φ₁ Φ₂ b).length = L := by
  fin_cases b <;> assumption

private lemma pairBranch_inDim {n : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n) (b : Fin 2) :
    (pairBranch Φ₁ Φ₂ b).inDim = n := by
  fin_cases b <;> assumption

private lemma pairBranch_outDim (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) (b : Fin 2) :
    (pairBranch Φ₁ Φ₂ b).outDim = 1 := by
  fin_cases b <;> assumption

private noncomputable def pairParallelANN {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) : NeuralNetwork.ANN :=
  (parallelizeConstInOut L n 1 (pairBranch Φ₁ Φ₂)
    (pairBranch_length Φ₁ Φ₂ hL₁ hL₂)
    (pairBranch_inDim Φ₁ Φ₂ hin₁ hin₂)
    (pairBranch_outDim Φ₁ Φ₂ hout₁ hout₂)).comp
    (extensionANN n 2)
    (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])

private lemma length_pairParallelANN {n L : ℕ} (hpos : 1 ≤ L) (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) :
    (pairParallelANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).length = L := by
  unfold pairParallelANN
  rw [length_comp, length_extensionANN, length_parallelizeConstInOut hpos]
  omega

private lemma realize_pairParallelANN {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1)
    (x : Fin n → ℝ) :
    (pairParallelANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).realize relu x =
      fun b : Fin 2 ↦ if b.val = 0 then
        Φ₁.realizeAt relu hin₁ hout₁ x (0 : Fin 1)
      else Φ₂.realizeAt relu hin₂ hout₂ x (0 : Fin 1) := by
  unfold pairParallelANN
  rw [realize_comp_extensionANN]
  have hcast_ext :
      castVec (by rw [inDim_parallelizeConstInOut, outDim_extensionANN] :
        (parallelizeConstInOut L n 1 (pairBranch Φ₁ Φ₂)
          (pairBranch_length Φ₁ Φ₂ hL₁ hL₂)
          (pairBranch_inDim Φ₁ Φ₂ hin₁ hin₂)
          (pairBranch_outDim Φ₁ Φ₂ hout₁ hout₂)).inDim = (extensionANN n 2).outDim)
        (concatVec fun _ : Fin 2 ↦ x) = concatVec fun _ : Fin 2 ↦ x := by
    ext idx
    rfl
  rw [hcast_ext, realize_parallelizeConstInOut]
  ext b
  fin_cases b
  · have h0 := concatVec_apply
      (fun k : Fin 2 ↦ (pairBranch Φ₁ Φ₂ k).realizeAt relu
        (pairBranch_inDim Φ₁ Φ₂ hin₁ hin₂ k) (pairBranch_outDim Φ₁ Φ₂ hout₁ hout₂ k)
        (blockVec (concatVec (fun _ : Fin 2 ↦ x)) k))
      0 (0 : Fin 1)
    simpa [realizeAt_def, castVec_apply, blockVec_concatVec, pairBranch, finProdFinEquiv] using h0
  · have h1 := concatVec_apply
      (fun k : Fin 2 ↦ (pairBranch Φ₁ Φ₂ k).realizeAt relu
        (pairBranch_inDim Φ₁ Φ₂ hin₁ hin₂ k) (pairBranch_outDim Φ₁ Φ₂ hout₁ hout₂ k)
        (blockVec (concatVec (fun _ : Fin 2 ↦ x)) k))
      1 (0 : Fin 1)
    simpa [realizeAt_def, castVec_apply, blockVec_concatVec, pairBranch, finProdFinEquiv] using h1

private lemma maxPairANN_dim_match {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) :
    maxTwoLayerANN.inDim = (pairParallelANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).outDim := by
  rw [inDim_maxTwoLayerANN, pairParallelANN, outDim_comp, outDim_parallelizeConstInOut]

/-- Pairwise ReLU maximization of two equal-depth networks `Φ₁, Φ₂` with `inDim = n`,
`outDim = 1`, and `length = L` (`1 ≤ L`), producing a network of depth `L + 1`. -/
private noncomputable def maxPairANN {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) : NeuralNetwork.ANN :=
  maxTwoLayerANN.comp (pairParallelANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂)
    (maxPairANN_dim_match Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂)

private lemma inDim_maxPairANN {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) :
    (maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).inDim = n := rfl

private lemma outDim_maxPairANN {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) :
    (maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).outDim = 1 := rfl

private lemma length_maxPairANN {n L : ℕ} (hpos : 1 ≤ L) (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1) :
    (maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).length = L + 1 := by
  unfold maxPairANN
  rw [length_comp, length_maxTwoLayerANN, length_pairParallelANN hpos]
  omega

private lemma realize_maxPairANN_apply {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1)
    (x : Fin n → ℝ) :
    (maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).realize relu x =
      maxTwoLayerANN.realize relu
        (castVec (maxPairANN_dim_match Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂)
          ((pairParallelANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).realize relu x)) :=
  realize_comp maxTwoLayerANN (pairParallelANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂)
    (maxPairANN_dim_match Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂) relu x

private lemma realize_maxPairANN {n L : ℕ} (Φ₁ Φ₂ : NeuralNetwork.ANN)
    (hL₁ : Φ₁.length = L) (hL₂ : Φ₂.length = L)
    (hin₁ : Φ₁.inDim = n) (hin₂ : Φ₂.inDim = n)
    (hout₁ : Φ₁.outDim = 1) (hout₂ : Φ₂.outDim = 1)
    (x : Fin n → ℝ) :
    (maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).realizeAt relu
      (inDim_maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂)
      (outDim_maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂) x (0 : Fin 1) =
      max (Φ₁.realizeAt relu hin₁ hout₁ x (0 : Fin 1))
        (Φ₂.realizeAt relu hin₂ hout₂ x (0 : Fin 1)) := by
  change (maxPairANN Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂).realize relu x (0 : Fin 1) =
    max (Φ₁.realizeAt relu hin₁ hout₁ x (0 : Fin 1))
      (Φ₂.realizeAt relu hin₂ hout₂ x (0 : Fin 1))
  rw [realize_maxPairANN_apply, realize_pairParallelANN]
  have hcast_mid :
      castVec (maxPairANN_dim_match Φ₁ Φ₂ hL₁ hL₂ hin₁ hin₂ hout₁ hout₂)
        (fun b : Fin 2 ↦ if b.val = 0 then
          Φ₁.realizeAt relu hin₁ hout₁ x (0 : Fin 1)
        else Φ₂.realizeAt relu hin₂ hout₂ x (0 : Fin 1)) =
      fun b : Fin 2 ↦ if b.val = 0 then
        Φ₁.realizeAt relu hin₁ hout₁ x (0 : Fin 1)
      else Φ₂.realizeAt relu hin₂ hout₂ x (0 : Fin 1) := by
    ext b
    rfl
  rw [hcast_mid, realize_maxTwoLayerANN]

private lemma clog_two_halves {N : ℕ} (hN : 2 ≤ N) :
    Nat.clog 2 ((N + 1) / 2) + 1 = Nat.clog 2 N ∧
      Nat.clog 2 (N / 2) + 1 ≤ Nat.clog 2 N := by
  set k := Nat.clog 2 ((N + 1) / 2)
  have hle_pow : (N + 1) / 2 ≤ 2 ^ k := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
  have hle1 : Nat.clog 2 N ≤ k + 1 := by
    rw [Nat.clog_le_iff_le_pow (by omega), pow_succ']
    omega
  have hge1 : k + 1 ≤ Nat.clog 2 N := by
    by_cases hk0 : k = 0
    · rw [hk0, zero_add]
      have h0 : 0 < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simp; omega)
      omega
    · have hlt : 2 ^ (k - 1) < (N + 1) / 2 :=
        (Nat.lt_clog_iff_pow_lt (by omega)).mp (by omega)
      have hpow : 2 ^ k < N := by
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [hk_eq, pow_succ']
        omega
      have hltN : k < Nat.clog 2 N := (Nat.lt_clog_iff_pow_lt (by omega)).mpr hpow
      omega
  have h1 : k + 1 = Nat.clog 2 N := le_antisymm hge1 hle1
  have h2 : Nat.clog 2 (N / 2) ≤ k := Nat.clog_mono_right 2 (by omega)
  omega

/-- Balanced binary tree of ReLU `maxPairANN` networks computing `max_{j : Fin (m + 1)} (Ψ j x 0)`
in exact depth `1 + Nat.clog 2 (m + 1)` from single-layer affine networks `Ψ j` (`length = 1`). -/
private lemma exists_treeMaxSingleLayerANN {n : ℕ} :
    ∀ (m : ℕ) (Ψ : Fin (m + 1) → NeuralNetwork.ANN),
      (∀ j, (Ψ j).length = 1) →
      (hin : ∀ j, (Ψ j).inDim = n) →
      (hout : ∀ j, (Ψ j).outDim = 1) →
      ∃ (Φ : NeuralNetwork.ANN) (hinΦ : Φ.inDim = n) (houtΦ : Φ.outDim = 1),
        Φ.length = 1 + Nat.clog 2 (m + 1) ∧
        ∀ x : Fin n → ℝ, Φ.realizeAt relu hinΦ houtΦ x (0 : Fin 1) =
          Finset.univ.sup' Finset.univ_nonempty
            fun j : Fin (m + 1) ↦ (Ψ j).realizeAt relu (hin j) (hout j) x (0 : Fin 1)
  | 0, Ψ, hL, hin, hout =>
    ⟨Ψ 0, hin 0, hout 0, by simp [hL 0], fun x ↦ by
      refine le_antisymm ?_ ?_
      · exact Finset.le_sup'
          (fun j : Fin 1 ↦ (Ψ j).realizeAt relu (hin j) (hout j) x (0 : Fin 1))
          (Finset.mem_univ 0)
      · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
        fin_cases j
        exact le_rfl⟩
  | m + 1, Ψ, hL, hin, hout => by
    let N := m + 2
    let a := (N + 1) / 2
    let b := N / 2
    have ha_pos : 1 ≤ a := by omega
    have hb_pos : 1 ≤ b := by omega
    have ha_lt : a - 1 < m + 1 := by omega
    have hb_lt : b - 1 < m + 1 := by omega
    let Ψ₁ : Fin ((a - 1) + 1) → NeuralNetwork.ANN := fun j ↦ Ψ ⟨j.val, by omega⟩
    let Ψ₂ : Fin ((b - 1) + 1) → NeuralNetwork.ANN := fun j ↦ Ψ ⟨a + j.val, by omega⟩
    rcases exists_treeMaxSingleLayerANN (a - 1) Ψ₁
      (fun j ↦ hL _) (fun j ↦ hin _) (fun j ↦ hout _) with ⟨Φ₁, hin₁, hout₁, hlen₁, hreal₁⟩
    rcases exists_treeMaxSingleLayerANN (b - 1) Ψ₂
      (fun j ↦ hL _) (fun j ↦ hin _) (fun j ↦ hout _) with ⟨Φ₂, hin₂, hout₂, hlen₂, hreal₂⟩
    have hclog := clog_two_halves (N := m + 2) (by omega)
    have ha_eq : a - 1 + 1 = (m + 2 + 1) / 2 := by omega
    have hb_eq : b - 1 + 1 = (m + 2) / 2 := by omega
    let L' := 1 + Nat.clog 2 ((m + 2 + 1) / 2)
    have hΦ₁_le : Φ₁.length ≤ L' := by rw [hlen₁, ha_eq]
    have hΦ₂_le : Φ₂.length ≤ L' := by rw [hlen₂, hb_eq]; dsimp [L']; omega
    let Φ₁' := extendDepth Φ₁ L'
    let Φ₂' := extendDepth Φ₂ L'
    refine ⟨maxPairANN Φ₁' Φ₂'
      (length_extendDepth Φ₁ hΦ₁_le) (length_extendDepth Φ₂ hΦ₂_le)
      (by rw [inDim_extendDepth, hin₁]) (by rw [inDim_extendDepth, hin₂])
      (by rw [outDim_extendDepth, hout₁]) (by rw [outDim_extendDepth, hout₂]),
      inDim_maxPairANN _ _ _ _ _ _ _ _, outDim_maxPairANN _ _ _ _ _ _ _ _, ?_, fun x ↦ ?_⟩
    · rw [length_maxPairANN (by omega)]
      have hm_eq : m + 1 + 1 = m + 2 := rfl
      rw [hm_eq]
      dsimp [L']
      omega
    · rw [realize_maxPairANN]
      have hr₁ : Φ₁'.realizeAt relu (by rw [inDim_extendDepth, hin₁])
          (by rw [outDim_extendDepth, hout₁]) x (0 : Fin 1) =
          Φ₁.realizeAt relu hin₁ hout₁ x (0 : Fin 1) := by
        simp [Φ₁', realize_extendDepth]
      have hr₂ : Φ₂'.realizeAt relu (by rw [inDim_extendDepth, hin₂])
          (by rw [outDim_extendDepth, hout₂]) x (0 : Fin 1) =
          Φ₂.realizeAt relu hin₂ hout₂ x (0 : Fin 1) := by
        simp [Φ₂', realize_extendDepth]
      rw [hr₁, hr₂, hreal₁ x, hreal₂ x]
      refine le_antisymm ?_ ?_
      · refine max_le ?_ ?_
        · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
          exact Finset.le_sup'
            (fun r : Fin (m + 2) ↦ (Ψ r).realizeAt relu (hin r) (hout r) x (0 : Fin 1))
            (Finset.mem_univ ⟨j.val, by omega⟩)
        · refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
          exact Finset.le_sup'
            (fun r : Fin (m + 2) ↦ (Ψ r).realizeAt relu (hin r) (hout r) x (0 : Fin 1))
            (Finset.mem_univ ⟨a + j.val, by omega⟩)
      · refine Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ ?_
        by_cases hra : r.val < a
        · let j : Fin ((a - 1) + 1) := ⟨r.val, by omega⟩
          have hr_eq : (⟨j.val, by omega⟩ : Fin (m + 2)) = r := Fin.ext rfl
          have hterm : (Ψ₁ j).realizeAt relu (hin _) (hout _) x (0 : Fin 1) =
              (Ψ r).realizeAt relu (hin r) (hout r) x (0 : Fin 1) := by
            dsimp [Ψ₁]
          rw [← hterm]
          exact (Finset.le_sup'
            (fun j' : Fin ((a - 1) + 1) ↦ (Ψ₁ j').realizeAt relu (hin _) (hout _) x (0 : Fin 1))
            (Finset.mem_univ j)).trans (le_max_left _ _)
        · let j : Fin ((b - 1) + 1) := ⟨r.val - a, by omega⟩
          have hr_eq : (⟨a + j.val, by omega⟩ : Fin (m + 2)) = r := by
            ext; dsimp [j]; omega
          have hterm : (Ψ₂ j).realizeAt relu (hin _) (hout _) x (0 : Fin 1) =
              (Ψ r).realizeAt relu (hin r) (hout r) x (0 : Fin 1) := by
            dsimp [Ψ₂]; rw [hr_eq]
          rw [← hterm]
          exact (Finset.le_sup'
            (fun j' : Fin ((b - 1) + 1) ↦ (Ψ₂ j').realizeAt relu (hin _) (hout _) x (0 : Fin 1))
            (Finset.mem_univ j)).trans (le_max_right _ _)

private def affineFunctionalANN {n : ℕ} (φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : NeuralNetwork.ANN :=
  affineANN (Matrix.of fun (_ : Fin 1) (s : Fin n) ↦ φ.linear (Pi.single s 1))
    (fun _ : Fin 1 ↦ φ 0)

private lemma realize_affineFunctionalANN {n : ℕ} (φ : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    (affineFunctionalANN φ).realizeAt relu rfl rfl x (0 : Fin 1) = φ x := by
  have hx : x = ∑ s : Fin n, x s • Pi.single s (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : φ x - φ 0 = ∑ s : Fin n, φ.linear (Pi.single s (1 : ℝ)) * x s := by
    conv_lhs => rw [hx]
    have hs : φ ((∑ s : Fin n, x s • Pi.single s (1 : ℝ)) +ᵥ (0 : Fin n → ℝ)) =
        φ.linear (∑ s : Fin n, x s • Pi.single s (1 : ℝ)) +ᵥ φ 0 :=
      φ.map_vadd (0 : Fin n → ℝ) (∑ s : Fin n, x s • Pi.single s (1 : ℝ))
    change φ ((∑ s : Fin n, x s • Pi.single s (1 : ℝ)) + 0) =
      φ.linear (∑ s : Fin n, x s • Pi.single s (1 : ℝ)) + φ 0 at hs
    rw [add_zero] at hs
    rw [hs, add_sub_cancel_right, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hreal : (affineFunctionalANN φ).realizeAt relu rfl rfl x (0 : Fin 1) =
      (∑ s : Fin n, φ.linear (Pi.single s (1 : ℝ)) * x s) + φ 0 := by
    simp [affineFunctionalANN, realize_affineANN, Matrix.mulVec, dotProduct]
  rw [hreal, ← hlin, sub_add_cancel]

/-- Converse direction of Arora–Basu–Mianjy–Mukherjee: every degree-`1`
semialgebraic spline `ℓ : (Fin n → ℝ) → ℝ` is realized by a feed-forward ReLU neural network `Φ`
with depth `Φ.length ≤ Nat.clog 2 (n + 1) + 1`. -/
theorem isSemialgebraicSpline_one_exists_reluANN (n : ℕ) {ℓ : (Fin n → ℝ) → ℝ}
    (hℓ : IsSemialgebraicSpline 1 ℓ) :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = 1),
      Φ.length ≤ Nat.clog 2 (n + 1) + 1 ∧
      ∀ x : Fin n → ℝ, Φ.realizeAt relu hin hout x (0 : Fin 1) = ℓ x := by
  rcases isSemialgebraicSpline_one_isLinCombSmallMax hℓ with ⟨K, c, m, a, hm, hrep⟩
  have htree : ∀ k : Fin K,
      ∃ (Φ : NeuralNetwork.ANN) (hinΦ : Φ.inDim = n) (houtΦ : Φ.outDim = 1),
        Φ.length = 1 + Nat.clog 2 (m k + 1) ∧
        ∀ x : Fin n → ℝ, Φ.realizeAt relu hinΦ houtΦ x (0 : Fin 1) =
          Finset.univ.sup' Finset.univ_nonempty
            fun j : Fin (m k + 1) ↦
              (affineFunctionalANN (a k j)).realizeAt relu rfl rfl x (0 : Fin 1) :=
    fun k ↦ exists_treeMaxSingleLayerANN (m k) (fun j ↦ affineFunctionalANN (a k j))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  choose tree htree_in htree_out htree_len htree_real using htree
  have htree_len_le : ∀ k, (tree k).length ≤ Nat.clog 2 (n + 1) + 1 := fun k ↦ by
    have hmono : Nat.clog 2 (m k + 1) ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (hm k)
    have hk := htree_len k
    omega
  have htree_sup : ∀ k x, (tree k).realizeAt relu (htree_in k) (htree_out k) x (0 : Fin 1) =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a k j x) := fun k x ↦ by
    rw [htree_real k x]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    exact realize_affineFunctionalANN (a k j) x
  refine ⟨linearCombRelu 1 n c tree htree_in htree_out,
    inDim_linearCombRelu 1 n c tree htree_in htree_out,
    outDim_linearCombRelu 1 n c tree htree_in htree_out, ?_, fun x ↦ ?_⟩
  · rw [length_linearCombRelu]
    refine max_le (by omega) ?_
    rw [Finset.sup_le_iff]
    intro k _
    exact htree_len_le k
  · rw [realizeAt_def, castVec_apply]
    erw [castVec_rfl, Fin.cast_refl]
    rw [realize_linearCombRelu]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id_eq, hrep x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [htree_sup k x]

/-- Full equivalence of Arora–Basu–Mianjy–Mukherjee: a function
`ℓ : (Fin n → ℝ) → ℝ` is a degree-`1` semialgebraic spline if and only if it is realized by a
ReLU neural network (equivalently, one of depth at most `Nat.clog 2 (n + 1) + 1`). -/
theorem isSemialgebraicSpline_one_iff_exists_reluANN (n : ℕ) (ℓ : (Fin n → ℝ) → ℝ) :
    IsSemialgebraicSpline 1 ℓ ↔
      ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = 1),
        Φ.length ≤ Nat.clog 2 (n + 1) + 1 ∧
        ∀ x : Fin n → ℝ, Φ.realizeAt relu hin hout x (0 : Fin 1) = ℓ x := by
  constructor
  · exact isSemialgebraicSpline_one_exists_reluANN n
  · rintro ⟨Φ, hin, hout, _, hreal⟩
    have h1 := reluANN_isSemialgebraicSpline Φ ⟨0, by omega⟩
    have hrew : (fun x : Fin n → ℝ ↦ Φ.realizeAt relu hin hout x (0 : Fin 1)) = ℓ := by
      funext x
      exact hreal x
    rw [← hrew]
    have hcomp := h1.comp (g := fun (r : Fin Φ.inDim) (x : Fin n → ℝ) ↦ x (r.cast hin))
      (fun r ↦ by
        simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X (r.cast hin))
          (MvPolynomial.totalDegree_X (r.cast hin)).le)
    simp only [realizeAt_def, castVec_apply]
    exact hcomp.mono (by omega)

end BinaryTreeMax

end Papers.arxiv_2408_09624
