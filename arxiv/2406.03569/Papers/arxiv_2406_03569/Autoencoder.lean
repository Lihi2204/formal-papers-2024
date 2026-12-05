module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oisín M. Morrison, Federico Pichi, Jan S.
   Hesthaven, "GFN: A graph feedforward network for resolution-invariant reduced operator
   learning in multifidelity applications", arXiv:2406.03569, https://arxiv.org/abs/2406.03569.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2406_03569.Mesh

/-!
# Multi-Layer GFN Autoencoder, Matrix $\ell^\infty$ Norm, and GFN-ROM Losses

This module defines the matrix $\ell^\infty$ operator norm (maximum absolute row sum), hidden
layer stacks, single- and multi-layer Graph Feedforward Network (GFN) autoencoders bridged to
`NeuralNetwork.ANNChain`, and the GFN-ROM training loss functionals of Morrison, Pichi, and
Hesthaven (`arXiv:2406.03569`, Section 5 and Appendix A.1).

## Main declarations

- `Papers.arxiv_2406_03569.matLinftyNorm`: matrix $\ell^\infty$ operator norm via
  `Matrix.linftyOpNormedAddCommGroup`.
- `Papers.arxiv_2406_03569.HiddenStack`: possibly-empty chain of activated `AffineLayer`s with
  `depth`, `eval`, `append`, `weightNormProd`, `absWeightMul`, and `toANNChain`.
- `Papers.arxiv_2406_03569.GFNAutoencoder`, `gfnEncode0`, `gfnEncode`, `gfnDecodeLast`,
  `gfnDecode`, `gfnAutoencode`, `GFNAutoencoder.toANNChain`,
  `GFNAutoencoder.realize_toANNChain`: single- and multi-layer GFN autoencoder (`app:mult_layers`).
- `Papers.arxiv_2406_03569.reconLoss`, `mapLoss`, `totalLoss`: per-example and weighted
  multifidelity GFN-ROM training losses (`sec:GFN-ROM`).

## Source correspondence

From `main.tex` (`arXiv:2406.03569`):

- Section 4.1: `GFNAutoencoder.single`, `gfnEncode0`,
  `gfnDecodeLast`.
- Section 5 (`\label{sec:GFN-ROM}`, lines 493–502): `reconLoss`, `mapLoss`, `totalLoss`.
- Appendix A.1 (`\label{app:mult_layers}`, lines 958–982): `HiddenStack`, `GFNAutoencoder`,
  `gfnEncode`, `gfnDecode`, `gfnAutoencode`, `GFNAutoencoder.toANNChain`.

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes` for paper-wide statement
discrepancies.
-/

public section

namespace Papers.arxiv_2406_03569

open NeuralNetwork
open scoped NNReal

/-! ### Matrix $\ell^\infty$ Operator Norm -/

section MatrixNorm

/-- Matrix $\ell^\infty$ operator norm (maximum absolute row sum) using Mathlib's
`Matrix.linftyOpNormedAddCommGroup`. -/
noncomputable def matLinftyNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  ‖A‖

/-- Characterization of `matLinftyNorm A` as the maximum absolute row sum. -/
theorem matLinftyNorm_eq_sup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matLinftyNorm A = ((Finset.univ : Finset (Fin m)).sup fun i ↦ ∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) := by
  let _ := Matrix.linftyOpNormedAddCommGroup (m := Fin m) (n := Fin n) (α := ℝ)
  exact Matrix.linfty_opNorm_def A

theorem matLinftyNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matLinftyNorm A := by
  rw [matLinftyNorm_eq_sup]
  exact NNReal.coe_nonneg _

/-- Every absolute row sum of `A` is bounded by `matLinftyNorm A`. -/
theorem sum_abs_le_matLinftyNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j : Fin n, |A i j| ≤ matLinftyNorm A := by
  rw [matLinftyNorm_eq_sup]
  have hle : (∑ j : Fin n, ‖A i j‖₊) ≤
      (Finset.univ : Finset (Fin m)).sup (fun r ↦ ∑ j : Fin n, ‖A r j‖₊) :=
    Finset.le_sup (f := fun r ↦ ∑ j : Fin n, ‖A r j‖₊) (Finset.mem_univ i)
  have hcoe : ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤
      (((Finset.univ : Finset (Fin m)).sup (fun r ↦ ∑ j : Fin n, ‖A r j‖₊) : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr hle
  simpa [Real.norm_eq_abs] using hcoe

/-- Upper-bound characterization of `matLinftyNorm A` from row sums. -/
theorem matLinftyNorm_le_of_sum_abs_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hrow : ∀ i : Fin m, ∑ j : Fin n, |A i j| ≤ r) :
    matLinftyNorm A ≤ r := by
  rw [matLinftyNorm_eq_sup]
  have hrnn : (Finset.univ : Finset (Fin m)).sup (fun i ↦ ∑ j : Fin n, ‖A i j‖₊) ≤ ⟨r, hr⟩ := by
    refine Finset.sup_le fun i _ ↦ ?_
    change ((∑ j : Fin n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ r
    simpa [Real.norm_eq_abs] using hrow i
  exact NNReal.coe_le_coe.mpr hrnn

end MatrixNorm

/-! ### Hidden Layer Stacks and Multi-Layer GFN Autoencoder -/

section Autoencoder

/-- A possibly-empty chain of hidden affine layers, each followed by the scalar activation `σ`. -/
inductive HiddenStack : ℕ → ℕ → Type
  /-- Zero hidden layers (identity map on `ℝ^d`). -/
  | nil {d : ℕ} : HiddenStack d d
  /-- Prepend an affine layer `head` before the remaining hidden layers `tail`. -/
  | cons {m k n : ℕ} (head : AffineLayer m k) (tail : HiddenStack k n) : HiddenStack m n

namespace HiddenStack

/-- Number of hidden layers in a `HiddenStack`. -/
def depth : {m n : ℕ} → HiddenStack m n → ℕ
  | _, _, nil => 0
  | _, _, cons _ tail => tail.depth + 1

@[simp]
lemma depth_nil {d : ℕ} : (nil (d := d)).depth = 0 := by rfl

@[simp]
lemma depth_cons {m k n : ℕ} (head : AffineLayer m k) (tail : HiddenStack k n) :
    (cons head tail).depth = tail.depth + 1 := by rfl

/-- Evaluation of a hidden layer stack with pointwise activation `σ : ℝ → ℝ`. -/
def eval : {m n : ℕ} → HiddenStack m n → (ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, nil, _, x => x
  | _, _, cons head tail, σ, x => tail.eval σ (multidimAct σ (head.eval x))

@[simp]
lemma eval_nil {d : ℕ} (σ : ℝ → ℝ) (x : Fin d → ℝ) :
    (nil (d := d)).eval σ x = x := by rfl

@[simp]
lemma eval_cons {m k n : ℕ} (head : AffineLayer m k) (tail : HiddenStack k n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (cons head tail).eval σ x = tail.eval σ (multidimAct σ (head.eval x)) := by rfl

/-- Sequential composition of two compatible hidden stacks. -/
def append : {m k n : ℕ} → HiddenStack m k → HiddenStack k n → HiddenStack m n
  | _, _, _, nil, s₂ => s₂
  | _, _, _, cons head tail, s₂ => cons head (tail.append s₂)

@[simp]
lemma append_nil_left {m n : ℕ} (s : HiddenStack m n) :
    (nil (d := m)).append s = s := by rfl

@[simp]
lemma append_cons {m r k n : ℕ} (head : AffineLayer m r) (tail : HiddenStack r k)
    (s₂ : HiddenStack k n) :
    (cons head tail).append s₂ = cons head (tail.append s₂) := by rfl

@[simp]
lemma depth_append {m k n : ℕ} (s₁ : HiddenStack m k) (s₂ : HiddenStack k n) :
    (s₁.append s₂).depth = s₁.depth + s₂.depth := by
  induction s₁ with
  | nil => simp
  | cons head tail ih =>
    simp [ih]
    omega

@[simp]
lemma eval_append {m k n : ℕ} (s₁ : HiddenStack m k) (s₂ : HiddenStack k n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (s₁.append s₂).eval σ x = s₂.eval σ (s₁.eval σ x) := by
  induction s₁ with
  | nil => rfl
  | cons head tail ih =>
    simpa only [append_cons, eval_cons] using ih s₂ (multidimAct σ (head.eval x))

/-- Product `∏_p ‖W^{(p)}‖_∞` of the $\ell^\infty$ operator norms of all layers in the stack. -/
noncomputable def weightNormProd : {m n : ℕ} → HiddenStack m n → ℝ
  | _, _, nil => 1
  | _, _, cons head tail => matLinftyNorm head.weight * tail.weightNormProd

@[simp]
lemma weightNormProd_nil {d : ℕ} : (nil (d := d)).weightNormProd = 1 := by rfl

@[simp]
lemma weightNormProd_cons {m k n : ℕ} (head : AffineLayer m k) (tail : HiddenStack k n) :
    (cons head tail).weightNormProd = matLinftyNorm head.weight * tail.weightNormProd := by rfl

theorem weightNormProd_nonneg {m n : ℕ} (s : HiddenStack m n) :
    0 ≤ s.weightNormProd := by
  induction s with
  | nil => exact zero_le_one
  | cons head tail ih => exact mul_nonneg (matLinftyNorm_nonneg head.weight) ih

@[simp]
lemma weightNormProd_append {m k n : ℕ} (s₁ : HiddenStack m k) (s₂ : HiddenStack k n) :
    (s₁.append s₂).weightNormProd = s₁.weightNormProd * s₂.weightNormProd := by
  induction s₁ with
  | nil => simp
  | cons head tail ih => simp [ih, mul_assoc]

/-- Propagation of nonnegative entrywise bounds through the absolute weight matrices of `s`. -/
def absWeightMul : {m n : ℕ} → HiddenStack m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, nil, v => v
  | _, _, cons head tail, v => tail.absWeightMul (fun i ↦ ∑ j, |head.weight i j| * v j)

@[simp]
lemma absWeightMul_nil {d : ℕ} (v : Fin d → ℝ) :
    (nil (d := d)).absWeightMul v = v := by rfl

@[simp]
lemma absWeightMul_cons {m k n : ℕ} (head : AffineLayer m k) (tail : HiddenStack k n)
    (v : Fin m → ℝ) :
    (cons head tail).absWeightMul v =
      tail.absWeightMul (fun i ↦ ∑ j, |head.weight i j| * v j) := by rfl

@[simp]
lemma absWeightMul_append {m k n : ℕ} (s₁ : HiddenStack m k) (s₂ : HiddenStack k n)
    (v : Fin m → ℝ) :
    (s₁.append s₂).absWeightMul v = s₂.absWeightMul (s₁.absWeightMul v) := by
  induction s₁ with
  | nil => rfl
  | cons head tail ih =>
    simpa only [append_cons, absWeightMul_cons] using ih s₂ _

theorem absWeightMul_nonneg {m n : ℕ} (s : HiddenStack m n) {v : Fin m → ℝ}
    (hv : ∀ j, 0 ≤ v j) (i : Fin n) : 0 ≤ s.absWeightMul v i := by
  induction s with
  | nil => exact hv i
  | cons head tail ih =>
    exact ih (fun r ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hv j)) i

/-- Entrywise absolute-weight propagation is bounded by `weightNormProd * M`. -/
theorem absWeightMul_le_weightNormProd {m n : ℕ} (s : HiddenStack m n) {v : Fin m → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ M) (i : Fin n) :
    s.absWeightMul v i ≤ s.weightNormProd * M := by
  induction s generalizing M with
  | nil =>
    simpa using (hv i).2
  | cons head tail ih =>
    have hstep : ∀ r, 0 ≤ (∑ j, |head.weight r j| * v j) ∧
        (∑ j, |head.weight r j| * v j) ≤ matLinftyNorm head.weight * M := by
      intro r
      refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hv j).1, ?_⟩
      calc ∑ j, |head.weight r j| * v j
          ≤ ∑ j, |head.weight r j| * M :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j).2 (abs_nonneg _)
        _ = (∑ j, |head.weight r j|) * M := (Finset.sum_mul ..).symm
        _ ≤ matLinftyNorm head.weight * M :=
            mul_le_mul_of_nonneg_right (sum_abs_le_matLinftyNorm head.weight r) hM
    have hres := ih (mul_nonneg (matLinftyNorm_nonneg head.weight) hM) hstep i
    simpa [mul_assoc, mul_left_comm] using hres

/-- Convert a hidden stack followed by an affine output layer into a canonical `ANNChain`. -/
def toANNChain : {m k n : ℕ} → HiddenStack m k → AffineLayer k n → ANNChain m n
  | _, _, _, nil, last => ANNChain.single last
  | _, _, _, cons head tail, last => ANNChain.cons head (tail.toANNChain last)

@[simp]
theorem realize_toANNChain {m k n : ℕ} (s : HiddenStack m k) (last : AffineLayer k n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (s.toANNChain last).realize σ x = last.eval (s.eval σ x) := by
  induction s with
  | nil => rfl
  | cons head tail ih =>
    simpa only [toANNChain, ANNChain.realize_cons, eval_cons] using
      ih last (multidimAct σ (head.eval x))

end HiddenStack

/-- Multi-layer Graph Feedforward Network (GFN) autoencoder with weights defined on a reference
mesh of size `N_o`, first encoder output width `L₁`, latent dimension `L`, and final hidden
decoder width `L_d` (Appendix A.1, `app:mult_layers`). -/
@[ext]
structure GFNAutoencoder (N_o L₁ L L_d : ℕ) where
  /-- First encoder affine layer interacting directly with the mesh `M_o`. -/
  encFirst : AffineLayer N_o L₁
  /-- Remaining `P` hidden encoder layers (`enc_{P⋯1}`). -/
  encHidden : HiddenStack L₁ L
  /-- Hidden decoder layers (`dec_{Q⋯P+1}`). -/
  decHidden : HiddenStack L L_d
  /-- Final affine decoder output layer interacting directly with the mesh `M_o`. -/
  decLast : AffineLayer L_d N_o

/-- Construct a single-layer GFN autoencoder (`P = 0`, `Q = 0`). -/
def GFNAutoencoder.single {N_o L : ℕ} (enc : AffineLayer N_o L) (dec : AffineLayer L N_o) :
    GFNAutoencoder N_o L L L :=
  ⟨enc, HiddenStack.nil, HiddenStack.nil, dec⟩

@[simp]
lemma GFNAutoencoder.single_encFirst {N_o L : ℕ} (enc : AffineLayer N_o L)
    (dec : AffineLayer L N_o) : (GFNAutoencoder.single enc dec).encFirst = enc := by rfl

@[simp]
lemma GFNAutoencoder.single_encHidden {N_o L : ℕ} (enc : AffineLayer N_o L)
    (dec : AffineLayer L N_o) :
    (GFNAutoencoder.single enc dec).encHidden = HiddenStack.nil := by rfl

@[simp]
lemma GFNAutoencoder.single_decHidden {N_o L : ℕ} (enc : AffineLayer N_o L)
    (dec : AffineLayer L N_o) :
    (GFNAutoencoder.single enc dec).decHidden = HiddenStack.nil := by rfl

@[simp]
lemma GFNAutoencoder.single_decLast {N_o L : ℕ} (enc : AffineLayer N_o L)
    (dec : AffineLayer L N_o) : (GFNAutoencoder.single enc dec).decLast = dec := by rfl

/-- Number `P` of hidden encoder layers after `enc_0`. -/
def GFNAutoencoder.encDepth {N_o L₁ L L_d : ℕ} (ae : GFNAutoencoder N_o L₁ L L_d) : ℕ :=
  ae.encHidden.depth

/-- Total number `Q` of hidden layers across encoder and decoder
(excluding `enc_0` and `dec_{Q+1}`). -/
def GFNAutoencoder.totalHiddenDepth {N_o L₁ L L_d : ℕ} (ae : GFNAutoencoder N_o L₁ L L_d) : ℕ :=
  ae.encHidden.depth + ae.decHidden.depth

lemma GFNAutoencoder.encDepth_def {N_o L₁ L L_d : ℕ} (ae : GFNAutoencoder N_o L₁ L L_d) :
    ae.encDepth = ae.encHidden.depth := by rfl

lemma GFNAutoencoder.totalHiddenDepth_def {N_o L₁ L L_d : ℕ}
    (ae : GFNAutoencoder N_o L₁ L L_d) :
    ae.totalHiddenDepth = ae.encHidden.depth + ae.decHidden.depth := by rfl

section AutoencoderEval

variable {X : Type*} [MetricSpace X] {N_o N_n L₁ L L_d : ℕ}

/-- First encoder layer `enc_0^{M_o → M_n}` with GFN-transformed weights and activation `σ`. -/
noncomputable def gfnEncode0 (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L₁) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) : Fin L₁ → ℝ :=
  multidimAct σ ((gfnEncLayer M_o M_n enc).eval u)

lemma gfnEncode0_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L₁) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) (i : Fin L₁) :
    gfnEncode0 M_o M_n enc σ u i =
      σ (∑ j : Fin N_n, gfnEncWeight M_o M_n enc.weight i j * u j + enc.bias i) := by
  simp [gfnEncode0, multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Full GFN encoder `enc^{M_o → M_n} = enc_{P⋯1} ∘ enc_0^{M_o → M_n}`. -/
noncomputable def gfnEncode (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) : Fin L → ℝ :=
  ae.encHidden.eval σ (gfnEncode0 M_o M_n ae.encFirst σ u)

lemma gfnEncode_def (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    gfnEncode M_o M_n ae σ u = ae.encHidden.eval σ (gfnEncode0 M_o M_n ae.encFirst σ u) := by rfl

@[simp]
lemma gfnEncode_single (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) (dec : AffineLayer L N_o) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    gfnEncode M_o M_n (GFNAutoencoder.single enc dec) σ u = gfnEncode0 M_o M_n enc σ u := by rfl

/-- Final affine decoder layer `dec_{Q+1}^{M_o → M_n}` with GFN-transformed weights and biases. -/
noncomputable def gfnDecodeLast (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L_d N_o) (x : Fin L_d → ℝ) : Fin N_n → ℝ :=
  (gfnDecLayer M_o M_n dec).eval x

lemma gfnDecodeLast_apply (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (dec : AffineLayer L_d N_o) (x : Fin L_d → ℝ) (i : Fin N_n) :
    gfnDecodeLast M_o M_n dec x i =
      ∑ j : Fin L_d, gfnDecWeight M_o M_n dec.weight i j * x j +
        gfnDecBias M_o M_n dec.bias i := by
  simp [gfnDecodeLast, AffineLayer.eval_apply, Matrix.mulVec, dotProduct]

/-- Full GFN decoder `dec^{M_o → M_n} = dec_{Q+1}^{M_o → M_n} ∘ dec_{Q⋯P+1}`. -/
noncomputable def gfnDecode (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (z : Fin L → ℝ) : Fin N_n → ℝ :=
  gfnDecodeLast M_o M_n ae.decLast (ae.decHidden.eval σ z)

lemma gfnDecode_def (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (z : Fin L → ℝ) :
    gfnDecode M_o M_n ae σ z = gfnDecodeLast M_o M_n ae.decLast (ae.decHidden.eval σ z) := by rfl

@[simp]
lemma gfnDecode_single (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (enc : AffineLayer N_o L) (dec : AffineLayer L N_o) (σ : ℝ → ℝ) (z : Fin L → ℝ) :
    gfnDecode M_o M_n (GFNAutoencoder.single enc dec) σ z = gfnDecodeLast M_o M_n dec z := by rfl

/-- Full GFN autoencoder `dec^{M_o → M_n} ∘ enc^{M_o → M_n}`. -/
noncomputable def gfnAutoencode (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) : Fin N_n → ℝ :=
  gfnDecode M_o M_n ae σ (gfnEncode M_o M_n ae σ u)

lemma gfnAutoencode_def (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    gfnAutoencode M_o M_n ae σ u = gfnDecode M_o M_n ae σ (gfnEncode M_o M_n ae σ u) := by rfl

/-- View the GFN-transformed autoencoder on `M_n` as a canonical `NeuralNetwork.ANNChain`. -/
noncomputable def GFNAutoencoder.toANNChain (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) : ANNChain N_n N_n :=
  ANNChain.cons (gfnEncLayer M_o M_n ae.encFirst)
    ((ae.encHidden.append ae.decHidden).toANNChain (gfnDecLayer M_o M_n ae.decLast))

/-- The realization of `ae.toANNChain M_o M_n` equals `gfnAutoencode M_o M_n ae`. -/
theorem GFNAutoencoder.realize_toANNChain (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    (ae.toANNChain M_o M_n).realize σ u = gfnAutoencode M_o M_n ae σ u := by
  simp [GFNAutoencoder.toANNChain, gfnAutoencode, gfnDecode, gfnDecodeLast, gfnEncode, gfnEncode0]

/-! ### GFN-ROM Loss Functions -/

/-- Per-example GFN-ROM reconstruction loss on mesh `M_n` (Section 5, `sec:GFN-ROM`). -/
noncomputable def reconLoss (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) : ℝ :=
  (1 / (N_n : ℝ)) * ∑ i : Fin N_n, (gfnAutoencode M_o M_n ae σ u i - u i) ^ 2

lemma reconLoss_def (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (σ : ℝ → ℝ) (u : Fin N_n → ℝ) :
    reconLoss M_o M_n ae σ u =
      (1 / (N_n : ℝ)) * ∑ i : Fin N_n, (gfnAutoencode M_o M_n ae σ u i - u i) ^ 2 := by rfl

/-- Per-example GFN-ROM mapper loss comparing encoded snapshot and mapper output in latent space. -/
noncomputable def mapLoss {P : Type*} (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (μ : P) (u : Fin N_n → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ i : Fin L, (gfnEncode M_o M_n ae σ u i - mapper μ i) ^ 2

lemma mapLoss_def {P : Type*} (M_o : Mesh X N_o) (M_n : Mesh X N_n)
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (μ : P) (u : Fin N_n → ℝ) :
    mapLoss M_o M_n ae mapper σ μ u =
      (1 / (L : ℝ)) * ∑ i : Fin L, (gfnEncode M_o M_n ae σ u i - mapper μ i) ^ 2 := by rfl

/-- Overall weighted multifidelity GFN-ROM training loss over `T` samples on possibly distinct
meshes `M_t` with mapper weight hyperparameter `ω` (Section 5, `sec:GFN-ROM`). -/
noncomputable def totalLoss {P : Type*} {T : ℕ} (M_o : Mesh X N_o)
    (N_t : Fin T → ℕ) (M_t : ∀ t : Fin T, Mesh X (N_t t))
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (ω : ℝ) (μ_t : Fin T → P) (u_t : ∀ t : Fin T, Fin (N_t t) → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T,
    ((N_t t : ℝ) / ∑ s : Fin T, (N_t s : ℝ)) *
      (reconLoss M_o (M_t t) ae σ (u_t t) + ω * mapLoss M_o (M_t t) ae mapper σ (μ_t t) (u_t t))

lemma totalLoss_def {P : Type*} {T : ℕ} (M_o : Mesh X N_o)
    (N_t : Fin T → ℕ) (M_t : ∀ t : Fin T, Mesh X (N_t t))
    (ae : GFNAutoencoder N_o L₁ L L_d) (mapper : P → Fin L → ℝ) (σ : ℝ → ℝ)
    (ω : ℝ) (μ_t : Fin T → P) (u_t : ∀ t : Fin T, Fin (N_t t) → ℝ) :
    totalLoss M_o N_t M_t ae mapper σ ω μ_t u_t =
      (1 / (T : ℝ)) * ∑ t : Fin T,
        ((N_t t : ℝ) / ∑ s : Fin T, (N_t s : ℝ)) *
          (reconLoss M_o (M_t t) ae σ (u_t t) +
            ω * mapLoss M_o (M_t t) ae mapper σ (μ_t t) (u_t t)) := by rfl

end AutoencoderEval

end Autoencoder

end Papers.arxiv_2406_03569
