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

public import Papers.arxiv_2408_09624.ReluLinearSplines
public import Papers.arxiv_2408_09624.TransformerDefs

/-!
# Components of a ReLU-Transformer as Semialgebraic Splines (`arXiv:2408.09624v1`, Section 4.1)

This module formalizes Lemma `lem:comp` and Theorem `thm:main1` (`(i)`–`(ix)`), together with
the separate-variable degree remarks and residual-connection extensions, of
Lai, Lim, and Liu (*Attention is a smoothed cubic spline*, `arXiv:2408.09624v1`):

1. **Matrix-variate, matrix-valued splines (`IsMatrixSpline`, `IsBiMatrixSpline`)**: entrywise
   semialgebraic polynomial splines on `Matrix (Fin n) (Fin p) ℝ` and
   `Matrix (Fin n) (Fin p) ℝ × Matrix (Fin r) (Fin p) ℝ`.
2. **Composition and matrix multiplication (`lem:comp` `(i)` and `(ii)`)**:
   - `IsMatrixSpline.comp`: composition of a degree-`k` spline with a degree-`k'` spline has
     degree `k * k'`.
   - `IsMatrixSpline.mul`: matrix product `X ↦ A(X) * B(X)` of splines of degrees `k` and `k'`
     has degree `k + k'`.
3. **Theorem `thm:main1` (`(i)`–`(ix)`)**:
   - `(i)` ReLU attention module `M.evalRelu` is a cubic (`k = 3`) spline
     (`thm1_attention`).
   - `(ii)` Masked ReLU attention module `M.evalMaskedRelu` is a cubic (`k = 3`) spline
     (`thm1_maskedAttention`).
   - `(iii)` Encoder–decoder ReLU attention module `M.evalRelu` is a cubic (`k = 3`) spline
     jointly in `(X, Y)` (`thm1_encDecAttention`), quadratic (`k = 2`) in `X`, and linear
     (`k = 1`) in `Y`.
   - `(iv)` ReLU encoder block `B.eval` (and with residual connection `addSelfResidual B.eval`)
     is a cubic (`k = 3`) spline (`thm1_encoderBlock`, `thm1_encoderBlock_residual`).
   - `(v)` ReLU decoder block `B.eval` (and with residual connection `addSelfResidual B.eval`)
     is a cubic (`k = 3`) spline (`thm1_decoderBlock`, `thm1_decoderBlock_residual`).
   - `(vi)` ReLU encoder–decoder block `B.eval` (and with residual connection
     `addTargetResidual B.eval`) is a quintic (`k = 5`) spline jointly in `(X, Y)`
     (`thm1_encDecBlock`, `thm1_encDecBlock_residual`), quadratic (`k = 2`) in `X`, and cubic
     (`k = 3`) in `Y`.
   - `(vii)` `t`-layer ReLU encoder `E.eval` is a spline of degree `3 ^ t` (`thm1_encoder`).
   - `(viii)` `t`-layer ReLU decoder `D.eval` is a spline of degree `3 ^ t` (`thm1_decoder`).
   - `(ix)` `(s + t)`-layer ReLU transformer `T.eval` is a spline of degree
     `3 ^ (t + s) + 3 ^ t - 3 ^ s` (`thm1_transformer`).

## Source correspondence

- `\label{eq:mat}`: `IsMatrixSpline`, `IsBiMatrixSpline`.
- `\label{lem:comp}` (`\ref{it:comp}`, `\ref{it:mult}`):
  `IsMatrixSpline.comp`, `IsMatrixSpline.mul`.
- `\label{thm:main1}` `(i)`–`(ix)`:
  `thm1_attention`, `thm1_maskedAttention`, `thm1_encDecAttention`, `thm1_encoderBlock`,
  `thm1_decoderBlock`, `thm1_encDecBlock`, `thm1_encoder`, `thm1_decoder`, `thm1_transformer`.
- `\label{sec:norm}`:
  `thm1_encoderBlock_residual`, `thm1_decoderBlock_residual`, `thm1_encDecBlock_residual`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_09624

open NumericalAnalysis

/-! ### Matrix-Variate, Matrix-Valued Semialgebraic Splines -/

section MatrixSplines

/-- A matrix-variate, matrix-valued map `f : ℝ^{n × p} → ℝ^{m × p}` is a *degree-`k` spline* if
each `(i, j)` output entry is a degree-`k` semialgebraic spline in the `n × p` input
coordinates. -/
def IsMatrixSpline {n p m : ℕ} (k : ℕ)
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin p),
    IsSemialgebraicSpline k
      (fun v : Fin n × Fin p → ℝ ↦ f (Matrix.of fun r c ↦ v (r, c)) i j)

/-- A two-matrix-variate, matrix-valued map `f : ℝ^{n × p} × ℝ^{r × p} → ℝ^{m × p}` is a
*degree-`k` spline* if each `(i, j)` output entry is a degree-`k` semialgebraic spline jointly
in `(X, Y)`. -/
def IsBiMatrixSpline {n r p m : ℕ} (k : ℕ)
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin p),
    IsSemialgebraicSpline k
      (fun w : (Fin n × Fin p) ⊕ (Fin r × Fin p) → ℝ ↦
        f (Matrix.of fun a b ↦ w (Sum.inl (a, b)))
          (Matrix.of fun a b ↦ w (Sum.inr (a, b))) i j)

/-- General `σ`-variate matrix-valued degree-`k` spline predicate used to unify single-matrix
and two-matrix composition and matrix-product arguments. -/
def IsParamMatrixSpline {σ : Type*} {m p : ℕ} (k : ℕ)
    (A : (σ → ℝ) → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin p), IsSemialgebraicSpline k (fun x : σ → ℝ ↦ A x i j)

lemma isMatrixSpline_iff_isParamMatrixSpline {n p m k : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) :
    IsMatrixSpline k f ↔
      IsParamMatrixSpline k (fun v : Fin n × Fin p → ℝ ↦ f (Matrix.of fun r c ↦ v (r, c))) :=
  Iff.rfl

lemma isBiMatrixSpline_iff_isParamMatrixSpline {n r p m k : ℕ}
    (f : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin r) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ) :
    IsBiMatrixSpline k f ↔
      IsParamMatrixSpline k (fun w : (Fin n × Fin p) ⊕ (Fin r × Fin p) → ℝ ↦
        f (Matrix.of fun a b ↦ w (Sum.inl (a, b)))
          (Matrix.of fun a b ↦ w (Sum.inr (a, b)))) :=
  Iff.rfl

theorem IsParamMatrixSpline.mono {σ : Type*} {m p k₁ k₂ : ℕ}
    {A : (σ → ℝ) → Matrix (Fin m) (Fin p) ℝ}
    (h : IsParamMatrixSpline k₁ A) (hk : k₁ ≤ k₂) :
    IsParamMatrixSpline k₂ A :=
  fun i j ↦ (h i j).mono hk

theorem IsParamMatrixSpline.add {σ : Type*} {m p k : ℕ}
    {A B : (σ → ℝ) → Matrix (Fin m) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) (hB : IsParamMatrixSpline k B) :
    IsParamMatrixSpline k (fun x ↦ A x + B x) :=
  fun i j ↦ (hA i j).add (hB i j)

theorem IsParamMatrixSpline.transpose {σ : Type*} {m p k : ℕ}
    {A : (σ → ℝ) → Matrix (Fin m) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline k (fun x ↦ Matrix.transpose (A x)) :=
  fun i j ↦ hA j i

private lemma isSemialgebraicSpline_zero {σ : Type*} {k : ℕ} :
    IsSemialgebraicSpline k (fun _ : σ → ℝ ↦ (0 : ℝ)) := by
  simpa using IsSemialgebraicSpline.of_totalDegree_le (0 : MvPolynomial σ ℝ) (by simp)

private lemma isSemialgebraicSpline_const {σ : Type*} {k : ℕ} (c : ℝ) :
    IsSemialgebraicSpline k (fun _ : σ → ℝ ↦ c) := by
  simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.C c) (by simp)

theorem IsParamMatrixSpline.reluMat {σ : Type*} {m p k : ℕ}
    {A : (σ → ℝ) → Matrix (Fin m) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline k (fun x ↦ reluMat (A x)) :=
  fun i j ↦ (hA i j).max isSemialgebraicSpline_zero

theorem IsParamMatrixSpline.maskedReluMat {σ : Type*} {p k : ℕ}
    {A : (σ → ℝ) → Matrix (Fin p) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline k (fun x ↦ Papers.arxiv_2408_09624.maskedReluMat (A x)) := by
  intro i j
  simp only [maskedReluMat_def, Matrix.of_apply]
  split_ifs
  · exact (hA i j).max isSemialgebraicSpline_zero
  · exact isSemialgebraicSpline_zero

/-- Composition of a matrix-valued spline with a parameterized matrix spline
(`\label{lem:comp}\ref{it:comp}`). -/
theorem IsMatrixSpline.comp_param {σ : Type*} {q p m k k' : ℕ}
    {f : Matrix (Fin q) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    {g : (σ → ℝ) → Matrix (Fin q) (Fin p) ℝ}
    (hf : IsMatrixSpline k' f) (hg : IsParamMatrixSpline k g) :
    IsParamMatrixSpline (k * k') (fun x ↦ f (g x)) := by
  intro i j
  let e : Fin q × Fin p ≃ Fin (q * p) := finProdFinEquiv
  let f' : (Fin (q * p) → ℝ) → ℝ :=
    fun u ↦ f (Matrix.of fun r c ↦ u (e (r, c))) i j
  have hf' : IsSemialgebraicSpline k' f' := by
    rcases hf i j with ⟨hfcont, c, ρ, hρ, hfpiece⟩
    have hcont' : Continuous f' := by
      change Continuous ((fun v : Fin q × Fin p → ℝ ↦ f (Matrix.of fun r c ↦ v (r, c)) i j) ∘
        (fun u : Fin (q * p) → ℝ ↦ fun rc : Fin q × Fin p ↦ u (e rc)))
      exact hfcont.comp (continuous_pi fun rc : Fin q × Fin p ↦ continuous_apply (e rc))
    refine ⟨hcont', c, fun r ↦ MvPolynomial.rename e (ρ r), ?_, fun ψ ↦ ?_⟩
    · intro r; exact (MvPolynomial.totalDegree_rename_le _ _).trans (hρ r)
    · rcases hfpiece ψ with ⟨ζ, hζ, hζeq⟩
      refine ⟨MvPolynomial.rename e ζ, (MvPolynomial.totalDegree_rename_le _ _).trans hζ,
        fun u hu ↦ ?_⟩
      have h1 := hζeq (fun rc ↦ u (e rc)) fun r ↦ by
        have hur := hu r
        rw [MvPolynomial.eval_rename] at hur
        exact hur
      dsimp only [f']
      rw [MvPolynomial.eval_rename]
      exact h1
  have hcomp := IsSemialgebraicSpline.comp
    (g := fun idx : Fin (q * p) ↦ fun x : σ → ℝ ↦ g x (e.symm idx).1 (e.symm idx).2)
    (fun idx ↦ hg (e.symm idx).1 (e.symm idx).2) hf'
  have heq : (fun x : σ → ℝ ↦ f (g x) i j) =
      fun x : σ → ℝ ↦ f' (fun idx ↦ g x (e.symm idx).1 (e.symm idx).2) := by
    funext x
    dsimp only [f']
    congr 2
    ext r c
    simp [e]
  rw [heq]
  exact hcomp

/-- Lemma `\label{lem:comp}\ref{it:comp}`: composition of a degree-`k` matrix spline `g` with a
degree-`k'` matrix spline `f` is a spline of degree `k * k'`. -/
theorem IsMatrixSpline.comp {n p q m k k' : ℕ}
    {f : Matrix (Fin q) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ}
    {g : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin q) (Fin p) ℝ}
    (hf : IsMatrixSpline k' f) (hg : IsMatrixSpline k g) :
    IsMatrixSpline (k * k') (fun X ↦ f (g X)) :=
  hf.comp_param hg

/-- Pointwise matrix product of two parameterized matrix splines of degrees `k` and `k'` is a
spline of degree `k + k'` (`\label{lem:comp}\ref{it:mult}`). -/
theorem IsParamMatrixSpline.mul {σ : Type*} {m n p k k' : ℕ}
    {A : (σ → ℝ) → Matrix (Fin m) (Fin n) ℝ}
    {B : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) (hB : IsParamMatrixSpline k' B) :
    IsParamMatrixSpline (k + k') (fun x ↦ A x * B x) := by
  intro i j
  have hfin : ∀ S : Finset (Fin n),
      IsSemialgebraicSpline (k + k') (fun x : σ → ℝ ↦ ∑ l ∈ S, A x i l * B x l j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using (isSemialgebraicSpline_zero (σ := σ) (k := k + k'))
    | @insert a S' ha ih =>
      have hterm := (hA i a).mul (hB a j)
      have hrew : (fun x : σ → ℝ ↦ ∑ l ∈ insert a S', A x i l * B x l j) =
          fun x ↦ A x i a * B x a j + ∑ l ∈ S', A x i l * B x l j := by
        funext x
        exact Finset.sum_insert ha
      rw [hrew]
      exact hterm.add ih
  simpa [Matrix.mul_apply] using hfin Finset.univ

/-- Lemma `\label{lem:comp}\ref{it:mult}`: matrix multiplication of two matrix splines of degrees
`k` and `k'` is a matrix spline of degree `k + k'`. -/
theorem IsMatrixSpline.mul {r s m k k' : ℕ}
    {A : Matrix (Fin r) (Fin s) ℝ → Matrix (Fin m) (Fin s) ℝ}
    {B : Matrix (Fin r) (Fin s) ℝ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsMatrixSpline k A) (hB : IsMatrixSpline k' B) :
    IsMatrixSpline (k + k') (fun X ↦ A X * B X) :=
  IsParamMatrixSpline.mul (σ := Fin r × Fin s) (m := m) (n := s) (p := s) hA hB

end MatrixSplines

/-! ### Theorem 4.1 (`thm:main1`): Transformer Components as Splines -/

section MainTheorem1

private lemma isMatrixSpline_affineMatLayer {n p m : ℕ} (L : AffineMatLayer n p m) :
    IsMatrixSpline 1 L.eval := by
  intro i j
  have hsum : IsSemialgebraicSpline 1
      (fun v : Fin n × Fin p → ℝ ↦ ∑ r : Fin n, L.weight i r * v (r, j)) := by
    have hfin : ∀ S : Finset (Fin n),
        IsSemialgebraicSpline 1 (fun v : Fin n × Fin p → ℝ ↦ ∑ r ∈ S, L.weight i r * v (r, j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using (isSemialgebraicSpline_zero (σ := Fin n × Fin p) (k := 1))
      | @insert a S' ha ih =>
        have hcoord : IsSemialgebraicSpline 1 (fun v : Fin n × Fin p → ℝ ↦ v (a, j)) := by
          simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X (a, j))
            (MvPolynomial.totalDegree_X (a, j)).le
        have hterm := hcoord.smul (L.weight i a)
        have hrew : (fun v : Fin n × Fin p → ℝ ↦ ∑ r ∈ insert a S', L.weight i r * v (r, j)) =
            fun v ↦ L.weight i a * v (a, j) + ∑ r ∈ S', L.weight i r * v (r, j) := by
          funext v; exact Finset.sum_insert ha
        rw [hrew]
        exact hterm.add ih
    exact hfin Finset.univ
  have hconst : IsSemialgebraicSpline 1 (fun _ : Fin n × Fin p → ℝ ↦ L.bias i j) :=
    isSemialgebraicSpline_const (L.bias i j)
  have hrew : (fun v : Fin n × Fin p → ℝ ↦ L.eval (Matrix.of fun r c ↦ v (r, c)) i j) =
      fun v ↦ (∑ r : Fin n, L.weight i r * v (r, j)) + L.bias i j := by
    funext v
    simp [AffineMatLayer.eval_apply]
  rw [hrew]
  exact hsum.add hconst

private lemma isParamMatrixSpline_affineMatLayer {σ : Type*} {n p m k : ℕ}
    (L : AffineMatLayer n p m) {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline k (fun x ↦ L.eval (A x)) := by
  simpa using (isMatrixSpline_affineMatLayer L).comp_param hA

private lemma isParamMatrixSpline_matRealizeANN {σ : Type*} {p k : ℕ}
    (Φ : NeuralNetwork.ANN) {A : (σ → ℝ) → Matrix (Fin Φ.inDim) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline k (fun x ↦ matRealizeANN Φ (A x)) := by
  have h1 : IsMatrixSpline 1 (matRealizeANN Φ (p := p)) :=
    fun i j ↦ isSemialgebraicSpline_matRealizeANN Φ p i j
  simpa using h1.comp_param hA

private lemma isParamMatrixSpline_attentionHead {σ : Type*} {n p d m k : ℕ}
    (H : AttentionHead n p d m) {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline (3 * k) (fun x ↦ H.evalRelu (A x)) := by
  have hQ := isParamMatrixSpline_affineMatLayer H.qLayer hA
  have hK := isParamMatrixSpline_affineMatLayer H.kLayer hA
  have hV := isParamMatrixSpline_affineMatLayer H.vLayer hA
  have hKQ := (hK.transpose.mul hQ).reluMat
  have hV_KQ := hV.mul hKQ
  have hdeg : k + (k + k) = 3 * k := by omega
  simpa [AttentionHead.evalRelu_def, hdeg] using hV_KQ

private lemma isParamMatrixSpline_maskedAttentionHead {σ : Type*} {n p d m k : ℕ}
    (H : AttentionHead n p d m) {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline (3 * k) (fun x ↦ H.evalMaskedRelu (A x)) := by
  have hQ := isParamMatrixSpline_affineMatLayer H.qLayer hA
  have hK := isParamMatrixSpline_affineMatLayer H.kLayer hA
  have hV := isParamMatrixSpline_affineMatLayer H.vLayer hA
  have hKQ := (hK.transpose.mul hQ).maskedReluMat
  have hV_KQ := hV.mul hKQ
  have hdeg : k + (k + k) = 3 * k := by omega
  simpa [AttentionHead.evalMaskedRelu_def, hdeg] using hV_KQ

private lemma isParamMatrixSpline_multiHeadAttention {σ : Type*} {h n p d m k : ℕ}
    (M : MultiHeadAttention h n p d m) {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline (3 * k) (fun x ↦ M.evalRelu (A x)) := by
  intro idx j
  let pIdx := finProdFinEquiv.symm idx
  exact isParamMatrixSpline_attentionHead (M.heads pIdx.1) hA pIdx.2 j

private lemma isParamMatrixSpline_maskedMultiHeadAttention {σ : Type*} {h n p d m k : ℕ}
    (M : MultiHeadAttention h n p d m) {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline (3 * k) (fun x ↦ M.evalMaskedRelu (A x)) := by
  intro idx j
  let pIdx := finProdFinEquiv.symm idx
  exact isParamMatrixSpline_maskedAttentionHead (M.heads pIdx.1) hA pIdx.2 j

private lemma isParamMatrixSpline_encDecAttentionHead {σ : Type*} {n r p d m kX kY : ℕ}
    (H : EncDecAttentionHead n r p d m)
    {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    {B : (σ → ℝ) → Matrix (Fin r) (Fin p) ℝ}
    (hA : IsParamMatrixSpline kX A) (hB : IsParamMatrixSpline kY B) :
    IsParamMatrixSpline (2 * kX + kY) (fun x ↦ H.evalRelu (A x) (B x)) := by
  have hQ := isParamMatrixSpline_affineMatLayer H.qLayer hB
  have hK := isParamMatrixSpline_affineMatLayer H.kLayer hA
  have hV := isParamMatrixSpline_affineMatLayer H.vLayer hA
  have hKQ := (hK.transpose.mul hQ).reluMat
  have hV_KQ := hV.mul hKQ
  have hdeg : kX + (kX + kY) = 2 * kX + kY := by omega
  simpa [EncDecAttentionHead.evalRelu_def, hdeg] using hV_KQ

private lemma isParamMatrixSpline_multiHeadEncDecAttention {σ : Type*} {h n r p d m kX kY : ℕ}
    (M : MultiHeadEncDecAttention h n r p d m)
    {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    {B : (σ → ℝ) → Matrix (Fin r) (Fin p) ℝ}
    (hA : IsParamMatrixSpline kX A) (hB : IsParamMatrixSpline kY B) :
    IsParamMatrixSpline (2 * kX + kY) (fun x ↦ M.evalRelu (A x) (B x)) := by
  intro idx j
  let pIdx := finProdFinEquiv.symm idx
  exact isParamMatrixSpline_encDecAttentionHead (M.heads pIdx.1) hA hB pIdx.2 j

private lemma isParamMatrixSpline_id (n p : ℕ) :
    IsParamMatrixSpline 1
      (fun v : Fin n × Fin p → ℝ ↦ Matrix.of fun r c ↦ v (r, c)) := by
  intro i j
  simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X (i, j))
    (MvPolynomial.totalDegree_X (i, j)).le

private lemma isParamMatrixSpline_biLeft (n r p : ℕ) :
    IsParamMatrixSpline 1
      (fun w : (Fin n × Fin p) ⊕ (Fin r × Fin p) → ℝ ↦
        Matrix.of fun a b ↦ w (Sum.inl (a, b))) := by
  intro i j
  simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X (Sum.inl (i, j)))
    (MvPolynomial.totalDegree_X (Sum.inl (i, j))).le

private lemma isParamMatrixSpline_biRight (n r p : ℕ) :
    IsParamMatrixSpline 1
      (fun w : (Fin n × Fin p) ⊕ (Fin r × Fin p) → ℝ ↦
        Matrix.of fun a b ↦ w (Sum.inr (a, b))) := by
  intro i j
  simpa using IsSemialgebraicSpline.of_totalDegree_le (MvPolynomial.X (Sum.inr (i, j)))
    (MvPolynomial.totalDegree_X (Sum.inr (i, j))).le

/-- Theorem `thm:main1` `(i)`: every multihead ReLU attention module is a cubic (`k = 3`)
spline. -/
theorem thm1_attention {h n p d m : ℕ} (M : MultiHeadAttention h n p d m) :
    IsMatrixSpline 3 M.evalRelu :=
  isParamMatrixSpline_multiHeadAttention M (isParamMatrixSpline_id n p)

/-- Theorem `thm:main1` `(ii)`: every multihead masked ReLU attention module is a cubic (`k = 3`)
spline. -/
theorem thm1_maskedAttention {h n p d m : ℕ} (M : MultiHeadAttention h n p d m) :
    IsMatrixSpline 3 M.evalMaskedRelu :=
  isParamMatrixSpline_maskedMultiHeadAttention M (isParamMatrixSpline_id n p)

/-- Theorem `thm:main1` `(iii)`: every multihead encoder–decoder ReLU attention module is a cubic
(`k = 3`) spline jointly in `(X, Y)`. -/
theorem thm1_encDecAttention {h n r p d m : ℕ} (M : MultiHeadEncDecAttention h n r p d m) :
    IsBiMatrixSpline 3 M.evalRelu :=
  isParamMatrixSpline_multiHeadEncDecAttention M
    (isParamMatrixSpline_biLeft n r p) (isParamMatrixSpline_biRight n r p)

/-- Separate-variable degrees for encoder–decoder attention (`\label{thm:main1}` proof):
`Y ↦ γ(X, Y)` is a linear (`k = 1`) spline for fixed `X`, and `X ↦ γ(X, Y)` is a quadratic
(`k = 2`) spline for fixed `Y`. -/
theorem thm1_encDecAttention_separate {h n r p d m : ℕ} (M : MultiHeadEncDecAttention h n r p d m) :
    (∀ X : Matrix (Fin n) (Fin p) ℝ, IsMatrixSpline 1 (M.evalRelu X)) ∧
    (∀ Y : Matrix (Fin r) (Fin p) ℝ, IsMatrixSpline 2 (fun X ↦ M.evalRelu X Y)) := by
  refine ⟨fun X ↦ ?_, fun Y ↦ ?_⟩
  · have hX : IsParamMatrixSpline 0 (fun _ : Fin r × Fin p → ℝ ↦ X) := fun i j ↦
      isSemialgebraicSpline_const (X i j)
    exact isParamMatrixSpline_multiHeadEncDecAttention M hX (isParamMatrixSpline_id r p)
  · have hY : IsParamMatrixSpline 0 (fun _ : Fin n × Fin p → ℝ ↦ Y) := fun i j ↦
      isSemialgebraicSpline_const (Y i j)
    exact isParamMatrixSpline_multiHeadEncDecAttention M (isParamMatrixSpline_id n p) hY

private lemma isParamMatrixSpline_encoderBlock {σ : Type*} {p n n' k : ℕ}
    (B : ReluEncoderBlock p n n') {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline (3 * k) (fun x ↦ B.eval (A x)) := by
  have hattn := isParamMatrixSpline_multiHeadAttention B.attn hA
  have hcast : IsParamMatrixSpline (3 * k)
      (fun x ↦ Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
        B.attn.evalRelu (A x) (i.cast B.hin) j) :=
    fun i j ↦ hattn (i.cast B.hin) j
  have hffn := isParamMatrixSpline_matRealizeANN B.ffn hcast
  intro i j
  exact hffn (i.cast B.hout.symm) j

/-- Theorem `thm:main1` `(iv)`: every ReLU encoder block is a cubic (`k = 3`) spline. -/
theorem thm1_encoderBlock {p n n' : ℕ} (B : ReluEncoderBlock p n n') :
    IsMatrixSpline 3 B.eval :=
  isParamMatrixSpline_encoderBlock B (isParamMatrixSpline_id n p)

/-- Section 2.10 extension of Theorem `thm:main1` `(iv)`: an encoder block
with a residual connection `addSelfResidual B.eval` remains a cubic (`k = 3`) spline. -/
theorem thm1_encoderBlock_residual {p n : ℕ} (B : ReluEncoderBlock p n n) :
    IsMatrixSpline 3 (addSelfResidual B.eval) :=
  IsParamMatrixSpline.add (thm1_encoderBlock B) ((isParamMatrixSpline_id n p).mono (by omega))

private lemma isParamMatrixSpline_decoderBlock {σ : Type*} {p n n' k : ℕ}
    (B : ReluDecoderBlock p n n') {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    (hA : IsParamMatrixSpline k A) :
    IsParamMatrixSpline (3 * k) (fun x ↦ B.eval (A x)) := by
  have hattn := isParamMatrixSpline_maskedMultiHeadAttention B.maskedAttn hA
  have hcast : IsParamMatrixSpline (3 * k)
      (fun x ↦ Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
        B.maskedAttn.evalMaskedRelu (A x) (i.cast B.hin) j) :=
    fun i j ↦ hattn (i.cast B.hin) j
  have hffn := isParamMatrixSpline_matRealizeANN B.ffn hcast
  intro i j
  exact hffn (i.cast B.hout.symm) j

/-- Theorem `thm:main1` `(v)`: every ReLU decoder block is a cubic (`k = 3`) spline. -/
theorem thm1_decoderBlock {p n n' : ℕ} (B : ReluDecoderBlock p n n') :
    IsMatrixSpline 3 B.eval :=
  isParamMatrixSpline_decoderBlock B (isParamMatrixSpline_id n p)

/-- Section 2.10 extension of Theorem `thm:main1` `(v)`: a decoder block
with a residual connection `addSelfResidual B.eval` remains a cubic (`k = 3`) spline. -/
theorem thm1_decoderBlock_residual {p n : ℕ} (B : ReluDecoderBlock p n n) :
    IsMatrixSpline 3 (addSelfResidual B.eval) :=
  IsParamMatrixSpline.add (thm1_decoderBlock B) ((isParamMatrixSpline_id n p).mono (by omega))

private lemma isParamMatrixSpline_encDecBlock {σ : Type*} {p n r r' kX kY : ℕ}
    (B : ReluEncDecBlock p n r r')
    {A : (σ → ℝ) → Matrix (Fin n) (Fin p) ℝ}
    {C : (σ → ℝ) → Matrix (Fin r) (Fin p) ℝ}
    (hA : IsParamMatrixSpline kX A) (hC : IsParamMatrixSpline kY C) :
    IsParamMatrixSpline (2 * kX + 3 * kY) (fun x ↦ B.eval (A x) (C x)) := by
  have hself := isParamMatrixSpline_maskedMultiHeadAttention B.maskedAttn hC
  have hcross := isParamMatrixSpline_multiHeadEncDecAttention B.encDecAttn hA hself
  have hcast : IsParamMatrixSpline (2 * kX + 3 * kY)
      (fun x ↦ Matrix.of fun (i : Fin B.ffn.inDim) (j : Fin p) ↦
        B.encDecAttn.evalRelu (A x) (B.maskedAttn.evalMaskedRelu (C x)) (i.cast B.hin) j) :=
    fun i j ↦ hcross (i.cast B.hin) j
  have hffn := isParamMatrixSpline_matRealizeANN B.ffn hcast
  intro i j
  exact hffn (i.cast B.hout.symm) j

/-- Theorem `thm:main1` `(vi)`: every ReLU encoder–decoder block is a quintic (`k = 5`) spline
jointly in `(X, Y)`. -/
theorem thm1_encDecBlock {p n r r' : ℕ} (B : ReluEncDecBlock p n r r') :
    IsBiMatrixSpline 5 B.eval :=
  isParamMatrixSpline_encDecBlock B
    (isParamMatrixSpline_biLeft n r p) (isParamMatrixSpline_biRight n r p)

/-- Separate-variable degrees for an encoder–decoder block (`\label{thm:main1}` proof):
`Y ↦ τ(X, Y)` is a cubic (`k = 3`) spline for fixed `X`, and `X ↦ τ(X, Y)` is a quadratic
(`k = 2`) spline for fixed `Y`. -/
theorem thm1_encDecBlock_separate {p n r r' : ℕ} (B : ReluEncDecBlock p n r r') :
    (∀ X : Matrix (Fin n) (Fin p) ℝ, IsMatrixSpline 3 (B.eval X)) ∧
    (∀ Y : Matrix (Fin r) (Fin p) ℝ, IsMatrixSpline 2 (fun X ↦ B.eval X Y)) := by
  refine ⟨fun X ↦ ?_, fun Y ↦ ?_⟩
  · have hX : IsParamMatrixSpline 0 (fun _ : Fin r × Fin p → ℝ ↦ X) := fun i j ↦
      isSemialgebraicSpline_const (X i j)
    exact isParamMatrixSpline_encDecBlock B hX (isParamMatrixSpline_id r p)
  · have hY : IsParamMatrixSpline 0 (fun _ : Fin n × Fin p → ℝ ↦ Y) := fun i j ↦
      isSemialgebraicSpline_const (Y i j)
    exact isParamMatrixSpline_encDecBlock B (isParamMatrixSpline_id n p) hY

/-- Section 2.10 extension of Theorem `thm:main1` `(vi)`: an encoder–decoder
block with a residual connection `addTargetResidual B.eval` remains a quintic (`k = 5`) spline. -/
theorem thm1_encDecBlock_residual {p n r : ℕ} (B : ReluEncDecBlock p n r r) :
    IsBiMatrixSpline 5 (addTargetResidual B.eval) :=
  IsParamMatrixSpline.add (thm1_encDecBlock B) ((isParamMatrixSpline_biRight n r p).mono (by omega))

/-- Theorem `thm:main1` `(vii)`: a `t`-layer ReLU encoder is a spline of degree `3 ^ t`. -/
theorem thm1_encoder : {t p n_in n_out : ℕ} → (E : ReluEncoder t p n_in n_out) →
    IsMatrixSpline (3 ^ t) E.eval
  | 0, p, n, _, .nil => by
    exact isParamMatrixSpline_id n p
  | t + 1, _, _, _, .cons block rest => by
    have hrest := thm1_encoder rest
    have hcomp := isParamMatrixSpline_encoderBlock block hrest
    have hdeg : 3 * 3 ^ t = 3 ^ (t + 1) := by ring
    rw [← hdeg]
    exact hcomp

/-- Theorem `thm:main1` `(viii)`: a `t`-layer ReLU decoder is a spline of degree `3 ^ t`. -/
theorem thm1_decoder : {t p n_in n_out : ℕ} → (D : ReluDecoder t p n_in n_out) →
    IsMatrixSpline (3 ^ t) D.eval
  | 0, p, n, _, .nil => by
    exact isParamMatrixSpline_id n p
  | t + 1, _, _, _, .cons block rest => by
    have hrest := thm1_decoder rest
    have hcomp := isParamMatrixSpline_decoderBlock block hrest
    have hdeg : 3 * 3 ^ t = 3 ^ (t + 1) := by ring
    rw [← hdeg]
    exact hcomp

private lemma isBiMatrixSpline_encDecStack {s p n n_enc r : ℕ} :
    ∀ {t : ℕ} (S : ReluEncDecStack t p n_enc r)
      {E : ((Fin n × Fin p) ⊕ (Fin r × Fin p) → ℝ) → Matrix (Fin n_enc) (Fin p) ℝ},
      IsParamMatrixSpline (3 ^ s) E →
      IsParamMatrixSpline (3 ^ (t + s) + 3 ^ t - 3 ^ s)
        (fun w ↦ S.eval (E w) (Matrix.of fun a b ↦ w (Sum.inr (a, b))))
  | 0, .nil, E, _ => by
    have hdeg : 3 ^ (0 + s) + 3 ^ 0 - 3 ^ s = 1 := by simp
    rw [hdeg]
    exact isParamMatrixSpline_biRight n r p
  | t + 1, .cons block rest, E, hE => by
    have hrest := isBiMatrixSpline_encDecStack (s := s) rest hE
    have hstep := isParamMatrixSpline_encDecBlock block hE hrest
    have hle1 : 3 ^ s ≤ 3 ^ (t + s) := Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : 3 ^ s ≤ 3 ^ (t + 1 + s) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 3 ^ (t + 1 + s) = 3 * 3 ^ (t + s) := by
      rw [show t + 1 + s = (t + s) + 1 by omega, pow_succ']
    have hpow_t : 3 ^ (t + 1) = 3 * 3 ^ t := pow_succ' 3 t
    have hdeg : 2 * 3 ^ s + 3 * (3 ^ (t + s) + 3 ^ t - 3 ^ s) =
        3 ^ (t + 1 + s) + 3 ^ (t + 1) - 3 ^ s := by
      omega
    rw [← hdeg]
    exact hstep

/-- Theorem `thm:main1` `(ix)`: an `(s + t)`-layer ReLU transformer with `s` encoder layers and
`t` encoder–decoder layers is a spline of degree `3 ^ (t + s) + 3 ^ t - 3 ^ s`. -/
theorem thm1_transformer {s t p n n_enc r : ℕ} (T : ReluTransformer s t p n n_enc r) :
    IsBiMatrixSpline (3 ^ (t + s) + 3 ^ t - 3 ^ s) T.eval := by
  have hE : IsParamMatrixSpline (3 ^ s)
      (fun w : (Fin n × Fin p) ⊕ (Fin r × Fin p) → ℝ ↦
        T.encoder.eval (Matrix.of fun a b ↦ w (Sum.inl (a, b)))) :=
    ((thm1_encoder T.encoder).comp_param (isParamMatrixSpline_biLeft n r p)).mono (by omega)
  exact isBiMatrixSpline_encDecStack (s := s) T.decStack hE

end MainTheorem1

end Papers.arxiv_2408_09624
