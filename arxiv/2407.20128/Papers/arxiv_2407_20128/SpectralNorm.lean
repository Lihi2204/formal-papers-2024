module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.CirculantFourier
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.OperatorNormSchur
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectral Norm Bounds for Zero-Sum Polymatrix Games

Formalizes the spectral-norm (`ℓ²` operator norm) bounds and graph examples from
Faizal, Ozdaglar, and Wainwright (`arXiv:2407.20128`): two-player block norm, Kronecker
factorization and uniform-edge games, Schur `ℓ¹`/`ℓ∞` and block bounds,
star-connected skew graphs, skew-symmetric `k`-regular circulants and
contiguous ring graphs, mixed weak/strong
edge bounds, and the circulant counterexample witness `erratum_circulant_eig_lb_and_omega_k`.
-/

namespace Papers.arxiv_2407_20128

private def paley7Z : Fin 7 → ℤ := ![0, 1, 1, -1, 1, -1, -1]

noncomputable section

open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator RealInnerProductSpace
open Finset

public section

/-! ### 1. Operator-Norm Helpers and Two-Player Block Matrix Norm -/

section HelpersAndTwoPlayer

universe u

private lemma l2_opNorm_le_of_mulVec_sq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : EuclideanSpace 𝕜 n, ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ c ^ 2 * ‖x‖ ^ 2) :
    ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow]; exact h x

private lemma l2_opNorm_mulVec_sq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (A.l2_opNorm_mulVec x)

private lemma euclideanSpace_norm_sq_real {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = ∑ i : n, (x.ofLp i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma l2_opNorm_transpose_real {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

private lemma sum_le_card_mul_of_imp {α : Type*} [Fintype α] {g : α → ℝ} {p : α → Prop}
    [DecidablePred p] {d : ℕ} {C : ℝ} (hC : 0 ≤ C) (hg0 : ∀ x, ¬p x → g x = 0)
    (hg : ∀ x, g x ≤ C) (hcard : (Finset.univ.filter p).card ≤ d) :
    ∑ x : α, g x ≤ (d : ℝ) * C := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p,
    Finset.sum_eq_zero fun x hx ↦ hg0 x (Finset.mem_filter.mp hx).2, add_zero]
  exact (Finset.sum_le_sum fun x _ ↦ hg x).trans <| by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hC

private lemma sum_mul_sq_le_weighted {α : Type*} (s : Finset α) {w x : α → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (x i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * x i)
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  · congr 1 <;> exact Finset.sum_congr rfl fun i hi ↦ by simp [mul_pow, Real.sq_sqrt (hw i hi)]

private lemma l2_opNorm_reindex_le {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix m n ℝ) : ‖Matrix.reindex e₁ e₂ M‖ ≤ ‖M‖ := by
  refine l2_opNorm_le_of_mulVec_sq (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ x.ofLp (e₂ j)
  have hy : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [euclideanSpace_norm_sq_real, y] using Fintype.sum_equiv e₂
      (fun j ↦ (x.ofLp (e₂ j)) ^ 2) (fun j' ↦ (x.ofLp j') ^ 2) fun _ ↦ rfl
  have hmul : ‖WithLp.toLp 2 ((Matrix.reindex e₁ e₂ M) *ᵥ x.ofLp)‖ ^ 2 =
      ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖ ^ 2 := by
    rw [euclideanSpace_norm_sq_real, euclideanSpace_norm_sq_real]
    refine (Fintype.sum_equiv e₁ _ _ fun i ↦ congrArg (· ^ 2) ?_).symm
    simpa [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, y] using Fintype.sum_equiv e₂
      (fun j ↦ M i j * x.ofLp (e₂ j)) (fun j' ↦ M i (e₂.symm j') * x.ofLp j') fun j ↦ by simp
  rw [hmul, ← hy]; exact l2_opNorm_mulVec_sq M y

/-- Reindexing rows and columns of a real matrix preserves its Euclidean operator norm. -/
theorem l2_opNorm_reindex {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n]
    [Fintype n'] [DecidableEq n] [DecidableEq n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix m n ℝ) : ‖Matrix.reindex e₁ e₂ M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e₁ e₂ M) ?_
  have hinv : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ M) = M := by ext i j; simp
  conv_lhs => rw [← hinv]
  exact l2_opNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ M)

/-- Spectral norm of the two-player zero-sum block matrix:
`‖[0, Rbar; -Rbarᵀ, 0]‖ = ‖Rbar‖`. -/
theorem l2_opNorm_twoPlayerBlockMatrix {B₁ B₂ : Type u} [Fintype B₁] [Fintype B₂]
    [DecidableEq B₁] [DecidableEq B₂] (Rbar : Matrix B₁ B₂ ℝ) :
    ‖twoPlayerBlockMatrix Rbar‖ = ‖Rbar‖ := by
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_mulVec_sq (norm_nonneg Rbar) fun v ↦ ?_
    let v₀ : EuclideanSpace ℝ B₁ := WithLp.toLp 2 fun a ↦ v.ofLp ⟨0, a⟩
    let v₁ : EuclideanSpace ℝ B₂ := WithLp.toLp 2 fun b ↦ v.ofLp ⟨1, b⟩
    have hv : ‖v‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_real, Fintype.sum_sigma, Fin.sum_univ_two,
        euclideanSpace_norm_sq_real, euclideanSpace_norm_sq_real]
      rfl
    have h0 (a : B₁) :
        ((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨0, a⟩ = (Rbar *ᵥ v₁.ofLp) a := by
      rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Matrix.mulVec_apply, dotProduct]
      have hz : ∑ x : TwoPlayerAction B₁ B₂ 0,
          twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨0, x⟩ * v.ofLp ⟨0, x⟩ = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [twoPlayerBlockMatrix_zero_zero Rbar a x, zero_mul]
      change (∑ x : TwoPlayerAction B₁ B₂ 0,
          twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨0, x⟩ * v.ofLp ⟨0, x⟩) +
        (∑ x : TwoPlayerAction B₁ B₂ 1,
          twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨1, x⟩ * v.ofLp ⟨1, x⟩) = _
      rw [hz, zero_add]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [twoPlayerBlockMatrix_zero_one Rbar a x]; rfl
    have h1 (b : B₂) :
        ((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨1, b⟩ = -(Rbarᵀ *ᵥ v₀.ofLp) b := by
      rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
        Matrix.mulVec_apply, dotProduct]
      have hz : ∑ x : TwoPlayerAction B₁ B₂ 1,
          twoPlayerBlockMatrix Rbar ⟨1, b⟩ ⟨1, x⟩ * v.ofLp ⟨1, x⟩ = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          rw [twoPlayerBlockMatrix_one_one Rbar b x, zero_mul]
      change (∑ x : TwoPlayerAction B₁ B₂ 0,
          twoPlayerBlockMatrix Rbar ⟨1, b⟩ ⟨0, x⟩ * v.ofLp ⟨0, x⟩) +
        (∑ x : TwoPlayerAction B₁ B₂ 1,
          twoPlayerBlockMatrix Rbar ⟨1, b⟩ ⟨1, x⟩ * v.ofLp ⟨1, x⟩) = _
      rw [hz, add_zero, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [twoPlayerBlockMatrix_one_zero Rbar b x, neg_mul]; rfl
    have hs0 : (∑ a : TwoPlayerAction B₁ B₂ 0,
        ((WithLp.toLp 2 ((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp)).ofLp ⟨0, a⟩) ^ 2) =
        ‖WithLp.toLp 2 (Rbar *ᵥ v₁.ofLp)‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_real]
      change ∑ a : B₁, (((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨0, a⟩) ^ 2 = _
      exact Finset.sum_congr rfl fun a _ ↦ by simp [h0 a]
    have hs1 : (∑ b : TwoPlayerAction B₁ B₂ 1,
        ((WithLp.toLp 2 ((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp)).ofLp ⟨1, b⟩) ^ 2) =
        ‖WithLp.toLp 2 (Rbarᵀ *ᵥ v₀.ofLp)‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_real]
      change ∑ b : B₂, (((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨1, b⟩) ^ 2 = _
      exact Finset.sum_congr rfl fun b _ ↦ by simp [h1 b]
    have hb0 := l2_opNorm_mulVec_sq Rbar v₁
    have hb1 := l2_opNorm_mulVec_sq Rbarᵀ v₀
    rw [l2_opNorm_transpose_real] at hb1
    rw [euclideanSpace_norm_sq_real, Fintype.sum_sigma, Fin.sum_univ_two, hs0, hs1, hv]; linarith
  · refine l2_opNorm_le_of_mulVec_sq (norm_nonneg _) fun x ↦ ?_
    let v : EuclideanSpace ℝ (Σ i : Fin 2, TwoPlayerAction B₁ B₂ i) :=
      WithLp.toLp 2 fun | ⟨0, _⟩ => 0 | ⟨1, b⟩ => x.ofLp b
    have hv : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_real, Fintype.sum_sigma, Fin.sum_univ_two,
        euclideanSpace_norm_sq_real]
      change (∑ _ : B₁, (0 : ℝ) ^ 2) + (∑ b : B₂, (x.ofLp b) ^ 2) = _
      simp
    have hle : ‖WithLp.toLp 2 (Rbar *ᵥ x.ofLp)‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp)‖ ^ 2 := by
      rw [euclideanSpace_norm_sq_real, euclideanSpace_norm_sq_real, Fintype.sum_sigma,
        Fin.sum_univ_two]
      change ∑ a : B₁, ((Rbar *ᵥ x.ofLp) a) ^ 2 ≤
        (∑ a : B₁, (((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨0, a⟩) ^ 2) +
          (∑ b : B₂, (((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨1, b⟩) ^ 2)
      refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun (a : B₁) _ ↦ ?_))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have ha : ((twoPlayerBlockMatrix Rbar) *ᵥ v.ofLp) ⟨0, a⟩ = (Rbar *ᵥ x.ofLp) a := by
        rw [Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two,
          Matrix.mulVec_apply, dotProduct]
        have hz : ∑ y : TwoPlayerAction B₁ B₂ 0,
            twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨0, y⟩ * v.ofLp ⟨0, y⟩ = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by
            rw [twoPlayerBlockMatrix_zero_zero Rbar a y, zero_mul]
        change (∑ y : TwoPlayerAction B₁ B₂ 0,
            twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨0, y⟩ * v.ofLp ⟨0, y⟩) +
          (∑ b : TwoPlayerAction B₁ B₂ 1,
            twoPlayerBlockMatrix Rbar ⟨0, a⟩ ⟨1, b⟩ * v.ofLp ⟨1, b⟩) = _
        rw [hz, zero_add]
        exact Finset.sum_congr rfl fun b _ ↦ by
          rw [twoPlayerBlockMatrix_zero_one Rbar a b]; rfl
      rw [ha]
    exact hle.trans ((l2_opNorm_mulVec_sq (twoPlayerBlockMatrix Rbar) v).trans_eq (by rw [hv]))

end HelpersAndTwoPlayer

/-! ### 2. Kronecker Product Decomposition and Uniform-Edge Polymatrix Games -/

section KroneckerAndEdgeBlock

/-- Block payoff matrix placing scaled copies `A i j • P` on edges `(i, j)`. -/
def edgeBlockMatrix {ι B : Type*} (A : Matrix ι ι ℝ) (P : Matrix B B ℝ) :
    Matrix (Σ _ : ι, B) (Σ _ : ι, B) ℝ :=
  Matrix.reindex (Equiv.sigmaEquivProd ι B).symm (Equiv.sigmaEquivProd ι B).symm (A ⊗ₖ P)

/-- Unfolding formula for `edgeBlockMatrix`. -/
lemma edgeBlockMatrix_def {ι B : Type*} (A : Matrix ι ι ℝ) (P : Matrix B B ℝ) :
    edgeBlockMatrix A P = Matrix.reindex (Equiv.sigmaEquivProd ι B).symm
      (Equiv.sigmaEquivProd ι B).symm (A ⊗ₖ P) := by rfl

/-- Entrywise evaluation of `edgeBlockMatrix`. -/
@[simp, grind =] lemma edgeBlockMatrix_apply {ι B : Type*} (A : Matrix ι ι ℝ)
    (P : Matrix B B ℝ) (i j : ι) (a b : B) :
    edgeBlockMatrix A P ⟨i, a⟩ ⟨j, b⟩ = A i j * P a b := by
  rw [edgeBlockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]; simp

/-- Each `(i, j)` payoff block of `edgeBlockMatrix A P` equals `A i j • P`. -/
theorem edgePayoff_edgeBlockMatrix {ι B : Type*} (A : Matrix ι ι ℝ) (P : Matrix B B ℝ)
    (i j : ι) : edgePayoff (edgeBlockMatrix A P) i j = A i j • P := by
  ext a b; simp [edgePayoff_apply]

/-- Skew-symmetric `A` (zero diagonal, `|A i j| ≤ 1`) and symmetric `P` (`|P a b| ≤ 1`) induce a
zero-sum polymatrix game via `edgeBlockMatrix A P` (`\label{SecRprops}`, L1272-1275). -/
theorem isZeroSumPolymatrixGame_edgeBlockMatrix {ι B : Type*} [Fintype ι] [Fintype B]
    {A : Matrix ι ι ℝ} {P : Matrix B B ℝ} (hAT : Aᵀ = -A) (hAdiag : ∀ i, A i i = 0)
    (hAabs : ∀ i j, |A i j| ≤ 1) (hPT : Pᵀ = P) (hPabs : ∀ a b, |P a b| ≤ 1) :
    IsZeroSumPolymatrixGame (edgeBlockMatrix A P) := by
  refine (isZeroSumPolymatrixGame_iff _).mpr ⟨(isPolymatrixPayoff_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · intro i a b; rw [edgeBlockMatrix_apply, hAdiag i, zero_mul]
  · intro i a j b; rw [edgeBlockMatrix_apply, abs_mul]
    exact (mul_le_mul (hAabs i j) (hPabs a b) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  · intro π _
    have hskew (i j : ι) (a b : B) :
        edgeBlockMatrix A P ⟨j, b⟩ ⟨i, a⟩ = -(edgeBlockMatrix A P ⟨i, a⟩ ⟨j, b⟩) := by
      have hAji : A j i = -A i j := by simpa using congrFun (congrFun hAT i) j
      have hPba : P b a = P a b := by simpa using congrFun (congrFun hPT a) b
      simp [hAji, hPba]
    have hsum : ∑ i : ι, ∑ a : B, π i a * expectedPayoff (edgeBlockMatrix A P) π i a =
        -(∑ i : ι, ∑ a : B, π i a * expectedPayoff (edgeBlockMatrix A P) π i a) := by
      simp only [expectedPayoff_apply, Finset.mul_sum]
      calc ∑ i : ι, ∑ a : B, ∑ j : ι, ∑ b : B, π i a * (edgeBlockMatrix A P ⟨i, a⟩ ⟨j, b⟩ * π j b)
          = ∑ p : ι × B, ∑ q : ι × B,
              π p.1 p.2 * (edgeBlockMatrix A P ⟨p.1, p.2⟩ ⟨q.1, q.2⟩ * π q.1 q.2) := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ q : ι × B, ∑ p : ι × B,
              -(π q.1 q.2 * (edgeBlockMatrix A P ⟨q.1, q.2⟩ ⟨p.1, p.2⟩ * π p.1 p.2)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by
              rw [hskew q.1 p.1 q.2 p.2]; ring
        _ = -(∑ i : ι, ∑ a : B, ∑ j : ι, ∑ b : B,
              π i a * (edgeBlockMatrix A P ⟨i, a⟩ ⟨j, b⟩ * π j b)) := by
            simp only [Finset.sum_neg_distrib, Fintype.sum_prod_type]
    linarith

/-- Spectral norm factorization (`\label{SecRprops}`, L1277-1280):
`‖edgeBlockMatrix A P‖ = ‖A‖ * ‖P‖`. -/
theorem l2_opNorm_edgeBlockMatrix {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype B] [DecidableEq B] (A : Matrix ι ι ℝ) (P : Matrix B B ℝ) :
    ‖edgeBlockMatrix A P‖ = ‖A‖ * ‖P‖ := by
  rw [edgeBlockMatrix_def, l2_opNorm_reindex, Matrix.l2_opNorm_kronecker]

end KroneckerAndEdgeBlock

/-! ### 3. Schur's Test, Matrix 1/∞ Norms, and Block Row/Column Bounds -/

section SchurBounds

private lemma univ_sup'_nonneg {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h f else 0 := by
  split_ifs with h
  · obtain ⟨x, hx⟩ := h; exact (hf x).trans (Finset.le_sup' f hx)
  · exact le_rfl

private lemma le_univ_sup' {α : Type*} [Fintype α] (f : α → ℝ) (x : α) :
    f x ≤ if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h f else 0 := by
  split_ifs with h
  · exact Finset.le_sup' f (Finset.mem_univ x)
  · exact absurd ⟨x, Finset.mem_univ x⟩ h

private lemma univ_sup'_le_iff {α : Type*} [Fintype α] (f : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h f else 0) ≤ c ↔
      ∀ x : α, f x ≤ c := by
  split_ifs with h
  · exact ⟨fun hle x ↦ (Finset.le_sup' f (Finset.mem_univ x)).trans hle,
      fun hx ↦ Finset.sup'_le _ _ fun x _ ↦ hx x⟩
  · exact ⟨fun _ x ↦ absurd (Finset.mem_univ x) fun hx ↦ h ⟨x, hx⟩, fun _ ↦ hc⟩

private lemma sqrt_mul_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ max a b :=
  Real.sqrt_le_iff.mpr ⟨le_max_of_le_left ha, by
    rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hb (le_max_of_le_left ha)⟩

private lemma schur_double_sum {m n : Type*} [Fintype m] [Fintype n]
    {w : m → n → ℝ} {u : m → ℝ} {v : n → ℝ} {rSum cSum : ℝ} (hr0 : 0 ≤ rSum)
    (hrow : ∀ i, u i ≤ rSum * ∑ j, w i j * v j) (hcol : ∀ j, ∑ i, w i j ≤ cSum)
    (hv0 : ∀ j, 0 ≤ v j) : ∑ i, u i ≤ rSum * cSum * ∑ j, v j := by
  calc ∑ i, u i ≤ ∑ i, rSum * ∑ j, w i j * v j := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = rSum * ∑ j, (∑ i, w i j) * v j := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    _ ≤ rSum * ∑ j, cSum * v j := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (hv0 j)) hr0
    _ = rSum * cSum * ∑ j, v j := by rw [← Finset.mul_sum]; ring

/-- Elementary `ℓ¹`/`ℓ∞` bound `‖M‖ ≤ max (maxColL1Norm M) (maxRowL1Norm M)`
(`PolymatrixArxiv.tex` L1291-1292). -/
theorem l2_opNorm_le_max_row_col_sum {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖M‖ ≤ max (Matrix.maxColL1Norm M) (Matrix.maxRowL1Norm M) :=
  (Matrix.l2_opNorm_le_sqrt_maxRowL1_mul_maxColL1 M).trans <| by
    rw [mul_comm]
    exact sqrt_mul_le_max (Matrix.maxColL1Norm_nonneg M) (Matrix.maxRowL1Norm_nonneg M)

/-- Frobenius/entrywise bound: `‖M‖ ≤ √(|m| |n|) C` whenever `|M i j| ≤ C` (`0 ≤ C`). -/
theorem l2_opNorm_le_maxEntry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ i j, |M i j| ≤ C) :
    ‖M‖ ≤ Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * C := by
  have hbd := Matrix.l2_opNorm_le_sqrt_mul_of_rowL1_colL1 M
    (R := (Fintype.card n : ℝ) * C) (C := (Fintype.card m : ℝ) * C)
    (mul_nonneg (Nat.cast_nonneg _) hC0) (mul_nonneg (Nat.cast_nonneg _) hC0)
    (fun i ↦ by
      rw [Matrix.rowL1Norm_def]
      exact (Finset.sum_le_sum fun j _ ↦ by
        simpa [Real.norm_eq_abs] using hC i j).trans_eq (by simp))
    (fun j ↦ by
      rw [Matrix.colL1Norm_def]
      exact (Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.norm_eq_abs] using hC i j).trans_eq (by simp))
  refine hbd.trans_eq ?_
  rw [show (Fintype.card n : ℝ) * C * ((Fintype.card m : ℝ) * C) =
      ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * C ^ 2 by ring,
    Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), Real.sqrt_sq hC0]

/-- Maximum block-row operator-norm sum `max_i ∑_j ‖edgePayoff R i j‖`. -/
def blockRowNormSum {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h fun i ↦ ∑ j : ι, ‖edgePayoff R i j‖
  else 0

/-- Unfolding formula for `blockRowNormSum`. -/
lemma blockRowNormSum_def {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    blockRowNormSum R = if h : (Finset.univ : Finset ι).Nonempty then
      Finset.univ.sup' h fun i ↦ ∑ j : ι, ‖edgePayoff R i j‖ else 0 := by rfl

/-- Nonnegativity of `blockRowNormSum`. -/
lemma blockRowNormSum_nonneg {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) : 0 ≤ blockRowNormSum R := by
  rw [blockRowNormSum_def]
  exact univ_sup'_nonneg _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every block row sum is bounded by `blockRowNormSum R`. -/
lemma sum_edgePayoff_norm_le_blockRowNormSum {ι : Type*} {A : ι → Type*} [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    (i : ι) : ∑ j : ι, ‖edgePayoff R i j‖ ≤ blockRowNormSum R := by
  rw [blockRowNormSum_def]; exact le_univ_sup' (fun i ↦ ∑ j : ι, ‖edgePayoff R i j‖) i

/-- Characterization of upper bounds on `blockRowNormSum`. -/
lemma blockRowNormSum_le_iff {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    blockRowNormSum R ≤ c ↔ ∀ i : ι, ∑ j : ι, ‖edgePayoff R i j‖ ≤ c := by
  rw [blockRowNormSum_def]; exact univ_sup'_le_iff _ hc

/-- Maximum block-column operator-norm sum `max_j ∑_i ‖edgePayoff R i j‖`. -/
def blockColNormSum {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) : ℝ :=
  if h : (Finset.univ : Finset ι).Nonempty then
    Finset.univ.sup' h fun j ↦ ∑ i : ι, ‖edgePayoff R i j‖
  else 0

/-- Unfolding formula for `blockColNormSum`. -/
lemma blockColNormSum_def {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    blockColNormSum R = if h : (Finset.univ : Finset ι).Nonempty then
      Finset.univ.sup' h fun j ↦ ∑ i : ι, ‖edgePayoff R i j‖ else 0 := by rfl

/-- Nonnegativity of `blockColNormSum`. -/
lemma blockColNormSum_nonneg {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) : 0 ≤ blockColNormSum R := by
  rw [blockColNormSum_def]
  exact univ_sup'_nonneg _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every block column sum is bounded by `blockColNormSum R`. -/
lemma sum_edgePayoff_norm_col_le_blockColNormSum {ι : Type*} {A : ι → Type*} [Fintype ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ)
    (j : ι) : ∑ i : ι, ‖edgePayoff R i j‖ ≤ blockColNormSum R := by
  rw [blockColNormSum_def]; exact le_univ_sup' (fun j ↦ ∑ i : ι, ‖edgePayoff R i j‖) j

/-- Characterization of upper bounds on `blockColNormSum`. -/
lemma blockColNormSum_le_iff {ι : Type*} {A : ι → Type*} [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} {c : ℝ} (hc : 0 ≤ c) :
    blockColNormSum R ≤ c ↔ ∀ j : ι, ∑ i : ι, ‖edgePayoff R i j‖ ≤ c := by
  rw [blockColNormSum_def]; exact univ_sup'_le_iff _ hc

/-- Block Schur test: `‖R‖ ≤ √(blockRowNormSum R * blockColNormSum R)`. -/
theorem l2_opNorm_le_sqrt_block_row_col_sum {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    ‖R‖ ≤ Real.sqrt (blockRowNormSum R * blockColNormSum R) := by
  refine l2_opNorm_le_of_mulVec_sq (Real.sqrt_nonneg _) fun x ↦ ?_
  let xBlk (j : ι) : EuclideanSpace ℝ (A j) := WithLp.toLp 2 fun b ↦ x.ofLp ⟨j, b⟩
  have hx : ‖x‖ ^ 2 = ∑ j : ι, ‖xBlk j‖ ^ 2 := by
    rw [euclideanSpace_norm_sq_real, Fintype.sum_sigma]; simp [euclideanSpace_norm_sq_real, xBlk]
  rw [Real.sq_sqrt (mul_nonneg (blockRowNormSum_nonneg R) (blockColNormSum_nonneg R)),
    euclideanSpace_norm_sq_real, Fintype.sum_sigma, hx]
  refine schur_double_sum (blockRowNormSum_nonneg R) (fun i ↦ ?_)
    (sum_edgePayoff_norm_col_le_blockColNormSum R) (fun j ↦ sq_nonneg _)
  let y : EuclideanSpace ℝ (A i) := ∑ j : ι, WithLp.toLp 2 (edgePayoff R i j *ᵥ (xBlk j).ofLp)
  have hy (a : A i) : (R *ᵥ x.ofLp) ⟨i, a⟩ = y.ofLp a := by
    rw [WithLp.ofLp_sum]
    simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_sigma,
      edgePayoff_apply, xBlk]
  calc ∑ a : A i, ((WithLp.toLp 2 (R *ᵥ x.ofLp)).ofLp ⟨i, a⟩) ^ 2 = ‖y‖ ^ 2 := by
        rw [euclideanSpace_norm_sq_real]; exact Finset.sum_congr rfl fun a _ ↦ by simp [hy a]
    _ ≤ (∑ j : ι, ‖edgePayoff R i j‖ * ‖xBlk j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦
          (edgePayoff R i j).l2_opNorm_mulVec (xBlk j)) 2
    _ ≤ (∑ j : ι, ‖edgePayoff R i j‖) * ∑ j : ι, ‖edgePayoff R i j‖ * ‖xBlk j‖ ^ 2 :=
        sum_mul_sq_le_weighted Finset.univ fun j _ ↦ norm_nonneg _
    _ ≤ blockRowNormSum R * ∑ j : ι, ‖edgePayoff R i j‖ * ‖xBlk j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_edgePayoff_norm_le_blockRowNormSum R i)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))

/-- Block `ℓ¹`/`ℓ∞` bound: `‖R‖ ≤ max (blockRowNormSum R) (blockColNormSum R)`. -/
theorem l2_opNorm_le_block_max {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) :
    ‖R‖ ≤ max (blockRowNormSum R) (blockColNormSum R) :=
  (l2_opNorm_le_sqrt_block_row_col_sum R).trans <|
    sqrt_mul_le_max (blockRowNormSum_nonneg R) (blockColNormSum_nonneg R)

/-- For pairwise zero-sum games (`R^{(j,i)} = -(R^{(i,j)})ᵀ`), `‖R‖ ≤ blockRowNormSum R`. -/
theorem l2_opNorm_le_blockRowNormSum_of_pairwiseZeroSum {ι : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ}
    (hpair : ∀ i j, edgePayoff R j i = -(edgePayoff R i j)ᵀ) : ‖R‖ ≤ blockRowNormSum R := by
  have hcol : blockColNormSum R = blockRowNormSum R := by
    rw [blockColNormSum_def, blockRowNormSum_def]
    simp_rw [show ∀ i j : ι, ‖edgePayoff R i j‖ = ‖edgePayoff R j i‖ from fun i j ↦ by
      rw [hpair j i, norm_neg, l2_opNorm_transpose_real]]
  simpa [hcol] using l2_opNorm_le_block_max R

/-- For a skew-symmetric block matrix (`Rᵀ = -R`), `‖R‖ ≤ blockRowNormSum R`. -/
theorem l2_opNorm_le_blockRowNormSum_of_skew {ι : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hskew : Rᵀ = -R) : ‖R‖ ≤ blockRowNormSum R := by
  refine l2_opNorm_le_blockRowNormSum_of_pairwiseZeroSum fun i j ↦ ?_
  ext b a
  have hij : R ⟨j, b⟩ ⟨i, a⟩ = -R ⟨i, a⟩ ⟨j, b⟩ := by
    simpa using congrFun (congrFun hskew ⟨i, a⟩) ⟨j, b⟩
  simp [edgePayoff_apply, hij]

/-- Polymatrix spectral-norm bound (`PolymatrixArxiv.tex` L1239-1243): `‖R‖ ≤ A_max * d_max * Rmax`
when every block row/col has `≤ dmax` nonzeros and `|R p q| ≤ Rmax`. -/
theorem l2_opNorm_le_Amax_mul_dmax_mul_maxEntry {ι : Type*} {A : ι → Type*} [Fintype ι]
    [Nonempty ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} {dmax : ℕ} {Rmax : ℝ} (hRmax0 : 0 ≤ Rmax)
    (hRmax : ∀ p q, |R p q| ≤ Rmax)
    (hrow : ∀ i, (Finset.univ.filter fun j ↦ edgePayoff R i j ≠ 0).card ≤ dmax)
    (hcol : ∀ j, (Finset.univ.filter fun i ↦ edgePayoff R i j ≠ 0).card ≤ dmax) :
    ‖R‖ ≤ (maxActions A : ℝ) * (dmax : ℝ) * Rmax := by
  have hAR0 : 0 ≤ (maxActions A : ℝ) * Rmax := mul_nonneg (Nat.cast_nonneg _) hRmax0
  have hblk (i j : ι) : ‖edgePayoff R i j‖ ≤ (maxActions A : ℝ) * Rmax :=
    (l2_opNorm_le_maxEntry (M := edgePayoff R i j) hRmax0 fun a b ↦ by
      simpa [edgePayoff_apply] using hRmax ⟨i, a⟩ ⟨j, b⟩).trans <|
      mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, by
        rw [sq]; exact mul_le_mul (Nat.cast_le.mpr (card_le_maxActions i))
          (Nat.cast_le.mpr (card_le_maxActions j)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩)
        hRmax0
  have hc0 : 0 ≤ (maxActions A : ℝ) * (dmax : ℝ) * Rmax :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hRmax0
  exact (l2_opNorm_le_block_max R).trans <| max_le
    ((blockRowNormSum_le_iff hc0).mpr fun i ↦ (sum_le_card_mul_of_imp hAR0
      (fun j h ↦ by rw [not_not.mp h, norm_zero]) (hblk i) (hrow i)).trans_eq (by ring))
    ((blockColNormSum_le_iff hc0).mpr fun j ↦ (sum_le_card_mul_of_imp hAR0
      (fun i h ↦ by rw [not_not.mp h, norm_zero]) (fun i ↦ hblk i j) (hcol j)).trans_eq (by ring))

end SchurBounds

/-! ### 4. Star-Connected Graph (`\label{FigStar}`, L1297-1317) -/

section StarGraph

/-- Spectral norm of a skew-symmetric star adjacency matrix centered at `c`:
`‖A‖ = √(∑ j, (A c j)^2)`. -/
theorem l2_opNorm_starSkew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (c : ι) (hAT : Aᵀ = -A) (hcc : A c c = 0)
    (hstar : ∀ i ≠ c, ∀ j ≠ c, A i j = 0) :
    ‖A‖ = Real.sqrt (∑ j : ι, (A c j) ^ 2) := by
  set s : ℝ := ∑ j : ι, (A c j) ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_erase : ∑ j ∈ Finset.univ.erase c, (A c j) ^ 2 = s := by
    dsimp only [s]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (A c j) ^ 2) (Finset.mem_univ c), hcc,
      zero_pow two_ne_zero, zero_add]
  have hskew (i j : ι) : A j i = -A i j := by simpa using congrFun (congrFun hAT i) j
  refine le_antisymm ?_ ?_
  · refine l2_opNorm_le_of_mulVec_sq (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [Real.sq_sqrt hs0, euclideanSpace_norm_sq_real,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    have hc_le : ((A *ᵥ x.ofLp) c) ^ 2 ≤ s * ∑ j ∈ Finset.univ.erase c, (x.ofLp j) ^ 2 := by
      rw [Matrix.mulVec_apply, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
      simp only [Matrix.row_apply, hcc, zero_mul, zero_add, ← hs_erase]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun j ↦ A c j) (fun j ↦ x.ofLp j)
    have hsum_erase : ∑ i ∈ Finset.univ.erase c, ((WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp i) ^ 2 =
        s * (x.ofLp c) ^ 2 := by
      calc ∑ i ∈ Finset.univ.erase c, ((WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp i) ^ 2
          = ∑ i ∈ Finset.univ.erase c, (A c i) ^ 2 * (x.ofLp c) ^ 2 :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [WithLp.ofLp_toLp, Matrix.mulVec_apply, dotProduct,
                ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
                Finset.sum_eq_zero fun j hj ↦ by
                  simp [hstar i (Finset.ne_of_mem_erase hi) j (Finset.ne_of_mem_erase hj)],
                add_zero]
              simp [Matrix.row_apply, hskew c i, mul_pow]
        _ = s * (x.ofLp c) ^ 2 := by rw [← Finset.sum_mul, hs_erase]
    calc ((WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp c) ^ 2 +
          ∑ i ∈ Finset.univ.erase c, ((WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp i) ^ 2
        ≤ s * ∑ j ∈ Finset.univ.erase c, (x.ofLp j) ^ 2 + s * (x.ofLp c) ^ 2 :=
          add_le_add (by simpa using hc_le) (le_of_eq hsum_erase)
      _ = s * ‖x‖ ^ 2 := by
          rw [euclideanSpace_norm_sq_real,
            ← Finset.add_sum_erase Finset.univ (fun j ↦ (x.ofLp j) ^ 2) (Finset.mem_univ c)]; ring
  · let e : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if i = c then 1 else 0
    have he1 : ‖e‖ ^ 2 = 1 := by
      simp [euclideanSpace_norm_sq_real, e, apply_ite (· ^ 2)]
    have hAe : ‖WithLp.toLp 2 (A *ᵥ e.ofLp)‖ ^ 2 = s := by
      rw [euclideanSpace_norm_sq_real]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, e, hskew c i]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,
      hAe ▸ (l2_opNorm_mulVec_sq A e).trans_eq (by rw [he1, mul_one])⟩

/-- Unit-weight star-connected skew-symmetric graph (`\label{FigStar}`, L1315-1317):
`‖A‖ = √(|ι| - 1)`. -/
theorem l2_opNorm_starSkew_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (c : ι) (hAT : Aᵀ = -A) (hcc : A c c = 0)
    (hstar : ∀ i ≠ c, ∀ j ≠ c, A i j = 0) (hunit : ∀ j ≠ c, |A c j| = 1) :
    ‖A‖ = Real.sqrt ((Fintype.card ι : ℝ) - 1) := by
  rw [l2_opNorm_starSkew c hAT hcc hstar]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c), hcc, zero_pow two_ne_zero,
    zero_add, Finset.sum_congr rfl fun j hj ↦ by
      rw [← sq_abs, hunit j (Finset.ne_of_mem_erase hj), one_pow],
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ c),
    Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨c⟩), Nat.cast_one]

/-- Explicit `6 × 6` skew-symmetric star-graph adjacency matrix from `PolymatrixArxiv.tex` L1305
and `figs/fig_star.pdf`. -/
def starAdj6 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (![0, 1, -1, -1, 1, 1] : Fin 6 → ℝ) j
    else if j = 0 then -((![0, 1, -1, -1, 1, 1] : Fin 6 → ℝ) i)
    else 0

/-- Unfolding formula for `starAdj6`. -/
lemma starAdj6_def : starAdj6 =
    Matrix.of fun i j ↦
      if i = 0 then (![0, 1, -1, -1, 1, 1] : Fin 6 → ℝ) j
      else if j = 0 then -((![0, 1, -1, -1, 1, 1] : Fin 6 → ℝ) i)
      else 0 := by rfl

/-- Spectral norm of the `6`-node star graph example (`\label{FigStar}`, L1305-1317):
`‖starAdj6‖ = √5`. -/
theorem l2_opNorm_starAdj6 : ‖starAdj6‖ = Real.sqrt 5 := by
  have h := l2_opNorm_starSkew_unit (A := starAdj6) (0 : Fin 6)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [starAdj6_def])
    (by simp [starAdj6_def])
    (by intro i hi j hj; fin_cases i <;> fin_cases j <;> simp_all [starAdj6_def])
    (by intro j hj; fin_cases j <;> simp_all [starAdj6_def])
  norm_num at h; exact h

end StarGraph

/-! ### 5. Skew-Symmetric `k`-Regular Circulant and Contiguous Ring Graph -/

section CirculantAndRing

/-- Skew-symmetric `k`-regular circulant symbol predicate (`\label{SeckRegularRMatrix}`,
L3406-3414): zero at `0`, odd `r (-m) = -r m`, entries in `{-1, 0, 1}`, and `k` nonzeros. -/
def IsSkewCirculant {N : ℕ} [NeZero N] (r : Fin N → ℝ) (k : ℕ) : Prop :=
  r 0 = 0 ∧ (∀ m, r (-m) = -r m) ∧ (∀ m, r m = -1 ∨ r m = 0 ∨ r m = 1) ∧
    (Finset.univ.filter fun m ↦ r m ≠ 0).card = k

/-- Unfolding formula for `IsSkewCirculant`. -/
lemma isSkewCirculant_def {N : ℕ} [NeZero N] (r : Fin N → ℝ) (k : ℕ) :
    IsSkewCirculant r k = (r 0 = 0 ∧ (∀ m, r (-m) = -r m) ∧
      (∀ m, r m = -1 ∨ r m = 0 ∨ r m = 1) ∧
      (Finset.univ.filter fun m ↦ r m ≠ 0).card = k) := by rfl

/-- Logical characterization of `IsSkewCirculant`. -/
@[simp, grind =] lemma isSkewCirculant_iff {N : ℕ} [NeZero N] (r : Fin N → ℝ) (k : ℕ) :
    IsSkewCirculant r k ↔ r 0 = 0 ∧ (∀ m, r (-m) = -r m) ∧
      (∀ m, r m = -1 ∨ r m = 0 ∨ r m = 1) ∧
      (Finset.univ.filter fun m ↦ r m ≠ 0).card = k := by rfl

/-- An odd symbol `r (-m) = -r m` produces a skew-symmetric row-circulant matrix. -/
theorem rowCirculant_transpose_eq_neg_of_skew {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    (hskew : ∀ m, r (-m) = -r m) :
    (Matrix.rowCirculant r)ᵀ = -Matrix.rowCirculant r := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.rowCirculant_apply]
  rw [← neg_sub j i, hskew (j - i)]

private lemma sum_filter_const_of_isSkew {N : ℕ} [NeZero N] {r : Fin N → ℝ} {k : ℕ}
    (hr : IsSkewCirculant r k) {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hg1 : g 1 = 1) (hgneg : g (-1) = 1) : ∑ m : Fin N, g (r m) = (k : ℝ) := by
  obtain ⟨_, _, hvals, hcard⟩ := (isSkewCirculant_iff r k).mp hr
  have hzero : ∑ m ∈ Finset.univ.filter (fun m ↦ ¬r m ≠ 0), g (r m) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [not_not.mp (Finset.mem_filter.mp hm).2, hg0]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m ↦ r m ≠ 0), hzero, add_zero,
    Finset.sum_congr rfl fun m hm ↦ by
      rcases hvals m with h | h | h
      · rw [h, hgneg]
      · exact absurd h (Finset.mem_filter.mp hm).2
      · rw [h, hg1]]
  simp [hcard]

/-- Universal lower bound `√k ≤ ‖Matrix.rowCirculant r‖` (`IsSkewCirculant r k`). -/
theorem sqrt_le_l2_opNorm_of_isSkewCirculant {N : ℕ} [NeZero N] {r : Fin N → ℝ} {k : ℕ}
    (hr : IsSkewCirculant r k) : Real.sqrt (k : ℝ) ≤ ‖Matrix.rowCirculant r‖ := by
  obtain ⟨_, hskew, _, _⟩ := (isSkewCirculant_iff r k).mp hr
  let A := Matrix.rowCirculant r
  have hk_eq : ((Aᵀ * A) 0 0) = (k : ℝ) := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.rowCirculant_apply,
      zero_sub, hskew, neg_sq, ← sq]
    exact sum_filter_const_of_isSkew hr (g := fun x ↦ x ^ 2)
      (by norm_num) (by norm_num) (by norm_num)
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg A, ?_⟩
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← hk_eq]
  exact (le_abs_self _).trans (Matrix.norm_apply_le_l2_opNorm (Aᵀ * A) 0 0)

/-- Universal upper bound `‖Matrix.rowCirculant r‖ ≤ k` (`IsSkewCirculant r k`). -/
theorem l2_opNorm_le_of_isSkewCirculant {N : ℕ} [NeZero N] {r : Fin N → ℝ} {k : ℕ}
    (hr : IsSkewCirculant r k) : ‖Matrix.rowCirculant r‖ ≤ (k : ℝ) := by
  obtain ⟨_, hskew, _, _⟩ := (isSkewCirculant_iff r k).mp hr
  have hrow (i : Fin N) : ∑ j : Fin N, |Matrix.rowCirculant r i j| = (k : ℝ) := by
    simp only [Matrix.rowCirculant_apply]
    rw [Fintype.sum_equiv (Equiv.subRight i) (fun j ↦ |r (j - i)|) (fun m ↦ |r m|)
      fun _ ↦ rfl]
    exact sum_filter_const_of_isSkew hr (g := abs) abs_zero abs_one (by norm_num)
  have hT := rowCirculant_transpose_eq_neg_of_skew hskew
  refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 _ (Nat.cast_nonneg k) (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Matrix.rowL1Norm_def]; simp_rw [Real.norm_eq_abs]; exact (hrow i).le
  · rw [Matrix.colL1Norm_def]; simp_rw [Real.norm_eq_abs]
    have hcol : ∑ i : Fin N, |Matrix.rowCirculant r i j| =
        ∑ i : Fin N, |Matrix.rowCirculant r j i| := Finset.sum_congr rfl fun i _ ↦ by
      have hij : Matrix.rowCirculant r i j = -Matrix.rowCirculant r j i := by
        simpa using congrFun (congrFun hT j) i
      rw [hij, abs_neg]
    rw [hcol]; exact (hrow j).le

private lemma l2_opNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_le_of_mulVec_sq (norm_nonneg A) fun z ↦ ?_)
    (l2_opNorm_le_of_mulVec_sq (norm_nonneg _) fun x ↦ ?_)
  · let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let y : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    have hmul (i : m) : ((A.map Complex.ofReal) *ᵥ z.ofLp) i =
        ((A *ᵥ x.ofLp) i : ℂ) + Complex.I * ((A *ᵥ y.ofLp) i : ℂ) := by
      apply Complex.ext <;> simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
        Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, x, y]
    have hn : ‖WithLp.toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ y.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, hmul i, Complex.sq_norm,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hn, hz]; linarith [l2_opNorm_mulVec_sq A x, l2_opNorm_mulVec_sq A y]
  · let z : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (x.ofLp j : ℂ)
    have hz : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hn : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 ((A.map Complex.ofReal) *ᵥ z.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul_i : ((A.map Complex.ofReal) *ᵥ z.ofLp) i = ((A *ᵥ x.ofLp) i : ℂ) := by
        simp [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, z]
      simp only [hmul_i, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact hn ▸ (l2_opNorm_mulVec_sq (A.map Complex.ofReal) z).trans_eq (by rw [hz])

/-- Exact Fourier spectral norm identity for any real row-circulant matrix
(`\label{SeckRegularRMatrix}`, L3415-3422):
`‖Matrix.rowCirculant r‖ = sup_j ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ r m) j‖`. -/
theorem l2_opNorm_rowCirculant_eq_max_fourier {N : ℕ} [NeZero N] (r : Fin N → ℝ) :
    ‖Matrix.rowCirculant r‖ =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r m : ℂ)) j‖ := by
  let U : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨Matrix.dftMatrix N,
      Matrix.mem_unitaryGroup_iff.mpr (Matrix.CirculantFourier.dftMatrix_mul_conjTranspose_self N)⟩
  have hA_eq : (Matrix.rowCirculant r).map Complex.ofReal =
      (U : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (Matrix.CirculantFourier.circulantEigval fun m ↦ (r m : ℂ)) *
        (↑(star U) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.map_rowCirculant]
    exact Matrix.CirculantFourier.rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose
      (fun m ↦ (r m : ℂ))
  have hnorm_eq : ∀ j : Fin N,
      ‖Matrix.CirculantFourier.circulantEigval (fun m ↦ (r m : ℂ)) j‖ =
        ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r m : ℂ)) j‖ := fun j ↦ by
    rw [← Matrix.CirculantFourier.star_circulantEigval_real r j, norm_star]
  rw [← l2_opNorm_map_ofReal, hA_eq, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ by
    rw [← hnorm_eq j]
    exact norm_le_pi_norm (Matrix.CirculantFourier.circulantEigval fun m ↦ (r m : ℂ)) j)
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r m : ℂ)) j‖)
      (Finset.mem_univ 0)))).mpr fun j ↦ by
    rw [hnorm_eq j]
    exact Finset.le_sup'
      (fun j ↦ ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r m : ℂ)) j‖)
      (Finset.mem_univ j)

/-- Skew-symmetric Fourier eigenvalue formula (`\label{SeckRegularRMatrix}`, L3428-3431):
`circulantPosEigval (fun m ↦ r m) j = 2 * I * ∑ m ∈ Ico 1 ((N + 1) / 2), r m * sin (2π j m / N)`. -/
theorem circulantFourierEig_skew {N : ℕ} [NeZero N] {r : Fin N → ℝ}
    (hskew : ∀ m, r (-m) = -r m) (j : Fin N) :
    Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r m : ℂ)) j = 2 * Complex.I *
      ∑ m ∈ Finset.Ico 1 ((N + 1) / 2),
        ((r (Fin.ofNat N m) * Real.sin (2 * Real.pi * (j : ℕ) * m / N) : ℝ) : ℂ) := by
  have hr0 : r 0 = 0 := by have h0 := hskew 0; rw [neg_zero] at h0; linarith
  have hN0 : 0 < N := NeZero.pos N
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hωN : ω ^ N = 1 := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).pow_eq_one
  let f (m : ℕ) : ℂ := (r (Fin.ofNat N m) : ℂ) * ω ^ ((j : ℕ) * m)
  have hω_pow (m : ℕ) : ω ^ ((j : ℕ) * m) =
      Complex.exp ((2 * Real.pi * (j : ℕ) * m / N : ℝ) * Complex.I) := by
    dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hpair (m : ℕ) (hm : m ∈ Finset.Ico 1 ((N + 1) / 2)) : f m + f (N - m) = 2 * Complex.I *
      ((r (Fin.ofNat N m) * Real.sin (2 * Real.pi * (j : ℕ) * m / N) : ℝ) : ℂ) := by
    rw [Finset.mem_Ico] at hm
    have hneg_fin : Fin.ofNat N (N - m) = -Fin.ofNat N m := Fin.ext <| by
      rw [Fin.val_neg', Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : m < N),
        Nat.mod_eq_of_lt (by omega : N - m < N)]
    have hmul1 : ω ^ ((j : ℕ) * (N - m)) * ω ^ ((j : ℕ) * m) = 1 := by
      rw [← pow_add, ← mul_add, Nat.sub_add_cancel (by omega : m ≤ N), mul_comm, pow_mul, hωN,
        one_pow]
    dsimp only [f]
    rw [hneg_fin, hskew, eq_inv_of_mul_eq_one_left hmul1, hω_pow m, ← Complex.exp_neg, ← neg_mul,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_neg,
      Complex.ofReal_mul, ← Complex.ofReal_sin]; ring
  have hmid : ∑ m ∈ Finset.Ico ((N + 1) / 2) (N / 2 + 1), f m = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have hneg : -Fin.ofNat N m = Fin.ofNat N m := Fin.ext <| by
        rw [Fin.val_neg', Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : m < N),
          show N - m = m by omega, Nat.mod_eq_of_lt (by omega : m < N)]
      have hrz : r (Fin.ofNat N m) = 0 := by
        have hs := hskew (Fin.ofNat N m); rw [hneg] at hs; linarith
      dsimp only [f]; rw [hrz, Complex.ofReal_zero, zero_mul]
  have htail : ∑ m ∈ Finset.Ico (N / 2 + 1) N, f m =
      ∑ m ∈ Finset.Ico 1 ((N + 1) / 2), f (N - m) :=
    Finset.sum_bij (fun m _ ↦ N - m) (fun _ hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
      (fun _ ha _ hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun m hm ↦ ⟨N - m, by rw [Finset.mem_Ico] at hm ⊢; omega, by
        rw [Finset.mem_Ico] at hm; omega⟩)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [show N - (N - m) = m by omega])
  calc Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r m : ℂ)) j
      = ∑ m ∈ Finset.range N, f m := by
        rw [Matrix.CirculantFourier.circulantPosEigval_apply, ← Fin.sum_univ_eq_sum_range f N]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [f]
        rw [show Fin.ofNat N (m : ℕ) = m from Fin.ext (Nat.mod_eq_of_lt m.isLt), hω_pow]
        congr 2; push_cast; ring
    _ = ∑ m ∈ Finset.Ico 1 ((N + 1) / 2), (f m + f (N - m)) := by
        rw [show Finset.range N = insert 0 (Finset.Ico 1 N) by ext m; simp [Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp), show f 0 = 0 by simp [f, hr0], zero_add,
          ← Finset.sum_Ico_consecutive _ (by omega) (show (N + 1) / 2 ≤ N by omega),
          ← Finset.sum_Ico_consecutive _ (by omega : (N + 1) / 2 ≤ N / 2 + 1) (by omega),
          hmid, zero_add, htail, Finset.sum_add_distrib]
    _ = 2 * Complex.I * ∑ m ∈ Finset.Ico 1 ((N + 1) / 2),
          ((r (Fin.ofNat N m) * Real.sin (2 * Real.pi * (j : ℕ) * m / N) : ℝ) : ℂ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hpair

/-- Circulant symbol of the `k`-regular contiguous ring graph on `N` nodes (`\label{FigRing}`,
`N = 10, k = 4` in `figs/fig_ring.pdf`): `+1` on `1 ≤ m ≤ k/2`, `-1` on `N - k/2 ≤ m < N`,
and `0` elsewhere. -/
def contiguousRingSymbol (N k : ℕ) : Fin N → ℝ :=
  fun m ↦ if 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ k / 2 then 1
    else if N - k / 2 ≤ (m : ℕ) then -1 else 0

/-- Unfolding formula for `contiguousRingSymbol`. -/
lemma contiguousRingSymbol_def (N k : ℕ) :
    contiguousRingSymbol N k = fun m : Fin N ↦
      if 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ k / 2 then 1
      else if N - k / 2 ≤ (m : ℕ) then -1 else 0 := by rfl

/-- Pointwise evaluation of `contiguousRingSymbol`. -/
@[simp] lemma contiguousRingSymbol_apply (N k : ℕ) (m : Fin N) :
    contiguousRingSymbol N k m =
      if 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ k / 2 then 1
      else if N - k / 2 ≤ (m : ℕ) then -1 else 0 := by rfl

/-- For even `k < N` and `N > 0`, `contiguousRingSymbol N k` is a skew-symmetric `k`-regular
circulant symbol. -/
theorem isSkewCirculant_contiguousRingSymbol {N k : ℕ} [NeZero N] (hk_even : Even k)
    (hk_lt : k < N) : IsSkewCirculant (contiguousRingSymbol N k) k := by
  obtain ⟨M, rfl⟩ := hk_even
  have hM_half : (M + M) / 2 = M := by omega
  have hN0 : 0 < N := NeZero.pos N
  have hr0 : contiguousRingSymbol N (M + M) 0 = 0 := by
    simp only [contiguousRingSymbol_apply, Fin.val_zero, hM_half]
    split_ifs <;> first | rfl | (exfalso; omega)
  refine (isSkewCirculant_iff _ _).mpr ⟨hr0, ?_, ?_, ?_⟩
  · intro m
    by_cases hm0 : m = 0
    · subst hm0; rw [neg_zero, hr0, neg_zero]
    · have hm_lt := m.isLt
      have hneg_val : ((-m : Fin N) : ℕ) = N - (m : ℕ) := by
        rw [Fin.val_neg', Nat.mod_eq_of_lt (Nat.sub_lt hN0 (Nat.pos_of_ne_zero fun h ↦
          hm0 (Fin.ext h)))]
      simp only [contiguousRingSymbol_apply, hneg_val, hM_half]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
  · intro m; simp only [contiguousRingSymbol_apply]; split_ifs <;> simp
  · have hcard_Icc (a b : ℕ) (hab : a ≤ b + 1) (hbN : b < N) :
        (Finset.univ.filter fun m : Fin N ↦ a ≤ (m : ℕ) ∧ (m : ℕ) ≤ b).card = b + 1 - a := by
      have hbij := Finset.card_bij
        (s := Finset.univ.filter fun m : Fin N ↦ a ≤ (m : ℕ) ∧ (m : ℕ) ≤ b)
        (t := Finset.Icc a b) (fun m _ ↦ (m : ℕ)) (fun _ hm ↦ by simpa [Finset.mem_Icc] using hm)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_Icc] at hm; omega⟩,
          by simpa [Finset.mem_Icc] using hm, rfl⟩)
      rw [hbij, Nat.card_Icc]
    have hfilt : (Finset.univ.filter fun m : Fin N ↦ contiguousRingSymbol N (M + M) m ≠ 0) =
        (Finset.univ.filter fun m : Fin N ↦ 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ M) ∪
          (Finset.univ.filter fun m : Fin N ↦ N - M ≤ (m : ℕ) ∧ (m : ℕ) ≤ N - 1) := by
      ext m; have hm_lt := m.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        contiguousRingSymbol_apply, hM_half]
      split_ifs <;> simp <;> omega
    have hdisj : Disjoint (Finset.univ.filter fun m : Fin N ↦ 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ M)
        (Finset.univ.filter fun m : Fin N ↦ N - M ≤ (m : ℕ) ∧ (m : ℕ) ≤ N - 1) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj, hcard_Icc 1 M (by omega) (by omega),
      hcard_Icc (N - M) (N - 1) (by omega) (by omega)]
    omega

private lemma half_le_sin_of_Icc {θ : ℝ} (h1 : Real.pi / 6 ≤ θ)
    (h2 : θ ≤ 5 * Real.pi / 6) : (1 / 2 : ℝ) ≤ Real.sin θ := by
  rcases le_total θ (Real.pi / 2) with hle | _
  · rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], hle⟩ h1
  · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

/-- Linear lower bound for the contiguous `k`-regular ring graph (`\label{SeckRegularRMatrix}`,
L3452): `k / 6 ≤ ‖Matrix.rowCirculant (contiguousRingSymbol N k)‖` for `3 ≤ N`, even `2 ≤ k < N`. -/
theorem l2_opNorm_contiguousRing_ge {N k : ℕ} (hN : 3 ≤ N) (hk_even : Even k)
    (hk2 : 2 ≤ k) (hk_lt : k < N) :
    (k : ℝ) / 6 ≤ ‖Matrix.rowCirculant (contiguousRingSymbol N k)‖ := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨M, rfl⟩ := hk_even
  have hM1 : 1 ≤ M := by omega
  have hM_half : (M + M) / 2 = M := by omega
  let jNat : ℕ := N / (2 * M + 1)
  have hj1 : 1 ≤ jNat := Nat.div_pos (by omega) (by omega)
  let j : Fin N := ⟨jNat, Nat.div_lt_self (by omega) (by omega)⟩
  have hN_lo : (2 * M + 1) * jNat ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self N _
  have hN_hi : N ≤ (2 * M + 1) * jNat + 2 * M := by
    have hlt := Nat.lt_div_mul_add (a := N) (b := 2 * M + 1) (by omega)
    dsimp only [jNat] at *; rw [mul_comm _ (2 * M + 1)] at hlt; omega
  have hskew : ∀ m, contiguousRingSymbol N (M + M) (-m) = -contiguousRingSymbol N (M + M) m :=
    ((isSkewCirculant_iff _ _).mp (isSkewCirculant_contiguousRingSymbol ⟨M, rfl⟩ hk_lt)).2.1
  have hlam :
      ‖Matrix.CirculantFourier.circulantPosEigval
          (fun m ↦ (contiguousRingSymbol N (M + M) m : ℂ)) j‖ =
      2 * |∑ m ∈ Finset.Ico 1 ((N + 1) / 2), contiguousRingSymbol N (M + M) (Fin.ofNat N m) *
        Real.sin (2 * Real.pi * jNat * m / N)| := by
    rw [circulantFourierEig_skew hskew j, ← Complex.ofReal_sum]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, j]
  let a : ℕ := (M + 1) / 2
  let b : ℕ := (5 * M + 2) / 6
  have hsub_M : Finset.Icc 1 M ⊆ Finset.Ico 1 ((N + 1) / 2) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
  have hsub_ab : Finset.Icc a b ⊆ Finset.Icc 1 M := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm ⊢; omega
  have hsum_eq :
      ∑ m ∈ Finset.Ico 1 ((N + 1) / 2), contiguousRingSymbol N (M + M) (Fin.ofNat N m) *
          Real.sin (2 * Real.pi * jNat * m / N) =
        ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * jNat * m / N) := by
    have hof (m : ℕ) (hm : m < N) : (Fin.ofNat N m : ℕ) = m := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt hm]
    refine (Finset.sum_subset hsub_M fun m hmS hmM ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun m hm ↦ ?_)
    · rw [Finset.mem_Ico] at hmS; rw [Finset.mem_Icc] at hmM
      rw [contiguousRingSymbol_apply, hof m (by omega), hM_half]
      split_ifs <;> first | (simp; done) | (exfalso; omega)
    · rw [Finset.mem_Icc] at hm
      rw [contiguousRingSymbol_apply, hof m (by omega), hM_half, ite_eq_left_iff.mpr (absurd hm),
        one_mul]
  have hsin_nonneg : ∀ m ∈ Finset.Icc 1 M, 0 ≤ Real.sin (2 * Real.pi * jNat * m / N) :=
    fun m hm ↦ Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) <| by
      rw [Finset.mem_Icc] at hm; rw [div_le_iff₀ (by positivity)]
      have hmul : (2 * (jNat : ℝ) * m : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by nlinarith [hm.2, hN_lo] : 2 * jNat * m ≤ N)
      nlinarith [Real.pi_pos]
  have hsin_ge_half : ∀ m ∈ Finset.Icc a b,
      (1 / 2 : ℝ) ≤ Real.sin (2 * Real.pi * jNat * m / N) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    refine half_le_sin_of_Icc ?_ ?_
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h12 : (N : ℝ) ≤ 12 * (jNat : ℝ) * m := by
        have h1 : N ≤ (4 * M + 1) * jNat := by nlinarith [hN_hi, hj1]
        have h2 : 4 * M + 1 ≤ 12 * a := by omega
        exact_mod_cast (by nlinarith [hm.1, hj1] : N ≤ 12 * jNat * m)
      nlinarith [Real.pi_pos]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h12 : 12 * (jNat : ℝ) * m ≤ 5 * (N : ℝ) := by
        have h1 : 12 * b ≤ 5 * (2 * M + 1) := by omega
        exact_mod_cast (by nlinarith [hm.2, hN_lo] : 12 * jNat * m ≤ 5 * N)
      nlinarith [Real.pi_pos]
  have hcard_ge : (M : ℝ) ≤ 3 * ((Finset.Icc a b).card : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : M ≤ 3 * (b + 1 - a))
  calc ((M + M : ℕ) : ℝ) / 6 = (M : ℝ) / 3 := by push_cast; ring
    _ ≤ ((Finset.Icc a b).card : ℝ) := by linarith
    _ = 2 * ∑ _m ∈ Finset.Icc a b, (1 / 2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ m ∈ Finset.Icc a b, Real.sin (2 * Real.pi * jNat * m / N) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsin_ge_half) zero_le_two
    _ ≤ 2 * ∑ m ∈ Finset.Icc 1 M, Real.sin (2 * Real.pi * jNat * m / N) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_ab fun m hm _ ↦ hsin_nonneg m hm) zero_le_two
    _ = ‖Matrix.CirculantFourier.circulantPosEigval
          (fun m ↦ (contiguousRingSymbol N (M + M) m : ℂ)) j‖ := by
        rw [hlam, hsum_eq, abs_of_nonneg (Finset.sum_nonneg hsin_nonneg)]
    _ ≤ ‖Matrix.rowCirculant (contiguousRingSymbol N (M + M))‖ := by
        rw [l2_opNorm_rowCirculant_eq_max_fourier]
        exact Finset.le_sup'
          (fun j ↦ ‖Matrix.CirculantFourier.circulantPosEigval
            (fun m ↦ (contiguousRingSymbol N (M + M) m : ℂ)) j‖)
          (Finset.mem_univ j)

/-- Linear upper bound for the contiguous `k`-regular ring graph (`\label{SeckRegularRMatrix}`,
L3453): `‖Matrix.rowCirculant (contiguousRingSymbol N k)‖ ≤ k`. -/
theorem l2_opNorm_contiguousRing_le {N k : ℕ} [NeZero N] (hk_even : Even k) (hk_lt : k < N) :
    ‖Matrix.rowCirculant (contiguousRingSymbol N k)‖ ≤ (k : ℝ) :=
  l2_opNorm_le_of_isSkewCirculant (isSkewCirculant_contiguousRingSymbol hk_even hk_lt)

end CirculantAndRing

/-! ### 6. Mixed Weak and Strong Pairwise Edge Bound (L1365-1391) -/

section WeakStrongRing

/-- Spectral norm bound for a `k`-regular polymatrix game whose edges decompose into at most
`⌊ρ k⌋` strong blocks (`±P`) and `k - ⌊ρ k⌋` weak blocks (`±ω P`) per row and column, with
`ρ, ω ∈ [0, 1]` (`\label{SecRprops}`, L1365-1391): `‖R‖ ≤ k * ‖P‖ * (ρ + (1 - ρ) * ω)`. -/
theorem l2_opNorm_weakStrongRing_le {ι B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype B] [DecidableEq B] {R strongPart weakPart : Matrix (Σ _ : ι, B) (Σ _ : ι, B) ℝ}
    {P : Matrix B B ℝ} {k : ℕ} {ρ ω : ℝ} (hdecomp : R = strongPart + ω • weakPart)
    (hρ : ρ ∈ Set.Icc 0 1) (hω : ω ∈ Set.Icc 0 1)
    (hstrong_entry : ∀ i j,
      edgePayoff strongPart i j = P ∨ edgePayoff strongPart i j = -P ∨
        edgePayoff strongPart i j = 0)
    (hweak_entry : ∀ i j,
      edgePayoff weakPart i j = P ∨ edgePayoff weakPart i j = -P ∨
        edgePayoff weakPart i j = 0)
    (hstrong_row : ∀ i,
      (Finset.univ.filter fun j ↦ edgePayoff strongPart i j ≠ 0).card ≤ Nat.floor (ρ * k))
    (hstrong_col : ∀ j,
      (Finset.univ.filter fun i ↦ edgePayoff strongPart i j ≠ 0).card ≤ Nat.floor (ρ * k))
    (hweak_row : ∀ i,
      (Finset.univ.filter fun j ↦ edgePayoff weakPart i j ≠ 0).card ≤ k - Nat.floor (ρ * k))
    (hweak_col : ∀ j,
      (Finset.univ.filter fun i ↦ edgePayoff weakPart i j ≠ 0).card ≤ k - Nat.floor (ρ * k)) :
    ‖R‖ ≤ (k : ℝ) * ‖P‖ * (ρ + (1 - ρ) * ω) := by
  have hfl_k : Nat.floor (ρ * (k : ℝ)) ≤ k :=
    Nat.floor_le_of_le (by nlinarith [hρ.2, show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hfl_r : (Nat.floor (ρ * (k : ℝ)) : ℝ) ≤ ρ * (k : ℝ) :=
    Nat.floor_le (mul_nonneg hρ.1 (Nat.cast_nonneg k))
  have hscalar : ((Nat.floor (ρ * (k : ℝ)) : ℝ) +
      ((k - Nat.floor (ρ * (k : ℝ)) : ℕ) : ℝ) * ω) * ‖P‖ ≤
      (k : ℝ) * ‖P‖ * (ρ + (1 - ρ) * ω) := by
    rw [Nat.cast_sub hfl_k, show (Nat.floor (ρ * (k : ℝ)) : ℝ) +
        ((k : ℝ) - (Nat.floor (ρ * (k : ℝ)) : ℝ)) * ω =
        (Nat.floor (ρ * (k : ℝ)) : ℝ) * (1 - ω) + (k : ℝ) * ω by ring,
      mul_assoc (k : ℝ) ‖P‖, mul_comm ‖P‖ _, ← mul_assoc,
      show (k : ℝ) * (ρ + (1 - ρ) * ω) = ρ * (k : ℝ) * (1 - ω) + (k : ℝ) * ω by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hfl_r, hω.2]) (norm_nonneg P)
  have hbd (fS fW : ι → Matrix B B ℝ) (hfS : ∀ t, fS t = P ∨ fS t = -P ∨ fS t = 0)
      (hfW : ∀ t, fW t = P ∨ fW t = -P ∨ fW t = 0)
      (hcS : (Finset.univ.filter fun t ↦ fS t ≠ 0).card ≤ Nat.floor (ρ * k))
      (hcW : (Finset.univ.filter fun t ↦ fW t ≠ 0).card ≤ k - Nat.floor (ρ * k)) :
      ∑ t : ι, ‖fS t + ω • fW t‖ ≤ (k : ℝ) * ‖P‖ * (ρ + (1 - ρ) * ω) := by
    have hs := sum_le_card_mul_of_imp (g := fun t ↦ ‖fS t‖) (norm_nonneg P)
      (fun t h ↦ by rw [not_not.mp h, norm_zero])
      (fun t ↦ by rcases hfS t with h | h | h <;> simp [h]) hcS
    have hw := sum_le_card_mul_of_imp (g := fun t ↦ ‖fW t‖) (norm_nonneg P)
      (fun t h ↦ by rw [not_not.mp h, norm_zero])
      (fun t ↦ by rcases hfW t with h | h | h <;> simp [h]) hcW
    calc ∑ t : ι, ‖fS t + ω • fW t‖
        ≤ ∑ t : ι, (‖fS t‖ + ω * ‖fW t‖) := Finset.sum_le_sum fun t _ ↦
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hω.1])
      _ = (∑ t : ι, ‖fS t‖) + ω * ∑ t : ι, ‖fW t‖ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hw hω.1, hscalar]
  have hR (i j : ι) :
      edgePayoff R i j = edgePayoff strongPart i j + ω • edgePayoff weakPart i j := by
    ext a b; simp [edgePayoff_apply, hdecomp]
  have hc0 : 0 ≤ (k : ℝ) * ‖P‖ * (ρ + (1 - ρ) * ω) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (norm_nonneg P)) (by nlinarith [hρ.1, hρ.2, hω.1])
  exact (l2_opNorm_le_block_max R).trans <| max_le
    ((blockRowNormSum_le_iff hc0).mpr fun i ↦ by
      simpa [hR] using hbd (edgePayoff strongPart i) (edgePayoff weakPart i)
        (hstrong_entry i) (hweak_entry i) (hstrong_row i) (hweak_row i))
    ((blockColNormSum_le_iff hc0).mpr fun j ↦ by
      simpa [hR] using hbd (fun i ↦ edgePayoff strongPart i j) (fun i ↦ edgePayoff weakPart i j)
        (fun i ↦ hstrong_entry i j) (fun i ↦ hweak_entry i j) (hstrong_col j) (hweak_col j))

end WeakStrongRing

/-! ### 6. Circulant Eigenvalue Lower Bound and `Ω(k)` Counterexamples -/

private lemma sin_pi_add_self (x : ℝ) : Real.sin (Real.pi + x) = -Real.sin x := by
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring

private lemma cos_bounds_of_Icc (θ : ℝ) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    1 - θ ^ 2 / 2 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 - 2 * (θ / 2 - (θ / 2) ^ 3 / 6) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := by
    rcases eq_or_lt_of_le hθ0 with rfl | _
    · simp
    · exact (Real.sin_lt (by linarith)).le
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_ge : θ / 2 - (θ / 2) ^ 3 / 6 ≤ Real.sin (θ / 2) := Real.sin_ge_sub_cube (by linarith)
  have hsub_nn : 0 ≤ θ / 2 - (θ / 2) ^ 3 / 6 := by
    have hsq : (θ / 2) ^ 2 ≤ 6 := by nlinarith [Real.pi_lt_d4]
    nlinarith
  exact ⟨by have := pow_le_pow_left₀ hsin_nn hsin_le 2; linarith,
    by have := pow_le_pow_left₀ hsub_nn hsin_ge 2; linarith⟩

/-- Counterexamples to the Fourier eigenvalue lower bound and `Ω(k)` growth claim for general
skew-symmetric `k`-regular circulants (`\label{SeckRegularRMatrix}`, lines 3446–3453):
1. For `N = 8, k = 6, j = 2` on `contiguousRingSymbol 8 6`,
   `‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₈ m : ℂ)) 2‖ = 0`, whereas
   `⌊6 / 4⌋ * min_diff = 1 > 0`.
2. For `N = 9, k = 8, j = 2` on `contiguousRingSymbol 9 8` (where `k / 4 = 2` is an even integer),
   `‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₉ m : ℂ)) 2‖ < ⌊8 / 4⌋ * min_diff`.
3. The `7`-node Paley skew-circulant `r := ![0, 1, 1, -1, 1, -1, -1]` satisfies
   `IsSkewCirculant r 6`, yet `‖Matrix.rowCirculant r‖ = Real.sqrt 7 < 6`. -/
theorem erratum_circulant_eig_lb_and_omega_k :
    let r₈ := contiguousRingSymbol 8 6
    let r₉ := contiguousRingSymbol 9 8
    let r₇ : Fin 7 → ℝ := ![0, 1, 1, -1, 1, -1, -1]
    IsSkewCirculant r₈ 6 ∧
      ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₈ m : ℂ)) 2‖ = 0 ∧
      ((6 / 4 : ℕ) : ℝ) *
          |Real.sin (2 * Real.pi * 2 * (2 - 1 : ℝ) / 8) -
            Real.sin (2 * Real.pi * 2 * (3 - 1 : ℝ) / 8)| = 1 ∧
      (∀ m ℓ : ℕ, 1 < m → m < ℓ → ℓ ≤ (8 + 1) / 2 →
        ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₈ m : ℂ)) 2‖ <
          ((6 / 4 : ℕ) : ℝ) *
            |Real.sin (2 * Real.pi * 2 * ((m : ℝ) - 1) / 8) -
              Real.sin (2 * Real.pi * 2 * ((ℓ : ℝ) - 1) / 8)|) ∧
      IsSkewCirculant r₉ 8 ∧
      (∀ m ℓ : ℕ, 1 < m → m < ℓ → ℓ ≤ (9 + 1) / 2 →
        ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₉ m : ℂ)) 2‖ <
          ((8 / 4 : ℕ) : ℝ) *
            |Real.sin (2 * Real.pi * 2 * ((m : ℝ) - 1) / 9) -
              Real.sin (2 * Real.pi * 2 * ((ℓ : ℝ) - 1) / 9)|) ∧
      IsSkewCirculant r₇ 6 ∧
      ‖Matrix.rowCirculant r₇‖ = Real.sqrt 7 ∧
      ‖Matrix.rowCirculant r₇‖ < 6 := by
  intro r₈ r₉ r₇
  have hr8_skew : IsSkewCirculant r₈ 6 :=
    isSkewCirculant_contiguousRingSymbol ⟨3, rfl⟩ (by norm_num)
  have hlam8 : ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₈ m : ℂ)) 2‖ = 0 := by
    rw [circulantFourierEig_skew ((isSkewCirculant_iff _ _).mp hr8_skew).2.1 2,
      ← Complex.ofReal_sum]
    have hsum : ∑ m ∈ Finset.Ico 1 ((8 + 1) / 2),
        r₈ (Fin.ofNat 8 m) *
          Real.sin (2 * Real.pi * ((2 : Fin 8) : ℕ) * m / ((8 : ℕ) : ℝ)) = 0 := by
      rw [show (8 + 1) / 2 = 4 by norm_num, Finset.sum_Ico_succ_top (by norm_num),
        Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num),
        Finset.Ico_self, Finset.sum_empty, zero_add]
      have hrv : r₈ (Fin.ofNat 8 1) = 1 ∧ r₈ (Fin.ofNat 8 2) = 1 ∧ r₈ (Fin.ofNat 8 3) = 1 := by
        simp [r₈, contiguousRingSymbol_apply]
      rw [hrv.1, hrv.2.1, hrv.2.2,
        show (2 * Real.pi * ((2 : Fin 8) : ℕ) * (1 : ℕ) / ((8 : ℕ) : ℝ) : ℝ) =
          Real.pi / 2 by norm_num; ring, Real.sin_pi_div_two,
        show (2 * Real.pi * ((2 : Fin 8) : ℕ) * (2 : ℕ) / ((8 : ℕ) : ℝ) : ℝ) =
          Real.pi by norm_num; ring, Real.sin_pi,
        show (2 * Real.pi * ((2 : Fin 8) : ℕ) * (3 : ℕ) / ((8 : ℕ) : ℝ) : ℝ) =
          Real.pi + Real.pi / 2 by norm_num; ring, sin_pi_add_self, Real.sin_pi_div_two]
      norm_num
    rw [hsum, Complex.ofReal_zero, mul_zero, norm_zero]
  have hdiff8_eq : ((6 / 4 : ℕ) : ℝ) * |Real.sin (2 * Real.pi * 2 * (2 - 1 : ℝ) / 8) -
      Real.sin (2 * Real.pi * 2 * (3 - 1 : ℝ) / 8)| = 1 := by
    rw [show 2 * Real.pi * 2 * (2 - 1 : ℝ) / 8 = Real.pi / 2 by ring,
      show 2 * Real.pi * 2 * (3 - 1 : ℝ) / 8 = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
    norm_num
  have hdiff8_all : ∀ m ℓ : ℕ, 1 < m → m < ℓ → ℓ ≤ (8 + 1) / 2 →
      ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₈ m : ℂ)) 2‖ < ((6 / 4 : ℕ) : ℝ) *
        |Real.sin (2 * Real.pi * 2 * ((m : ℝ) - 1) / 8) -
          Real.sin (2 * Real.pi * 2 * ((ℓ : ℝ) - 1) / 8)| := by
    intro m ℓ hm hml hl
    rw [hlam8]
    rcases (by omega : m = 2 ∧ ℓ = 3 ∨ m = 2 ∧ ℓ = 4 ∨ m = 3 ∧ ℓ = 4) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Nat.cast_ofNat]; rw [hdiff8_eq]; norm_num
    · rw [show 2 * Real.pi * 2 * (((2 : ℕ) : ℝ) - 1) / 8 = Real.pi / 2 by norm_num; ring,
        show 2 * Real.pi * 2 * (((4 : ℕ) : ℝ) - 1) / 8 = Real.pi + Real.pi / 2 by norm_num; ring,
        Real.sin_pi_div_two, sin_pi_add_self, Real.sin_pi_div_two]; norm_num
    · rw [show 2 * Real.pi * 2 * (((3 : ℕ) : ℝ) - 1) / 8 = Real.pi by norm_num; ring,
        show 2 * Real.pi * 2 * (((4 : ℕ) : ℝ) - 1) / 8 = Real.pi + Real.pi / 2 by norm_num; ring,
        Real.sin_pi, sin_pi_add_self, Real.sin_pi_div_two]; norm_num
  have hr9_skew : IsSkewCirculant r₉ 8 :=
    isSkewCirculant_contiguousRingSymbol ⟨4, rfl⟩ (by norm_num)
  let s9 : Fin 4 → ℝ := fun t ↦ Real.sin (4 * Real.pi * ((t : ℕ) + 1) / 9)
  have hs9_0 : 984 / 1000 ≤ s9 0 ∧ s9 0 ≤ 985 / 1000 := by
    rw [show s9 0 = Real.cos (Real.pi / 18) by
      simp only [s9, Fin.val_zero]; rw [← Real.sin_pi_div_two_sub]; congr 1; norm_num; ring]
    have hc := cos_bounds_of_Icc (Real.pi / 18) (by positivity) (by linarith [Real.pi_pos])
    have hcube : (Real.pi / 36) ^ 3 ≤ (31416 / 360000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 3
    have hsq : (31415 / 360000 - (31416 / 360000 : ℝ) ^ 3 / 6) ^ 2 ≤
        (Real.pi / 18 / 2 - (Real.pi / 18 / 2) ^ 3 / 6) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d4, Real.pi_lt_d4]) 2
    exact ⟨by nlinarith [Real.pi_lt_d4, Real.pi_gt_d4], by linarith⟩
  have hs9_1 : 341 / 1000 ≤ s9 1 ∧ s9 1 ≤ 350 / 1000 := by
    rw [show s9 1 = Real.sin (Real.pi / 9) by
      simp only [s9, Fin.val_one]; rw [← Real.sin_pi_sub]; congr 1; norm_num; ring]
    have hge := Real.sin_ge_sub_cube (by positivity : 0 ≤ Real.pi / 9)
    have hle := (Real.sin_lt (by positivity : 0 < Real.pi / 9)).le
    have hcube : (Real.pi / 9) ^ 3 ≤ (31416 / 90000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 3
    exact ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩
  have hs9_2 : -(867 / 1000) ≤ s9 2 ∧ s9 2 ≤ -(866 / 1000) := by
    rw [show s9 2 = -(Real.sqrt 3 / 2) by
      simp only [s9, Fin.val_two]
      rw [show (4 * Real.pi * (((2 : ℕ) : ℝ) + 1) / 9 : ℝ) = Real.pi + Real.pi / 3 by
        norm_num; ring, sin_pi_add_self, Real.sin_pi_div_three]]
    have hs3_lo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := (Real.lt_sqrt_of_sq_lt (by norm_num)).le
    have hs3_hi : Real.sqrt 3 ≤ 1734 / 1000 :=
      (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)).le
    constructor <;> linarith
  have hs9_3 : -(644 / 1000) ≤ s9 3 ∧ s9 3 ≤ -(619 / 1000) := by
    rw [show s9 3 = -Real.cos (5 * Real.pi / 18) by
      simp only [s9, show ((3 : Fin 4) : ℕ) = 3 by rfl]
      rw [show (4 * Real.pi * (((3 : ℕ) : ℝ) + 1) / 9 : ℝ) = 2 * Real.pi - 2 * Real.pi / 9 by
        norm_num; ring, Real.sin_two_pi_sub, ← Real.cos_pi_div_two_sub]; congr 2; ring]
    have hc := cos_bounds_of_Icc (5 * Real.pi / 18) (by positivity) (by linarith [Real.pi_pos])
    have hcube : (5 * Real.pi / 18 / 2) ^ 3 ≤ (5 * 31416 / 360000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 3
    have hsq_ge : (5 * 31415 / 360000 - (5 * 31416 / 360000 : ℝ) ^ 3 / 6) ^ 2 ≤
        (5 * Real.pi / 18 / 2 - (5 * Real.pi / 18 / 2) ^ 3 / 6) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d4]) 2
    have hsq_le : (5 * Real.pi / 18) ^ 2 ≤ (5 * 31416 / 180000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 2
    constructor <;> linarith
  have hlam9_lt :
      ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₉ m : ℂ)) 2‖ < 38 / 100 := by
    rw [circulantFourierEig_skew ((isSkewCirculant_iff _ _).mp hr9_skew).2.1 2,
      ← Complex.ofReal_sum, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    have hsum : ∑ m ∈ Finset.Ico 1 ((9 + 1) / 2),
        r₉ (Fin.ofNat 9 m) * Real.sin (2 * Real.pi * ((2 : Fin 9) : ℕ) * m / ((9 : ℕ) : ℝ)) =
        s9 0 + s9 1 + s9 2 + s9 3 := by
      rw [show (9 + 1) / 2 = 5 by norm_num, Finset.sum_Ico_succ_top (by norm_num),
        Finset.sum_Ico_succ_top (by norm_num), Finset.sum_Ico_succ_top (by norm_num),
        Finset.sum_Ico_succ_top (by norm_num), Finset.Ico_self, Finset.sum_empty, zero_add]
      have hrv : r₉ (Fin.ofNat 9 1) = 1 ∧ r₉ (Fin.ofNat 9 2) = 1 ∧
          r₉ (Fin.ofNat 9 3) = 1 ∧ r₉ (Fin.ofNat 9 4) = 1 := by
        simp [r₉, contiguousRingSymbol_apply]
      have ht (m : ℕ) (t : Fin 4) (hm : m = (t : ℕ) + 1) :
          Real.sin (2 * Real.pi * ((2 : Fin 9) : ℕ) * (m : ℝ) / ((9 : ℕ) : ℝ)) = s9 t := by
        subst hm; simp only [s9, show ((2 : Fin 9) : ℕ) = 2 by rfl]; congr 1; push_cast; ring
      rw [hrv.1, hrv.2.1, hrv.2.2.1, hrv.2.2.2]
      simp only [one_mul, ht 1 0 rfl, ht 2 1 rfl, ht 3 2 rfl, ht 4 3 rfl]
    rw [hsum]
    have habs : |s9 0 + s9 1 + s9 2 + s9 3| < 19 / 100 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hdiff9_all : ∀ m ℓ : ℕ, 1 < m → m < ℓ → ℓ ≤ (9 + 1) / 2 →
      ‖Matrix.CirculantFourier.circulantPosEigval (fun m ↦ (r₉ m : ℂ)) 2‖ < ((8 / 4 : ℕ) : ℝ) *
        |Real.sin (2 * Real.pi * 2 * ((m : ℝ) - 1) / 9) -
          Real.sin (2 * Real.pi * 2 * ((ℓ : ℝ) - 1) / 9)| := by
    intro m ℓ hm hml hl
    have harg (n : ℕ) (t : Fin 4) (hn : n = (t : ℕ) + 2) :
        Real.sin (2 * Real.pi * 2 * ((n : ℝ) - 1) / 9) = s9 t := by
      subst hn; simp only [s9]; congr 1; push_cast; norm_num; ring
    have hlb : (21 / 100 : ℝ) ≤
        |Real.sin (2 * Real.pi * 2 * ((m : ℝ) - 1) / 9) -
          Real.sin (2 * Real.pi * 2 * ((ℓ : ℝ) - 1) / 9)| := by
      rcases (by omega : m = 2 ∧ ℓ = 3 ∨ m = 2 ∧ ℓ = 4 ∨ m = 2 ∧ ℓ = 5 ∨
          m = 3 ∧ ℓ = 4 ∨ m = 3 ∧ ℓ = 5 ∨ m = 4 ∧ ℓ = 5) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [rw [harg 2 0 rfl, harg 3 1 rfl]; rw [harg 2 0 rfl, harg 4 2 rfl];
         rw [harg 2 0 rfl, harg 5 3 rfl]; rw [harg 3 1 rfl, harg 4 2 rfl];
         rw [harg 3 1 rfl, harg 5 3 rfl]; rw [harg 4 2 rfl, harg 5 3 rfl]] <;>
        first | (rw [abs_of_nonneg (by linarith)]; linarith)
              | (rw [abs_of_nonpos (by linarith)]; linarith)
    rw [show ((8 / 4 : ℕ) : ℝ) = 2 by norm_num]; linarith
  have hr7_skew : IsSkewCirculant r₇ 6 := by
    refine (isSkewCirculant_iff r₇ 6).mpr ⟨by simp [r₇], fun m ↦ by fin_cases m <;> norm_num [r₇],
      fun m ↦ by fin_cases m <;> simp [r₇], ?_⟩
    have hfilt : (Finset.univ.filter fun m : Fin 7 ↦ r₇ m ≠ 0) = Finset.univ.erase 0 := by
      ext m; fin_cases m <;> norm_num [r₇]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hpaley_norm : ‖Matrix.rowCirculant r₇‖ = Real.sqrt 7 := by
    let A : Matrix (Fin 7) (Fin 7) ℝ := Matrix.rowCirculant r₇
    have hshift : ∀ d : Fin 7, ∑ k : Fin 7, paley7Z k * paley7Z (k + d) =
        if d = 0 then 6 else -1 := by decide
    have hz_id : ∀ i j : Fin 7, ∑ k : Fin 7, paley7Z (i - k) * paley7Z (j - k) =
        if i = j then 6 else -1 := fun i j ↦ by
      have heq := Fintype.sum_equiv (Equiv.subLeft i)
        (fun k ↦ paley7Z (i - k) * paley7Z (j - k))
        (fun m ↦ paley7Z m * paley7Z (m + (j - i)))
        fun k ↦ congrArg (fun x ↦ paley7Z (i - k) * paley7Z x) (by rw [Equiv.subLeft_apply]; abel)
      have hiff : j - i = 0 ↔ i = j := by rw [sub_eq_zero, eq_comm]
      simp only [heq, hshift (j - i), hiff]
    have hATA : Aᵀ * A = (7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - Matrix.of fun _ _ ↦ 1 := by
      ext i j
      simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.rowCirculant_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
      have hcast : (∑ k : Fin 7, r₇ (i - k) * r₇ (j - k)) =
          ((∑ k : Fin 7, paley7Z (i - k) * paley7Z (j - k) : ℤ) : ℝ) := by
        have hr7_eq : ∀ m : Fin 7, r₇ m = (paley7Z m : ℝ) :=
          fun m ↦ by fin_cases m <;> norm_num [r₇, paley7Z]
        push_cast; exact Finset.sum_congr rfl fun k _ ↦ by rw [hr7_eq, hr7_eq]
      rw [hcast, hz_id i j]; split_ifs <;> norm_num
    have hsq : ‖A‖ ^ 2 = 7 := by
      rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      refine le_antisymm ?_ ?_
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
        change ‖WithLp.toLp 2 ((Aᵀ * A) *ᵥ x.ofLp)‖ ≤ 7 * ‖x‖
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _)), mul_pow,
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        have hmul : ∀ i : Fin 7, ((Aᵀ * A) *ᵥ x.ofLp) i =
            7 * x.ofLp i - ∑ j : Fin 7, x.ofLp j := fun i ↦ by
          rw [Matrix.mulVec_apply, dotProduct, hATA]
          simp [Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
        have hsum_sq : ∑ i : Fin 7, (7 * x.ofLp i - ∑ j : Fin 7, x.ofLp j) ^ 2 =
            49 * ∑ i : Fin 7, (x.ofLp i) ^ 2 - 7 * (∑ j : Fin 7, x.ofLp j) ^ 2 := by
          set S := ∑ j : Fin 7, x.ofLp j
          simp_rw [show ∀ i : Fin 7, (7 * x.ofLp i - S) ^ 2 =
            49 * (x.ofLp i) ^ 2 - 14 * S * x.ofLp i + S ^ 2 by intro; ring,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          change 49 * _ - 14 * S * S + 7 * S ^ 2 = _; ring
        rw [Finset.sum_congr rfl fun i _ ↦ by rw [WithLp.ofLp_toLp, hmul i], hsum_sq]
        nlinarith [sq_nonneg (∑ j : Fin 7, x.ofLp j)]
      · let v : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![1, -1, 0, 0, 0, 0, 0]
        have hv_norm : ‖v‖ = Real.sqrt 2 := by
          rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
          norm_num [v, Fin.sum_univ_succ]
        have hMv : (Aᵀ * A) *ᵥ v.ofLp = (7 : ℝ) • v.ofLp := by
          ext i; rw [Matrix.mulVec_apply, dotProduct, hATA]
          simp only [smul_eq_mul, Fin.sum_univ_succ, Pi.smul_apply]; fin_cases i <;> norm_num [v]
        have hbd := Matrix.l2_opNorm_mulVec (Aᵀ * A) v
        change ‖WithLp.toLp 2 ((Aᵀ * A) *ᵥ v.ofLp)‖ ≤ ‖Aᵀ * A‖ * ‖v‖ at hbd
        rw [hMv, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num), hv_norm] at hbd
        exact le_of_mul_le_mul_right hbd (Real.sqrt_pos.mpr (by norm_num))
    rw [← Real.sqrt_sq (norm_nonneg A), hsq]
  exact ⟨hr8_skew, hlam8, hdiff8_eq, hdiff8_all, hr9_skew, hdiff9_all, hr7_skew, hpaley_norm,
    by rw [hpaley_norm, Real.sqrt_lt' (by norm_num)]; norm_num⟩

end

end

end Papers.arxiv_2407_20128
