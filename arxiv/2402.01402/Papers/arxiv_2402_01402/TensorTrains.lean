module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Functional Tensor Trains, Block Sparsity, and TT-Gradient Cross

Lean 4 formalization of Section 3.2 ("Tree Based Tensor Representation - Tensor Trains",
lines 313–488) of Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised
learning techniques for the approximation of high dimensional functions and feedback control*
(`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.TensorTrains.tensorBasisEval`,
  `Papers.arxiv_2402_01402.TensorTrains.fttEval`,
  `Papers.arxiv_2402_01402.TensorTrains.fttCoreMat`,
  `Papers.arxiv_2402_01402.TensorTrains.fttPrefixMat`,
  `Papers.arxiv_2402_01402.TensorTrains.fttEval_eq_prod_fttCoreMat`,
  `Papers.arxiv_2402_01402.TensorTrains.fttEval_storageCount_le`,
  `Papers.arxiv_2402_01402.TensorTrains.fttEval_ofOuterProd`,
  `Papers.arxiv_2402_01402.TensorTrains.fttEval_add`,
  `Papers.arxiv_2402_01402.TensorTrains.additiveRank`,
  `Papers.arxiv_2402_01402.TensorTrains.exists_ftt_additive`.
* `Papers.arxiv_2402_01402.TensorTrains.IsOrthonormalProdBasis`,
  `Papers.arxiv_2402_01402.TensorTrains.sum_sq_tensorBasisEval_eq_sum_sq`.
* `Papers.arxiv_2402_01402.TensorTrains.IsUpperShiftBlockSparseCore`,
  `Papers.arxiv_2402_01402.TensorTrains.IsUpperShiftBlockSparse`,
  `Papers.arxiv_2402_01402.TensorTrains.blockSparseExampleCore`,
  `Papers.arxiv_2402_01402.TensorTrains.isUpperShiftBlockSparseCore_blockSparseExampleCore`,
  `Papers.arxiv_2402_01402.TensorTrains.prefixMat_eq_zero_of_isUpperShiftBlockSparse`,
  `Papers.arxiv_2402_01402.TensorTrains.eval_eq_zero_of_isUpperShiftBlockSparse`,
  `Papers.arxiv_2402_01402.TensorTrains.HasVariableLocality`,
  `Papers.arxiv_2402_01402.TensorTrains.HasVariableLocality.mono`,
  `Papers.arxiv_2402_01402.TensorTrains.hasVariableLocality_zero_iff`.
* `Papers.arxiv_2402_01402.TensorTrains.fttPartialEval`,
  `Papers.arxiv_2402_01402.TensorTrains.fttGradEval`,
  `Papers.arxiv_2402_01402.TensorTrains.hasDerivAt_fttEval_update`,
  `Papers.arxiv_2402_01402.TensorTrains.hasGradientAt_fttEval`,
  `Papers.arxiv_2402_01402.TensorTrains.ttGradientCrossLoss`,
  `Papers.arxiv_2402_01402.TensorTrains.ttGradientCrossLoss_nonneg`,
  `Papers.arxiv_2402_01402.TensorTrains.ttGradientCrossLoss_eq_zero_iff`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`):
  - Tensor-product basis expansion (`\label{eq:function_fulltensor}`, line 323), Functional Tensor
    Train evaluation (`\label{FTT}`, line 372), core-wise feature contraction (Figures 1 & 2),
    rank-one and additive FTT representations, and quadrature Parseval norm equivalence (line 413):
    `tensorBasisEval` through `sum_sq_tensorBasisEval_eq_sum_sq`.
  - Subsubsection 3.2.1 (Block-Sparse Tensor Trains, lines 419–455, Example *Block Sparsity* and
    variable locality Definition `\cite{Micha}`): `IsUpperShiftBlockSparseCore` through
    `hasVariableLocality_zero_iff`.
  - Subsubsection 3.2.2 (TT-Gradient Cross, lines 456–488):
    `fttPartialEval` through `ttGradientCrossLoss_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.TensorTrains

open _root_.TensorTrain
open scoped BigOperators Matrix

/-! ### 1. Functional Tensor Trains and core-wise feature contraction -/

section FunctionalTT

/-- Multivariate tensor-product basis expansion
`v(x) = ∑ i, c i * ∏ p, Ψ p (x p) (i p)` over univariate basis families `Ψ`. -/
def tensorBasisEval {d : ℕ} {n : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (c : ((p : Fin d) → Fin (n p)) → R) (x : Fin d → X) : R :=
  ∑ i : (p : Fin d) → Fin (n p), c i * ∏ p : Fin d, Ψ p (x p) (i p)

theorem tensorBasisEval_def {d : ℕ} {n : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (Ψ : (p : Fin d) → X → Fin (n p) → R) (c : ((p : Fin d) → Fin (n p)) → R) :
    tensorBasisEval Ψ c =
      fun x ↦ ∑ i : (p : Fin d) → Fin (n p), c i * ∏ p : Fin d, Ψ p (x p) (i p) := rfl

@[simp, grind =]
theorem tensorBasisEval_apply {d : ℕ} {n : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (c : ((p : Fin d) → Fin (n p)) → R) (x : Fin d → X) :
    tensorBasisEval Ψ c x =
      ∑ i : (p : Fin d) → Fin (n p), c i * ∏ p : Fin d, Ψ p (x p) (i p) := rfl

/-- Functional Tensor Train (FTT) evaluation of a tensor-train decomposition `T` against
univariate basis families `Ψ` at `x : Fin d → X`. -/
def fttEval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (x : Fin d → X) : R :=
  tensorBasisEval Ψ T.eval x

theorem fttEval_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R) :
    fttEval T Ψ =
      fun x ↦ ∑ i : (p : Fin d) → Fin (n p), T.eval i * ∏ p : Fin d, Ψ p (x p) (i p) := rfl

@[simp, grind =]
theorem fttEval_apply {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (x : Fin d → X) :
    fttEval T Ψ x =
      ∑ i : (p : Fin d) → Fin (n p), T.eval i * ∏ p : Fin d, Ψ p (x p) (i p) := rfl

/-- Core-wise feature contraction `M_p(x_p) := ∑ s, Ψ p x_p s • T.slice p s` of shape
`r_p × r_{p + 1}`, contracting the physical basis index `s` of core `p` with `Ψ p x_p`. -/
def fttCoreMat {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (p : Fin d) (x_p : X) :
    Matrix (Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
      (Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) R :=
  ∑ s : Fin (n p), Ψ p x_p s • T.slice p s

theorem fttCoreMat_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (p : Fin d) (x_p : X) :
    fttCoreMat T Ψ p x_p = ∑ s : Fin (n p), Ψ p x_p s • T.slice p s := rfl

@[simp, grind =]
theorem fttCoreMat_apply {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (p : Fin d) (x_p : X)
    (α : Fin (r ⟨p.1, Nat.lt_succ_of_le p.2.le⟩))
    (β : Fin (r ⟨p.1 + 1, Nat.succ_lt_succ p.2⟩)) :
    fttCoreMat T Ψ p x_p α β = ∑ s : Fin (n p), Ψ p x_p s * T.cores p α s β := by
  simp [fttCoreMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Ordered matrix product `M_0(x_0) * ⋯ * M_{k - 1}(x_{k - 1})` of feature-contracted cores
`M_p(x_p) = fttCoreMat T Ψ p (x p)` for `k ≤ d`. -/
def fttPrefixMat {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R) :
    (k : ℕ) → (hk : k ≤ d) → (Fin d → X) →
      Matrix (Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) R
  | 0, _, _ => 1
  | k + 1, hk, x =>
    fttPrefixMat T Ψ k (Nat.le_of_succ_le hk) x * fttCoreMat T Ψ ⟨k, hk⟩ (x ⟨k, hk⟩)

@[simp, grind =]
theorem fttPrefixMat_zero {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (h₀ : 0 ≤ d) (x : Fin d → X) : fttPrefixMat T Ψ 0 h₀ x = 1 := rfl

@[simp, grind =]
theorem fttPrefixMat_succ {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [Semiring R]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (k : ℕ) (hk : k + 1 ≤ d) (x : Fin d → X) :
    fttPrefixMat T Ψ (k + 1) hk x =
      fttPrefixMat T Ψ k (Nat.le_of_succ_le hk) x * fttCoreMat T Ψ ⟨k, hk⟩ (x ⟨k, hk⟩) := rfl

private def extendPrefixIdx {d : ℕ} {n : Fin d → ℕ} [∀ p, NeZero (n p)]
    (k : ℕ) (hk : k ≤ d) (i : (q : Fin k) → Fin (n ⟨q.1, lt_of_lt_of_le q.2 hk⟩))
    (p : Fin d) : Fin (n p) :=
  if hp : p.1 < k then i ⟨p.1, hp⟩ else 0

private lemma fttPrefixMat_eq_sum {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*}
    [CommSemiring R] [∀ p, NeZero (n p)]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (k : ℕ) (hk : k ≤ d) (x : Fin d → X) :
    fttPrefixMat T Ψ k hk x =
      ∑ i : (q : Fin k) → Fin (n ⟨q.1, lt_of_lt_of_le q.2 hk⟩),
        (∏ q : Fin k, Ψ ⟨q.1, lt_of_lt_of_le q.2 hk⟩ (x ⟨q.1, lt_of_lt_of_le q.2 hk⟩) (i q)) •
          T.prefixMat k hk (extendPrefixIdx k hk i) := by
  induction k with
  | zero =>
    simp only [fttPrefixMat_zero, TTDecomposition.prefixMat_zero, Finset.univ_unique,
      Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | succ k ih =>
    let hk' : k ≤ d := Nat.le_of_succ_le hk
    let e : ((q : Fin k) → Fin (n ⟨q.1, lt_of_lt_of_le q.2 hk'⟩)) × Fin (n ⟨k, hk⟩) ≃
        ((q : Fin (k + 1)) → Fin (n ⟨q.1, lt_of_lt_of_le q.2 hk⟩)) :=
      { toFun := fun ⟨i', s⟩ q ↦
          if hq : q.1 < k then i' ⟨q.1, hq⟩
          else Fin.cast (by congr 1; ext; dsimp; omega) s
        invFun := fun i ↦ (fun q ↦ i q.castSucc, i (Fin.last k))
        left_inv := by
          rintro ⟨i', s⟩; ext q
          · simp [q.2]
          · simp [Fin.last]
        right_inv := by
          intro i; ext q; dsimp; split_ifs with hq
          · rfl
          · have hqk : q = Fin.last k := Fin.ext (by dsimp; omega); subst hqk; simp }
    rw [fttPrefixMat_succ, ih hk', fttCoreMat_def, Matrix.sum_mul, ← e.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, TTDecomposition.prefixMat_succ]
    have hprod :
        (∏ q : Fin (k + 1),
          Ψ ⟨q.1, lt_of_lt_of_le q.2 hk⟩ (x ⟨q.1, lt_of_lt_of_le q.2 hk⟩) (e (i', s) q)) =
        (∏ q : Fin k, Ψ ⟨q.1, lt_of_lt_of_le q.2 hk'⟩ (x ⟨q.1, lt_of_lt_of_le q.2 hk'⟩) (i' q)) *
          Ψ ⟨k, hk⟩ (x ⟨k, hk⟩) s := by
      rw [Fin.prod_univ_castSucc]
      exact congr_arg₂ (· * ·) (Finset.prod_congr rfl fun q _ ↦ by simp [e, q.2])
        (by simp [e, Fin.last])
    have hpref : T.prefixMat k hk' (extendPrefixIdx (k + 1) hk (e (i', s))) =
        T.prefixMat k hk' (extendPrefixIdx k hk' i') :=
      T.prefixMat_eq_of_eq_lt k hk' fun p hp ↦ by
        simp [extendPrefixIdx, hp, Nat.lt_succ_of_lt hp, e]
    rw [hprod, hpref, show extendPrefixIdx (k + 1) hk (e (i', s)) ⟨k, hk⟩ = s by
      simp [extendPrefixIdx, e, Fin.last]]

/-- Contraction diagram theorem (Figures 1 & 2): `fttEval T Ψ x` equals
the `(0, 0)` entry of the ordered matrix product `fttPrefixMat T Ψ d le_rfl x` of the
feature-contracted cores `fttCoreMat T Ψ p (x p)` across `p : Fin d`. -/
theorem fttEval_eq_prod_fttCoreMat {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (x : Fin d → X) :
    fttEval T Ψ x =
      fttPrefixMat T Ψ d le_rfl x ⟨0, NeZero.pos (r 0)⟩ ⟨0, NeZero.pos (r (Fin.last d))⟩ := by
  by_cases hn0 : ∀ p : Fin d, 0 < n p
  · have : ∀ p : Fin d, NeZero (n p) := fun p ↦ ⟨Nat.ne_of_gt (hn0 p)⟩
    rw [fttPrefixMat_eq_sum T Ψ d le_rfl x, Matrix.sum_apply, fttEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hext : extendPrefixIdx d le_rfl i = i := by ext p; simp [extendPrefixIdx, p.2]
    rw [Matrix.smul_apply, smul_eq_mul, hext, mul_comm, TTDecomposition.eval_def]
  · push Not at hn0; obtain ⟨p₀, hp₀⟩ := hn0
    have hn_zero : n p₀ = 0 := Nat.eq_zero_of_le_zero hp₀
    have hempty : IsEmpty ((p : Fin d) → Fin (n p)) := ⟨fun i ↦ Fin.elim0 (hn_zero ▸ i p₀)⟩
    have hcoeff_zero : ∀ k (hk : k ≤ d), fttPrefixMat T Ψ k hk x = 0 ∨ k ≤ p₀.1 := by
      intro k hk; induction k with
      | zero => exact Or.inr (Nat.zero_le _)
      | succ k ih =>
        rcases ih (Nat.le_of_succ_le hk) with h0 | hle
        · left; rw [fttPrefixMat_succ, h0, Matrix.zero_mul]
        · by_cases hkp : k = p₀.1
          · left; have hp_eq : (⟨k, hk⟩ : Fin d) = p₀ := Fin.ext hkp
            have hcore : fttCoreMat T Ψ ⟨k, hk⟩ (x ⟨k, hk⟩) = 0 := by
              rw [fttCoreMat_def]; apply Finset.sum_eq_zero; intro s _
              exact Fin.elim0 (hn_zero ▸ (hp_eq ▸ s))
            rw [fttPrefixMat_succ, hcore, Matrix.mul_zero]
          · right; omega
    have hzero : fttPrefixMat T Ψ d le_rfl x = 0 :=
      (hcoeff_zero d le_rfl).resolve_right (Nat.not_le_of_gt p₀.2)
    rw [fttEval_apply, Finset.sum_eq_zero (fun i _ ↦ False.elim (hempty.false i)), hzero,
      Matrix.zero_apply]

/-- Storage and contraction complexity bound (`O(d N R_{max}^2)`): forming and contracting the
feature-contracted core matrices uses at most `storageCount d n r ≤ d * N * Rmax ^ 2` scalar
entries when `n p ≤ N` and `r k ≤ Rmax`. -/
theorem fttEval_storageCount_le {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {N Rmax : ℕ}
    (hn : ∀ p : Fin d, n p ≤ N) (hr : ∀ k : Fin (d + 1), r k ≤ Rmax) :
    storageCount d n r ≤ d * N * Rmax ^ 2 :=
  storageCount_le_mul_sq hn hr

/-- Exact rank-1 Functional Tensor Train factorization: evaluating `TTDecomposition.ofOuterProd u`
against `Ψ` factors as the product of univariate expansions `∏ p, ∑ s, u p s * Ψ p (x p) s`. -/
theorem fttEval_ofOuterProd {d : ℕ} {n : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (u : (p : Fin d) → Fin (n p) → R)
    (Ψ : (p : Fin d) → X → Fin (n p) → R) (x : Fin d → X) :
    fttEval (TTDecomposition.ofOuterProd u) Ψ x =
      ∏ p : Fin d, ∑ s : Fin (n p), u p s * Ψ p (x p) s := by
  rw [fttEval_apply]
  simp only [TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun p s ↦ u p s * Ψ p (x p) s).symm

/-- Additivity of Functional Tensor Train evaluation under `TTDecomposition.add` for `d > 0`. -/
theorem fttEval_add {d : ℕ} {n : Fin d → ℕ} {r₁ r₂ : Fin (d + 1) → ℕ} {X R : Type*}
    [CommSemiring R] [NeZero (r₁ 0)] [NeZero (r₁ (Fin.last d))]
    [NeZero (r₂ 0)] [NeZero (r₂ (Fin.last d))]
    (T₁ : TTDecomposition d n r₁ R) (T₂ : TTDecomposition d n r₂ R)
    (hr10 : r₁ 0 = 1) (hr1d : r₁ (Fin.last d) = 1)
    (hr20 : r₂ 0 = 1) (hr2d : r₂ (Fin.last d) = 1) (hd : 0 < d)
    (Ψ : (p : Fin d) → X → Fin (n p) → R) (x : Fin d → X) :
    fttEval (T₁.add T₂ hr10 hr1d hr20 hr2d) Ψ x = fttEval T₁ Ψ x + fttEval T₂ Ψ x := by
  simp only [fttEval_apply, TTDecomposition.eval_add T₁ T₂ hr10 hr1d hr20 hr2d hd, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

/-- Bond-rank profile for rank-2 additive Functional Tensor Trains: `1` at the boundaries
`k = 0` and `k = d`, and `2` at every interior bond `0 < k < d`. -/
def additiveRank (d : ℕ) (k : Fin (d + 1)) : ℕ :=
  if k.1 = 0 ∨ k.1 = d then 1 else 2

theorem additiveRank_def (d : ℕ) (k : Fin (d + 1)) :
    additiveRank d k = if k.1 = 0 ∨ k.1 = d then 1 else 2 := rfl

@[simp, grind =]
theorem additiveRank_zero (d : ℕ) : additiveRank d 0 = 1 := by simp [additiveRank]

@[simp, grind =]
theorem additiveRank_last (d : ℕ) : additiveRank d (Fin.last d) = 1 := by simp [additiveRank]

theorem additiveRank_interior {d : ℕ} {k : Fin (d + 1)} (hk0 : k.1 ≠ 0) (hkd : k.1 ≠ d) :
    additiveRank d k = 2 := by simp [additiveRank, hk0, hkd]

private instance instNeZeroAdditiveRankZero (d : ℕ) : NeZero (additiveRank d 0) := ⟨by simp⟩

private instance instNeZeroAdditiveRankLast (d : ℕ) : NeZero (additiveRank d (Fin.last d)) :=
  ⟨by simp⟩

private def additiveTT {d : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R]
    (c₀ a : (p : Fin d) → Fin (n p) → R) :
    TTDecomposition d n (additiveRank d) R where
  cores p α s β :=
    if p.1 = 0 ∧ p.1 + 1 = d then a p s
    else if p.1 = 0 then if β.1 = 0 then a p s else c₀ p s
    else if p.1 + 1 = d then if α.1 = 0 then c₀ p s else a p s
    else if α.1 = 0 ∧ β.1 = 0 then c₀ p s
    else if α.1 = 1 ∧ β.1 = 0 then a p s
    else if α.1 = 1 ∧ β.1 = 1 then c₀ p s
    else 0

/-- Exact rank-2 FTT representation of separable additive functions: for `d > 0`, if each
univariate basis family `Ψ p` spans the constant function `1` and a univariate component `g p`,
then `x ↦ ∑ p : Fin d, g p (x p)` is represented exactly by an FTT of boundary ranks `1` and
interior ranks `2`. -/
theorem exists_ftt_additive {d : ℕ} {n : Fin d → ℕ} {X R : Type*} [CommSemiring R] (hd : 0 < d)
    (Ψ : (p : Fin d) → X → Fin (n p) → R)
    (h1 : ∀ p : Fin d, ∃ c₀ : Fin (n p) → R, ∀ y : X, ∑ s : Fin (n p), c₀ s * Ψ p y s = 1)
    (g : (p : Fin d) → X → R)
    (hg : ∀ p : Fin d, ∃ a : Fin (n p) → R, ∀ y : X, g p y = ∑ s : Fin (n p), a s * Ψ p y s) :
    ∃ (r : Fin (d + 1) → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last d)))
      (T : TTDecomposition d n r R),
      r 0 = 1 ∧ r (Fin.last d) = 1 ∧
      (∀ k : Fin (d + 1), k.1 ≠ 0 → k.1 ≠ d → r k = 2) ∧
      ∀ x : Fin d → X, fttEval T Ψ x = ∑ p : Fin d, g p (x p) := by
  choose c₀ hc₀ using h1
  choose a ha using hg
  refine ⟨additiveRank d, inferInstance, inferInstance, additiveTT c₀ a,
    additiveRank_zero d, additiveRank_last d, fun _ h0 hd ↦ additiveRank_interior h0 hd, ?_⟩
  intro x
  rw [fttEval_eq_prod_fttCoreMat]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with rfl | hd2
  · rw [fttPrefixMat_succ, fttPrefixMat_zero, Matrix.one_mul, fttCoreMat_apply]
    simp only [additiveTT, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ha 0 (x 0)]
    exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  · have hpref : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < d),
        fttPrefixMat (additiveTT c₀ a) Ψ k hklt.le x
          ⟨0, NeZero.pos (additiveRank d 0)⟩
          ⟨0, by simp [additiveRank, Nat.ne_of_gt hk1, Nat.ne_of_lt hklt]⟩ =
          (∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 < k), g p (x p)) ∧
        fttPrefixMat (additiveTT c₀ a) Ψ k hklt.le x
          ⟨0, NeZero.pos (additiveRank d 0)⟩
          ⟨1, by simp [additiveRank, Nat.ne_of_gt hk1, Nat.ne_of_lt hklt]⟩ = 1 := by
      intro k hk1 hklt; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; have hne1 : (1 : ℕ) ≠ d := by omega
          rw [fttPrefixMat_succ, fttPrefixMat_zero, Matrix.one_mul]
          refine ⟨?_, ?_⟩
          · rw [fttCoreMat_apply]
            have hfilt : Finset.univ.filter (fun p : Fin d ↦ p.1 < 1) = {⟨0, hd⟩} := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_singleton, ha ⟨0, hd⟩ (x ⟨0, hd⟩)]
            exact Finset.sum_congr rfl fun s _ ↦ by
              simp only [additiveTT, hne1, and_false, ↓reduceIte, mul_comm]
          · rw [fttCoreMat_apply, ← hc₀ ⟨0, hd⟩ (x ⟨0, hd⟩)]
            exact Finset.sum_congr rfl fun s _ ↦ by
              simp only [additiveTT, hne1, and_false, ↓reduceIte, one_ne_zero, mul_comm]
        · have hk_lt_d : k < d := Nat.lt_of_succ_lt hklt
          have hne_kd : k + 1 ≠ d := Nat.ne_of_lt hklt
          obtain ⟨ih0, ih1⟩ := ih (Nat.pos_of_ne_zero hk0) hk_lt_d
          have hrk : additiveRank d ⟨k, Nat.lt_succ_of_le hk_lt_d.le⟩ = 2 :=
            additiveRank_interior hk0 (Nat.ne_of_lt hk_lt_d)
          have hsum2 : ∀ f : Fin (additiveRank d ⟨k, Nat.lt_succ_of_le hk_lt_d.le⟩) → R,
              ∑ γ, f γ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := fun f ↦ by
            rw [← (finCongr hrk).symm.sum_comp, Fin.sum_univ_two]; rfl
          have hfilt : Finset.univ.filter (fun p : Fin d ↦ p.1 < k + 1) =
              insert ⟨k, hk_lt_d⟩ (Finset.univ.filter (fun p : Fin d ↦ p.1 < k)) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnot : (⟨k, hk_lt_d⟩ : Fin d) ∉
              Finset.univ.filter (fun p : Fin d ↦ p.1 < k) := by simp
          rw [fttPrefixMat_succ, Matrix.mul_apply, Matrix.mul_apply, hsum2, hsum2]
          refine ⟨?_, ?_⟩
          · rw [ih0, ih1, one_mul, fttCoreMat_apply, fttCoreMat_apply, hfilt,
              Finset.sum_insert hnot, add_comm]
            have hmid0 : (∑ s : Fin (n ⟨k, hk_lt_d⟩),
                Ψ ⟨k, hk_lt_d⟩ (x ⟨k, hk_lt_d⟩) s *
                  (additiveTT c₀ a).cores ⟨k, hk_lt_d⟩
                    ⟨0, by simp [additiveRank, hk0, Nat.ne_of_lt hk_lt_d]⟩ s
                    ⟨0, by simp [additiveRank, hne_kd]⟩) = 1 := by
              rw [← hc₀ ⟨k, hk_lt_d⟩ (x ⟨k, hk_lt_d⟩)]
              exact Finset.sum_congr rfl fun s _ ↦ by
                simp only [additiveTT, hk0, hne_kd, and_self, ↓reduceIte, mul_comm]
            rw [hmid0, mul_one]
            congr 1
            rw [ha ⟨k, hk_lt_d⟩ (x ⟨k, hk_lt_d⟩)]
            exact Finset.sum_congr rfl fun s _ ↦ by
              simp only [additiveTT, hk0, hne_kd, and_self, false_and, one_ne_zero, ↓reduceIte,
                mul_comm]
          · rw [ih0, ih1, one_mul, fttCoreMat_apply, fttCoreMat_apply]
            have hz : (∑ s : Fin (n ⟨k, hk_lt_d⟩),
                Ψ ⟨k, hk_lt_d⟩ (x ⟨k, hk_lt_d⟩) s *
                  (additiveTT c₀ a).cores ⟨k, hk_lt_d⟩
                    ⟨0, by simp [additiveRank, hk0, Nat.ne_of_lt hk_lt_d]⟩ s
                    ⟨1, by simp [additiveRank, hne_kd]⟩) = 0 :=
              Finset.sum_eq_zero fun s _ ↦ by simp [additiveTT, hk0, hne_kd]
            rw [hz, mul_zero, zero_add, ← hc₀ ⟨k, hk_lt_d⟩ (x ⟨k, hk_lt_d⟩)]
            exact Finset.sum_congr rfl fun s _ ↦ by
              simp only [additiveTT, hk0, hne_kd, and_self, and_false, one_ne_zero, ↓reduceIte,
                mul_comm]
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd'lt : d' < d' + 1 := Nat.lt_succ_self d'
    have hd'0 : d' ≠ 0 := fun h ↦ by simp [h] at hd2
    obtain ⟨ih0, ih1⟩ := hpref d' (Nat.pos_of_ne_zero hd'0) hd'lt
    have hrd' : additiveRank (d' + 1) ⟨d', Nat.lt_succ_of_le hd'lt.le⟩ = 2 :=
      additiveRank_interior hd'0 (Nat.ne_of_lt hd'lt)
    have hsum2 : ∀ f : Fin (additiveRank (d' + 1) ⟨d', Nat.lt_succ_of_le hd'lt.le⟩) → R,
        ∑ γ, f γ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := fun f ↦ by
      rw [← (finCongr hrd').symm.sum_comp, Fin.sum_univ_two]; rfl
    rw [fttPrefixMat_succ, Matrix.mul_apply, hsum2, ih0, ih1, one_mul, fttCoreMat_apply,
      fttCoreMat_apply, Fin.sum_univ_castSucc]
    have hfilt : Finset.univ.filter (fun p : Fin (d' + 1) ↦ p.1 < d') =
        Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective d'⟩ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castSucc]
      exact ⟨fun hp ↦ ⟨⟨p.1, hp⟩, rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.2⟩
    rw [hfilt, Finset.sum_map]
    have hlast0 : (∑ s : Fin (n ⟨d', hd'lt⟩),
        Ψ ⟨d', hd'lt⟩ (x ⟨d', hd'lt⟩) s *
          (additiveTT c₀ a).cores ⟨d', hd'lt⟩
            ⟨0, by simp [additiveRank, hd'0]⟩ s
            ⟨0, by simp [additiveRank]⟩) = 1 := by
      rw [← hc₀ ⟨d', hd'lt⟩ (x ⟨d', hd'lt⟩)]
      exact Finset.sum_congr rfl fun s _ ↦ by
        simp only [additiveTT, hd'0, false_and, ↓reduceIte, mul_comm]
    rw [hlast0, mul_one]
    congr 1
    rw [ha (Fin.last d') (x (Fin.last d'))]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [additiveTT, hd'0, false_and, one_ne_zero, ↓reduceIte, Fin.last, mul_comm]

end FunctionalTT

/-! ### 2. Discrete quadrature Parseval norm identity -/

section QuadratureParseval

/-- Discrete quadrature orthonormality of univariate basis families `Ψ` with respect to
quadrature weights `w` and nodes `node` across all coordinates `p : Fin d`. -/
def IsOrthonormalProdBasis {d : ℕ} {n m : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (w : (p : Fin d) → Fin (m p) → R) (node : (p : Fin d) → Fin (m p) → X)
    (Ψ : (p : Fin d) → X → Fin (n p) → R) : Prop :=
  ∀ (p : Fin d) (s s' : Fin (n p)),
    ∑ q : Fin (m p), w p q * Ψ p (node p q) s * Ψ p (node p q) s' = if s = s' then 1 else 0

theorem isOrthonormalProdBasis_def {d : ℕ} {n m : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (w : (p : Fin d) → Fin (m p) → R) (node : (p : Fin d) → Fin (m p) → X)
    (Ψ : (p : Fin d) → X → Fin (n p) → R) :
    IsOrthonormalProdBasis w node Ψ =
      ∀ (p : Fin d) (s s' : Fin (n p)),
        ∑ q : Fin (m p), w p q * Ψ p (node p q) s * Ψ p (node p q) s' =
          if s = s' then 1 else 0 := rfl

@[simp, grind =]
theorem isOrthonormalProdBasis_iff {d : ℕ} {n m : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    (w : (p : Fin d) → Fin (m p) → R) (node : (p : Fin d) → Fin (m p) → X)
    (Ψ : (p : Fin d) → X → Fin (n p) → R) :
    IsOrthonormalProdBasis w node Ψ ↔
      ∀ (p : Fin d) (s s' : Fin (n p)),
        ∑ q : Fin (m p), w p q * Ψ p (node p q) s * Ψ p (node p q) s' =
          if s = s' then 1 else 0 := Iff.rfl

/-- Discrete quadrature Parseval norm identity (line 413): for a quadrature-orthonormal
tensor-product basis `Ψ`, the weighted quadrature `L²` norm squared of `tensorBasisEval Ψ c`
equals the Frobenius norm squared `∑ i, c i ^ 2` of the coefficient tensor `c`. -/
theorem sum_sq_tensorBasisEval_eq_sum_sq {d : ℕ} {n m : Fin d → ℕ} {X R : Type*} [CommSemiring R]
    {w : (p : Fin d) → Fin (m p) → R} {node : (p : Fin d) → Fin (m p) → X}
    {Ψ : (p : Fin d) → X → Fin (n p) → R} (horth : IsOrthonormalProdBasis w node Ψ)
    (c : ((p : Fin d) → Fin (n p)) → R) :
    ∑ q : (p : Fin d) → Fin (m p),
        (∏ p : Fin d, w p (q p)) * (tensorBasisEval Ψ c (fun p ↦ node p (q p))) ^ 2 =
      ∑ i : (p : Fin d) → Fin (n p), c i ^ 2 := by
  have hsq : ∀ q : (p : Fin d) → Fin (m p),
      (∏ p : Fin d, w p (q p)) * (tensorBasisEval Ψ c (fun p ↦ node p (q p))) ^ 2 =
        ∑ i, ∑ i', c i * c i' *
          ∏ p : Fin d, w p (q p) * Ψ p (node p (q p)) (i p) * Ψ p (node p (q p)) (i' p) := by
    intro q; rw [tensorBasisEval_apply, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    calc (∏ p : Fin d, w p (q p)) *
            ((c i * ∏ p : Fin d, Ψ p (node p (q p)) (i p)) *
             (c i' * ∏ p : Fin d, Ψ p (node p (q p)) (i' p)))
        = (c i * c i') * ((∏ p : Fin d, w p (q p)) *
            ((∏ p : Fin d, Ψ p (node p (q p)) (i p)) *
             (∏ p : Fin d, Ψ p (node p (q p)) (i' p)))) := by ring
      _ = c i * c i' * ∏ p : Fin d,
            w p (q p) * Ψ p (node p (q p)) (i p) * Ψ p (node p (q p)) (i' p) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact congr_arg _ (Finset.prod_congr rfl fun p _ ↦ by ring)
  simp_rw [hsq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have hinner : ∀ i' : (p : Fin d) → Fin (n p),
      (∑ q : (p : Fin d) → Fin (m p), c i * c i' *
        ∏ p : Fin d, w p (q p) * Ψ p (node p (q p)) (i p) * Ψ p (node p (q p)) (i' p)) =
      c i * c i' * (if i = i' then 1 else 0) := by
    intro i'
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum fun p q ↦ w p q * Ψ p (node p q) (i p) * Ψ p (node p q) (i' p)]
    congr 1
    rw [Finset.prod_congr rfl fun p _ ↦ horth p (i p) (i' p)]
    by_cases hii' : i = i'
    · subst hii'; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hii']
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hii'
      exact Finset.prod_eq_zero (Finset.mem_univ p₀)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hp₀)
  simp_rw [hinner, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

end QuadratureParseval

/-! ### 3. Block-sparse tensor trains and variable locality -/

section BlockSparseAndLocality

/-- Upper-shift block sparsity of a single three-way tensor-train core `G`: every nonzero entry
`G α s β ≠ 0` satisfies the degree-conservation relation `α + s = β`. -/
def IsUpperShiftBlockSparseCore {rL m rR : ℕ} {R : Type*} [Zero R]
    (G : Fin rL → Fin m → Fin rR → R) : Prop :=
  ∀ (α : Fin rL) (s : Fin m) (β : Fin rR), G α s β ≠ 0 → α.1 + s.1 = β.1

theorem isUpperShiftBlockSparseCore_def {rL m rR : ℕ} {R : Type*} [Zero R]
    (G : Fin rL → Fin m → Fin rR → R) :
    IsUpperShiftBlockSparseCore G =
      ∀ (α : Fin rL) (s : Fin m) (β : Fin rR), G α s β ≠ 0 → α.1 + s.1 = β.1 := rfl

@[simp, grind =]
theorem isUpperShiftBlockSparseCore_iff {rL m rR : ℕ} {R : Type*} [Zero R]
    (G : Fin rL → Fin m → Fin rR → R) :
    IsUpperShiftBlockSparseCore G ↔
      ∀ (α : Fin rL) (s : Fin m) (β : Fin rR), G α s β ≠ 0 → α.1 + s.1 = β.1 := Iff.rfl

/-- Upper-shift block sparsity of a tensor-train decomposition `T`: every core `T.cores p` is
upper-shift block sparse. -/
def IsUpperShiftBlockSparse {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*} [Zero R]
    (T : TTDecomposition d n r R) : Prop :=
  ∀ p : Fin d, IsUpperShiftBlockSparseCore (T.cores p)

theorem isUpperShiftBlockSparse_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [Zero R] (T : TTDecomposition d n r R) :
    IsUpperShiftBlockSparse T = ∀ p : Fin d, IsUpperShiftBlockSparseCore (T.cores p) := rfl

@[simp, grind =]
theorem isUpperShiftBlockSparse_iff {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {R : Type*}
    [Zero R] (T : TTDecomposition d n r R) :
    IsUpperShiftBlockSparse T ↔ ∀ p : Fin d, IsUpperShiftBlockSparseCore (T.cores p) := Iff.rfl

/-- Concrete `4 × 4 × 4` core for Example *Block Sparsity* (`p = 4`, `g = 3`) with `1` on the
active superdiagonals `α + s = β` and `0` elsewhere. -/
def blockSparseExampleCore {R : Type*} [Zero R] [One R] (α : Fin 4) (s : Fin 4) (β : Fin 4) : R :=
  if α.1 + s.1 = β.1 then 1 else 0

theorem blockSparseExampleCore_def {R : Type*} [Zero R] [One R]
    (α : Fin 4) (s : Fin 4) (β : Fin 4) :
    blockSparseExampleCore α s β = (if α.1 + s.1 = β.1 then (1 : R) else 0) := rfl

@[simp, grind =]
theorem blockSparseExampleCore_apply {R : Type*} [Zero R] [One R]
    (α : Fin 4) (s : Fin 4) (β : Fin 4) :
    blockSparseExampleCore α s β = (if α.1 + s.1 = β.1 then (1 : R) else 0) := rfl

/-- `blockSparseExampleCore` satisfies `IsUpperShiftBlockSparseCore`. -/
theorem isUpperShiftBlockSparseCore_blockSparseExampleCore :
    IsUpperShiftBlockSparseCore (blockSparseExampleCore (R := ℝ)) := by
  intro α s β h; rw [blockSparseExampleCore_apply] at h
  split_ifs at h with heq
  · exact heq
  · exact absurd rfl h

/-- The four `4 × 4` sparsity slices of Example *Block Sparsity* (`s = 0, 1, 2, 3`). -/
theorem blockSparseExampleCore_slice_zero :
    Matrix.of (fun α β ↦ blockSparseExampleCore (R := ℝ) α 0 β) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext α β; fin_cases α <;> fin_cases β <;> rfl

theorem blockSparseExampleCore_slice_one :
    Matrix.of (fun α β ↦ blockSparseExampleCore (R := ℝ) α 1 β) =
      !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  ext α β; fin_cases α <;> fin_cases β <;> rfl

theorem blockSparseExampleCore_slice_two :
    Matrix.of (fun α β ↦ blockSparseExampleCore (R := ℝ) α 2 β) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext α β; fin_cases α <;> fin_cases β <;> rfl

theorem blockSparseExampleCore_slice_three :
    Matrix.of (fun α β ↦ blockSparseExampleCore (R := ℝ) α 3 β) =
      !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext α β; fin_cases α <;> fin_cases β <;> rfl

/-- Prefix degree-conservation theorem: for an upper-shift block-sparse tensor train `T`, any
nonzero `(α₀, β_k)` entry of `T.prefixMat k hk i` satisfies `α₀.1 + ∑_{p < k} (i p).1 = β_k.1`. -/
theorem prefixMat_eq_zero_of_isUpperShiftBlockSparse {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    {T : TTDecomposition d n r R} (hsp : IsUpperShiftBlockSparse T)
    (k : ℕ) (hk : k ≤ d) (i : (p : Fin d) → Fin (n p))
    (α₀ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩))
    (hne : α₀.1 + ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 < k), (i p).1 ≠ β.1) :
    T.prefixMat k hk i α₀ β = 0 := by
  induction k with
  | zero =>
    rw [TTDecomposition.prefixMat_zero, Matrix.one_apply]
    have hfilt : Finset.univ.filter (fun p : Fin d ↦ p.1 < 0) = ∅ := by ext p; simp
    rw [hfilt, Finset.sum_empty, add_zero] at hne
    exact ite_eq_right_iff.mpr fun h ↦ absurd (congr_arg Fin.val h) hne
  | succ k ih =>
    rw [TTDecomposition.prefixMat_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro γ _
    by_cases hγ : α₀.1 + ∑ p ∈ Finset.univ.filter (fun p : Fin d ↦ p.1 < k), (i p).1 = γ.1
    · have hstep : γ.1 + (i ⟨k, hk⟩).1 ≠ β.1 := by
        have hfilt : Finset.univ.filter (fun p : Fin d ↦ p.1 < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun p : Fin d ↦ p.1 < k)) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp)] at hne; omega
      have hc0 : T.cores ⟨k, hk⟩ γ (i ⟨k, hk⟩) β = 0 := by
        by_contra hnz; exact hstep (hsp ⟨k, hk⟩ γ (i ⟨k, hk⟩) β hnz)
      rw [TTDecomposition.slice_apply, hc0, mul_zero]
    · rw [ih (Nat.le_of_succ_le hk) γ hγ, zero_mul]

/-- Total-degree conservation theorem for upper-shift block-sparse tensor trains: contracting
from boundary bond index `α₀` to `β_d` vanishes whenever `α₀.1 + ∑ p, (i p).1 ≠ β_d.1`. -/
theorem eval_eq_zero_of_isUpperShiftBlockSparse {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R]
    {T : TTDecomposition d n r R} (hsp : IsUpperShiftBlockSparse T)
    (i : (p : Fin d) → Fin (n p))
    (α₀ : Fin (r ⟨0, Nat.zero_lt_succ d⟩)) (β_d : Fin (r ⟨d, Nat.lt_succ_self d⟩))
    (hne : α₀.1 + ∑ p : Fin d, (i p).1 ≠ β_d.1) :
    T.prefixMat d le_rfl i α₀ β_d = 0 := by
  refine prefixMat_eq_zero_of_isUpperShiftBlockSparse hsp d le_rfl i α₀ β_d ?_
  rwa [show Finset.univ.filter (fun p : Fin d ↦ p.1 < d) = Finset.univ by ext p; simp]

/-- Homogeneous total-degree restriction: contracting from `α₀ = 0` to `β_d = g` restricts
strictly to multi-indices of total degree `∑ p, (i p).1 = g`. -/
theorem eval_degree_eq_zero_of_isUpperShiftBlockSparse {d : ℕ} {n : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {R : Type*} [Semiring R] [NeZero (r 0)]
    {T : TTDecomposition d n r R} (hsp : IsUpperShiftBlockSparse T)
    {g : ℕ} (hg : g < r (Fin.last d)) (i : (p : Fin d) → Fin (n p))
    (hdeg : ∑ p : Fin d, (i p).1 ≠ g) :
    T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ ⟨g, hg⟩ = 0 :=
  eval_eq_zero_of_isUpperShiftBlockSparse hsp i ⟨0, NeZero.pos (r 0)⟩ ⟨g, hg⟩ (by simpa using hdeg)

/-- Variable locality of bandwidth `K_loc` for a `g`-mode coefficient tensor `B` over `d`
variables: `B ℓ = 0` whenever two indices `ℓ m₁, ℓ m₂` satisfy `|ℓ m₁ - ℓ m₂| > K_loc`. -/
def HasVariableLocality {g d : ℕ} {R : Type*} [Zero R]
    (B : (Fin g → Fin d) → R) (K_loc : ℕ) : Prop :=
  ∀ ℓ : Fin g → Fin d,
    (∃ m₁ m₂ : Fin g, K_loc < Int.natAbs ((ℓ m₁ : ℤ) - (ℓ m₂ : ℤ))) → B ℓ = 0

theorem hasVariableLocality_def {g d : ℕ} {R : Type*} [Zero R]
    (B : (Fin g → Fin d) → R) (K_loc : ℕ) :
    HasVariableLocality B K_loc =
      ∀ ℓ : Fin g → Fin d,
        (∃ m₁ m₂ : Fin g, K_loc < Int.natAbs ((ℓ m₁ : ℤ) - (ℓ m₂ : ℤ))) → B ℓ = 0 := rfl

@[simp, grind =]
theorem hasVariableLocality_iff {g d : ℕ} {R : Type*} [Zero R]
    (B : (Fin g → Fin d) → R) (K_loc : ℕ) :
    HasVariableLocality B K_loc ↔
      ∀ ℓ : Fin g → Fin d,
        (∃ m₁ m₂ : Fin g, K_loc < Int.natAbs ((ℓ m₁ : ℤ) - (ℓ m₂ : ℤ))) → B ℓ = 0 := Iff.rfl

/-- Monotonicity of variable locality with respect to the locality bandwidth `K_loc`. -/
theorem HasVariableLocality.mono {g d : ℕ} {R : Type*} [Zero R]
    {B : (Fin g → Fin d) → R} {K₁ K₂ : ℕ} (hB : HasVariableLocality B K₁) (hK : K₁ ≤ K₂) :
    HasVariableLocality B K₂ :=
  fun ℓ ⟨m₁, m₂, hm⟩ ↦ hB ℓ ⟨m₁, m₂, lt_of_le_of_lt hK hm⟩

/-- Zero-bandwidth variable locality (`K_loc = 0`) holds if and only if `B` is supported
strictly on diagonal/constant tuples `ℓ = fun _ ↦ j` (for `g > 0`). -/
theorem hasVariableLocality_zero_iff {g d : ℕ} {R : Type*} [Zero R] (hg : 0 < g)
    (B : (Fin g → Fin d) → R) :
    HasVariableLocality B 0 ↔ ∀ ℓ : Fin g → Fin d, B ℓ ≠ 0 → ∃ j : Fin d, ℓ = fun _ ↦ j := by
  constructor
  · intro hB ℓ hnz
    refine ⟨ℓ ⟨0, hg⟩, funext fun m ↦ ?_⟩
    by_contra hne
    have hval : ((ℓ m).1 : ℤ) ≠ ((ℓ ⟨0, hg⟩).1 : ℤ) :=
      fun h ↦ hne (Fin.ext (Int.ofNat.inj h))
    exact hnz (hB ℓ ⟨m, ⟨0, hg⟩, Int.natAbs_pos.mpr (sub_ne_zero.mpr hval)⟩)
  · intro hdiag ℓ ⟨m₁, m₂, hpos⟩
    by_contra hnz
    obtain ⟨j, rfl⟩ := hdiag ℓ hnz
    simp at hpos

end BlockSparseAndLocality

/-! ### 4. FTT gradients and TT-Gradient Cross regression loss -/

section TTGradientCross

/-- Partial derivative evaluation `\partial_{x_p} fttEval T Ψ x` obtained by replacing the
`p`-th univariate basis vector `Ψ p` with its derivative `Ψ' p`. -/
def fttPartialEval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*} [CommSemiring R]
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ Ψ' : (p : Fin d) → X → Fin (n p) → R)
    (p : Fin d) (x : Fin d → X) : R :=
  fttEval T (Function.update Ψ p (Ψ' p)) x

theorem fttPartialEval_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ Ψ' : (p : Fin d) → X → Fin (n p) → R)
    (p : Fin d) (x : Fin d → X) :
    fttPartialEval T Ψ Ψ' p x = fttEval T (Function.update Ψ p (Ψ' p)) x := rfl

@[simp, grind =]
theorem fttPartialEval_apply {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X R : Type*}
    [CommSemiring R] [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r R) (Ψ Ψ' : (p : Fin d) → X → Fin (n p) → R)
    (p : Fin d) (x : Fin d → X) :
    fttPartialEval T Ψ Ψ' p x = fttEval T (Function.update Ψ p (Ψ' p)) x := rfl

/-- Euclidean gradient vector `\nabla (fttEval T Ψ)(x)` assembled from the `d` single-core FTT
partial derivatives `fttPartialEval T Ψ Ψ' p x`. -/
noncomputable def fttGradEval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X : Type*}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (Ψ Ψ' : (p : Fin d) → X → Fin (n p) → ℝ)
    (x : Fin d → X) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun p ↦ fttPartialEval T Ψ Ψ' p x)

theorem fttGradEval_def {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X : Type*}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (Ψ Ψ' : (p : Fin d) → X → Fin (n p) → ℝ)
    (x : Fin d → X) :
    fttGradEval T Ψ Ψ' x = WithLp.toLp 2 (fun p ↦ fttPartialEval T Ψ Ψ' p x) := rfl

@[simp, grind =]
theorem fttGradEval_apply {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {X : Type*}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (Ψ Ψ' : (p : Fin d) → X → Fin (n p) → ℝ)
    (x : Fin d → X) (p : Fin d) :
    fttGradEval T Ψ Ψ' x p = fttPartialEval T Ψ Ψ' p x := rfl

/-- Coordinatewise differentiability of `fttEval`: differentiating `fttEval T Ψ` along
coordinate `p` yields `fttPartialEval T Ψ Ψ' p x`. -/
theorem hasDerivAt_fttEval_update {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (Ψ Ψ' : (p : Fin d) → ℝ → Fin (n p) → ℝ)
    (x : Fin d → ℝ) (p : Fin d)
    (hΨ : ∀ s : Fin (n p), HasDerivAt (fun t ↦ Ψ p t s) (Ψ' p (x p) s) (x p)) :
    HasDerivAt (fun t ↦ fttEval T Ψ (Function.update x p t))
      (fttPartialEval T Ψ Ψ' p x) (x p) := by
  have hterm : ∀ i : (q : Fin d) → Fin (n q),
      HasDerivAt
        (fun t ↦ T.eval i * ∏ q : Fin d, Ψ q (Function.update x p t q) (i q))
        (T.eval i * ∏ q : Fin d, Function.update Ψ p (Ψ' p) q (x q) (i q)) (x p) := by
    intro i
    have hfn : (fun t ↦ T.eval i * ∏ q : Fin d, Ψ q (Function.update x p t q) (i q)) =
        fun t ↦ Ψ p t (i p) * (T.eval i * ∏ q ∈ Finset.univ.erase p, Ψ q (x q) (i q)) := by
      ext t
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
      have hrest : (∏ q ∈ Finset.univ.erase p, Ψ q (Function.update x p t q) (i q)) =
          ∏ q ∈ Finset.univ.erase p, Ψ q (x q) (i q) :=
        Finset.prod_congr rfl fun q hq ↦ by simp [Function.update, (Finset.mem_erase.mp hq).1]
      rw [hrest]; ring
    rw [hfn]
    convert HasDerivAt.mul_const (hΨ (i p))
      (T.eval i * ∏ q ∈ Finset.univ.erase p, Ψ q (x q) (i q)) using 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
    have hrest :
        (∏ q ∈ Finset.univ.erase p, Function.update Ψ p (Ψ' p) q (x q) (i q)) =
        ∏ q ∈ Finset.univ.erase p, Ψ q (x q) (i q) :=
      Finset.prod_congr rfl fun q hq ↦ by simp [Function.update, (Finset.mem_erase.mp hq).1]
    rw [hrest]; ring
  simpa only [fttEval_apply, fttPartialEval_apply] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i

private lemma hasFDerivAt_finset_prod {d : ℕ} (s : Finset (Fin d))
    (g : Fin d → (Fin d → ℝ) → ℝ) (g' : Fin d → (Fin d → ℝ) →L[ℝ] ℝ)
    (x : Fin d → ℝ) (hg : ∀ q ∈ s, HasFDerivAt (g q) (g' q) x) :
    HasFDerivAt (fun y ↦ ∏ q ∈ s, g q y)
      (∑ q ∈ s, (∏ r ∈ s.erase q, g r x) • g' q) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : ℝ) x
  | @insert a s ha ih =>
    have h1 : HasFDerivAt (fun y ↦ g a y * ∏ q ∈ s, g q y)
        (g a x • (∑ q ∈ s, (∏ r ∈ s.erase q, g r x) • g' q) +
          (∏ q ∈ s, g q x) • g' a) x :=
      HasFDerivAt.mul (hg a (Finset.mem_insert_self a s))
        (ih fun q hq ↦ hg q (Finset.mem_insert_of_mem hq))
    convert h1 using 1
    · ext y; exact Finset.prod_insert ha
    · rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqa : q ≠ a := fun h ↦ ha (h ▸ hq)
      have hnot_erase : a ∉ s.erase q := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hqa.symm, Finset.prod_insert hnot_erase, smul_smul, mul_comm]

/-- Total gradient of `fttEval T Ψ` on `EuclideanSpace ℝ (Fin d)` equals `fttGradEval T Ψ Ψ'`. -/
theorem hasGradientAt_fttEval {d : ℕ} {n : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last d))]
    (T : TTDecomposition d n r ℝ) (Ψ Ψ' : (p : Fin d) → ℝ → Fin (n p) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (hΨ : ∀ (p : Fin d) (s : Fin (n p)),
      HasDerivAt (fun t ↦ Ψ p t s) (Ψ' p (x p) s) (x p)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval T Ψ y.ofLp)
      (fttGradEval T Ψ Ψ' x.ofLp) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ (i : (q : Fin d) → Fin (n q)),
      HasFDerivAt (fun y : Fin d → ℝ ↦ T.eval i * ∏ q : Fin d, Ψ q (y q) (i q))
        (∑ p : Fin d,
          (T.eval i * ∏ q : Fin d, Function.update Ψ p (Ψ' p) q (x.ofLp q) (i q)) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) p)) x.ofLp := by
    intro i
    have hprod := hasFDerivAt_finset_prod Finset.univ
      (fun q (y : Fin d → ℝ) ↦ Ψ q (y q) (i q))
      (fun q ↦ (ContinuousLinearMap.toSpanSingleton ℝ (Ψ' q (x.ofLp q) (i q))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) q))
      x.ofLp (fun q _ ↦ HasFDerivAt.comp (g := fun t ↦ Ψ q t (i q))
        (f := fun y : Fin d → ℝ ↦ y q) x.ofLp (hΨ q (i q)).hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) q).hasFDerivAt)
    convert hprod.const_mul (T.eval i) using 1
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
    have hrest :
        (∏ q ∈ Finset.univ.erase p, Function.update Ψ p (Ψ' p) q (x.ofLp q) (i q)) =
        ∏ q ∈ Finset.univ.erase p, Ψ q (x.ofLp q) (i q) :=
      Finset.prod_congr rfl fun q hq ↦ by simp [Function.update, (Finset.mem_erase.mp hq).1]
    rw [hrest]; ring
  have hsum : HasFDerivAt (fun y : Fin d → ℝ ↦ fttEval T Ψ y)
      (∑ i : (q : Fin d) → Fin (n q), ∑ p : Fin d,
        (T.eval i * ∏ q : Fin d, Function.update Ψ p (Ψ' p) q (x.ofLp q) (i q)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) p)) x.ofLp :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ fttEval T Ψ y.ofLp)
      ((∑ i : (q : Fin d) → Fin (n q), ∑ p : Fin d,
        (T.eval i * ∏ q : Fin d, Function.update Ψ p (Ψ' p) q (x.ofLp q) (i q)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) p)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap) x :=
    hsum.comp x (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) (p := 2) x)
  convert hcomp using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply,
    FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, fttGradEval_apply, fttPartialEval_apply, fttEval_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- TT-Gradient Cross Sobolev-type regression objective:
`∑ i, |Vtilde (xs i) - V (xs i)| ^ 2 + lam * ‖gradVtilde (xs i) - gradV (xs i)‖ ^ 2`. -/
def ttGradientCrossLoss {N : ℕ} {E G : Type*} [NormedAddCommGroup G]
    (lam : ℝ) (xs : Fin N → E) (V : E → ℝ) (gradV : E → G)
    (Vtilde : E → ℝ) (gradVtilde : E → G) : ℝ :=
  ∑ i : Fin N, (|Vtilde (xs i) - V (xs i)| ^ 2 + lam * ‖gradVtilde (xs i) - gradV (xs i)‖ ^ 2)

theorem ttGradientCrossLoss_def {N : ℕ} {E G : Type*} [NormedAddCommGroup G]
    (lam : ℝ) (xs : Fin N → E) (V : E → ℝ) (gradV : E → G)
    (Vtilde : E → ℝ) (gradVtilde : E → G) :
    ttGradientCrossLoss lam xs V gradV Vtilde gradVtilde =
      ∑ i : Fin N,
        (|Vtilde (xs i) - V (xs i)| ^ 2 + lam * ‖gradVtilde (xs i) - gradV (xs i)‖ ^ 2) := rfl

@[simp, grind =]
theorem ttGradientCrossLoss_apply {N : ℕ} {E G : Type*} [NormedAddCommGroup G]
    (lam : ℝ) (xs : Fin N → E) (V : E → ℝ) (gradV : E → G)
    (Vtilde : E → ℝ) (gradVtilde : E → G) :
    ttGradientCrossLoss lam xs V gradV Vtilde gradVtilde =
      ∑ i : Fin N,
        (|Vtilde (xs i) - V (xs i)| ^ 2 + lam * ‖gradVtilde (xs i) - gradV (xs i)‖ ^ 2) := rfl

/-- Nonnegativity of `ttGradientCrossLoss` whenever `0 ≤ lam`. -/
theorem ttGradientCrossLoss_nonneg {N : ℕ} {E G : Type*} [NormedAddCommGroup G]
    {lam : ℝ} (hlam : 0 ≤ lam) (xs : Fin N → E) (V : E → ℝ) (gradV : E → G)
    (Vtilde : E → ℝ) (gradVtilde : E → G) :
    0 ≤ ttGradientCrossLoss lam xs V gradV Vtilde gradVtilde :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- Zero-loss characterization for `ttGradientCrossLoss` when `0 < lam`: the Sobolev-type
regression loss vanishes if and only if both values and gradients agree at every sample `xs i`. -/
theorem ttGradientCrossLoss_eq_zero_iff {N : ℕ} {E G : Type*} [NormedAddCommGroup G]
    {lam : ℝ} (hlam : 0 < lam) (xs : Fin N → E) (V : E → ℝ) (gradV : E → G)
    (Vtilde : E → ℝ) (gradVtilde : E → G) :
    ttGradientCrossLoss lam xs V gradV Vtilde gradVtilde = 0 ↔
      ∀ i : Fin N, Vtilde (xs i) = V (xs i) ∧ gradVtilde (xs i) = gradV (xs i) := by
  rw [ttGradientCrossLoss_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _)))]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _))] at hi
    rcases hi with ⟨hv, hg⟩
    rw [sq_eq_zero_iff, abs_eq_zero, sub_eq_zero] at hv
    rw [mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hg
    exact ⟨hv, hg.resolve_left (ne_of_gt hlam)⟩
  · obtain ⟨hv, hg⟩ := h i; simp [hv, hg]

end TTGradientCross

end Papers.arxiv_2402_01402.TensorTrains
