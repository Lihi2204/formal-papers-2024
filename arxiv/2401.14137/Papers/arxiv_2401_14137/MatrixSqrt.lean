module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Ferdinand Thein, "On the
   relation between approaches for boundary feedback control of hyperbolic systems",
   arXiv:2401.14137, https://arxiv.org/abs/2401.14137, DOI:
   https://doi.org/10.1016/j.ejcon.2025.101182. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.Statistics.Whitening.Basic
import PaperLib.Analysis.Matrix.CongruenceDiag

/-!
# Positive-Definite Matrix Square Root Conjugation and Schur-Complement Negativity

Provides similarity and symmetry lemmas for conjugation by the symmetric positive-definite square
root `Matrix.covSqrt` and inverse square root `Matrix.posDefInvSqrt`, together with block-diagonal
positive definiteness, quadratic-form coercivity, and Schur-complement negative definiteness for
large relaxation damping.

## Main declarations

- `Papers.«arxiv-2401.14137».charpoly_covSqrt_conj`: characteristic polynomial invariance under
  conjugation $X^{1/2} M X^{-1/2}$.
- `Papers.«arxiv-2401.14137».isSymm_covSqrt_conj_of_mul_isSymm`: symmetry of $X^{1/2} M X^{-1/2}$
  when $X > 0$ and $X M$ is symmetric.
- `Papers.«arxiv-2401.14137».posDef_fromBlocks_diag`: block-diagonal positive definiteness.
- `Papers.«arxiv-2401.14137».posDef_exists_lower_bound`: coercive quadratic form lower bound
  $c (v \cdot v) \le v^T M v$ for positive-definite $M$.
- `Papers.«arxiv-2401.14137».schur_negDef_of_large_damping`: Schur-complement negative
  definiteness for $\begin{pmatrix} A & B \\ B^T & C - K D \end{pmatrix}$ for large $K > 0$.

## Source correspondence

- `main.tex` (`\label{sec:comparison}`, lines 280–411):
  symmetrizer square-root transformation $\mathbf{w} = (\mathbf{A}^{(0)})^{1/2}\mathbf{U}$,
  block transformations, similarity preservation of eigenvalues, and quadratic form negativity.
-/

public section

namespace Papers.arxiv_2401_14137

open Matrix

/-- Conjugation of a real symmetric matrix by a symmetric matrix is symmetric. -/
private theorem isSymm_conj_of_isSymm {n : Type*} [Fintype n] {S M : Matrix n n ℝ}
    (hS : S.IsSymm) (hM : M.IsSymm) :
    (S * M * S).IsSymm := by
  simp [IsSymm, Matrix.transpose_mul, hS.eq, hM.eq, Matrix.mul_assoc]

section RealSymmPosDef

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by the symmetric positive-definite square root `X.covSqrt` preserves
characteristic polynomials. -/
theorem charpoly_covSqrt_conj {X : Matrix n n ℝ} (hX : X.PosDef) (M : Matrix n n ℝ) :
    (X.covSqrt * M * X.posDefInvSqrt).charpoly = M.charpoly := by
  have hdet : X.covSqrt.det ≠ 0 := hX.posDef_covSqrt.det_pos.ne'
  refine Matrix.charpoly_eq_of_mul_eq_mul hdet ?_
  calc
    (X.covSqrt * M * X.posDefInvSqrt) * X.covSqrt
      = X.covSqrt * M * (X.posDefInvSqrt * X.covSqrt) := by simp [Matrix.mul_assoc]
    _ = X.covSqrt * M := by rw [hX.posDefInvSqrt_mul_covSqrt, Matrix.mul_one]

/-- If $X$ is real symmetric positive definite and $X M$ is symmetric, then
$X^{1/2} M X^{-1/2}$ is symmetric. -/
theorem isSymm_covSqrt_conj_of_mul_isSymm {X M : Matrix n n ℝ}
    (hX : X.PosDef) (hXM : (X * M).IsSymm) :
    (X.covSqrt * M * X.posDefInvSqrt).IsSymm := by
  have heq : X.covSqrt * M * X.posDefInvSqrt =
      X.posDefInvSqrt * (X * M) * X.posDefInvSqrt := by
    calc
      X.covSqrt * M * X.posDefInvSqrt
        = (X.posDefInvSqrt * X.covSqrt) * (X.covSqrt * M * X.posDefInvSqrt) := by
          rw [hX.posDefInvSqrt_mul_covSqrt, Matrix.one_mul]
      _ = X.posDefInvSqrt * ((X.covSqrt * X.covSqrt) * M) * X.posDefInvSqrt := by
          simp [Matrix.mul_assoc]
      _ = X.posDefInvSqrt * (X * M) * X.posDefInvSqrt := by
          rw [hX.posSemidef.covSqrt_mul_self]
  rw [heq]
  exact isSymm_conj_of_isSymm hX.isSymm_posDefInvSqrt hXM

end RealSymmPosDef

section BlockPosDef

/-- A block-diagonal matrix $\mathrm{diag}(X_1, X_2)$ of real positive-definite matrices is
positive definite. -/
theorem posDef_fromBlocks_diag {m k : Type*} [Finite m] [Finite k]
    {X₁ : Matrix m m ℝ} {X₂ : Matrix k k ℝ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) :
    (Matrix.fromBlocks X₁ 0 0 X₂).PosDef := by
  cases nonempty_fintype m
  cases nonempty_fintype k
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · exact Matrix.IsSymm.fromBlocks hX₁.isHermitian Matrix.transpose_zero hX₂.isHermitian
  · intro x hx
    simp only [star_trivial]
    have hsplit : x ⬝ᵥ (Matrix.fromBlocks X₁ 0 0 X₂ *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (X₁ *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (X₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    rw [hsplit]
    have hne : (x ∘ Sum.inl) ≠ 0 ∨ (x ∘ Sum.inr) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hx
      ext (i | j)
      · exact congr_fun hcon.1 i
      · exact congr_fun hcon.2 j
    rcases hne with h1 | h2
    · have hpos := hX₁.dotProduct_mulVec_pos h1
      have hnonneg := hX₂.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      simp only [star_trivial] at hpos hnonneg
      exact add_pos_of_pos_of_nonneg hpos hnonneg
    · have hnonneg := hX₁.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
      have hpos := hX₂.dotProduct_mulVec_pos h2
      simp only [star_trivial] at hnonneg hpos
      exact add_pos_of_nonneg_of_pos hnonneg hpos

/-- Coercive lower bound on the quadratic form of a real positive-definite matrix: there exists
$\lambda > 0$ such that $v^T M v \ge \lambda \|v\|_2^2$ for all $v$. -/
theorem posDef_exists_lower_bound {m : Type*} [Fintype m] {M : Matrix m m ℝ} (hM : M.PosDef) :
    ∃ c > 0, ∀ v : m → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  by_cases hm : IsEmpty m
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    simp [dotProduct]
  · rw [not_isEmpty_iff] at hm
    obtain ⟨P, d, hP_unit, hP_orth, hPMP⟩ :=
      (Matrix.PosDef.one (n := m) (R := ℝ)).exists_simultaneous_congruence_diag hM.isHermitian
    have hd_pos : ∀ i, 0 < d i :=
      (Matrix.posDef_iff_forall_pos_of_congruence_diag hP_unit hPMP).mp hM
    have hPtP : Pᵀ * P = 1 := by simpa using hP_orth
    have hPPt : P * Pᵀ = 1 := mul_eq_one_comm.mp hPtP
    have hPMP' : Pᵀ * M * P = diagonal d := by
      simpa [hM.isHermitian.eq] using hPMP
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hc : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hd_pos i
    refine ⟨c, hc, fun v ↦ ?_⟩
    let y : m → ℝ := Pᵀ *ᵥ v
    have hy_norm : y ⬝ᵥ y = v ⬝ᵥ v := by
      calc
        y ⬝ᵥ y = (Pᵀ *ᵥ v) ⬝ᵥ (Pᵀ *ᵥ v) := rfl
        _ = (P *ᵥ (Pᵀ *ᵥ v)) ⬝ᵥ v := by rw [dotProduct_mulVec, vecMul_transpose]
        _ = ((P * Pᵀ) *ᵥ v) ⬝ᵥ v := by rw [mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hPPt, one_mulVec]
    have hquad : v ⬝ᵥ (M *ᵥ v) = ∑ i : m, d i * (y i) ^ 2 := by
      calc
        v ⬝ᵥ (M *ᵥ v) = (1 *ᵥ v) ⬝ᵥ (M *ᵥ (1 *ᵥ v)) := by simp
        _ = ((P * Pᵀ) *ᵥ v) ⬝ᵥ (M *ᵥ ((P * Pᵀ) *ᵥ v)) := by rw [hPPt]
        _ = (P *ᵥ y) ⬝ᵥ (M *ᵥ (P *ᵥ y)) := by rw [← mulVec_mulVec]
        _ = (P *ᵥ y) ᵥ* M ⬝ᵥ (P *ᵥ y) := dotProduct_mulVec _ _ _
        _ = (y ᵥ* Pᵀ ᵥ* M) ⬝ᵥ (P *ᵥ y) := by rw [← vecMul_transpose]
        _ = (y ᵥ* (Pᵀ * M)) ⬝ᵥ (P *ᵥ y) := by rw [vecMul_vecMul]
        _ = y ⬝ᵥ ((Pᵀ * M) *ᵥ (P *ᵥ y)) := (dotProduct_mulVec _ _ _).symm
        _ = y ⬝ᵥ ((Pᵀ * M * P) *ᵥ y) := by rw [mulVec_mulVec]
        _ = y ⬝ᵥ (diagonal d *ᵥ y) := by rw [hPMP']
        _ = ∑ i : m, d i * (y i) ^ 2 := by
          simp [dotProduct, mulVec_diagonal, sq, mul_left_comm]
    rw [← hy_norm, hquad]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)

/-- Upper bound on the quadratic form of any rectangular matrix $B \in \mathbb{R}^{m\times k}$:
for any $\varepsilon > 0$ there exists $K_0 \ge 0$ such that
$2 |u^T B q| \le \varepsilon (u \cdot u) + K_0 (q \cdot q)$ for all $u, q$. -/
theorem quadForm_rect_am_gm {m k : Type*} [Fintype m] [Fintype k]
    (B : Matrix m k ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (u : m → ℝ) (q : k → ℝ),
      2 * |u ⬝ᵥ (B *ᵥ q)| ≤ ε * (u ⬝ᵥ u) + K₀ * (q ⬝ᵥ q) := by
  let S : ℝ := ∑ i : m, ∑ j : k, (B i j) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hdot_m : ∀ x : m → ℝ, x ⬝ᵥ x = ∑ i : m, x i ^ 2 := fun x ↦ by simp [dotProduct, sq]
  have hdot_k : ∀ x : k → ℝ, x ⬝ᵥ x = ∑ j : k, x j ^ 2 := fun x ↦ by simp [dotProduct, sq]
  refine ⟨S / ε, div_nonneg hS (le_of_lt hε), fun u q ↦ ?_⟩
  have hcs1 : |u ⬝ᵥ (B *ᵥ q)| ^ 2 ≤ (u ⬝ᵥ u) * ((B *ᵥ q) ⬝ᵥ (B *ᵥ q)) := by
    rw [sq_abs, hdot_m u, hdot_m (B *ᵥ q)]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (B *ᵥ q)
  have hcs2 : (B *ᵥ q) ⬝ᵥ (B *ᵥ q) ≤ S * (q ⬝ᵥ q) := by
    rw [hdot_m (B *ᵥ q), hdot_k q]
    simp only [Matrix.mulVec, S]
    calc
      ∑ i : m, (∑ j : k, B i j * q j) ^ 2
        ≤ ∑ i : m, (∑ j : k, (B i j) ^ 2) * (∑ j : k, (q j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) q
      _ = (∑ i : m, ∑ j : k, (B i j) ^ 2) * (∑ j : k, (q j) ^ 2) := by
          rw [← Finset.sum_mul]
  have hu : 0 ≤ u ⬝ᵥ u := by rw [hdot_m]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hq : 0 ≤ q ⬝ᵥ q := by rw [hdot_k]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsq : |u ⬝ᵥ (B *ᵥ q)| ^ 2 ≤ (u ⬝ᵥ u) * (S * (q ⬝ᵥ q)) :=
    le_trans hcs1 (mul_le_mul_of_nonneg_left hcs2 hu)
  have hrhs_sq : (Real.sqrt ε * Real.sqrt (u ⬝ᵥ u) *
      (Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q))) ^ 2 = (u ⬝ᵥ u) * (S * (q ⬝ᵥ q)) := by
    calc
      (Real.sqrt ε * Real.sqrt (u ⬝ᵥ u) * (Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q))) ^ 2
        = (Real.sqrt ε) ^ 2 * (Real.sqrt (u ⬝ᵥ u)) ^ 2 *
            ((Real.sqrt (S / ε)) ^ 2 * (Real.sqrt (q ⬝ᵥ q)) ^ 2) := by ring
      _ = ε * (u ⬝ᵥ u) * ((S / ε) * (q ⬝ᵥ q)) := by
          rw [Real.sq_sqrt (le_of_lt hε), Real.sq_sqrt hu,
            Real.sq_sqrt (div_nonneg hS (le_of_lt hε)), Real.sq_sqrt hq]
      _ = (u ⬝ᵥ u) * (S * (q ⬝ᵥ q)) := by
          have hmul : ε * (S / ε) = S := mul_div_cancel₀ S (ne_of_gt hε)
          calc
            ε * (u ⬝ᵥ u) * ((S / ε) * (q ⬝ᵥ q))
              = (u ⬝ᵥ u) * ((ε * (S / ε)) * (q ⬝ᵥ q)) := by ring
            _ = (u ⬝ᵥ u) * (S * (q ⬝ᵥ q)) := by rw [hmul]
  have hprod : |u ⬝ᵥ (B *ᵥ q)| ≤ Real.sqrt ε * Real.sqrt (u ⬝ᵥ u) *
      (Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q)) := by
    have hrhs : 0 ≤ Real.sqrt ε * Real.sqrt (u ⬝ᵥ u) *
        (Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q)) := by positivity
    rw [← hrhs_sq] at hsq
    nlinarith [abs_nonneg (u ⬝ᵥ (B *ᵥ q))]
  have hnonneg : 0 ≤ (Real.sqrt ε * Real.sqrt (u ⬝ᵥ u) -
      Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q)) ^ 2 := sq_nonneg _
  have hamgm : 2 * (Real.sqrt ε * Real.sqrt (u ⬝ᵥ u) *
      (Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q))) ≤ ε * (u ⬝ᵥ u) + (S / ε) * (q ⬝ᵥ q) := by
    have h1 : (Real.sqrt ε * Real.sqrt (u ⬝ᵥ u)) ^ 2 = ε * (u ⬝ᵥ u) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hε), Real.sq_sqrt hu]
    have h2 : (Real.sqrt (S / ε) * Real.sqrt (q ⬝ᵥ q)) ^ 2 = (S / ε) * (q ⬝ᵥ q) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hS (le_of_lt hε)), Real.sq_sqrt hq]
    nlinarith
  linarith

/-- Schur-complement negative definiteness: if $A \in \mathbb{R}^{m\times m}$ is symmetric with
$-A$ positive definite, $D \in \mathbb{R}^{k\times k}$ is symmetric positive definite,
$B \in \mathbb{R}^{m\times k}$, and $C \in \mathbb{R}^{k\times k}$ is symmetric, then there
exists $K > 0$ such that $\begin{pmatrix} A & B \\ B^T & C - K D \end{pmatrix}$ has a strictly
positive-definite negation. -/
theorem schur_negDef_of_large_damping {m k : Type*} [Finite m] [Finite k]
    {A : Matrix m m ℝ} {B : Matrix m k ℝ} {C D : Matrix k k ℝ}
    (hA : (-A).PosDef) (hC : C.IsSymm) (hD : D.PosDef) :
    ∃ K > (0 : ℝ), (-(Matrix.fromBlocks A B Bᵀ (C - K • D))).PosDef := by
  cases nonempty_fintype m
  cases nonempty_fintype k
  obtain ⟨cA, hcA, hA_lb⟩ := posDef_exists_lower_bound hA
  obtain ⟨cD, hcD, hD_lb⟩ := posDef_exists_lower_bound hD
  obtain ⟨K₀, hK₀, hB_bound⟩ := quadForm_rect_am_gm B (half_pos hcA)
  obtain ⟨KC, hKC, hC_bound⟩ := quadForm_rect_am_gm C zero_lt_one
  let K : ℝ := (K₀ + KC + 1) / cD
  have hK : (0 : ℝ) < K := div_pos (by linarith) hcD
  refine ⟨K, hK, PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · have hAsymm : A.IsSymm := by
      have h := hA.isHermitian
      simpa [IsSymm] using h
    have hDsymm : D.IsSymm := hD.isHermitian
    have hCD : (C - K • D).IsSymm := by
      simp [IsSymm, Matrix.transpose_smul, hC.eq, hDsymm.eq]
    simpa [Matrix.fromBlocks_neg] using
      (Matrix.IsSymm.fromBlocks hAsymm rfl hCD).neg
  · intro x hx
    simp only [star_trivial]
    let u : m → ℝ := x ∘ Sum.inl
    let q : k → ℝ := x ∘ Sum.inr
    have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hq : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hsplit : x ⬝ᵥ ((-(Matrix.fromBlocks A B Bᵀ (C - K • D))) *ᵥ x) =
        u ⬝ᵥ ((-A) *ᵥ u) - 2 * (u ⬝ᵥ (B *ᵥ q)) - q ⬝ᵥ (C *ᵥ q) + K * (q ⬝ᵥ (D *ᵥ q)) := by
      have hBu : q ⬝ᵥ (Bᵀ *ᵥ u) = u ⬝ᵥ (B *ᵥ q) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      have h1 : ∑ i : m, x (Sum.inl i) * ((A *ᵥ u) i + (B *ᵥ q) i) =
          u ⬝ᵥ (A *ᵥ u) + u ⬝ᵥ (B *ᵥ q) := by
        simp [u, q, dotProduct, mul_add, Finset.sum_add_distrib]
      have h2 : ∑ j : k, x (Sum.inr j) *
            ((Bᵀ *ᵥ u) j + ((C *ᵥ q) j - K * (D *ᵥ q) j)) =
          q ⬝ᵥ (Bᵀ *ᵥ u) + q ⬝ᵥ (C *ᵥ q) - K * (q ⬝ᵥ (D *ᵥ q)) := by
        simp only [u, q, dotProduct, mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
        exact (add_sub_assoc (G := ℝ) _ _ _).symm
      have hnegA : u ⬝ᵥ ((-A) *ᵥ u) = -(u ⬝ᵥ (A *ᵥ u)) := by
        simp [dotProduct, neg_mulVec]
      have hblock : x ⬝ᵥ ((-(Matrix.fromBlocks A B Bᵀ (C - K • D))) *ᵥ x) =
          -(∑ i : m, x (Sum.inl i) * ((A *ᵥ u) i + (B *ᵥ q) i) +
            ∑ j : k, x (Sum.inr j) * ((Bᵀ *ᵥ u) j + ((C *ᵥ q) j - K * (D *ᵥ q) j))) := by
        simp [u, q, dotProduct, neg_mulVec, Matrix.fromBlocks_mulVec, Fintype.sum_sum_type,
          sub_mulVec, smul_mulVec]
      linarith
    rw [hsplit]
    have hA_est := hA_lb u
    have hD_est := hD_lb q
    have hB_est := hB_bound u q
    have hC_est := hC_bound q q
    have habsB : u ⬝ᵥ (B *ᵥ q) ≤ |u ⬝ᵥ (B *ᵥ q)| := le_abs_self _
    have habsC : q ⬝ᵥ (C *ᵥ q) ≤ |q ⬝ᵥ (C *ᵥ q)| := le_abs_self _
    have hKD : K * cD = K₀ + KC + 1 := div_mul_cancel₀ _ (ne_of_gt hcD)
    have hne : u ≠ 0 ∨ q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hx
      ext (i | j)
      · exact congr_fun hcon.1 i
      · exact congr_fun hcon.2 j
    have hpos_sum : 0 < (cA / 2) * (u ⬝ᵥ u) + 1 * (q ⬝ᵥ q) := by
      rcases hne with hu_ne | hq_ne
      · have hup : 0 < u ⬝ᵥ u := by
          refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
          exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        nlinarith
      · have hqp : 0 < q ⬝ᵥ q := by
          refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ?_
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hq_ne
          exact ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
        nlinarith
    nlinarith

end BlockPosDef

end Papers.arxiv_2401_14137
