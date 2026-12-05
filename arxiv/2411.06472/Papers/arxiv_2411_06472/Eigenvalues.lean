module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v1), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2411_06472.Model

import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Eigenvalue Equations and Characteristic Polynomial Factorization

Exact characteristic polynomial factorization, algebraic multiplicity of the zero eigenvalue,
eigenvector coordinate-sum characterization, explicit rational and repaired polynomial eigenvalue
equations, and special regimes for $S^{(b)}(t, \delta J) = S^{t+1} + b S^{t+2} + \delta J$.

## Main declarations

- `charpoly_dynMat`: $\det(z I - S^{(b)}(t, \delta J)) = z^{a_0(t)} P_{n, t, b, \delta}(z)$.
- `rootMultiplicity_zero_charpoly_dynMat`, `nonzero_roots_charpoly_dynMat`,
  `card_nonzero_roots_charpoly_dynMat`: algebraic multiplicity $a_0(t)$ of $\lambda_0 = 0$ and
  cardinality $p_1(t) + 1$ of the nonzero spectrum when $\delta \ne 0$ and $c_0(n, t, b) \ne 0$.
- `mem_spectrum_dynMat_iff_of_ne_zero`, `zero_mem_spectrum_dynMat`,
  `vecSum_ne_zero_of_mulVec_eq_smul`, `vecSum_eq_zero_of_mulVec_eq_zero`: spectral and
  eigenvector coordinate-sum characterizations.
- `eigenEqRational`, `eigenEqPolyRepaired`, `eigenEqPolyRepaired_eq_eigenPoly_div`,
  `eigenEqRational_eq_eigenPoly_mul`: equivalence with the rational and repaired polynomial forms.
- `I_set`, `T_set`, `p1_sub_p2_eq_indicator`, `eigenPoly_eval_b_zero`: step-difference formula
  for $p_1(t) - p_2(t)$ and simplified $b = 0$ eigenvalue polynomial.
- `eigenEqPolyLiteral`, `counterexample_eq_eigenvalues_typo`,
  `counterexample_thm_ev1_a0_exceptional_b`: counterexamples documenting source discrepancies.

## Source correspondence

- `arXiv:2411.06472v1` (`MKS_KIAS_2024_e3a_submit.tex`), Section 2:
  - Theorem 2.1 (`thm:ev1`, `eq:eigenvaluesG1`, `eq:eigenvalues`, `eq:a02`): `charpoly_dynMat`,
    `rootMultiplicity_zero_charpoly_dynMat`, `card_nonzero_roots_charpoly_dynMat`,
    `mem_spectrum_dynMat_iff_of_ne_zero`, `vecSum_ne_zero_of_mulVec_eq_smul`,
    `vecSum_eq_zero_of_mulVec_eq_zero`, `eigenEqRational_eq_eigenPoly_mul`,
    `eigenEqPolyRepaired_eq_eigenPoly_div`.
  - Remark 2.2 (`rem:remark1`, `eq:eigenvalues0`): `I_set`, `T_set`, `p1_sub_p2_eq_indicator`,
    `eigenPoly_eval_b_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06472

open Matrix BigOperators Polynomial

private lemma sum_range_reflect_eq {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (m + 1), f j = ∑ k ∈ Finset.range (m + 1), f (m - k) := by
  refine Finset.sum_nbij' (fun j ↦ m - j) (fun k ↦ m - k) ?_ ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro j hj; have := Finset.mem_range.mp hj; omega
  · intro k hk; have := Finset.mem_range.mp hk; omega
  · intro j hj; rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-! ### Exact Characteristic Polynomial Factorization -/

private lemma resolventSeries_mul_sub_eq_one {n t : ℕ} (hn : 1 ≤ n) (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) • nilpotentToeplitz n t b ^ k) *
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - nilpotentToeplitz n t b) = 1 := by
  set A := nilpotentToeplitz n t b
  rw [mul_sub, Matrix.mul_smul, mul_one, Finset.smul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (p1 n t + 1),
      z • (z⁻¹ ^ (k + 1) • A ^ k) - (z⁻¹ ^ (k + 1) • A ^ k) * A =
        z⁻¹ ^ k • A ^ k - z⁻¹ ^ (k + 1) • A ^ (k + 1) := fun k _ ↦ by
    rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul, Matrix.smul_mul, ← pow_succ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' (fun k ↦ z⁻¹ ^ k • A ^ k) (p1 n t + 1)]
  simp only [pow_zero, one_smul, nilpotentToeplitz_pow_eq_zero hn b, A, smul_zero, sub_zero]

private lemma det_smul_one_sub_nilpotentToeplitz (n t : ℕ) (b z : ℂ) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - nilpotentToeplitz n t b).det = z ^ n := by
  set M := z • (1 : Matrix (Fin n) (Fin n) ℂ) - nilpotentToeplitz n t b
  have htri : M.BlockTriangular (id : Fin n → Fin n) := fun i j hji ↦ by
    have hlt : (j : ℕ) < (i : ℕ) := hji
    have hne : i ≠ j := fun h ↦ by omega
    have h1 : ¬ ((i : ℕ) + (t + 1) = (j : ℕ)) := by omega
    have h2 : ¬ ((i : ℕ) + (t + 2) = (j : ℕ)) := by omega
    simp [M, nilpotentToeplitz_def, hne, shiftMat_pow_apply, h1, h2]
  rw [htri.det_eq_prod_diag Function.injective_id]
  simp [M, nilpotentToeplitz_def, shiftMat_pow_apply]

private lemma adjugate_smul_one_sub_nilpotentToeplitz {n t : ℕ} (hn : 1 ≤ n) (b : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - nilpotentToeplitz n t b).adjugate =
      z ^ n • ∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) • nilpotentToeplitz n t b ^ k := by
  set M := z • (1 : Matrix (Fin n) (Fin n) ℂ) - nilpotentToeplitz n t b
  set B := ∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) • nilpotentToeplitz n t b ^ k
  calc M.adjugate = (B * M) * M.adjugate := by rw [resolventSeries_mul_sub_eq_one hn b hz, one_mul]
    _ = B * (M.det • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [Matrix.mul_assoc, Matrix.mul_adjugate]
    _ = z ^ n • B := by rw [Matrix.mul_smul, mul_one, det_smul_one_sub_nilpotentToeplitz]

private lemma eval_charpoly_dynMat_of_ne_zero {n t : ℕ} (hn : 1 ≤ n) (b δ : ℂ) {z : ℂ}
    (hz : z ≠ 0) :
    (dynMat n t b δ).charpoly.eval z = (X ^ a0Formula n t * eigenPoly n t b δ).eval z := by
  have hscalar : Matrix.scalar (Fin n) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hmat : Matrix.scalar (Fin n) z - dynMat n t b δ =
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - nilpotentToeplitz n t b) +
        (-δ) • Matrix.vecMulVec (allOnesVec n) (allOnesVec n) := by
    rw [hscalar, dynMat_eq_nilpotentToeplitz_add, allOnesMat_def, sub_add_eq_sub_sub,
      sub_eq_add_neg, neg_smul]
  rw [Matrix.eval_charpoly, hmat, Matrix.det_add_smul_vecMulVec_adjugate,
    det_smul_one_sub_nilpotentToeplitz, adjugate_smul_one_sub_nilpotentToeplitz hn b hz]
  set B := ∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) • nilpotentToeplitz n t b ^ k
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (z ^ n • B) j i * allOnesVec n i * allOnesVec n j =
      z ^ n * ∑ k ∈ Finset.range (p1 n t + 1), z⁻¹ ^ (k + 1) * eigenPolyCoeff n t b k := by
    simp_rw [Matrix.smul_apply, smul_eq_mul, allOnesVec_apply, mul_one, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
    have hvec : (∑ j : Fin n, ∑ i : Fin n, B j i) = vecSum (B *ᵥ allOnesVec n) := by
      simp [vecSum_def, Matrix.mulVec, dotProduct]
    rw [hvec]; simp only [B, Matrix.sum_mulVec, vecSum_def, Finset.sum_apply, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← Finset.mul_sum, ← vecSum_def, vecSum_nilpotentToeplitz_pow_allOnesVec]
  rw [hsum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, eigenPoly_eval]
  have hp1_le : p1 n t + 1 ≤ n := p1_add_one_le hn
  have hsplit : a0Formula n t + (p1 n t + 1) = n := by rw [a0Formula_def]; omega
  rw [mul_sub, ← pow_add, hsplit, neg_mul, ← sub_eq_add_neg, mul_left_comm (z ^ a0Formula n t) δ]
  congr 2; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ p1 n t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp : a0Formula n t + (p1 n t - k) + (k + 1) = n := by rw [a0Formula_def]; omega
  have hpow : z ^ n * z⁻¹ ^ (k + 1) = z ^ a0Formula n t * z ^ (p1 n t - k) := by
    calc z ^ n * z⁻¹ ^ (k + 1)
        = z ^ (a0Formula n t + (p1 n t - k) + (k + 1)) * z⁻¹ ^ (k + 1) := by rw [hexp]
      _ = z ^ a0Formula n t * z ^ (p1 n t - k) * (z * z⁻¹) ^ (k + 1) := by
          rw [pow_add, pow_add, mul_assoc, ← mul_pow]
      _ = z ^ a0Formula n t * z ^ (p1 n t - k) := by rw [mul_inv_cancel₀ hz, one_pow, mul_one]
  calc z ^ n * (z⁻¹ ^ (k + 1) * eigenPolyCoeff n t b k)
      = (z ^ n * z⁻¹ ^ (k + 1)) * eigenPolyCoeff n t b k := by ring
    _ = z ^ a0Formula n t * (eigenPolyCoeff n t b k * z ^ (p1 n t - k)) := by rw [hpow]; ring

/-- Exact factorization of the characteristic polynomial of $S^{(b)}(t, \delta J)$ into
$z^{a_0(t)}$ times the monic degree-$(p_1(t) + 1)$ polynomial `eigenPoly`. -/
theorem charpoly_dynMat {n t : ℕ} (hn : 1 ≤ n) (b δ : ℂ) :
    (dynMat n t b δ).charpoly = X ^ a0Formula n t * eigenPoly n t b δ :=
  Polynomial.eq_of_infinite_eval_eq _ _ <|
    ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono fun _ hz ↦
      eval_charpoly_dynMat_of_ne_zero hn b δ hz

/-! ### Algebraic Multiplicity, Spectrum, and Eigenvector Orthogonality -/

/-- Whenever $1 \le t \le n - 2$, the predicted zero-eigenvalue multiplicity $a_0(t)$ is
strictly positive. -/
theorem a0Formula_pos {n t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2) : 1 ≤ a0Formula n t := by
  rw [a0Formula_def, p1_def]
  have hdiv : (n - 1) / (t + 1) ≤ (n - 1) / 2 := Nat.div_le_div_left (by omega) (by omega)
  omega

/-- Under $\delta \ne 0$ and $c_0(n, t, b) \ne 0$, the algebraic multiplicity of $\lambda_0 = 0$
as a root of $\det(z I - S^{(b)}(t, \delta J))$ equals $a_0(t) = n - p_1(t) - 1$. -/
theorem rootMultiplicity_zero_charpoly_dynMat {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    Polynomial.rootMultiplicity 0 (dynMat n t b δ).charpoly = a0Formula n t := by
  rw [charpoly_dynMat hn b δ, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (eigenPoly_monic n t b δ).ne_zero)]
  have h0X : Polynomial.rootMultiplicity (0 : ℂ) (X ^ a0Formula n t : ℂ[X]) = a0Formula n t := by
    simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) (a0Formula n t)
  have h0P : Polynomial.rootMultiplicity (0 : ℂ) (eigenPoly n t b δ) = 0 :=
    Polynomial.rootMultiplicity_eq_zero <| by
      rw [Polynomial.IsRoot, eigenPoly_eval_zero]; exact neg_ne_zero.mpr (mul_ne_zero hδ hc0)
  rw [h0X, h0P, add_zero]

/-- Under $\delta \ne 0$ and $c_0(n, t, b) \ne 0$, every root of `eigenPoly` is nonzero. -/
theorem ne_zero_of_isRoot_eigenPoly {n t : ℕ} {b δ z : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0)
    (hz : (eigenPoly n t b δ).IsRoot z) : z ≠ 0 := by
  intro h0; rw [h0, Polynomial.IsRoot, eigenPoly_eval_zero] at hz
  exact neg_ne_zero.mpr (mul_ne_zero hδ hc0) hz

/-- Counting multiplicity over $\mathbb{C}$, `eigenPoly` has exactly $p_1(t) + 1$ roots. -/
theorem card_roots_eigenPoly (n t : ℕ) (b δ : ℂ) :
    (eigenPoly n t b δ).roots.card = p1 n t + 1 := by
  have hsplits : (eigenPoly n t b δ).Splits := by
    simpa [Polynomial.map_id] using
      IsAlgClosed.splits_domain (f := RingHom.id ℂ) (eigenPoly n t b δ)
  rw [← hsplits.natDegree_eq_card_roots, eigenPoly_natDegree]

/-- Under $\delta \ne 0$ and $c_0(n, t, b) \ne 0$, the multiset of nonzero characteristic roots
of $S^{(b)}(t, \delta J)$ coincides with `(eigenPoly n t b δ).roots`. -/
theorem nonzero_roots_charpoly_dynMat {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    (dynMat n t b δ).charpoly.roots.filter (· ≠ 0) = (eigenPoly n t b δ).roots := by
  have hPne : eigenPoly n t b δ ≠ 0 := (eigenPoly_monic n t b δ).ne_zero
  rw [charpoly_dynMat hn b δ,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hPne),
    Multiset.filter_add, Polynomial.roots_X_pow]
  have hzero : (a0Formula n t • ({0} : Multiset ℂ)).filter (· ≠ 0) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ hz ↦ by
      simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hz; exact not_not.mpr hz.2
  have hP : (eigenPoly n t b δ).roots.filter (· ≠ 0) = (eigenPoly n t b δ).roots :=
    Multiset.filter_eq_self.mpr fun _ hz ↦
      ne_zero_of_isRoot_eigenPoly hδ hc0 ((Polynomial.mem_roots hPne).mp hz)
  rw [hzero, zero_add, hP]

/-- Under $\delta \ne 0$ and $c_0(n, t, b) \ne 0$, the nonzero characteristic roots of
$S^{(b)}(t, \delta J)$ equal `(eigenPoly n t b δ).roots`, have cardinality $p_1(t) + 1$, and
every root of `eigenPoly` is nonzero. -/
theorem card_nonzero_roots_charpoly_dynMat {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hδ : δ ≠ 0) (hc0 : c0Const n t b ≠ 0) :
    (dynMat n t b δ).charpoly.roots.filter (· ≠ 0) = (eigenPoly n t b δ).roots ∧
      ((dynMat n t b δ).charpoly.roots.filter (· ≠ 0)).card = p1 n t + 1 ∧
      ∀ z ∈ (eigenPoly n t b δ).roots, z ≠ 0 := by
  have hfilt := nonzero_roots_charpoly_dynMat hn hδ hc0
  exact ⟨hfilt, by rw [hfilt, card_roots_eigenPoly], fun _ hz ↦
    ne_zero_of_isRoot_eigenPoly hδ hc0
      ((Polynomial.mem_roots (eigenPoly_monic n t b δ).ne_zero).mp hz)⟩

/-- Nonzero complex numbers belong to the spectrum of $S^{(b)}(t, \delta J)$ if and only if they
are roots of `eigenPoly`. -/
theorem mem_spectrum_dynMat_iff_of_ne_zero {n t : ℕ} (hn : 1 ≤ n) (b δ : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    z ∈ spectrum ℂ (dynMat n t b δ) ↔ (eigenPoly n t b δ).IsRoot z := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_dynMat hn b δ,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
  simp [pow_ne_zero (a0Formula n t) hz, Polynomial.IsRoot]

/-- Whenever $1 \le t \le n - 2$, zero belongs to the spectrum of $S^{(b)}(t, \delta J)$. -/
theorem zero_mem_spectrum_dynMat {n t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n - 2) (b δ : ℂ) :
    (0 : ℂ) ∈ spectrum ℂ (dynMat n t b δ) := by
  have ha0 : 1 ≤ a0Formula n t := a0Formula_pos ht1 ht2
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_dynMat (by omega) b δ,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_mul]

/-- Every right-eigenvector of $S^{(b)}(t, \delta J)$ associated with a nonzero eigenvalue has
nonzero coordinate sum $\alpha(\mathbf{v}) \ne 0$. -/
theorem vecSum_ne_zero_of_mulVec_eq_smul {n t : ℕ} (hn : 1 ≤ n) (b δ : ℂ) {z : ℂ} (hz : z ≠ 0)
    {v : Fin n → ℂ} (hv : v ≠ 0) (heig : dynMat n t b δ *ᵥ v = z • v) :
    vecSum v ≠ 0 := by
  intro hsum
  have hA : nilpotentToeplitz n t b *ᵥ v = z • v := by
    rw [dynMat_mulVec, hsum, mul_zero, zero_smul, add_zero] at heig; exact heig
  have hpow : ∀ k : ℕ, nilpotentToeplitz n t b ^ k *ᵥ v = z ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  have hzero := hpow (p1 n t + 1)
  rw [nilpotentToeplitz_pow_eq_zero hn b, Matrix.zero_mulVec] at hzero
  exact (smul_eq_zero.mp hzero.symm).elim (pow_ne_zero _ hz) hv

/-- When $\delta \ne 0$, every zero-eigenvalue right-eigenvector of $S^{(b)}(t, \delta J)$ has
vanishing coordinate sum $\alpha(\mathbf{v}) = 0$ (orthogonality to $\mathbf{1}$). -/
theorem vecSum_eq_zero_of_mulVec_eq_zero {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hδ : δ ≠ 0) {v : Fin n → ℂ} (heig : dynMat n t b δ *ᵥ v = 0) :
    vecSum v = 0 := by
  let i0 : Fin n := ⟨n - 1, by omega⟩
  have hrow := congrFun heig i0
  rw [dynMat_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, allOnesVec_apply, smul_eq_mul,
    mul_one, nilpotentToeplitz_mulVec_eq_zero_of_ge b v (by simp [i0]; omega), zero_add] at hrow
  exact (mul_eq_zero.mp hrow).resolve_left hδ

/-! ### Explicit Rational and Repaired Polynomial Eigenvalue Equations -/

/-- The finite-size truncation correction double sum appearing in the rational and repaired
polynomial forms of the eigenvalue equation. -/
noncomputable def eigenEqCorrection (n t : ℕ) (b z : ℂ) : ℂ :=
  if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
    ∑ k ∈ Finset.range (p1 n t - p2 n t), z ^ k *
      ∑ q ∈ Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k),
        b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) *
          ((1 / (n : ℂ)) * ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))))
  else 0

/-- Definitional expansion of `eigenEqCorrection`. -/
theorem eigenEqCorrection_def (n t : ℕ) (b z : ℂ) :
    eigenEqCorrection n t b z =
      if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
        ∑ k ∈ Finset.range (p1 n t - p2 n t), z ^ k *
          ∑ q ∈ Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k),
            b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) * ((1 / (n : ℂ)) *
              ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))))
      else 0 := rfl

/-- The rational form of the nonzero-eigenvalue equation in terms of $w = z / (1 + b)$. -/
noncomputable def eigenEqRational (n t : ℕ) (b δ z : ℂ) : ℂ :=
  ((1 + b) / ((n : ℂ) * δ)) * (z / (1 + b)) ^ (p1 n t + 1)
    - (1 - (z / (1 + b)) ^ (p1 n t + 1)) / (1 - z / (1 + b))
    + (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ))) * (1 / (1 - z / (1 + b))) *
        (((p1 n t + 1 : ℕ) : ℂ) - (1 - (z / (1 + b)) ^ (p1 n t + 1)) / (1 - z / (1 + b)))
    - eigenEqCorrection n t b z / (1 + b) ^ p1 n t

/-- Definitional expansion of `eigenEqRational`. -/
theorem eigenEqRational_def (n t : ℕ) (b δ z : ℂ) :
    eigenEqRational n t b δ z =
      ((1 + b) / ((n : ℂ) * δ)) * (z / (1 + b)) ^ (p1 n t + 1)
        - (1 - (z / (1 + b)) ^ (p1 n t + 1)) / (1 - z / (1 + b))
        + (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ))) * (1 / (1 - z / (1 + b))) *
            (((p1 n t + 1 : ℕ) : ℂ) - (1 - (z / (1 + b)) ^ (p1 n t + 1)) / (1 - z / (1 + b)))
        - eigenEqCorrection n t b z / (1 + b) ^ p1 n t := rfl

/-- The repaired polynomial form of the nonzero-eigenvalue equation, using the exact lower
summation limit $q = n - (t + 1)(p_1(t) - k) + 1$ in the correction sum. -/
noncomputable def eigenEqPolyRepaired (n t : ℕ) (b δ z : ℂ) : ℂ :=
  (z / (1 + b)) ^ (p1 n t + 1)
    - ((n : ℂ) * δ / (1 + b)) * ∑ k ∈ Finset.range (p1 n t + 1),
        (1 - ((p1 n t - k : ℕ) : ℂ) *
          (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) * (z / (1 + b)) ^ k
    - ((n : ℂ) * δ / (1 + b) ^ (p1 n t + 1)) * eigenEqCorrection n t b z

/-- Definitional expansion of `eigenEqPolyRepaired`. -/
theorem eigenEqPolyRepaired_def (n t : ℕ) (b δ z : ℂ) :
    eigenEqPolyRepaired n t b δ z =
      (z / (1 + b)) ^ (p1 n t + 1)
        - ((n : ℂ) * δ / (1 + b)) * ∑ k ∈ Finset.range (p1 n t + 1),
            (1 - ((p1 n t - k : ℕ) : ℂ) *
              (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) * (z / (1 + b)) ^ k
        - ((n : ℂ) * δ / (1 + b) ^ (p1 n t + 1)) * eigenEqCorrection n t b z := rfl

private lemma sum_choose_mul_pow (j : ℕ) (b : ℂ) :
    ∑ q ∈ Finset.range (j + 1), ((j.choose q : ℕ) : ℂ) * b ^ q = (1 + b) ^ j := by
  have h := add_pow b 1 j; rw [add_comm] at h; rw [h]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma sum_mul_choose_mul_pow (j : ℕ) (b : ℂ) :
    ∑ q ∈ Finset.range (j + 1), (q : ℂ) * ((j.choose q : ℕ) : ℂ) * b ^ q =
      (j : ℂ) * b * (1 + b) ^ (j - 1) := by
  cases j with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hterm : ∀ q ∈ Finset.range (m + 1),
        ((q + 1 : ℕ) : ℂ) * (((m + 1).choose (q + 1) : ℕ) : ℂ) * b ^ (q + 1) =
          ((m + 1 : ℕ) : ℂ) * b * (((m.choose q : ℕ) : ℂ) * b ^ q) := fun q _ ↦ by
      have hc : (((m + 1) * m.choose q : ℕ) : ℂ) = (((m + 1).choose (q + 1) * (q + 1) : ℕ) : ℂ) :=
        by exact_mod_cast Nat.add_one_mul_choose_eq m q
      push_cast at hc ⊢; rw [pow_succ]; linear_combination -b ^ q * b * hc
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow]

private lemma eigenPolyCoeff_split {n t : ℕ} (hn : 1 ≤ n) {b : ℂ} (hb : 1 + b ≠ 0) {j : ℕ}
    (hj : j ≤ p1 n t) :
    eigenPolyCoeff n t b j =
      (n : ℂ) * (1 + b) ^ j *
          (1 - (j : ℂ) * (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) +
        ∑ q ∈ Finset.Icc (n - (t + 1) * j + 1) j,
          b ^ q * ((j.choose q : ℕ) : ℂ) *
            ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * (j : ℂ))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hle_n : (t + 1) * j < n := by
    have := p1_mul_le n t; have := Nat.mul_le_mul_left (t + 1) hj; omega
  let ft : ℕ → ℂ := fun q ↦
    ((j.choose q : ℕ) : ℂ) * b ^ q * ((n : ℂ) - (((t + 1 : ℕ) : ℂ) * (j : ℂ) + (q : ℂ)))
  have hfull : ∑ q ∈ Finset.range (j + 1), ft q =
      (n : ℂ) * (1 + b) ^ j *
        (1 - (j : ℂ) * (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) := by
    have hsplit : ∀ q ∈ Finset.range (j + 1), ft q =
        ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * (j : ℂ)) * (((j.choose q : ℕ) : ℂ) * b ^ q) -
          (q : ℂ) * ((j.choose q : ℕ) : ℂ) * b ^ q := fun _ _ ↦ by simp only [ft]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_choose_mul_pow, sum_mul_choose_mul_pow]
    cases j with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]; rw [pow_succ (1 + b) m]; field_simp [hn0, hb]; ring
  have hset : (Finset.range (j + 1)).filter (fun q ↦ n + 1 ≤ (t + 1) * j + q) =
      Finset.Icc (n - (t + 1) * j + 1) j := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have hdiff : ∑ q ∈ Finset.range (j + 1), ft q - eigenPolyCoeff n t b j =
      -∑ q ∈ Finset.Icc (n - (t + 1) * j + 1) j,
        b ^ q * ((j.choose q : ℕ) : ℂ) * ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * (j : ℂ))) := by
    rw [← Finset.sum_neg_distrib, ← hset, eigenPolyCoeff_def, ← Finset.sum_sub_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hlt hgt hgt
    · omega
    · simp only [ft]; rw [Nat.cast_sub hlt.le]; push_cast; ring
    · simp only [ft]; ring
    · have heq : n = (t + 1) * j + q := by omega
      have hcast : (n : ℂ) = ((t + 1 : ℕ) : ℂ) * (j : ℂ) + (q : ℂ) := by exact_mod_cast heq
      simp only [ft, hcast, sub_self, mul_zero]
  rw [← hfull]; linear_combination -hdiff

private lemma sum_correction_eq_indicator {n t : ℕ} (hn : 1 ≤ n) (b z : ℂ) :
    ∑ k ∈ Finset.range (p1 n t + 1), z ^ k *
      ∑ q ∈ Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k),
        b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) *
          ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))) =
      (n : ℂ) * eigenEqCorrection n t b z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hIcc_empty : ∀ k : ℕ, (t + 2) * (p1 n t - k) ≤ n →
      Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k) = ∅ := fun k hk ↦ by
    rw [Finset.Icc_eq_empty_iff]
    have : (t + 1) * (p1 n t - k) + (p1 n t - k) = (t + 2) * (p1 n t - k) := by ring
    omega
  let g : ℕ → ℂ := fun k ↦ z ^ k *
    ∑ q ∈ Finset.Icc (n - (t + 1) * (p1 n t - k) + 1) (p1 n t - k),
      b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) *
        ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ)))
  have hg_zero : ∀ k : ℕ, p1 n t - p2 n t ≤ k → g k = 0 := fun k hk ↦ by
    have hp2 : (t + 2) * p2 n t ≤ n - 1 := by
      rw [p2_def, mul_comm]; exact Nat.div_mul_le_self (n - 1) (t + 2)
    have hmul : (t + 2) * (p1 n t - k) ≤ n - 1 :=
      (Nat.mul_le_mul_left (t + 2) (by omega)).trans hp2
    simp [g, hIcc_empty k (by omega)]
  change ∑ k ∈ Finset.range (p1 n t + 1), g k = _
  rw [eigenEqCorrection_def]
  split_ifs with hcond
  · have htrunc : ∑ k ∈ Finset.range (p1 n t + 1), g k =
        ∑ k ∈ Finset.range (p1 n t - p2 n t), g k :=
      (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦
        hg_zero k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))).symm
    rw [htrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g]; rw [mul_left_comm (n : ℂ) (z ^ k)]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hn0]
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hp : p2 n t + 1 ≤ p1 n t
    · have hlt : (t + 2) * p1 n t < n + 1 := Nat.lt_of_not_ge fun hge ↦ hcond ⟨hp, hge⟩
      have hmul : (t + 2) * (p1 n t - k) ≤ (t + 2) * p1 n t :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      simp [g, hIcc_empty k (by omega)]
    · have := p2_le_p1 n t; exact hg_zero k (by omega)

/-- Exact identity relating the repaired polynomial eigenvalue expression to `eigenPoly` divided
by $(1 + b)^{p_1(t) + 1}$. -/
theorem eigenEqPolyRepaired_eq_eigenPoly_div {n t : ℕ} (hn : 1 ≤ n)
    {b : ℂ} (hb : 1 + b ≠ 0) (δ z : ℂ) :
    eigenEqPolyRepaired n t b δ z = (eigenPoly n t b δ).eval z / (1 + b) ^ (p1 n t + 1) := by
  rw [eigenEqPolyRepaired_def, eigenPoly_eval, sub_div, div_pow]
  have hrev : ∑ j ∈ Finset.range (p1 n t + 1), eigenPolyCoeff n t b j * z ^ (p1 n t - j) =
      ∑ k ∈ Finset.range (p1 n t + 1), eigenPolyCoeff n t b (p1 n t - k) * z ^ k := by
    rw [sum_range_reflect_eq (p1 n t)]
    exact Finset.sum_congr rfl fun _ hk ↦ by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hsplit : ∑ k ∈ Finset.range (p1 n t + 1), eigenPolyCoeff n t b (p1 n t - k) * z ^ k =
      ∑ k ∈ Finset.range (p1 n t + 1), (n : ℂ) * (1 + b) ^ (p1 n t - k) *
        (1 - ((p1 n t - k : ℕ) : ℂ) *
          (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) * z ^ k +
      (n : ℂ) * eigenEqCorrection n t b z := by
    rw [← sum_correction_eq_indicator hn b z, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [eigenPolyCoeff_split hn hb (Nat.sub_le _ _)]; ring
  rw [hrev, hsplit, mul_add, add_div, sub_add_eq_sub_sub]
  congr 1
  · congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkle : k ≤ p1 n t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (1 + b) ^ (p1 n t + 1) = (1 + b) * (1 + b) ^ (p1 n t - k) * (1 + b) ^ k := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, div_pow]
    field_simp [hb, pow_ne_zero (p1 n t - k) hb, pow_ne_zero k hb]
  · ring

/-- The repaired polynomial eigenvalue equation vanishes at $z$ if and only if `eigenPoly`
vanishes at $z$. -/
theorem eigenEqPolyRepaired_eq_zero_iff {n t : ℕ} (hn : 1 ≤ n)
    {b : ℂ} (hb : 1 + b ≠ 0) (δ z : ℂ) :
    eigenEqPolyRepaired n t b δ z = 0 ↔ (eigenPoly n t b δ).eval z = 0 := by
  rw [eigenEqPolyRepaired_eq_eigenPoly_div hn hb δ z, div_eq_zero_iff]
  simp [pow_ne_zero (p1 n t + 1) hb]

private lemma one_sub_mul_weighted_geom_sum (m : ℕ) (w : ℂ) :
    (1 - w) * ∑ k ∈ Finset.range (m + 1), ((m - k : ℕ) : ℂ) * w ^ k =
      ((m + 1 : ℕ) : ℂ) - ∑ k ∈ Finset.range (m + 1), w ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ k ∈ Finset.range (m + 2), ((m + 1 - k : ℕ) : ℂ) * w ^ k =
        (∑ k ∈ Finset.range (m + 1), ((m - k : ℕ) : ℂ) * w ^ k) +
          ∑ k ∈ Finset.range (m + 1), w ^ k := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
    have hgeom : (1 - w) * ∑ k ∈ Finset.range (m + 1), w ^ k = 1 - w ^ (m + 1) := by
      have hterm : ∀ k ∈ Finset.range (m + 1), (1 - w) * w ^ k = w ^ k - w ^ (k + 1) :=
        fun _ _ ↦ by rw [pow_succ]; ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
        Finset.sum_range_sub' (fun k ↦ w ^ k) (m + 1), pow_zero]
    rw [hsum, mul_add, ih, hgeom, Finset.sum_range_succ (fun k ↦ w ^ k) (m + 1)]
    push_cast; ring

/-- Exact proportionality between the rational eigenvalue expression and `eigenPoly` whenever
$1 + b \ne 0$, $\delta \ne 0$, and $z \ne 1 + b$. -/
theorem eigenEqRational_eq_eigenPoly_mul {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hb : 1 + b ≠ 0) (hδ : δ ≠ 0) {z : ℂ} (hz : z ≠ 1 + b) :
    eigenEqRational n t b δ z =
      ((1 + b) / ((n : ℂ) * δ)) * ((eigenPoly n t b δ).eval z / (1 + b) ^ (p1 n t + 1)) := by
  rw [← eigenEqPolyRepaired_eq_eigenPoly_div hn hb δ z, eigenEqRational_def,
    eigenEqPolyRepaired_def]
  set w : ℂ := z / (1 + b)
  set c : ℂ := ((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw1 : w ≠ 1 := fun h ↦ hz <| by
    simpa only [w, div_mul_cancel₀ z hb, one_mul] using congrArg (· * (1 + b)) h
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hgeom : ∑ k ∈ Finset.range (p1 n t + 1), w ^ k = (1 - w ^ (p1 n t + 1)) / (1 - w) := by
    rw [geom_sum_eq hw1]; field_simp [h1w, sub_ne_zero.mpr hw1]; ring
  have hweighted : ∑ k ∈ Finset.range (p1 n t + 1), ((p1 n t - k : ℕ) : ℂ) * w ^ k =
      (1 / (1 - w)) * (((p1 n t + 1 : ℕ) : ℂ) - (1 - w ^ (p1 n t + 1)) / (1 - w)) := by
    have hmul := one_sub_mul_weighted_geom_sum (p1 n t) w
    rw [hgeom] at hmul; rw [one_div, eq_inv_mul_iff_mul_eq₀ h1w]; exact hmul
  have hpolySum : ∑ k ∈ Finset.range (p1 n t + 1), (1 - ((p1 n t - k : ℕ) : ℂ) * c) * w ^ k =
      (1 - w ^ (p1 n t + 1)) / (1 - w) - c * ((1 / (1 - w)) *
        (((p1 n t + 1 : ℕ) : ℂ) - (1 - w ^ (p1 n t + 1)) / (1 - w))) := by
    have hrew : ∀ k ∈ Finset.range (p1 n t + 1),
        (1 - ((p1 n t - k : ℕ) : ℂ) * c) * w ^ k = w ^ k - c * (((p1 n t - k : ℕ) : ℂ) * w ^ k) :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hgeom, hweighted]
  rw [hpolySum, pow_succ (1 + b) (p1 n t)]
  field_simp [hb, hδ, hn0]; ring

/-- Away from $z = 1 + b$, the rational eigenvalue equation holds if and only if $z$ is a root of
`eigenPoly`. -/
theorem eigenEqRational_eq_zero_iff {n t : ℕ} (hn : 1 ≤ n)
    {b δ : ℂ} (hb : 1 + b ≠ 0) (hδ : δ ≠ 0) {z : ℂ} (hz : z ≠ 1 + b) :
    eigenEqRational n t b δ z = 0 ↔ (eigenPoly n t b δ).eval z = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eigenEqRational_eq_eigenPoly_mul hn hb hδ hz, mul_eq_zero, div_eq_zero_iff]
  simp [hb, hδ, hn0, pow_ne_zero (p1 n t + 1) hb]

/-! ### Step-Difference Characterization of $p_1(t) - p_2(t)$ and the $b = 0$ Regime -/

/-- The upper integer interval $I_{n-1} = [\lceil \sqrt{n - 1} \rceil, n - 1] \cap \mathbb{N}$. -/
def I_set (n : ℕ) : Set ℕ := {m : ℕ | ⌈Real.sqrt ((n - 1 : ℕ) : ℝ)⌉₊ ≤ m ∧ m ≤ n - 1}

/-- Definitional expansion of `I_set`. -/
theorem I_set_def (n : ℕ) :
    I_set n = {m : ℕ | ⌈Real.sqrt ((n - 1 : ℕ) : ℝ)⌉₊ ≤ m ∧ m ≤ n - 1} := rfl

@[simp] theorem mem_I_set {n m : ℕ} :
    m ∈ I_set n ↔ ⌈Real.sqrt ((n - 1 : ℕ) : ℝ)⌉₊ ≤ m ∧ m ≤ n - 1 := Iff.rfl

/-- The reciprocal-quotient image set
$T_{n-1} = \{\lfloor (n - 1) / k \rfloor : 1 \le k \le n - 1\}$. -/
def T_set (n : ℕ) : Set ℕ := {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ m = (n - 1) / k}

/-- Definitional expansion of `T_set`. -/
theorem T_set_def (n : ℕ) :
    T_set n = {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ m = (n - 1) / k} := rfl

@[simp] theorem mem_T_set {n m : ℕ} :
    m ∈ T_set n ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ m = (n - 1) / k := Iff.rfl

/-- Computable decidability of membership in `T_set n`. -/
instance instDecidableMemTSet (n m : ℕ) : Decidable (m ∈ T_set n) :=
  decidable_of_iff (m ∈ (Finset.Icc 1 (n - 1)).image fun k ↦ (n - 1) / k) (by
    simp only [Finset.mem_image, Finset.mem_Icc, mem_T_set]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨k, h1, h2, rfl⟩
    · rintro ⟨k, h1, h2, rfl⟩; exact ⟨k, ⟨h1, h2⟩, rfl⟩)

private lemma lt_mul_succ_of_mem_I_set {n m : ℕ} (hn : 2 ≤ n) (hm : m ∈ I_set n) :
    n - 1 < m * (m + 1) := by
  have hsqrt : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hm.1)
  have hnat : n - 1 ≤ m * m := by
    exact_mod_cast (by simpa [sq] using (Real.sqrt_le_left (Nat.cast_nonneg m)).mp hsqrt :
      ((n - 1 : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ))
  have hm_pos : 1 ≤ m := by by_contra hm0; have h0 : m = 0 := by omega
                            rw [h0] at hnat; omega
  nlinarith

/-- For $t + 1 \in I_{n-1}$, the difference $p_1(t) - p_2(t)$ is the indicator of
$t + 1 \in T_{n-1}$. -/
theorem p1_sub_p2_eq_indicator {n t : ℕ} (hn : 2 ≤ n) (htI : t + 1 ∈ I_set n) :
    p1 n t - p2 n t = if t + 1 ∈ T_set n then 1 else 0 := by
  set N := n - 1
  set m := t + 1
  have hlt : N < m * (m + 1) := lt_mul_succ_of_mem_I_set hn htI
  have hp2_le : p2 n t ≤ p1 n t := p2_le_p1 n t
  have h2 : N < (p2 n t + 1) * (m + 1) := by
    simpa [p2_def, N, m, mul_comm] using Nat.lt_mul_div_succ N (Nat.succ_pos m)
  have hstep : p1 n t ≤ p2 n t + 1 := by
    by_contra hgt
    have h1 : p1 n t * m ≤ N := Nat.div_mul_le_self N m
    have h3 : p2 n t * (m + 1) ≤ N := Nat.div_mul_le_self N (m + 1)
    have : m ≤ p2 n t := by nlinarith
    nlinarith
  have hiff : p2 n t < p1 n t ↔ m ∈ T_set n := by
    constructor
    · intro hltp
      refine ⟨p1 n t, by omega, Nat.div_le_self N m, ?_⟩
      have hlo : m * p1 n t ≤ N := by
        simpa [p1_def, N, m, mul_comm] using Nat.div_mul_le_self N m
      exact le_antisymm ((Nat.le_div_iff_mul_le (by omega)).mpr hlo)
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith)))
    · rintro ⟨k, hk1, _, hmk⟩
      have hkm : k * m ≤ N := by rw [hmk, mul_comm]; exact Nat.div_mul_le_self N k
      have hltkm : N < k * (m + 1) := by rw [hmk]; exact Nat.lt_mul_div_succ N (by omega)
      have hkp1 : k ≤ p1 n t := (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr hkm
      have hp2k : p2 n t < k := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (t + 1))).mpr hltkm
      omega
  by_cases hmem : m ∈ T_set n
  · simp only [hmem, ↓reduceIte]; have := hiff.mpr hmem; omega
  · simp only [hmem, ↓reduceIte]; have : ¬ (p2 n t < p1 n t) := fun h ↦ hmem (hiff.mp h); omega

/-- Simplified polynomial evaluation of `eigenPoly` at $b = 0$. -/
theorem eigenPoly_eval_b_zero {n t : ℕ} (hn : 1 ≤ n) (δ z : ℂ) :
    (eigenPoly n t 0 δ).eval z =
      z ^ (p1 n t + 1) - (n : ℂ) * δ *
        ∑ k ∈ Finset.range (p1 n t + 1),
          (1 - ((p1 n t - k : ℕ) : ℂ) * ((t + 1 : ℕ) : ℂ) / (n : ℂ)) * z ^ k := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eigenPoly_eval]; congr 1; rw [mul_comm (n : ℂ) δ, mul_assoc]; congr 1
  rw [sum_range_reflect_eq (p1 n t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hle : (t + 1) * (p1 n t - k) < n := by
    have := p1_mul_le n t; have := Nat.mul_le_mul_left (t + 1) (Nat.sub_le (p1 n t) k); omega
  have hcoeff : eigenPolyCoeff n t 0 (p1 n t - k) =
      (n : ℂ) * (1 - ((p1 n t - k : ℕ) : ℂ) * ((t + 1 : ℕ) : ℂ) / (n : ℂ)) := by
    rw [eigenPolyCoeff_def, Finset.sum_eq_single 0]
    · simp only [add_zero, hle, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        one_mul]
      rw [Nat.cast_sub hle.le]; push_cast; field_simp [hn0]
    · intro q _ hq0; simp [zero_pow hq0]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem
  rw [hcoeff, mul_assoc]

/-! ### Counterexamples for Source Discrepancies -/

/-- The literal printed polynomial eigenvalue expression with lower summation limit
$q = n - t(p_1(t) - k) + 1$ in place of $q = n - (t + 1)(p_1(t) - k) + 1$. -/
noncomputable def eigenEqPolyLiteral (n t : ℕ) (b δ z : ℂ) : ℂ :=
  (z / (1 + b)) ^ (p1 n t + 1)
    - ((n : ℂ) * δ / (1 + b)) * ∑ k ∈ Finset.range (p1 n t + 1),
        (1 - ((p1 n t - k : ℕ) : ℂ) *
          (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) * (z / (1 + b)) ^ k
    - if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
        ((n : ℂ) * δ / (1 + b) ^ (p1 n t + 1)) * ∑ k ∈ Finset.range (p1 n t - p2 n t),
          z ^ k * ∑ q ∈ Finset.Icc (n - t * (p1 n t - k) + 1) (p1 n t - k),
            b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) * ((1 / (n : ℂ)) *
              ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))))
      else 0

/-- Definitional expansion of `eigenEqPolyLiteral`. -/
theorem eigenEqPolyLiteral_def (n t : ℕ) (b δ z : ℂ) :
    eigenEqPolyLiteral n t b δ z =
      (z / (1 + b)) ^ (p1 n t + 1)
        - ((n : ℂ) * δ / (1 + b)) * ∑ k ∈ Finset.range (p1 n t + 1),
            (1 - ((p1 n t - k : ℕ) : ℂ) *
              (((t + 1 : ℕ) : ℂ) / (n : ℂ) + b / ((1 + b) * (n : ℂ)))) * (z / (1 + b)) ^ k
        - if p2 n t + 1 ≤ p1 n t ∧ n + 1 ≤ (t + 2) * p1 n t then
            ((n : ℂ) * δ / (1 + b) ^ (p1 n t + 1)) * ∑ k ∈ Finset.range (p1 n t - p2 n t),
              z ^ k * ∑ q ∈ Finset.Icc (n - t * (p1 n t - k) + 1) (p1 n t - k),
                b ^ q * (((p1 n t - k).choose q : ℕ) : ℂ) * ((1 / (n : ℂ)) *
                  ((q : ℂ) - ((n : ℂ) - ((t + 1 : ℕ) : ℂ) * ((p1 n t - k : ℕ) : ℂ))))
          else 0 := rfl

/-- Counterexample showing that the literal printed lower summation limit
$q = n - t(p_1(t) - k) + 1$ differs from the true normalized eigenvalue polynomial at
$(n, t, b, \delta) = (7, 1, 2, 1)$ and fails to vanish at every true nonzero eigenvalue. -/
theorem counterexample_eq_eigenvalues_typo :
    eigenEqPolyLiteral 7 1 2 1 0 = 1 / 3 ∧
      (eigenPoly 7 1 2 1).eval 0 / (1 + (2 : ℂ)) ^ (p1 7 1 + 1) = -(1 / 81) ∧
      eigenEqPolyLiteral 7 1 2 1 0 ≠
        (eigenPoly 7 1 2 1).eval 0 / (1 + (2 : ℂ)) ^ (p1 7 1 + 1) ∧
      ∃ z : ℂ, z ≠ 0 ∧ z ∈ spectrum ℂ (dynMat 7 1 2 1) ∧ eigenEqPolyLiteral 7 1 2 1 z ≠ 0 := by
  have hp1 : p1 7 1 = 3 := by decide
  have hp2 : p2 7 1 = 2 := by decide
  have hdiff : ∀ z : ℂ, eigenEqPolyLiteral 7 1 2 1 z =
      (eigenPoly 7 1 2 1).eval z / (1 + (2 : ℂ)) ^ (p1 7 1 + 1) + 28 / 81 := fun z ↦ by
    have hrep := eigenEqPolyRepaired_eq_eigenPoly_div (n := 7) (t := 1) (by omega)
      (b := 2) (by norm_num) 1 z
    have hcorr : eigenEqCorrection 7 1 2 z = 4 := by
      rw [eigenEqCorrection_def, hp1, hp2]
      split_ifs with h
      · have hIcc : Finset.Icc (7 - (1 + 1) * (3 - 0) + 1) (3 - 0) = {2, 3} := by decide
        have h23 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
        rw [show 3 - 2 = 1 from rfl, Finset.sum_range_one, pow_zero, one_mul, hIcc,
          Finset.sum_insert h23, Finset.sum_singleton,
          show Nat.choose (3 - 0) 2 = 3 by decide, show Nat.choose (3 - 0) 3 = 1 by decide]
        norm_num
      · exfalso; omega
    rw [← hrep, eigenEqPolyLiteral_def, eigenEqPolyRepaired_def, hcorr, hp1, hp2]
    split_ifs with h
    · rw [show 3 - 2 = 1 from rfl, Finset.sum_range_one, pow_zero, one_mul,
        show Finset.Icc (7 - 1 * (3 - 0) + 1) (3 - 0) = ∅ by decide,
        Finset.sum_empty, mul_zero, sub_zero]
      ring
    · exfalso; omega
  have hc0 : c0Const 7 1 2 = 1 := by
    rw [c0Const_def, eigenPolyCoeff_def, hp1]; simp [Finset.sum_range_succ]
  have heval0 : (eigenPoly 7 1 2 1).eval 0 / (1 + (2 : ℂ)) ^ (p1 7 1 + 1) = -(1 / 81) := by
    rw [eigenPoly_eval_zero, hc0, hp1]; norm_num
  have hlit0 : eigenEqPolyLiteral 7 1 2 1 0 = 1 / 3 := by rw [hdiff 0, heval0]; norm_num
  have hdeg : 0 < (eigenPoly 7 1 2 1).degree := by
    rw [Polynomial.degree_eq_natDegree (eigenPoly_monic 7 1 2 1).ne_zero, eigenPoly_natDegree, hp1]
    decide
  rcases Complex.exists_root hdeg with ⟨z, hz⟩
  have hz0 : z ≠ 0 := ne_zero_of_isRoot_eigenPoly (by norm_num) (by rw [hc0]; norm_num) hz
  exact ⟨hlit0, heval0, by rw [hlit0, heval0]; norm_num,
    ⟨z, hz0, (mem_spectrum_dynMat_iff_of_ne_zero (by omega) 2 1 hz0).mpr hz,
      by rw [hdiff z, hz.eq_zero]; norm_num⟩⟩

/-- Counterexample showing that at the exceptional value $b = -2$ for $(n, t, \delta) = (5, 2, 1)$
(satisfying $2 \le n$, $t \le n - 2$, $\delta \ne 0$, $1 + b \ne 0$), the constant-term
coefficient $c_0(5, 2, -2)$ vanishes and the algebraic multiplicity of $\lambda_0 = 0$ is $4$
rather than $a_0(2) = 3$. -/
theorem counterexample_thm_ev1_a0_exceptional_b :
    c0Const 5 2 (-2) = 0 ∧
      Polynomial.rootMultiplicity 0 (dynMat 5 2 (-2) 1).charpoly = 4 ∧
      a0Formula 5 2 = 3 := by
  have hp1 : p1 5 2 = 1 := by decide
  have ha0 : a0Formula 5 2 = 3 := by decide
  have hc0 : c0Const 5 2 (-2) = 0 := by
    rw [c0Const_def, eigenPolyCoeff_def, hp1]; simp [Finset.sum_range_succ]
  have hP : eigenPoly 5 2 (-2) 1 = X * (X - C 5) := by
    rw [eigenPoly_def, hp1, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : eigenPolyCoeff 5 2 (-2) 0 = 5 := by rw [eigenPolyCoeff_zero]; norm_num
    have h1 : eigenPolyCoeff 5 2 (-2) 1 = 0 := by simpa [c0Const_def, hp1] using hc0
    rw [h0, h1]; simp [pow_two]; ring
  have hmult : Polynomial.rootMultiplicity 0 (dynMat 5 2 (-2) 1).charpoly = 4 := by
    rw [charpoly_dynMat (n := 5) (t := 2) (by omega) (-2) 1, ha0, hP, ← mul_assoc, ← pow_succ,
      Polynomial.rootMultiplicity_mul
        (mul_ne_zero (pow_ne_zero 4 Polynomial.X_ne_zero) (Polynomial.X_sub_C_ne_zero 5))]
    have hm1 : Polynomial.rootMultiplicity (0 : ℂ) ((X : ℂ[X]) ^ 4) = 4 := by
      simpa using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ) 4
    have hm2 : Polynomial.rootMultiplicity (0 : ℂ) (X - C (5 : ℂ)) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])
    rw [hm1, hm2, add_zero]
  exact ⟨hc0, hmult, ha0⟩

end Papers.arxiv_2411_06472
