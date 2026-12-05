module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Jephian C. -H. Lin,
   "Confluent Vandermonde matrix and related topics", arXiv:2403.01474,
   https://arxiv.org/abs/2403.01474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2403_01474.ConfluentVandermonde

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Partial Fraction Decomposition and Hermite Interpolation Polynomials

This module formalizes the partial fraction decomposition via confluent Vandermonde evaluations,
the block-diagonal lower-triangular Toeplitz transition matrix
$T_\Lambda = V_\Lambda \hat{H}_\Lambda$, and Hermite interpolation polynomials
$H_\Lambda = V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$ from Chi-Kwong Li and
Jephian C.-H. Lin, *"Confluent Vandermonde matrix and related topics"* (`arXiv:2403.01474`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_01474.partialFracBasisPoly`, `Papers.arxiv_2403_01474.partialFracMatrix`,
  `Papers.arxiv_2403_01474.toeplitzTransitionMatrix`,
  `Papers.arxiv_2403_01474.toeplitzTransitionMatrix_eq_mul`: partial fraction basis polynomials
  $\hat{h}_{j, r}(x)$, coefficient matrix $\hat{H}_\Lambda$, transition matrix $T_\Lambda$, and
  factorization $T_\Lambda = V_\Lambda \hat{H}_\Lambda$.
* `Papers.arxiv_2403_01474.toeplitzBlock`,
  `Papers.arxiv_2403_01474.isToeplitz_toeplitzBlock`,
  `Papers.arxiv_2403_01474.toeplitzTransitionMatrix_eq_sigmaBlockDiag`,
  `Papers.arxiv_2403_01474.isLowerTriangular_toeplitzTransitionMatrix`,
  `Papers.arxiv_2403_01474.isUnit_toeplitzTransitionMatrix`,
  `Papers.arxiv_2403_01474.isUnit_confluentVandermonde_of_toeplitz`,
  `Papers.arxiv_2403_01474.isUnit_partialFracMatrix`: Toeplitz block-diagonal decomposition
  (using `Matrix.IsToeplitz`), lower triangularity, and invertibility of $T_\Lambda$, $V_\Lambda$,
  and $\hat{H}_\Lambda$.
* `Papers.arxiv_2403_01474.partialFracMatrix_inv_eq`,
  `Papers.arxiv_2403_01474.partialFracCoeffVec`,
  `Papers.arxiv_2403_01474.existsUnique_sum_partialFracBasisPoly`,
  `Papers.arxiv_2403_01474.ratFunc_partialFraction_grouped`,
  `Papers.arxiv_2403_01474.ratFunc_partialFraction_poles`: transition formulas, unique basis
  representation, and rational-function partial fraction decompositions in `RatFunc F`.
* `Papers.arxiv_2403_01474.hermiteMatrix`, `Papers.arxiv_2403_01474.hermiteBasisPoly`,
  `Papers.arxiv_2403_01474.existsUnique_degreeLT_confluentEval_eq`,
  `Papers.arxiv_2403_01474.hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv`,
  `Papers.arxiv_2403_01474.hermiteBasisPoly_ones_eq_lagrangeBasis`: Hermite interpolation matrix
  and basis polynomials, unique Hermite interpolation, factorization
  $H_\Lambda = \hat{H}_\Lambda T_\Lambda^{-1}$, and specialization to `Lagrange.basis`.

## Source correspondence

* Section 5 (`arXiv:2403.01474`): `partialFracBasisPoly`,
  `partialFracMatrix`, `toeplitzTransitionMatrix`, `toeplitzTransitionMatrix_eq_mul`,
  `eval_hasseDeriv_partialFracBasisPoly_of_ne`, `eval_hasseDeriv_partialFracBasisPoly_of_lt`,
  `eval_hasseDeriv_partialFracBasisPoly_self`, `eval_hasseDeriv_partialFracBasisPoly_shift`,
  `isToeplitz_iff_succ`, `toeplitzBlock`, `isLowerTriangular_toeplitzBlock`,
  `isToeplitz_toeplitzBlock`, `toeplitzTransitionMatrix_eq_sigmaBlockDiag`,
  `isLowerTriangular_toeplitzTransitionMatrix`, `isUnit_toeplitzTransitionMatrix`,
  `isUnit_confluentVandermonde_of_toeplitz`, `isUnit_partialFracMatrix`,
  `partialFracMatrix_inv_eq`, `partialFracMatrix_inv_mulVec_polyCoeffVec`, `partialFracCoeffVec`,
  `eq_sum_partialFracBasisPoly`, `existsUnique_sum_partialFracBasisPoly`,
  `ratFunc_partialFraction_grouped`, `ratFunc_partialFraction_poles`,
  `partialFracBasisPoly_example`, `partialFracBasisPoly_example_shift_three`,
  `partialFracMatrix_example`, `toeplitzTransitionMatrix_example`,
  `toeplitzTransitionMatrix_inv_example`, `ratFunc_partialFraction_example_136`,
  `partialFrac_hermite_triangle`.
* Section 6 (`arXiv:2403.01474`, including Example 6.1): `hermiteMatrix`, `hermiteBasisPoly`,
  `confluentEval_hermiteBasisPoly`, `eval_hasseDeriv_hermiteBasisPoly`,
  `hermiteMatrix_mulVec_confluentEval`, `eq_sum_hermiteBasisPoly`,
  `existsUnique_degreeLT_confluentEval_eq`,
  `hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv`,
  `partialFrac_hermite_triangle`, `hermiteBasisPoly_eq_sum_partialFracBasisPoly`,
  `hermiteBasisPoly_ones_eq_lagrangeBasis`, `hermiteBasisPoly_example`,
  `hermite_interpolation_example_136`.

## Formalization Notes

* In `arXiv:2403.01474`, Section 6 (line 660) contains a typographical extra inverse on
  $\hat{H}_\Lambda$, writing $V_\Lambda^{-1} = \hat{H}_\Lambda^{-1} T_\Lambda^{-1}$, whereas
  $T_\Lambda = V_\Lambda \hat{H}_\Lambda$ yields $V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$,
  as stated and used nine lines later in Example 6.1 (line 669:
  $H_\Lambda = V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$).
  `errata_sec6_hermite_inv_formula_counterexample` exhibits on $\Lambda = \{1^{(1)}, 3^{(2)},
  6^{(2)}\}$ over $\mathbb{Q}$ that $H_\Lambda = \hat{H}_\Lambda T_\Lambda^{-1}$ holds while
  $\hat{H}_\Lambda^{-1} T_\Lambda^{-1} \neq V_\Lambda^{-1}$.
* In `arXiv:2403.01474`, Section 6 Example 6.1 (line 673) omits the hat on $\hat{h}_{2,1}(x)$ in
  the middle expression $h_{2,0}(x) = \frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}h_{2,1}(x)$.
  `errata_sec6_example_h20_counterexample` verifies over $\mathbb{Q}$ that
  $\frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}\hat{h}_{2,1}(x) = h_{2,0}(x)$, whereas
  $\frac{1}{18}\hat{h}_{2,0}(x) + \frac{1}{108}h_{2,1}(x) \neq h_{2,0}(x)$.
-/

@[expose] public section

namespace Papers.arxiv_2403_01474

open Polynomial Matrix

/-! ### Partial fraction basis polynomials, coefficient matrix, and transition matrix -/

/-- The partial fraction basis polynomial
$\hat{h}_{j, r}(X) = (X - \lambda_j)^r \prod_{k \neq j} (X - \lambda_k)^{m_k}$ associated with
node index `j : Fin q` and local exponent `r : Fin (m j)`. -/
noncomputable def partialFracBasisPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (r : Fin (m j)) : R[X] :=
  (Polynomial.X - Polynomial.C (lam j)) ^ r.val *
    ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k)) ^ (m k)

/-- Definitional unfolding of `partialFracBasisPoly`. -/
theorem partialFracBasisPoly_def {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (r : Fin (m j)) :
    partialFracBasisPoly lam m j r =
      (Polynomial.X - Polynomial.C (lam j)) ^ r.val *
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k)) ^ (m k) :=
  rfl

/-- Every partial fraction basis polynomial `partialFracBasisPoly lam m j r` is monic. -/
theorem monic_partialFracBasisPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (r : Fin (m j)) :
    (partialFracBasisPoly lam m j r).Monic :=
  ((Polynomial.monic_X_sub_C (lam j)).pow r.val).mul
    (Polynomial.monic_prod_of_monic _ _ fun k _ ↦ (Polynomial.monic_X_sub_C (lam k)).pow (m k))

/-- Multiplying `partialFracBasisPoly lam m j r` by $(X - \lambda_j)^{m_j - r}$ recovers the
nodal polynomial `nodalPoly lam m`. -/
theorem mul_X_sub_C_pow_partialFracBasisPoly {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (r : Fin (m j)) :
    (Polynomial.X - Polynomial.C (lam j)) ^ (m j - r.val) * partialFracBasisPoly lam m j r =
      nodalPoly lam m := by
  have hpow : m j - r.val + r.val = m j := Nat.sub_add_cancel r.isLt.le
  rw [partialFracBasisPoly_def, ← mul_assoc, ← pow_add, hpow, nodalPoly_def]
  exact Finset.mul_prod_erase Finset.univ
    (fun k ↦ (Polynomial.X - Polynomial.C (lam k)) ^ (m k)) (Finset.mem_univ j)

/-- When `∑ i, m i = d`, every partial fraction basis polynomial `partialFracBasisPoly lam m j r`
has degree strictly less than `d`. -/
theorem degree_partialFracBasisPoly_lt {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (j : Fin q) (r : Fin (m j)) :
    (partialFracBasisPoly lam m j r).degree < d := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (partialFracBasisPoly lam m j r) 0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe d
  · have hmon := monic_partialFracBasisPoly lam m j r
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Nat.cast_lt]
    have hnd : (partialFracBasisPoly lam m j r).natDegree =
        r.val + ∑ k ∈ Finset.univ.erase j, m k := by
      rw [partialFracBasisPoly_def,
        ((Polynomial.monic_X_sub_C (lam j)).pow r.val).natDegree_mul
          (Polynomial.monic_prod_of_monic _ _ fun k _ ↦
            (Polynomial.monic_X_sub_C (lam k)).pow (m k)),
        (Polynomial.monic_X_sub_C (lam j)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦
          (Polynomial.monic_X_sub_C (lam k)).pow (m k)]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(Polynomial.monic_X_sub_C (lam k)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hsum : m j + ∑ k ∈ Finset.univ.erase j, m k = d :=
      (Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)).trans hd
    have hr : r.val < m j := r.isLt
    omega

private theorem degree_sum_partialFracBasisPoly_lt {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (c : ∀ j : Fin q, Fin (m j) → R) :
    (∑ j : Fin q, ∑ r : Fin (m j),
      Polynomial.C (c j r) * partialFracBasisPoly lam m j r).degree < d := by
  rw [← Polynomial.mem_degreeLT]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun r _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ (c j r)
    (Polynomial.mem_degreeLT.mpr (degree_partialFracBasisPoly_lt lam m hd j r))

/-- The $d \times d$ matrix $\hat{H}_\Lambda$ whose columns are the degree-$< d$ coefficient
vectors of the partial fraction basis polynomials $\hat{h}_{j, r}(X)$ ordered by
`confluentIndexEquiv`. -/
noncomputable def partialFracMatrix {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i s ↦
    let jr := (confluentIndexEquiv m hd).symm s
    polyCoeffVec d (partialFracBasisPoly lam m jr.1 jr.2) i

/-- Definitional unfolding of `partialFracMatrix`. -/
theorem partialFracMatrix_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    partialFracMatrix lam m hd =
      Matrix.of fun i s ↦
        let jr := (confluentIndexEquiv m hd).symm s
        polyCoeffVec d (partialFracBasisPoly lam m jr.1 jr.2) i :=
  rfl

@[simp, grind =]
theorem partialFracMatrix_apply_block {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (i : Fin d) (j : Fin q) (r : Fin (m j)) :
    partialFracMatrix lam m hd i (confluentIndexEquiv m hd ⟨j, r⟩) =
      (partialFracBasisPoly lam m j r).coeff i.val := by
  rw [partialFracMatrix_def, Matrix.of_apply]
  dsimp only
  rw [Equiv.symm_apply_apply, polyCoeffVec_apply]

/-- Multiplying `partialFracMatrix lam m hd` by a vector `x : Fin d → R` computes the coefficient
vector of the corresponding linear combination of partial fraction basis polynomials. -/
theorem partialFracMatrix_mulVec_eq_polyCoeffVec {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (x : Fin d → R) :
    partialFracMatrix lam m hd *ᵥ x =
      polyCoeffVec d
        (∑ j : Fin q, ∑ r : Fin (m j),
          Polynomial.C (x (confluentIndexEquiv m hd ⟨j, r⟩)) *
            partialFracBasisPoly lam m j r) := by
  ext i
  rw [Matrix.mulVec, dotProduct, polyCoeffVec_apply, finsetSum_coeff,
    ← (confluentIndexEquiv m hd).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [partialFracMatrix_apply_block, Polynomial.coeff_C_mul, mul_comm]

/-- The $d \times d$ transition matrix $T_\Lambda$ whose columns are the confluent evaluation
vectors $\mathrm{eval}_\Lambda(\hat{h}_{j, r})$ ordered by `confluentIndexEquiv`. -/
noncomputable def toeplitzTransitionMatrix {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i s ↦
    let jr := (confluentIndexEquiv m hd).symm s
    confluentEval lam m hd (partialFracBasisPoly lam m jr.1 jr.2) i

/-- Definitional unfolding of `toeplitzTransitionMatrix`. -/
theorem toeplitzTransitionMatrix_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    toeplitzTransitionMatrix lam m hd =
      Matrix.of fun i s ↦
        let jr := (confluentIndexEquiv m hd).symm s
        confluentEval lam m hd (partialFracBasisPoly lam m jr.1 jr.2) i :=
  rfl

@[simp, grind =]
theorem toeplitzTransitionMatrix_apply_blocks {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (i : Fin q) (s : Fin (m i)) (j : Fin q) (r : Fin (m j)) :
    toeplitzTransitionMatrix lam m hd
        (confluentIndexEquiv m hd ⟨i, s⟩) (confluentIndexEquiv m hd ⟨j, r⟩) =
      (Polynomial.hasseDeriv s.val (partialFracBasisPoly lam m j r)).eval (lam i) := by
  rw [toeplitzTransitionMatrix_def, Matrix.of_apply]
  dsimp only
  rw [Equiv.symm_apply_apply, confluentEval_apply_block]

/-- Matrix factorization $T_\Lambda = V_\Lambda \hat{H}_\Lambda$ expressing the transition matrix
as the product of the confluent Vandermonde matrix and the partial fraction matrix. -/
theorem toeplitzTransitionMatrix_eq_mul {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    toeplitzTransitionMatrix lam m hd =
      confluentVandermonde lam m hd * partialFracMatrix lam m hd := by
  symm
  exact confluentVandermonde_mul_of_polyCoeffVec lam m hd
    (fun s ↦
      let jr := (confluentIndexEquiv m hd).symm s
      partialFracBasisPoly lam m jr.1 jr.2)
    (fun s ↦ degree_partialFracBasisPoly_lt lam m hd _ _)

/-! ### Hasse derivative evaluations of partial fraction basis polynomials -/

/-- At any distinct node $i \neq j$ and derivative order $s < m_i$, the $s$-th Hasse derivative of
$\hat{h}_{j, r}$ vanishes at $\lambda_i$. -/
theorem eval_hasseDeriv_partialFracBasisPoly_of_ne {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) {i j : Fin q} (hij : i ≠ j) (r : Fin (m j))
    {s : ℕ} (hs : s < m i) :
    (Polynomial.hasseDeriv s (partialFracBasisPoly lam m j r)).eval (lam i) = 0 := by
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  obtain ⟨g, hg⟩ := Finset.dvd_prod_of_mem
    (fun k ↦ (Polynomial.X - Polynomial.C (lam k)) ^ (m k)) hi
  have hfac : partialFracBasisPoly lam m j r =
      (Polynomial.X - Polynomial.C (lam i)) ^ (m i) *
        ((Polynomial.X - Polynomial.C (lam j)) ^ r.val * g) := by
    rw [partialFracBasisPoly_def, hg]; ring
  rw [hfac]
  exact eval_hasseDeriv_X_sub_C_pow_mul_of_lt _ (lam i) hs

/-- For $s < r$, the $s$-th Hasse derivative of $\hat{h}_{j, r}$ vanishes at $\lambda_j$. -/
theorem eval_hasseDeriv_partialFracBasisPoly_of_lt {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (r : Fin (m j)) {s : ℕ} (hs : s < r.val) :
    (Polynomial.hasseDeriv s (partialFracBasisPoly lam m j r)).eval (lam j) = 0 := by
  rw [partialFracBasisPoly_def]
  exact eval_hasseDeriv_X_sub_C_pow_mul_of_lt _ (lam j) hs

/-- Evaluating the $r$-th Hasse derivative of $\hat{h}_{j, r}$ at $\lambda_j$ gives
$\prod_{k \neq j} (\lambda_j - \lambda_k)^{m_k}$. -/
theorem eval_hasseDeriv_partialFracBasisPoly_self {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (r : Fin (m j)) :
    (Polynomial.hasseDeriv r.val (partialFracBasisPoly lam m j r)).eval (lam j) =
      ∏ k ∈ Finset.univ.erase j, (lam j - lam k) ^ (m k) := by
  rw [partialFracBasisPoly_def, eval_hasseDeriv_X_sub_C_pow_mul_of_le _ (lam j) le_rfl,
    Nat.sub_self, Polynomial.hasseDeriv_zero, LinearMap.id_apply, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- Over an integral domain, if `lam` is injective then
$(\mathcal{D}^{(r)} \hat{h}_{j, r})(\lambda_j) \neq 0$. -/
theorem eval_hasseDeriv_partialFracBasisPoly_self_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {q : ℕ} {lam : Fin q → R} (hlam : Function.Injective lam) (m : Fin q → ℕ)
    (j : Fin q) (r : Fin (m j)) :
    (Polynomial.hasseDeriv r.val (partialFracBasisPoly lam m j r)).eval (lam j) ≠ 0 := by
  rw [eval_hasseDeriv_partialFracBasisPoly_self]
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ pow_ne_zero (m k) ?_
  exact sub_ne_zero.mpr (hlam.ne (Finset.ne_of_mem_erase hk).symm)

/-- Shift invariance of Hasse derivative evaluations of $\hat{h}_{j, r}$ at $\lambda_j$: for
$s \ge 1$ and $r_2 = r_1 + 1$, $(\mathcal{D}^{(s)} \hat{h}_{j, r_2})(\lambda_j) =
(\mathcal{D}^{(s - 1)} \hat{h}_{j, r_1})(\lambda_j)$. -/
theorem eval_hasseDeriv_partialFracBasisPoly_shift {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) {s : ℕ} (hs : 1 ≤ s)
    {r₁ r₂ : Fin (m j)} (hr : r₂.val = r₁.val + 1) :
    (Polynomial.hasseDeriv s (partialFracBasisPoly lam m j r₂)).eval (lam j) =
      (Polynomial.hasseDeriv (s - 1) (partialFracBasisPoly lam m j r₁)).eval (lam j) := by
  have hstep : partialFracBasisPoly lam m j r₂ =
      (Polynomial.X - Polynomial.C (lam j)) ^ 1 * partialFracBasisPoly lam m j r₁ := by
    rw [partialFracBasisPoly_def, partialFracBasisPoly_def, hr, pow_succ]; ring
  rw [hstep, eval_hasseDeriv_X_sub_C_pow_mul_of_le _ (lam j) hs]

/-! ### Toeplitz block structure and invertibility -/

/-- Stepwise characterization of `Matrix.IsToeplitz`: a `Fin n × Fin n` matrix is Toeplitz if and
only if shifting both row and column indices by `1` preserves entries. -/
theorem isToeplitz_iff_succ {n : ℕ} {R : Type*} (M : Matrix (Fin n) (Fin n) R) :
    Matrix.IsToeplitz M ↔
      ∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n),
        M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  constructor
  · intro h i j hi hj
    exact h ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ ⟨i, by omega⟩ ⟨j, by omega⟩ (by simp)
  · intro hsucc i₁ j₁ i₂ j₂ hdiff
    have hshift : ∀ (k i j : ℕ) (hi : i + k < n) (hj : j + k < n),
        M ⟨i + k, hi⟩ ⟨j + k, hj⟩ = M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ih =>
        intro i j hi hj
        have hstep : M ⟨i + (k + 1), hi⟩ ⟨j + (k + 1), hj⟩ =
            M ⟨(i + k) + 1, by omega⟩ ⟨(j + k) + 1, by omega⟩ := by
          congr 1
        rw [hstep, hsucc (i + k) (j + k) (by omega) (by omega), ih i j (by omega) (by omega)]
    by_cases hle : i₁.val ≤ i₂.val
    · have h1 := hshift (i₂.val - i₁.val) i₁.val j₁.val (by omega) (by omega)
      have hi₂ : (⟨i₁.val + (i₂.val - i₁.val), by omega⟩ : Fin n) = i₂ := Fin.ext (by simp; omega)
      have hj₂ : (⟨j₁.val + (i₂.val - i₁.val), by omega⟩ : Fin n) = j₂ := Fin.ext (by simp; omega)
      rw [hi₂, hj₂] at h1; exact h1.symm
    · have h1 := hshift (i₁.val - i₂.val) i₂.val j₂.val (by omega) (by omega)
      have hi₁ : (⟨i₂.val + (i₁.val - i₂.val), by omega⟩ : Fin n) = i₁ := Fin.ext (by simp; omega)
      have hj₁ : (⟨j₂.val + (i₁.val - i₂.val), by omega⟩ : Fin n) = j₁ := Fin.ext (by simp; omega)
      rw [hi₁, hj₁] at h1; exact h1

/-- The $j$-th diagonal block of $T_\Lambda$, of size $m_j \times m_j$, with $(s, r)$-entry
$(\mathcal{D}^{(s)} \hat{h}_{j, r})(\lambda_j)$. -/
noncomputable def toeplitzBlock {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) : Matrix (Fin (m j)) (Fin (m j)) R :=
  Matrix.of fun s r ↦
    (Polynomial.hasseDeriv s.val (partialFracBasisPoly lam m j r)).eval (lam j)

theorem toeplitzBlock_def {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) :
    toeplitzBlock lam m j =
      Matrix.of fun s r ↦
        (Polynomial.hasseDeriv s.val (partialFracBasisPoly lam m j r)).eval (lam j) :=
  rfl

@[simp, grind =]
theorem toeplitzBlock_apply {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) (s r : Fin (m j)) :
    toeplitzBlock lam m j s r =
      (Polynomial.hasseDeriv s.val (partialFracBasisPoly lam m j r)).eval (lam j) :=
  rfl

/-- Every local block `toeplitzBlock lam m j` is lower triangular. -/
theorem isLowerTriangular_toeplitzBlock {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) :
    (toeplitzBlock lam m j).IsLowerTriangular :=
  fun _ r hrs ↦ eval_hasseDeriv_partialFracBasisPoly_of_lt lam m j r hrs

/-- Every local block `toeplitzBlock lam m j` is a Toeplitz matrix. -/
theorem isToeplitz_toeplitzBlock {R : Type*} [CommRing R] {q : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (j : Fin q) :
    (toeplitzBlock lam m j).IsToeplitz := by
  rw [isToeplitz_iff_succ]
  intro s r hs hr
  exact eval_hasseDeriv_partialFracBasisPoly_shift lam m j (Nat.le_add_left 1 s) rfl

/-- The transition matrix `toeplitzTransitionMatrix lam m hd` is the flattened block-diagonal
direct sum `Matrix.sigmaBlockDiag m hd (toeplitzBlock lam m)` of the $q$ Toeplitz blocks. -/
theorem toeplitzTransitionMatrix_eq_sigmaBlockDiag {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    toeplitzTransitionMatrix lam m hd = Matrix.sigmaBlockDiag m hd (toeplitzBlock lam m) := by
  ext a b
  obtain ⟨⟨i, s⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective a
  obtain ⟨⟨j, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective b
  have ha : confluentIndexEquiv m hd ⟨i, s⟩ = Fin.cast hd (finSigmaFinEquiv ⟨i, s⟩) := rfl
  have hb : confluentIndexEquiv m hd ⟨j, r⟩ = Fin.cast hd (finSigmaFinEquiv ⟨j, r⟩) := rfl
  by_cases hij : i = j
  · subst hij
    rw [toeplitzTransitionMatrix_apply_blocks, ha, hb, Matrix.sigmaBlockDiag_apply_same,
      toeplitzBlock_apply]
  · rw [toeplitzTransitionMatrix_apply_blocks,
      eval_hasseDeriv_partialFracBasisPoly_of_ne lam m hij r s.isLt, ha, hb,
      Matrix.sigmaBlockDiag_apply_ne m hd (toeplitzBlock lam m) hij]

/-- The transition matrix `toeplitzTransitionMatrix lam m hd` is lower triangular. -/
theorem isLowerTriangular_toeplitzTransitionMatrix {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (toeplitzTransitionMatrix lam m hd).IsLowerTriangular := by
  intro a b hba
  have hab : a < b := hba
  obtain ⟨⟨i, s⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective a
  obtain ⟨⟨j, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective b
  rw [confluentIndexEquiv_lt_iff] at hab
  rw [toeplitzTransitionMatrix_apply_blocks]
  rcases hab with hij | ⟨rfl, hsr⟩
  · exact eval_hasseDeriv_partialFracBasisPoly_of_ne lam m hij.ne r s.isLt
  · exact eval_hasseDeriv_partialFracBasisPoly_of_lt lam m i r hsr

/-- Each diagonal entry of `toeplitzTransitionMatrix lam m hd` in block `j` equals
$\prod_{k \neq j} (\lambda_j - \lambda_k)^{m_k}$. -/
theorem toeplitzTransitionMatrix_apply_diag_block {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (j : Fin q) (r : Fin (m j)) :
    toeplitzTransitionMatrix lam m hd
        (confluentIndexEquiv m hd ⟨j, r⟩) (confluentIndexEquiv m hd ⟨j, r⟩) =
      ∏ k ∈ Finset.univ.erase j, (lam j - lam k) ^ (m k) := by
  rw [toeplitzTransitionMatrix_apply_blocks, eval_hasseDeriv_partialFracBasisPoly_self]

/-- Over a commutative ring, if $\lambda_i - \lambda_j$ is a unit whenever $i \neq j$, then
`toeplitzTransitionMatrix lam m hd` is invertible (`IsUnit`). -/
theorem isUnit_toeplitzTransitionMatrix_of_isUnit_sub {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hlam : ∀ i j : Fin q, i ≠ j → IsUnit (lam i - lam j)) :
    IsUnit (toeplitzTransitionMatrix lam m hd) := by
  rw [Matrix.isUnit_iff_isUnit_det,
    Matrix.det_of_isLowerTriangular _ (isLowerTriangular_toeplitzTransitionMatrix lam m hd)]
  refine IsUnit.prod_iff.mpr fun s _ ↦ ?_
  obtain ⟨⟨j, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  rw [toeplitzTransitionMatrix_apply_diag_block]
  exact IsUnit.prod_iff.mpr fun k hk ↦
    IsUnit.pow (m k) (hlam j k (Finset.ne_of_mem_erase hk).symm)

/-- Over a commutative ring, if $\lambda_i - \lambda_j$ is a unit whenever $i \neq j$, then
`confluentVandermonde lam m hd` is invertible, deduced from $T_\Lambda = V_\Lambda \hat{H}_\Lambda$.
-/
theorem isUnit_confluentVandermonde_of_isUnit_sub {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hlam : ∀ i j : Fin q, i ≠ j → IsUnit (lam i - lam j)) :
    IsUnit (confluentVandermonde lam m hd) := by
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_toeplitzTransitionMatrix_of_isUnit_sub lam m hd hlam)
  rw [toeplitzTransitionMatrix_eq_mul, Matrix.det_mul, IsUnit.mul_iff] at hT
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hT.1

/-- Over a commutative ring, if $\lambda_i - \lambda_j$ is a unit whenever $i \neq j$, then
`partialFracMatrix lam m hd` is invertible, deduced from $T_\Lambda = V_\Lambda \hat{H}_\Lambda$. -/
theorem isUnit_partialFracMatrix_of_isUnit_sub {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hlam : ∀ i j : Fin q, i ≠ j → IsUnit (lam i - lam j)) :
    IsUnit (partialFracMatrix lam m hd) := by
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_toeplitzTransitionMatrix_of_isUnit_sub lam m hd hlam)
  rw [toeplitzTransitionMatrix_eq_mul, Matrix.det_mul, IsUnit.mul_iff] at hT
  exact (Matrix.isUnit_iff_isUnit_det _).mpr hT.2

/-- Over a field, if `lam` is injective then `toeplitzTransitionMatrix lam m hd` is invertible. -/
theorem isUnit_toeplitzTransitionMatrix {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    IsUnit (toeplitzTransitionMatrix lam m hd) :=
  isUnit_toeplitzTransitionMatrix_of_isUnit_sub lam m hd fun _ _ hij ↦
    (sub_ne_zero.mpr (hlam.ne hij)).isUnit

/-- Over a field, if `lam` is injective then `confluentVandermonde lam m hd` is invertible,
deduced via $T_\Lambda = V_\Lambda \hat{H}_\Lambda$. -/
theorem isUnit_confluentVandermonde_of_toeplitz {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    IsUnit (confluentVandermonde lam m hd) :=
  isUnit_confluentVandermonde_of_isUnit_sub lam m hd fun _ _ hij ↦
    (sub_ne_zero.mpr (hlam.ne hij)).isUnit

/-- Over a field, if `lam` is injective then `partialFracMatrix lam m hd` is invertible. -/
theorem isUnit_partialFracMatrix {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    IsUnit (partialFracMatrix lam m hd) :=
  isUnit_partialFracMatrix_of_isUnit_sub lam m hd fun _ _ hij ↦
    (sub_ne_zero.mpr (hlam.ne hij)).isUnit

/-! ### Transition relations and partial fraction decomposition -/

/-- Over a field with distinct nodes, the inverse of $\hat{H}_\Lambda$ factors as
$\hat{H}_\Lambda^{-1} = T_\Lambda^{-1} V_\Lambda$. -/
theorem partialFracMatrix_inv_eq {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    (partialFracMatrix lam m hd)⁻¹ =
      (toeplitzTransitionMatrix lam m hd)⁻¹ * confluentVandermonde lam m hd := by
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_toeplitzTransitionMatrix lam m hd hlam)
  have hH := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_partialFracMatrix lam m hd hlam)
  calc
    (partialFracMatrix lam m hd)⁻¹ =
        ((toeplitzTransitionMatrix lam m hd)⁻¹ * confluentVandermonde lam m hd *
          partialFracMatrix lam m hd) * (partialFracMatrix lam m hd)⁻¹ := by
      rw [Matrix.mul_assoc (toeplitzTransitionMatrix lam m hd)⁻¹, ← toeplitzTransitionMatrix_eq_mul,
        Matrix.nonsing_inv_mul _ hT, Matrix.one_mul]
    _ = (toeplitzTransitionMatrix lam m hd)⁻¹ * confluentVandermonde lam m hd := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hH, Matrix.mul_one]

/-- Commutative transition identity $\hat{H}_\Lambda^{-1} [p(x)] = T_\Lambda^{-1}
\mathrm{eval}_\Lambda(p(x))$ for every polynomial `p` of degree strictly less than `d`. -/
theorem partialFracMatrix_inv_mulVec_polyCoeffVec {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    (partialFracMatrix lam m hd)⁻¹ *ᵥ polyCoeffVec d p =
      (toeplitzTransitionMatrix lam m hd)⁻¹ *ᵥ confluentEval lam m hd p := by
  rw [partialFracMatrix_inv_eq lam m hd hlam, ← Matrix.mulVec_mulVec,
    confluentVandermonde_mulVec_polyCoeffVec lam m hd hp]

/-- The partial fraction coefficient vector $T_\Lambda^{-1} \mathrm{eval}_\Lambda(p)$ associated
with a polynomial `p : F[X]`. -/
noncomputable def partialFracCoeffVec {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p : F[X]) : Fin d → F :=
  (toeplitzTransitionMatrix lam m hd)⁻¹ *ᵥ confluentEval lam m hd p

theorem partialFracCoeffVec_def {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (p : F[X]) :
    partialFracCoeffVec lam m hd p =
      (toeplitzTransitionMatrix lam m hd)⁻¹ *ᵥ confluentEval lam m hd p :=
  rfl

/-- Applying $T_\Lambda$ to `partialFracCoeffVec lam m hd p` recovers `confluentEval lam m hd p`. -/
theorem toeplitzTransitionMatrix_mulVec_partialFracCoeffVec {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    (p : F[X]) :
    toeplitzTransitionMatrix lam m hd *ᵥ partialFracCoeffVec lam m hd p =
      confluentEval lam m hd p := by
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_toeplitzTransitionMatrix lam m hd hlam)
  rw [partialFracCoeffVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]

/-- Applying $\hat{H}_\Lambda$ to `partialFracCoeffVec lam m hd p` recovers `polyCoeffVec d p`
for every polynomial `p` of degree strictly less than `d`. -/
theorem partialFracMatrix_mulVec_partialFracCoeffVec {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    partialFracMatrix lam m hd *ᵥ partialFracCoeffVec lam m hd p = polyCoeffVec d p := by
  have hH := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_partialFracMatrix lam m hd hlam)
  rw [partialFracCoeffVec_def, ← partialFracMatrix_inv_mulVec_polyCoeffVec lam m hd hlam hp,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH, Matrix.one_mulVec]

/-- Every polynomial `p` of degree strictly less than `d` expands as the linear combination of
`partialFracBasisPoly` with coefficients `partialFracCoeffVec lam m hd p`. -/
theorem eq_sum_partialFracBasisPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    p = ∑ j : Fin q, ∑ r : Fin (m j),
      Polynomial.C (partialFracCoeffVec lam m hd p (confluentIndexEquiv m hd ⟨j, r⟩)) *
        partialFracBasisPoly lam m j r := by
  have hdeg := degree_sum_partialFracBasisPoly_lt lam m hd
    (fun j r ↦ partialFracCoeffVec lam m hd p (confluentIndexEquiv m hd ⟨j, r⟩))
  conv_lhs => rw [← polyOfCoeffVec_polyCoeffVec hp]
  conv_rhs => rw [← polyOfCoeffVec_polyCoeffVec hdeg]
  congr 1
  rw [← partialFracMatrix_mulVec_eq_polyCoeffVec,
    partialFracMatrix_mulVec_partialFracCoeffVec lam m hd hlam hp]

/-- Existence and uniqueness of the expansion of any polynomial `p` of degree strictly less than
`d` in the partial fraction basis $\{\hat{h}_{j, r}\}$. -/
theorem existsUnique_sum_partialFracBasisPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    ∃! x : Fin d → F,
      p = ∑ j : Fin q, ∑ r : Fin (m j),
        Polynomial.C (x (confluentIndexEquiv m hd ⟨j, r⟩)) * partialFracBasisPoly lam m j r := by
  have hH := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_partialFracMatrix lam m hd hlam)
  refine ⟨partialFracCoeffVec lam m hd p, eq_sum_partialFracBasisPoly lam m hd hlam hp, ?_⟩
  intro x hx
  have hmul : partialFracMatrix lam m hd *ᵥ x = polyCoeffVec d p := by
    rw [partialFracMatrix_mulVec_eq_polyCoeffVec, ← hx]
  calc
    x = (partialFracMatrix lam m hd)⁻¹ *ᵥ (partialFracMatrix lam m hd *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, Matrix.one_mulVec]
    _ = (partialFracMatrix lam m hd)⁻¹ *ᵥ polyCoeffVec d p := by rw [hmul]
    _ = partialFracCoeffVec lam m hd p := by
      rw [partialFracMatrix_inv_mulVec_polyCoeffVec lam m hd hlam hp, partialFracCoeffVec_def]

private theorem ratFunc_X_sub_C_ne_zero {F : Type*} [Field F] (c : F) :
    RatFunc.X - RatFunc.C c ≠ 0 := by
  have hmap : algebraMap F[X] (RatFunc F) (Polynomial.X - Polynomial.C c) =
      RatFunc.X - RatFunc.C c := by rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [← hmap]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)

/-- Grouped-denominator rational-function partial fraction decomposition in `RatFunc F`: for
distinct nodes `lam` and any polynomial `p` of degree strictly less than `d`,
$p(X) / \prod_{i=1}^q (X - \lambda_i)^{m_i} = \sum_{j=1}^q (\sum_{r=0}^{m_j - 1} x_{j, r}
(X - \lambda_j)^r) / (X - \lambda_j)^{m_j}$ with $x = T_\Lambda^{-1} \mathrm{eval}_\Lambda(p)$. -/
theorem ratFunc_partialFraction_grouped {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    let x := partialFracCoeffVec lam m hd p
    algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) (nodalPoly lam m) =
      ∑ j : Fin q,
        algebraMap F[X] (RatFunc F)
          (∑ r : Fin (m j),
            Polynomial.C (x (confluentIndexEquiv m hd ⟨j, r⟩)) *
              (Polynomial.X - Polynomial.C (lam j)) ^ r.val) /
          (RatFunc.X - RatFunc.C (lam j)) ^ (m j) := by
  dsimp only
  let x := partialFracCoeffVec lam m hd p
  have hN : algebraMap F[X] (RatFunc F) (nodalPoly lam m) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (monic_nodalPoly lam m).ne_zero
  conv_lhs => rw [eq_sum_partialFracBasisPoly lam m hd hlam hp]
  rw [map_sum]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [← div_eq_mul_inv]
  have hpow : (RatFunc.X - RatFunc.C (lam j)) ^ (m j) ≠ 0 :=
    pow_ne_zero (m j) (ratFunc_X_sub_C_ne_zero (lam j))
  have hmap_pow : algebraMap F[X] (RatFunc F) ((Polynomial.X - Polynomial.C (lam j)) ^ (m j)) =
      (RatFunc.X - RatFunc.C (lam j)) ^ (m j) := by
    rw [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [div_eq_div_iff hN hpow, ← hmap_pow, ← map_mul, ← map_mul]
  congr 1
  have hfac : partialFracBasisPoly lam m j r * (Polynomial.X - Polynomial.C (lam j)) ^ (m j) =
      (Polynomial.X - Polynomial.C (lam j)) ^ r.val * nodalPoly lam m := by
    rw [partialFracBasisPoly_def, nodalPoly_def,
      ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ (Polynomial.X - Polynomial.C (lam k)) ^ (m k)) (Finset.mem_univ j)]
    ring
  rw [mul_assoc, hfac, ← mul_assoc]

/-- Principal-part pole expansion in `RatFunc F`: for distinct nodes `lam` and any polynomial `p`
of degree strictly less than `d`,
$p(X) / \prod_{i=1}^q (X - \lambda_i)^{m_i} = \sum_{j=1}^q \sum_{r=0}^{m_j - 1}
x_{j, r} / (X - \lambda_j)^{m_j - r}$ with $x = T_\Lambda^{-1} \mathrm{eval}_\Lambda(p)$. -/
theorem ratFunc_partialFraction_poles {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    let x := partialFracCoeffVec lam m hd p
    algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) (nodalPoly lam m) =
      ∑ j : Fin q, ∑ r : Fin (m j),
        RatFunc.C (x (confluentIndexEquiv m hd ⟨j, r⟩)) /
          (RatFunc.X - RatFunc.C (lam j)) ^ (m j - r.val) := by
  dsimp only
  let x := partialFracCoeffVec lam m hd p
  have hN : algebraMap F[X] (RatFunc F) (nodalPoly lam m) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (monic_nodalPoly lam m).ne_zero
  conv_lhs => rw [eq_sum_partialFracBasisPoly lam m hd hlam hp]
  rw [map_sum]; simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [← div_eq_mul_inv]
  have hpow : (RatFunc.X - RatFunc.C (lam j)) ^ (m j - r.val) ≠ 0 :=
    pow_ne_zero (m j - r.val) (ratFunc_X_sub_C_ne_zero (lam j))
  have hmap_pow :
      algebraMap F[X] (RatFunc F) ((Polynomial.X - Polynomial.C (lam j)) ^ (m j - r.val)) =
        (RatFunc.X - RatFunc.C (lam j)) ^ (m j - r.val) := by
    rw [map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [map_mul, RatFunc.algebraMap_C, div_eq_div_iff hN hpow, mul_assoc,
    mul_comm (algebraMap F[X] (RatFunc F) (partialFracBasisPoly lam m j r)), ← hmap_pow,
    ← map_mul, mul_X_sub_C_pow_partialFracBasisPoly]

/-! ### Worked partial fraction examples for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ -/

/-- Explicit factored expressions for the five partial fraction basis polynomials associated with
$\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ over any commutative ring. -/
theorem partialFracBasisPoly_example {R : Type*} [CommRing R] :
    partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 0 ⟨0, by decide⟩ =
        (Polynomial.X - Polynomial.C 3) ^ 2 * (Polynomial.X - Polynomial.C 6) ^ 2 ∧
      partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 1 ⟨0, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 6) ^ 2 ∧
      partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 1 ⟨1, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
          (Polynomial.X - Polynomial.C 6) ^ 2 ∧
      partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 2 ⟨0, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ^ 2 ∧
      partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 2 ⟨1, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ^ 2 *
          (Polynomial.X - Polynomial.C 6) := by
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have hp0 : (1 : Fin 3) ≠ 2 := by decide
  have hp1 : (0 : Fin 3) ≠ 2 := by decide
  have hp2 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [partialFracBasisPoly_def, he0, Finset.prod_pair hp0]; simp
  · rw [partialFracBasisPoly_def, he1, Finset.prod_pair hp1]; simp
  · rw [partialFracBasisPoly_def, he1, Finset.prod_pair hp1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one]
    ring
  · rw [partialFracBasisPoly_def, he2, Finset.prod_pair hp2]; simp
  · rw [partialFracBasisPoly_def, he2, Finset.prod_pair hp2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_one]
    ring

private theorem polyOfCoeffVec_five {R : Type*} [CommRing R] (c₀ c₁ c₂ c₃ c₄ : R) :
    polyOfCoeffVec ![c₀, c₁, c₂, c₃, c₄] =
      Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
        Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₃ * Polynomial.X ^ 3 +
        Polynomial.C c₄ * Polynomial.X ^ 4 := by
  rw [polyOfCoeffVec_def, Fin.sum_univ_five]
  have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, h3, h4]
  ring

private theorem example_idx_0 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5)
    (r : Fin (![1, 2, 2] 0)) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨0, r⟩ = 0 := by
  have hr : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  apply Fin.ext; rw [val_confluentIndexEquiv, hr]; decide

private theorem example_idx_1 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5)
    (r : Fin (![1, 2, 2] 1)) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨1, r⟩ = if r.val = 0 then 1 else 2 := by
  fin_cases r <;> (apply Fin.ext; rw [val_confluentIndexEquiv]; decide)

private theorem example_idx_2 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5)
    (r : Fin (![1, 2, 2] 2)) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨2, r⟩ = if r.val = 0 then 3 else 4 := by
  fin_cases r <;> (apply Fin.ext; rw [val_confluentIndexEquiv]; decide)

private theorem example_idx_10 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨1, ⟨0, by decide⟩⟩ = 1 := by
  rw [example_idx_1]; rfl

private theorem example_idx_11 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨1, ⟨1, by decide⟩⟩ = 2 := by
  rw [example_idx_1]; rfl

private theorem example_idx_20 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨2, ⟨0, by decide⟩⟩ = 3 := by
  rw [example_idx_2]; rfl

private theorem example_idx_21 (hd : ∑ i : Fin 3, ![1, 2, 2] i = 5) :
    confluentIndexEquiv (d := 5) ![1, 2, 2] hd ⟨2, ⟨1, by decide⟩⟩ = 4 := by
  rw [example_idx_2]; rfl

/-- Explicit $5 \times 5$ partial fraction matrix $\hat{H}_\Lambda$ for
$\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ over any commutative ring. -/
theorem partialFracMatrix_example {R : Type*} [CommRing R] :
    partialFracMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) =
      Matrix.of (m := Fin 5) (n := Fin 5) fun i ↦
        match i with
        | 0 => ![(324 : R), -36, 108, -9, 54]
        | 1 => ![-324, 48, -180, 15, -99]
        | 2 => ![117, -13, 87, -7, 57]
        | 3 => ![-18, 1, -16, 1, -13]
        | 4 => ![1, 0, 1, 0, 1] := by
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := partialFracBasisPoly_example (R := R)
  have hp0 : partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 0 ⟨0, by decide⟩ =
      polyOfCoeffVec ![(324 : R), -324, 117, -18, 1] := by
    rw [hb0, polyOfCoeffVec_five]; simp only [map_one, map_neg, map_ofNat]; ring
  have hp1 : partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 1 ⟨0, by decide⟩ =
      polyOfCoeffVec ![(-36 : R), 48, -13, 1, 0] := by
    rw [hb1, polyOfCoeffVec_five]; simp only [map_zero, map_one, map_neg, map_ofNat]; ring
  have hp2 : partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 1 ⟨1, by decide⟩ =
      polyOfCoeffVec ![(108 : R), -180, 87, -16, 1] := by
    rw [hb2, polyOfCoeffVec_five]; simp only [map_one, map_neg, map_ofNat]; ring
  have hp3 : partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 2 ⟨0, by decide⟩ =
      polyOfCoeffVec ![(-9 : R), 15, -7, 1, 0] := by
    rw [hb3, polyOfCoeffVec_five]; simp only [map_zero, map_one, map_neg, map_ofNat]; ring
  have hp4 : partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 2 ⟨1, by decide⟩ =
      polyOfCoeffVec ![(54 : R), -99, 57, -13, 1] := by
    rw [hb4, polyOfCoeffVec_five]; simp only [map_one, map_neg, map_ofNat]; ring
  ext i j
  fin_cases j <;> dsimp only
  · change partialFracMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) i 0 = _
    rw [← example_idx_0 (by decide) ⟨0, by decide⟩, partialFracMatrix_apply_block, hp0]
    fin_cases i <;> simp [coeff_polyOfCoeffVec]
  · change partialFracMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) i 1 = _
    rw [← example_idx_10 (by decide), partialFracMatrix_apply_block, hp1]
    fin_cases i <;> simp [coeff_polyOfCoeffVec]
  · change partialFracMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) i 2 = _
    rw [← example_idx_11 (by decide), partialFracMatrix_apply_block, hp2]
    fin_cases i <;> simp [coeff_polyOfCoeffVec]
  · change partialFracMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) i 3 = _
    rw [← example_idx_20 (by decide), partialFracMatrix_apply_block, hp3]
    fin_cases i <;> simp [coeff_polyOfCoeffVec]
  · change partialFracMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) i 4 = _
    rw [← example_idx_21 (by decide), partialFracMatrix_apply_block, hp4]
    fin_cases i <;> simp [coeff_polyOfCoeffVec]

/-- Explicit Taylor expansion around `x = 3` for $\hat{h}_{2,0}(x) = (x - 1)(x - 6)^2$ from
`\label{ex:parbyt}`. -/
theorem partialFracBasisPoly_example_shift_three {R : Type*} [CommRing R] :
    partialFracBasisPoly ![(1 : R), 3, 6] ![1, 2, 2] 1 ⟨0, by decide⟩ =
      Polynomial.C 18 - Polynomial.C 3 * (Polynomial.X - Polynomial.C 3) -
        Polynomial.C 4 * (Polynomial.X - Polynomial.C 3) ^ 2 +
        (Polynomial.X - Polynomial.C 3) ^ 3 := by
  obtain ⟨_, hb1, _, _, _⟩ := partialFracBasisPoly_example (R := R)
  rw [hb1]
  simp only [map_one, map_ofNat]
  ring

/-- Explicit $5 \times 5$ Toeplitz transition matrix $T_\Lambda$ for
$\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ over any commutative ring. -/
theorem toeplitzTransitionMatrix_example {R : Type*} [CommRing R] :
    toeplitzTransitionMatrix ![(1 : R), 3, 6] ![1, 2, 2] (by decide) =
      Matrix.of (m := Fin 5) (n := Fin 5) fun i ↦
        match i with
        | 0 => ![(100 : R), 0, 0, 0, 0]
        | 1 => ![0, 18, 0, 0, 0]
        | 2 => ![0, -3, 18, 0, 0]
        | 3 => ![0, 0, 0, 45, 0]
        | 4 => ![0, 0, 0, 39, 45] := by
  rw [toeplitzTransitionMatrix_eq_mul, confluentVandermonde_example_basic,
    partialFracMatrix_example]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

private theorem two_three_five_ne_zero_of_injective_one_three_six {F : Type*} [Field F]
    (hlam : Function.Injective ![(1 : F), 3, 6]) :
    (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 ∧ (5 : F) ≠ 0 := by
  have h01 : (1 : F) ≠ 3 := by simpa using hlam.ne (by decide : (0 : Fin 3) ≠ 1)
  have h12 : (3 : F) ≠ 6 := by simpa using hlam.ne (by decide : (1 : Fin 3) ≠ 2)
  have h02 : (1 : F) ≠ 6 := by simpa using hlam.ne (by decide : (0 : Fin 3) ≠ 2)
  refine ⟨fun h2 ↦ h01 (by linear_combination -h2), fun h3 ↦ h12 (by linear_combination -h3),
    fun h5 ↦ h02 (by linear_combination -h5)⟩

/-- Explicit $5 \times 5$ inverse transition matrix $T_\Lambda^{-1}$ for
$\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ over any field where $1, 3, 6$ are distinct. -/
theorem toeplitzTransitionMatrix_inv_example {F : Type*} [Field F]
    (hlam : Function.Injective ![(1 : F), 3, 6]) :
    (toeplitzTransitionMatrix ![(1 : F), 3, 6] ![1, 2, 2] (by decide))⁻¹ =
      Matrix.of (m := Fin 5) (n := Fin 5) fun i ↦
        match i with
        | 0 => ![(1 / 100 : F), 0, 0, 0, 0]
        | 1 => ![0, 1 / 18, 0, 0, 0]
        | 2 => ![0, 1 / 108, 1 / 18, 0, 0]
        | 3 => ![0, 0, 0, 1 / 45, 0]
        | 4 => ![0, 0, 0, -13 / 675, 1 / 45] := by
  let T := toeplitzTransitionMatrix (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)
  let M : Matrix (Fin 5) (Fin 5) F :=
    Matrix.of (m := Fin 5) (n := Fin 5) fun i ↦
      match i with
      | 0 => ![(1 / 100 : F), 0, 0, 0, 0]
      | 1 => ![0, 1 / 18, 0, 0, 0]
      | 2 => ![0, 1 / 108, 1 / 18, 0, 0]
      | 3 => ![0, 0, 0, 1 / 45, 0]
      | 4 => ![0, 0, 0, -13 / 675, 1 / 45]
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_toeplitzTransitionMatrix (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) hlam)
  obtain ⟨h2, h3, h5⟩ := two_three_five_ne_zero_of_injective_one_three_six hlam
  have h100 : (100 : F) ≠ 0 := by
    have h := mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 2 h5); norm_num at h; exact h
  have h18 : (18 : F) ≠ 0 := by
    have h := mul_ne_zero h2 (pow_ne_zero 2 h3); norm_num at h; exact h
  have h108 : (108 : F) ≠ 0 := by
    have h := mul_ne_zero (pow_ne_zero 2 h2) (pow_ne_zero 3 h3); norm_num at h; exact h
  have h45 : (45 : F) ≠ 0 := by
    have h := mul_ne_zero (pow_ne_zero 2 h3) h5; norm_num at h; exact h
  have h675 : (675 : F) ≠ 0 := by
    have h := mul_ne_zero (pow_ne_zero 3 h3) (pow_ne_zero 2 h5); norm_num at h; exact h
  have hc0 : ∀ a b c d e : F, ![a, b, c, d, e] 0 = a := fun _ _ _ _ _ ↦ rfl
  have hc1 : ∀ a b c d e : F, ![a, b, c, d, e] 1 = b := fun _ _ _ _ _ ↦ rfl
  have hc2 : ∀ a b c d e : F, ![a, b, c, d, e] 2 = c := fun _ _ _ _ _ ↦ rfl
  have hc3 : ∀ a b c d e : F, ![a, b, c, d, e] 3 = d := fun _ _ _ _ _ ↦ rfl
  have hc4 : ∀ a b c d e : F, ![a, b, c, d, e] 4 = e := fun _ _ _ _ _ ↦ rfl
  have hmul : M * T = 1 := by
    dsimp only [M, T]
    rw [toeplitzTransitionMatrix_example]
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, Matrix.one_apply,
        Fin.reduceFinMk, Fin.isValue, hc0, hc1, hc2, hc3, hc4] <;>
      (field_simp [h100, h18, h108, h45, h675]; norm_num)
  calc
    T⁻¹ = (M * T) * T⁻¹ := by rw [hmul, Matrix.one_mul]
    _ = M := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]

private theorem sum_fin_one_block {R : Type*} [AddCommMonoid R]
    (f : Fin (![1, 2, 2] 0) → R) :
    ∑ s, f s = f ⟨0, by decide⟩ :=
  Fin.sum_univ_one fun s : Fin 1 ↦ f s

private theorem sum_fin_two_block1 {R : Type*} [AddCommMonoid R]
    (f : Fin (![1, 2, 2] 1) → R) :
    ∑ s, f s = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two fun s : Fin 2 ↦ f s

private theorem sum_fin_two_block2 {R : Type*} [AddCommMonoid R]
    (f : Fin (![1, 2, 2] 2) → R) :
    ∑ s, f s = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two fun s : Fin 2 ↦ f s

/-- Explicit $5$-term partial fraction identity for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$
with coefficients $x = T_\Lambda^{-1} \mathrm{eval}_\Lambda(p) = (a, b, c, d, e)^\top$. -/
theorem ratFunc_partialFraction_example_136 {F : Type*} [Field F]
    (hlam : Function.Injective ![(1 : F), 3, 6]) {p : F[X]} (hp : p.degree < (5 : ℕ)) :
    let x := partialFracCoeffVec (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) p
    algebraMap F[X] (RatFunc F) p /
        ((RatFunc.X - 1) * (RatFunc.X - 3) ^ 2 * (RatFunc.X - 6) ^ 2) =
      RatFunc.C (x 0) / (RatFunc.X - 1) +
        (RatFunc.C (x 1) + RatFunc.C (x 2) * (RatFunc.X - 3)) / (RatFunc.X - 3) ^ 2 +
        (RatFunc.C (x 3) + RatFunc.C (x 4) * (RatFunc.X - 6)) / (RatFunc.X - 6) ^ 2 := by
  dsimp only
  have hgrp := ratFunc_partialFraction_grouped (d := 5) ![(1 : F), 3, 6] ![1, 2, 2]
    (by decide) hlam hp
  have hnod : algebraMap F[X] (RatFunc F) (nodalPoly ![(1 : F), 3, 6] ![1, 2, 2]) =
      (RatFunc.X - 1) * (RatFunc.X - 3) ^ 2 * (RatFunc.X - 6) ^ 2 := by
    rw [nodalPoly_def, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, pow_one, map_mul, map_pow, map_sub,
      RatFunc.algebraMap_X, map_one, map_ofNat]
  rw [hnod] at hgrp
  rw [hgrp, Fin.sum_univ_three, sum_fin_one_block, sum_fin_two_block1, sum_fin_two_block2]
  simp only [example_idx_0, example_idx_1, example_idx_2, ↓reduceIte, one_ne_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pow_zero, pow_one, mul_one, RatFunc.algebraMap_C,
    map_add, map_mul, map_sub, map_one, map_ofNat, RatFunc.algebraMap_X]

/-! ### Hermite interpolation polynomials, Lagrange bridge, and worked example -/

/-- The $d \times d$ Hermite interpolation matrix $H_\Lambda = V_\Lambda^{-1}$. -/
noncomputable def hermiteMatrix {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  (confluentVandermonde lam m hd)⁻¹

/-- Definitional unfolding of `hermiteMatrix`. -/
theorem hermiteMatrix_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    hermiteMatrix lam m hd = (confluentVandermonde lam m hd)⁻¹ :=
  rfl

/-- The Hermite interpolation basis polynomial $h_{j, r}(X)$ reconstructed from column
`confluentIndexEquiv m hd ⟨j, r⟩` of `hermiteMatrix lam m hd`. -/
noncomputable def hermiteBasisPoly {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (j : Fin q) (r : Fin (m j)) : R[X] :=
  polyOfCoeffVec (fun i ↦ hermiteMatrix lam m hd i (confluentIndexEquiv m hd ⟨j, r⟩))

/-- Definitional unfolding of `hermiteBasisPoly`. -/
theorem hermiteBasisPoly_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (j : Fin q) (r : Fin (m j)) :
    hermiteBasisPoly lam m hd j r =
      polyOfCoeffVec (fun i ↦ hermiteMatrix lam m hd i (confluentIndexEquiv m hd ⟨j, r⟩)) :=
  rfl

/-- Every Hermite basis polynomial `hermiteBasisPoly lam m hd j r` has degree strictly less than
`d`. -/
theorem degree_hermiteBasisPoly_lt {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (j : Fin q) (r : Fin (m j)) :
    (hermiteBasisPoly lam m hd j r).degree < d :=
  degree_polyOfCoeffVec_lt _

@[simp]
theorem polyCoeffVec_hermiteBasisPoly {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (j : Fin q) (r : Fin (m j)) :
    polyCoeffVec d (hermiteBasisPoly lam m hd j r) =
      fun i ↦ hermiteMatrix lam m hd i (confluentIndexEquiv m hd ⟨j, r⟩) :=
  polyCoeffVec_polyOfCoeffVec _

/-- Over a commutative ring where `confluentVandermonde lam m hd` is invertible, the confluent
evaluation vector of `hermiteBasisPoly lam m hd j r` is the standard basis vector at index
`confluentIndexEquiv m hd ⟨j, r⟩`. -/
theorem confluentEval_hermiteBasisPoly_of_isUnit {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd)) (j : Fin q) (r : Fin (m j)) :
    confluentEval lam m hd (hermiteBasisPoly lam m hd j r) =
      Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hV
  rw [← confluentVandermonde_mulVec_polyCoeffVec lam m hd (degree_hermiteBasisPoly_lt lam m hd j r),
    polyCoeffVec_hermiteBasisPoly]
  ext s
  change (confluentVandermonde lam m hd * hermiteMatrix lam m hd) s
      (confluentIndexEquiv m hd ⟨j, r⟩) =
    (Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1 : Fin d → R) s
  rw [hermiteMatrix_def, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply, Pi.single_apply]

/-- Over a field with distinct nodes, the confluent evaluation vector of
`hermiteBasisPoly lam m hd j r` is the standard basis vector at `confluentIndexEquiv m hd ⟨j, r⟩`.
-/
theorem confluentEval_hermiteBasisPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    (j : Fin q) (r : Fin (m j)) :
    confluentEval lam m hd (hermiteBasisPoly lam m hd j r) =
      Pi.single (confluentIndexEquiv m hd ⟨j, r⟩) 1 :=
  confluentEval_hermiteBasisPoly_of_isUnit lam m hd
    (isUnit_confluentVandermonde_of_toeplitz lam m hd hlam) j r

/-- Over a commutative ring where `confluentVandermonde lam m hd` is invertible, evaluating the
$s$-th Hasse derivative of `hermiteBasisPoly lam m hd j r` at $\lambda_i$ yields `1` when
$i = j \wedge s = r$ and `0` otherwise. -/
theorem eval_hasseDeriv_hermiteBasisPoly_of_isUnit {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd))
    (j : Fin q) (r : Fin (m j)) (i : Fin q) (s : Fin (m i)) :
    (Polynomial.hasseDeriv s.val (hermiteBasisPoly lam m hd j r)).eval (lam i) =
      if i = j ∧ s.val = r.val then 1 else 0 := by
  rw [← confluentEval_apply_block lam m hd _ i s,
    confluentEval_hermiteBasisPoly_of_isUnit lam m hd hV j r, Pi.single_apply]
  simp only [(confluentIndexEquiv m hd).injective.eq_iff]
  by_cases hij : i = j
  · subst hij; simp [Fin.ext_iff]
  · simp [hij]

/-- Over a field with distinct nodes, evaluating the $s$-th Hasse derivative of
`hermiteBasisPoly lam m hd j r` at $\lambda_i$ yields `1` when $i = j \wedge s = r$ and `0`
otherwise. -/
theorem eval_hasseDeriv_hermiteBasisPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    (j : Fin q) (r : Fin (m j)) (i : Fin q) (s : Fin (m i)) :
    (Polynomial.hasseDeriv s.val (hermiteBasisPoly lam m hd j r)).eval (lam i) =
      if i = j ∧ s.val = r.val then 1 else 0 :=
  eval_hasseDeriv_hermiteBasisPoly_of_isUnit lam m hd
    (isUnit_confluentVandermonde_of_toeplitz lam m hd hlam) j r i s

/-- Over a commutative ring where `confluentVandermonde lam m hd` is invertible, multiplying
`hermiteMatrix lam m hd` by `confluentEval lam m hd p` recovers `polyCoeffVec d p` for every
polynomial `p` of degree strictly less than `d`. -/
theorem hermiteMatrix_mulVec_confluentEval_of_isUnit {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd)) {p : R[X]} (hp : p.degree < d) :
    hermiteMatrix lam m hd *ᵥ confluentEval lam m hd p = polyCoeffVec d p := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hV
  rw [← confluentVandermonde_mulVec_polyCoeffVec lam m hd hp, Matrix.mulVec_mulVec,
    hermiteMatrix_def, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Over a field with distinct nodes, multiplying `hermiteMatrix lam m hd` by
`confluentEval lam m hd p` recovers `polyCoeffVec d p` for every polynomial `p` of degree strictly
less than `d`. -/
theorem hermiteMatrix_mulVec_confluentEval {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    hermiteMatrix lam m hd *ᵥ confluentEval lam m hd p = polyCoeffVec d p :=
  hermiteMatrix_mulVec_confluentEval_of_isUnit lam m hd
    (isUnit_confluentVandermonde_of_toeplitz lam m hd hlam) hp

/-- Over a commutative ring where `confluentVandermonde lam m hd` is invertible, every polynomial
`p` of degree strictly less than `d` expands in the Hermite basis with Hasse derivative evaluation
coefficients $(\mathcal{D}^{(r)} p)(\lambda_j)$. -/
theorem eq_sum_hermiteBasisPoly_of_isUnit {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd)) {p : R[X]} (hp : p.degree < d) :
    p = ∑ j : Fin q, ∑ r : Fin (m j),
      Polynomial.C ((Polynomial.hasseDeriv r.val p).eval (lam j)) *
        hermiteBasisPoly lam m hd j r := by
  have hdeg : (∑ j : Fin q, ∑ r : Fin (m j),
      Polynomial.C ((Polynomial.hasseDeriv r.val p).eval (lam j)) *
        hermiteBasisPoly lam m hd j r).degree < d := by
    rw [← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun r _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _
      (Polynomial.mem_degreeLT.mpr (degree_hermiteBasisPoly_lt lam m hd j r))
  conv_lhs => rw [← polyOfCoeffVec_polyCoeffVec hp]
  conv_rhs => rw [← polyOfCoeffVec_polyCoeffVec hdeg]
  congr 1
  rw [← hermiteMatrix_mulVec_confluentEval_of_isUnit lam m hd hV hp]
  ext i
  rw [Matrix.mulVec, dotProduct, polyCoeffVec_apply, finsetSum_coeff,
    ← (confluentIndexEquiv m hd).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcoeff : (hermiteBasisPoly lam m hd j r).coeff i.val =
      hermiteMatrix lam m hd i (confluentIndexEquiv m hd ⟨j, r⟩) := by
    rw [← polyCoeffVec_apply d, polyCoeffVec_hermiteBasisPoly]
  rw [confluentEval_apply_block, Polynomial.coeff_C_mul, hcoeff, mul_comm]

/-- Over a field with distinct nodes, every polynomial `p` of degree strictly less than `d`
expands in the Hermite basis as
$\sum_{j=1}^q \sum_{r=0}^{m_j - 1} (\mathcal{D}^{(r)} p)(\lambda_j) h_{j, r}(X)$. -/
theorem eq_sum_hermiteBasisPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    p = ∑ j : Fin q, ∑ r : Fin (m j),
      Polynomial.C ((Polynomial.hasseDeriv r.val p).eval (lam j)) *
        hermiteBasisPoly lam m hd j r :=
  eq_sum_hermiteBasisPoly_of_isUnit lam m hd
    (isUnit_confluentVandermonde_of_toeplitz lam m hd hlam) hp

/-- Over a commutative ring where `confluentVandermonde lam m hd` is invertible, for any target
evaluation vector `y : Fin d → R` there exists a unique polynomial in `Polynomial.degreeLT R d`
whose confluent evaluation vector equals `y`. -/
theorem existsUnique_degreeLT_confluentEval_eq_of_isUnit {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (hV : IsUnit (confluentVandermonde lam m hd)) (y : Fin d → R) :
    ∃! p : Polynomial.degreeLT R d, confluentEval lam m hd p.1 = y := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hV
  have heval : ∀ p : Polynomial.degreeLT R d,
      confluentEval lam m hd p.1 = y ↔
        confluentVandermonde lam m hd *ᵥ Polynomial.degreeLTEquiv R d p = y := fun p ↦ by
    rw [degreeLTEquiv_apply_eq_polyCoeffVec,
      confluentVandermonde_mulVec_polyCoeffVec lam m hd (Polynomial.mem_degreeLT.mp p.2)]
  refine ⟨(Polynomial.degreeLTEquiv R d).symm (hermiteMatrix lam m hd *ᵥ y), ?_, ?_⟩
  · dsimp only
    rw [heval, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hermiteMatrix_def,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro p hp
    rw [heval] at hp
    apply (Polynomial.degreeLTEquiv R d).injective
    rw [LinearEquiv.apply_symm_apply, ← hp, Matrix.mulVec_mulVec, hermiteMatrix_def,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Existence and uniqueness of Hermite interpolation over a field: if `lam` is injective, then
for every target vector `y : Fin d → F` there is a unique polynomial in `Polynomial.degreeLT F d`
satisfying `confluentEval lam m hd p.1 = y`. -/
theorem existsUnique_degreeLT_confluentEval_eq {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    (y : Fin d → F) :
    ∃! p : Polynomial.degreeLT F d, confluentEval lam m hd p.1 = y :=
  existsUnique_degreeLT_confluentEval_eq_of_isUnit lam m hd
    (isUnit_confluentVandermonde_of_toeplitz lam m hd hlam) y

/-- Over a field with distinct nodes, the Hermite matrix factors as
$H_\Lambda = \hat{H}_\Lambda T_\Lambda^{-1}$. -/
theorem hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv
    {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam) :
    hermiteMatrix lam m hd =
      partialFracMatrix lam m hd * (toeplitzTransitionMatrix lam m hd)⁻¹ := by
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_toeplitzTransitionMatrix lam m hd hlam)
  have hV :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_confluentVandermonde_of_toeplitz lam m hd hlam)
  calc
    hermiteMatrix lam m hd =
        (confluentVandermonde lam m hd)⁻¹ *
          (confluentVandermonde lam m hd *
            (partialFracMatrix lam m hd * (toeplitzTransitionMatrix lam m hd)⁻¹)) := by
      rw [hermiteMatrix_def, ← Matrix.mul_assoc (confluentVandermonde lam m hd),
        ← toeplitzTransitionMatrix_eq_mul, Matrix.mul_nonsing_inv _ hT, Matrix.mul_one]
    _ = partialFracMatrix lam m hd * (toeplitzTransitionMatrix lam m hd)⁻¹ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul]

/-- Commutative relation triangle between coefficient vectors `[p(x)]`, confluent evaluations
`eval(p(x))`, and partial-fraction coefficient vectors `x = partialFracCoeffVec lam m hd p`:
for `p` of degree strictly less than `d`, $V_\Lambda [p(x)] = \mathrm{eval}_\Lambda(p(x))$,
$\hat{H}_\Lambda \mathbf{x} = [p(x)]$, $T_\Lambda \mathbf{x} = \mathrm{eval}_\Lambda(p(x))$,
together with $T_\Lambda = V_\Lambda \hat{H}_\Lambda$,
$\hat{H}_\Lambda^{-1} = T_\Lambda^{-1} V_\Lambda$, and
$V_\Lambda^{-1} = \hat{H}_\Lambda T_\Lambda^{-1}$. -/
theorem partialFrac_hermite_triangle {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    {p : F[X]} (hp : p.degree < d) :
    let x := partialFracCoeffVec lam m hd p
    confluentVandermonde lam m hd *ᵥ polyCoeffVec d p = confluentEval lam m hd p ∧
      partialFracMatrix lam m hd *ᵥ x = polyCoeffVec d p ∧
      toeplitzTransitionMatrix lam m hd *ᵥ x = confluentEval lam m hd p ∧
      toeplitzTransitionMatrix lam m hd =
        confluentVandermonde lam m hd * partialFracMatrix lam m hd ∧
      (partialFracMatrix lam m hd)⁻¹ =
        (toeplitzTransitionMatrix lam m hd)⁻¹ * confluentVandermonde lam m hd ∧
      hermiteMatrix lam m hd =
        partialFracMatrix lam m hd * (toeplitzTransitionMatrix lam m hd)⁻¹ :=
  ⟨confluentVandermonde_mulVec_polyCoeffVec lam m hd hp,
    partialFracMatrix_mulVec_partialFracCoeffVec lam m hd hlam hp,
    toeplitzTransitionMatrix_mulVec_partialFracCoeffVec lam m hd hlam p,
    toeplitzTransitionMatrix_eq_mul lam m hd,
    partialFracMatrix_inv_eq lam m hd hlam,
    hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv lam m hd hlam⟩

/-- Each Hermite basis polynomial expands in the partial fraction basis via the corresponding
column of $T_\Lambda^{-1}$. -/
theorem hermiteBasisPoly_eq_sum_partialFracBasisPoly {F : Type*} [Field F] {q d : ℕ}
    (lam : Fin q → F) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (hlam : Function.Injective lam)
    (j : Fin q) (r : Fin (m j)) :
    hermiteBasisPoly lam m hd j r =
      ∑ k : Fin q, ∑ s : Fin (m k),
        Polynomial.C ((toeplitzTransitionMatrix lam m hd)⁻¹
            (confluentIndexEquiv m hd ⟨k, s⟩) (confluentIndexEquiv m hd ⟨j, r⟩)) *
          partialFracBasisPoly lam m k s := by
  have hdeg := degree_sum_partialFracBasisPoly_lt lam m hd
    (fun k s ↦ (toeplitzTransitionMatrix lam m hd)⁻¹
      (confluentIndexEquiv m hd ⟨k, s⟩) (confluentIndexEquiv m hd ⟨j, r⟩))
  conv_lhs => rw [← polyOfCoeffVec_polyCoeffVec (degree_hermiteBasisPoly_lt lam m hd j r)]
  conv_rhs => rw [← polyOfCoeffVec_polyCoeffVec hdeg]
  congr 1
  rw [polyCoeffVec_hermiteBasisPoly,
    hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv lam m hd hlam]
  ext i
  rw [Matrix.mul_apply, polyCoeffVec_apply, finsetSum_coeff,
    ← (confluentIndexEquiv m hd).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [partialFracMatrix_apply_block, Polynomial.coeff_C_mul, mul_comm]

/-- Concrete witness over `ℚ` for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ showing that the nodes
are distinct, the factorization $H_\Lambda = \hat{H}_\Lambda T_\Lambda^{-1}$ holds, and the
expression $\hat{H}_\Lambda^{-1} T_\Lambda^{-1}$ does not equal $V_\Lambda^{-1}$. -/
theorem errata_sec6_hermite_inv_formula_counterexample :
    Function.Injective ![(1 : ℚ), 3, 6] ∧
      hermiteMatrix (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) =
        partialFracMatrix ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) *
          (toeplitzTransitionMatrix ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide))⁻¹ ∧
      (partialFracMatrix (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide))⁻¹ *
          (toeplitzTransitionMatrix ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide))⁻¹ ≠
        (confluentVandermonde ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide))⁻¹ := by
  have hinj : Function.Injective ![(1 : ℚ), 3, 6] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hcorr := hermiteMatrix_eq_partialFracMatrix_mul_toeplitzTransitionMatrix_inv (d := 5)
    ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) hinj
  refine ⟨hinj, hcorr, fun hbad ↦ ?_⟩
  let Hhat := partialFracMatrix (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide)
  let T := toeplitzTransitionMatrix (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide)
  have hT := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_toeplitzTransitionMatrix (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) hinj)
  have hH := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_partialFracMatrix (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) hinj)
  have heq1 : Hhat⁻¹ * T⁻¹ = Hhat * T⁻¹ := by
    dsimp only [Hhat, T]; rw [hbad, ← hermiteMatrix_def, hcorr]
  have heq2 : Hhat⁻¹ = Hhat := calc
    Hhat⁻¹ = (Hhat⁻¹ * T⁻¹) * T := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.mul_one]
    _ = (Hhat * T⁻¹) * T := by rw [heq1]
    _ = Hhat := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.mul_one]
  have hsq : Hhat * Hhat = 1 := by rw [← Matrix.mul_nonsing_inv Hhat hH, heq2]
  have hentry : (Hhat * Hhat) 4 0 = (1 : Matrix (Fin 5) (Fin 5) ℚ) 4 0 :=
    congrArg (fun M ↦ M 4 0) hsq
  dsimp only [Hhat] at hentry
  rw [partialFracMatrix_example] at hentry
  simp only [Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply, Matrix.one_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hentry
  norm_num at hentry

/-- When all multiplicities equal `1`, the Hermite interpolation basis polynomials coincide with
the classical Lagrange basis polynomials `Lagrange.basis Finset.univ lam j`. -/
theorem hermiteBasisPoly_ones_eq_lagrangeBasis {F : Type*} [Field F] {q : ℕ}
    (lam : Fin q → F) (hlam : Function.Injective lam)
    (hd : ∑ _ : Fin q, 1 = q := by simp) (j : Fin q) :
    hermiteBasisPoly lam (fun _ ↦ 1) hd j ⟨0, by decide⟩ =
      Lagrange.basis Finset.univ lam j := by
  have hj_mem : j ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ j
  have hq_pos : 0 < (Finset.univ : Finset (Fin q)).card := Finset.card_pos.mpr ⟨j, hj_mem⟩
  have hdeg_hermite :
      (hermiteBasisPoly lam (fun _ ↦ 1) hd j ⟨0, by decide⟩).degree <
        (Finset.univ : Finset (Fin q)).card := by
    rw [Finset.card_fin]
    exact degree_hermiteBasisPoly_lt lam (fun _ ↦ 1) hd j ⟨0, by decide⟩
  have hdeg_lagrange :
      (Lagrange.basis Finset.univ lam j).degree < (Finset.univ : Finset (Fin q)).card := by
    rw [Lagrange.degree_basis hlam.injOn hj_mem, Nat.cast_withBot, Nat.cast_withBot,
      WithBot.coe_lt_coe]
    exact Nat.sub_lt hq_pos Nat.zero_lt_one
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hlam.injOn
    hdeg_hermite hdeg_lagrange fun i hi ↦ ?_
  have heval_h :=
    eval_hasseDeriv_hermiteBasisPoly lam (fun _ ↦ 1) hd hlam j ⟨0, by decide⟩ i ⟨0, by decide⟩
  simp only [Polynomial.hasseDeriv_zero, LinearMap.id_apply, and_true] at heval_h
  rw [heval_h]
  split_ifs with hij
  · subst hij; exact (Lagrange.eval_basis_self hlam.injOn hj_mem).symm
  · exact (Lagrange.eval_basis_of_ne (Ne.symm hij) hi).symm

private theorem hermiteBasisPoly_example_col {F : Type*} [Field F]
    (hlam : Function.Injective ![(1 : F), 3, 6])
    (j : Fin 3) (r : Fin (![1, 2, 2] j)) :
    let Tinv := (toeplitzTransitionMatrix (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide))⁻¹
    let col := confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨j, r⟩
    hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) j r =
      Polynomial.C (Tinv 0 col) *
          ((Polynomial.X - Polynomial.C 3) ^ 2 * (Polynomial.X - Polynomial.C 6) ^ 2) +
        Polynomial.C (Tinv 1 col) *
          ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 6) ^ 2) +
        Polynomial.C (Tinv 2 col) *
          ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) *
            (Polynomial.X - Polynomial.C 6) ^ 2) +
        Polynomial.C (Tinv 3 col) *
          ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ^ 2) +
        Polynomial.C (Tinv 4 col) *
          ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ^ 2 *
            (Polynomial.X - Polynomial.C 6)) := by
  dsimp only
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := partialFracBasisPoly_example (R := F)
  rw [hermiteBasisPoly_eq_sum_partialFracBasisPoly _ _ _ hlam, Fin.sum_univ_three,
    sum_fin_one_block, sum_fin_two_block1, sum_fin_two_block2,
    hb0, hb1, hb2, hb3, hb4]
  simp only [example_idx_0, example_idx_1, example_idx_2, ↓reduceIte, one_ne_zero]
  ring

/-- Explicit Hermite interpolation basis polynomials $h_{1,0}, h_{2,0}, h_{2,1}, h_{3,0}, h_{3,1}$
for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ over any field where $1, 3, 6$ are distinct. -/
theorem hermiteBasisPoly_example {F : Type*} [Field F]
    (hlam : Function.Injective ![(1 : F), 3, 6]) :
    hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) 0 ⟨0, by decide⟩ =
        Polynomial.C (1 / 100 : F) * (Polynomial.X - Polynomial.C 3) ^ 2 *
          (Polynomial.X - Polynomial.C 6) ^ 2 ∧
      hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) 1 ⟨0, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) *
          (Polynomial.C (1 / 18 : F) +
            Polynomial.C (1 / 108 : F) * (Polynomial.X - Polynomial.C 3)) *
          (Polynomial.X - Polynomial.C 6) ^ 2 ∧
      hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) 1 ⟨1, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) *
          (Polynomial.C (1 / 18 : F) * (Polynomial.X - Polynomial.C 3)) *
          (Polynomial.X - Polynomial.C 6) ^ 2 ∧
      hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) 2 ⟨0, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ^ 2 *
          (Polynomial.C (1 / 45 : F) -
            Polynomial.C (13 / 675 : F) * (Polynomial.X - Polynomial.C 6)) ∧
      hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) 2 ⟨1, by decide⟩ =
        (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 3) ^ 2 *
          (Polynomial.C (1 / 45 : F) * (Polynomial.X - Polynomial.C 6)) := by
  have hTinv := toeplitzTransitionMatrix_inv_example hlam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hermiteBasisPoly_example_col hlam, example_idx_0, hTinv]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, map_zero, zero_mul, add_zero]
    ring
  · rw [hermiteBasisPoly_example_col hlam, example_idx_10, hTinv]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero,
      zero_mul, add_zero, zero_add]
    ring
  · rw [hermiteBasisPoly_example_col hlam, example_idx_11, hTinv]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val, map_zero, zero_mul, add_zero,
      zero_add]
    ring
  · rw [hermiteBasisPoly_example_col hlam, example_idx_20, hTinv]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val, neg_div, map_neg, map_zero,
      zero_mul, add_zero, zero_add]
    ring
  · rw [hermiteBasisPoly_example_col hlam, example_idx_21, hTinv]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val, map_zero, zero_mul, zero_add]
    ring

/-- Explicit Hermite interpolation reconstruction from prescribed derivative evaluations
$(c_1, c_2, c_3, c_4, c_5)$ at $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$. -/
theorem hermite_interpolation_example_136 {F : Type*} [Field F]
    (hlam : Function.Injective ![(1 : F), 3, 6]) (c₁ c₂ c₃ c₄ c₅ : F) :
    let h := hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)
    let p :=
      Polynomial.C c₁ * h 0 ⟨0, by decide⟩ +
        Polynomial.C c₂ * h 1 ⟨0, by decide⟩ +
        Polynomial.C c₃ * h 1 ⟨1, by decide⟩ +
        Polynomial.C c₄ * h 2 ⟨0, by decide⟩ +
        Polynomial.C c₅ * h 2 ⟨1, by decide⟩
    p.degree < (5 : ℕ) ∧
      confluentEval (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) p =
        ![c₁, c₂, c₃, c₄, c₅] := by
  dsimp only
  let h := hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)
  let p :=
    Polynomial.C c₁ * h 0 ⟨0, by decide⟩ +
      Polynomial.C c₂ * h 1 ⟨0, by decide⟩ +
      Polynomial.C c₃ * h 1 ⟨1, by decide⟩ +
      Polynomial.C c₄ * h 2 ⟨0, by decide⟩ +
      Polynomial.C c₅ * h 2 ⟨1, by decide⟩
  have hdeg : p.degree < (5 : ℕ) := by
    rw [← Polynomial.mem_degreeLT]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
    · rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _
        (Polynomial.mem_degreeLT.mpr (degree_hermiteBasisPoly_lt _ _ _ _ _))
  refine ⟨hdeg, ?_⟩
  have hev := fun j r ↦
    confluentEval_hermiteBasisPoly (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide) hlam j r
  simp only [← Polynomial.smul_eq_C_mul, confluentEval_add, confluentEval_smul, hev,
    example_idx_0, example_idx_1, example_idx_2]
  ext i
  fin_cases i <;> simp

/-- Concrete witness over `ℚ` for Example 6.1 confirming that
$\frac{1}{18}\hat{h}_{2,0} + \frac{1}{108}\hat{h}_{2,1} = h_{2,0}$, whereas omitting the hat on
$\hat{h}_{2,1}$ (writing $\frac{1}{18}\hat{h}_{2,0} + \frac{1}{108}h_{2,1}$) does not equal
$h_{2,0}$. -/
theorem errata_sec6_example_h20_counterexample :
    Polynomial.C (1 / 18 : ℚ) * partialFracBasisPoly ![(1 : ℚ), 3, 6] ![1, 2, 2] 1 ⟨0, by decide⟩ +
        Polynomial.C (1 / 108 : ℚ) *
          partialFracBasisPoly ![(1 : ℚ), 3, 6] ![1, 2, 2] 1 ⟨1, by decide⟩ =
      hermiteBasisPoly (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) 1 ⟨0, by decide⟩ ∧
      Polynomial.C (1 / 18 : ℚ) *
          partialFracBasisPoly ![(1 : ℚ), 3, 6] ![1, 2, 2] 1 ⟨0, by decide⟩ +
        Polynomial.C (1 / 108 : ℚ) *
          hermiteBasisPoly (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) 1 ⟨1, by decide⟩ ≠
      hermiteBasisPoly (d := 5) ![(1 : ℚ), 3, 6] ![1, 2, 2] (by decide) 1 ⟨0, by decide⟩ := by
  have hinj : Function.Injective ![(1 : ℚ), 3, 6] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  obtain ⟨_, hb1, hb2, _, _⟩ := partialFracBasisPoly_example (R := ℚ)
  obtain ⟨_, hh20, hh21, _, _⟩ := hermiteBasisPoly_example hinj
  refine ⟨?_, ?_⟩
  · rw [hb1, hb2, hh20]
    simp only [map_one, map_ofNat]
    ring
  · intro heq
    have heval := congrArg (fun p : ℚ[X] ↦ p.eval 4) heq
    rw [hb1, hh21, hh20] at heval
    norm_num at heval

end Papers.arxiv_2403_01474
