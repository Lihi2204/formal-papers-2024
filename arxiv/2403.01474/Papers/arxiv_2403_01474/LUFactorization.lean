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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2403_01474.ConfluentVandermonde
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LU Factorization and Determinant of Confluent Vandermonde Matrices

This module formalizes the LU factorization, determinant formula, invertibility criteria, explicit
numerical example, and Chinese Remainder Theorem equivalence for confluent Vandermonde matrices
from Chi-Kwong Li and Jephian C.-H. Lin, *"Confluent Vandermonde matrix and related topics"*
(`arXiv:2403.01474`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_01474.newtonPrefixPoly`: the monic Newton-type prefix polynomials
  $p_0(X), \ldots, p_{d-1}(X)$ associated with nodes $\lambda_1, \ldots, \lambda_q$ and
  multiplicities $m_1, \ldots, m_q$ summing to $d$, together with degree and leading-coefficient
  identities.
* `Papers.arxiv_2403_01474.luUpperInv`, `Papers.arxiv_2403_01474.luUpper`,
  `Papers.arxiv_2403_01474.luLower`: the upper-unitriangular coefficient matrix $U^{-1}$, its
  upper-unitriangular inverse $U$, and the lower-triangular confluent evaluation matrix $L$.
* `Papers.arxiv_2403_01474.confluentVandermonde_mul_luUpperInv`,
  `Papers.arxiv_2403_01474.confluentVandermonde_eq_luLower_mul_luUpper`: the matrix identity
  $V_\Lambda U^{-1} = L$ and resulting LU factorization $V_\Lambda = L U$.
* `Papers.arxiv_2403_01474.det_confluentVandermonde`,
  `Papers.arxiv_2403_01474.det_confluentVandermonde_ne_zero`,
  `Papers.arxiv_2403_01474.isUnit_confluentVandermonde_of_pairwise_isUnit_sub`,
  `Papers.arxiv_2403_01474.isUnit_confluentVandermonde`: the closed-form determinant
  $\det(V_\Lambda) = \prod_{i < j} (\lambda_j - \lambda_i)^{m_i m_j}$ and invertibility of
  $V_\Lambda$ when nodes are distinct.
* `Papers.arxiv_2403_01474.injective_example_nodes_iff`,
  `Papers.arxiv_2403_01474.newtonPrefixPoly_example_136`,
  `Papers.arxiv_2403_01474.confluentVandermonde_example_136`,
  `Papers.arxiv_2403_01474.luUpperInv_example_136`,
  `Papers.arxiv_2403_01474.luLower_example_136`,
  `Papers.arxiv_2403_01474.det_confluentVandermonde_example_136`: worked $5 \times 5$ computation
  for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ and characteristic characterization
  $\mathrm{char}(\mathbb{F}) \notin \{2, 3, 5\}$.
* `Papers.arxiv_2403_01474.pairwise_isCoprime_X_sub_C_pow`,
  `Papers.arxiv_2403_01474.nodalQuotientEquivPi`,
  `Papers.arxiv_2403_01474.confluentEvalDegreeLTEquiv`,
  `Papers.arxiv_2403_01474.isUnit_confluentVandermonde_iff_forall_existsUnique_smodEq`,
  `Papers.arxiv_2403_01474.existsUnique_degreeLT_modByMonic_X_sub_C_pow`: Chinese Remainder
  Theorem isomorphism modulo $\prod_{i=1}^q (X - \lambda_i)^{m_i}$ and equivalence between unique
  simultaneous congruence modulo $(X - \lambda_i)^{m_i}$ in degree $< d$ and invertibility of
  $V_\Lambda$.

## Source correspondence

* Section 4 (`arXiv:2403.01474`): `newtonPrefixPoly`, `luUpperInv`, `luUpper`,
  `luLower`, `confluentVandermonde_mul_luUpperInv`, `isLowerTriangular_luLower`,
  `luLower_apply_diag_block`, `confluentVandermonde_eq_luLower_mul_luUpper`.
* Section 4 (`arXiv:2403.01474`): `det_confluentVandermonde`,
  `det_confluentVandermonde_ne_zero`, `isUnit_confluentVandermonde_of_pairwise_isUnit_sub`,
  `isUnit_confluentVandermonde`.
* Section 4 (`arXiv:2403.01474`, Example 4.3): `injective_example_nodes_iff`,
  `newtonPrefixPoly_example_136`, `confluentVandermonde_example_136`, `luUpperInv_example_136`,
  `luLower_example_136`, `det_confluentVandermonde_example_136`,
  `det_confluentVandermonde_example_136_ne_zero`.
* Section 4 (`arXiv:2403.01474`, Remark 4.4): `pairwise_isCoprime_X_sub_C_pow`,
  `iInf_span_X_sub_C_pow`, `nodalQuotientEquivPi`, `confluentEvalDegreeLTEquiv`,
  `isUnit_confluentVandermonde_iff_forall_existsUnique_smodEq`,
  `existsUnique_degreeLT_modByMonic_X_sub_C_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_01474

open Polynomial Matrix

/-! ### Newton-type prefix polynomials -/

/-- The `s`-th Newton-type prefix polynomial $p_s(X)$ ($0 \le s < d$) associated with nodes
`lam : Fin q → R` and multiplicities `m : Fin q → ℕ` summing to `d`: writing `s` in block form
as `⟨k, c⟩` with $0 \le k < q$ and $0 \le c < m_k$,
$$p_s(X) = \left(\prod_{i < k} (X - \lambda_i)^{m_i}\right) (X - \lambda_k)^c.$$ -/
noncomputable def newtonPrefixPoly {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (s : Fin d) : R[X] :=
  let kc := (confluentIndexEquiv m hd).symm s
  (∏ i ∈ Finset.Iio kc.1, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) *
    (Polynomial.X - Polynomial.C (lam kc.1)) ^ kc.2.val

/-- Definitional unfolding of `newtonPrefixPoly`. -/
theorem newtonPrefixPoly_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (s : Fin d) :
    newtonPrefixPoly lam m hd s =
      let kc := (confluentIndexEquiv m hd).symm s
      (∏ i ∈ Finset.Iio kc.1, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) *
        (Polynomial.X - Polynomial.C (lam kc.1)) ^ kc.2.val :=
  rfl

/-- Block-index evaluation of `newtonPrefixPoly` at `confluentIndexEquiv m hd ⟨k, c⟩`. -/
@[simp, grind =]
theorem newtonPrefixPoly_apply_block {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (k : Fin q) (c : Fin (m k)) :
    newtonPrefixPoly lam m hd (confluentIndexEquiv m hd ⟨k, c⟩) =
      (∏ i ∈ Finset.Iio k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) *
        (Polynomial.X - Polynomial.C (lam k)) ^ c.val := by
  rw [newtonPrefixPoly_def]
  dsimp only
  rw [Equiv.symm_apply_apply]

/-- Every prefix polynomial `newtonPrefixPoly lam m hd s` is monic. -/
theorem monic_newtonPrefixPoly {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (s : Fin d) :
    (newtonPrefixPoly lam m hd s).Monic := by
  obtain ⟨⟨k, c⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  rw [newtonPrefixPoly_apply_block]
  exact (Polynomial.monic_prod_of_monic _ _
    fun i _ ↦ (Polynomial.monic_X_sub_C (lam i)).pow (m i)).mul
    ((Polynomial.monic_X_sub_C (lam k)).pow c.val)

/-- Over a nontrivial commutative ring, `newtonPrefixPoly lam m hd s` has `natDegree` equal to
`s.val`. -/
@[simp]
theorem natDegree_newtonPrefixPoly {R : Type*} [CommRing R] [Nontrivial R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (s : Fin d) :
    (newtonPrefixPoly lam m hd s).natDegree = s.val := by
  obtain ⟨⟨k, c⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
  have hprod : (∏ i ∈ Finset.Iio k, (Polynomial.X - Polynomial.C (lam i)) ^ (m i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C (lam i)).pow (m i)
  have hpow : ((Polynomial.X - Polynomial.C (lam k)) ^ c.val).Monic :=
    (Polynomial.monic_X_sub_C (lam k)).pow c.val
  rw [newtonPrefixPoly_apply_block, hprod.natDegree_mul hpow,
    Polynomial.natDegree_prod_of_monic _ _
      (fun i _ ↦ (Polynomial.monic_X_sub_C (lam i)).pow (m i)),
    (Polynomial.monic_X_sub_C (lam k)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
    val_confluentIndexEquiv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Polynomial.monic_X_sub_C (lam i)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Every prefix polynomial `newtonPrefixPoly lam m hd s` has `degree` strictly less than `d`. -/
theorem degree_newtonPrefixPoly_lt {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (s : Fin d) :
    (newtonPrefixPoly lam m hd s).degree < d := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (newtonPrefixPoly lam m hd s) 0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe d
  · rw [Polynomial.degree_eq_natDegree
      (Polynomial.Monic.ne_zero (monic_newtonPrefixPoly lam m hd s)), natDegree_newtonPrefixPoly]
    exact Nat.cast_lt.mpr s.isLt

/-- The `s`-th coefficient of `newtonPrefixPoly lam m hd s` is `1`. -/
@[simp]
theorem coeff_newtonPrefixPoly_self {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (s : Fin d) :
    (newtonPrefixPoly lam m hd s).coeff s.val = 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · rw [← natDegree_newtonPrefixPoly lam m hd s]
    exact (monic_newtonPrefixPoly lam m hd s).leadingCoeff

/-- All coefficients of `newtonPrefixPoly lam m hd s` strictly above degree `s.val` vanish. -/
theorem coeff_newtonPrefixPoly_of_gt {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) {s : Fin d} {i : ℕ}
    (hi : s.val < i) :
    (newtonPrefixPoly lam m hd s).coeff i = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rwa [natDegree_newtonPrefixPoly]

/-! ### Triangular factors and LU factorization of the confluent Vandermonde matrix -/

/-- The upper-unitriangular matrix $U^{-1}$ whose $j$-th column is the coefficient vector
$[p_j(X)]$ of `newtonPrefixPoly lam m hd j`. -/
noncomputable def luUpperInv {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ polyCoeffVec d (newtonPrefixPoly lam m hd j) i

/-- Definitional unfolding of `luUpperInv`. -/
theorem luUpperInv_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    luUpperInv lam m hd =
      Matrix.of fun i j ↦ polyCoeffVec d (newtonPrefixPoly lam m hd j) i :=
  rfl

/-- Entry access for `luUpperInv`: the `(i, j)` entry is the `i`-th coefficient of the `j`-th
prefix polynomial. -/
@[simp, grind =]
theorem luUpperInv_apply {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (i j : Fin d) :
    luUpperInv lam m hd i j = (newtonPrefixPoly lam m hd j).coeff i.val :=
  rfl

/-- `luUpperInv` is upper unitriangular (upper triangular with `1`s along the main diagonal). -/
theorem isUpperUnitriangular_luUpperInv {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpperInv lam m hd).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [luUpperInv_apply]
    exact coeff_newtonPrefixPoly_of_gt lam m hd (Fin.lt_def.mp hji)
  · rw [luUpperInv_apply, coeff_newtonPrefixPoly_self]

/-- `luUpperInv` is upper triangular. -/
theorem isUpperTriangular_luUpperInv {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpperInv lam m hd).IsUpperTriangular :=
  (isUpperUnitriangular_luUpperInv lam m hd).isUpperTriangular

/-- The upper-unitriangular factor $U = (U^{-1})^{-1}$ in the LU factorization $V_\Lambda = L U$. -/
noncomputable def luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  (luUpperInv lam m hd)⁻¹

/-- Definitional unfolding of `luUpper`. -/
theorem luUpper_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    luUpper lam m hd = (luUpperInv lam m hd)⁻¹ :=
  rfl

/-- `luUpper` is upper unitriangular. -/
theorem isUpperUnitriangular_luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpper lam m hd).IsUpperUnitriangular :=
  (isUpperUnitriangular_luUpperInv lam m hd).inv

/-- `luUpper` is upper triangular. -/
theorem isUpperTriangular_luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpper lam m hd).IsUpperTriangular :=
  (isUpperUnitriangular_luUpper lam m hd).isUpperTriangular

/-- The determinant of `luUpperInv` is `1`. -/
@[simp]
theorem det_luUpperInv {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpperInv lam m hd).det = 1 :=
  (isUpperUnitriangular_luUpperInv lam m hd).det_eq_one

/-- The determinant of `luUpper` is `1`. -/
@[simp]
theorem det_luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpper lam m hd).det = 1 :=
  (isUpperUnitriangular_luUpper lam m hd).det_eq_one

/-- Right-inverse relation `luUpperInv * luUpper = 1`. -/
@[simp]
theorem luUpperInv_mul_luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    luUpperInv lam m hd * luUpper lam m hd = 1 :=
  Matrix.mul_nonsing_inv _ (isUpperUnitriangular_luUpperInv lam m hd).isUnit_det

/-- Left-inverse relation `luUpper * luUpperInv = 1`. -/
@[simp]
theorem luUpper_mul_luUpperInv {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    luUpper lam m hd * luUpperInv lam m hd = 1 :=
  Matrix.nonsing_inv_mul _ (isUpperUnitriangular_luUpperInv lam m hd).isUnit_det

/-- Inverting `luUpper` recovers `luUpperInv`. -/
@[simp]
theorem inv_luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luUpper lam m hd)⁻¹ = luUpperInv lam m hd :=
  Matrix.inv_eq_right_inv (luUpper_mul_luUpperInv lam m hd)

/-- The lower-triangular factor $L$ whose $j$-th column is the confluent evaluation vector
$\mathrm{eval}_\Lambda(p_j(X))$ of `newtonPrefixPoly lam m hd j`. -/
noncomputable def luLower {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j ↦ confluentEval lam m hd (newtonPrefixPoly lam m hd j) i

/-- Definitional unfolding of `luLower`. -/
theorem luLower_def {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    luLower lam m hd =
      Matrix.of fun i j ↦ confluentEval lam m hd (newtonPrefixPoly lam m hd j) i :=
  rfl

/-- Entry access for `luLower`: the `(i, j)` entry is the `i`-th component of
`confluentEval lam m hd (newtonPrefixPoly lam m hd j)`. -/
@[simp, grind =]
theorem luLower_apply {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (i j : Fin d) :
    luLower lam m hd i j = confluentEval lam m hd (newtonPrefixPoly lam m hd j) i :=
  rfl

/-- Columnwise evaluation identity $V_\Lambda U^{-1} = L$ multiplying the confluent Vandermonde
matrix on the right by the prefix-polynomial coefficient matrix `luUpperInv`. -/
theorem confluentVandermonde_mul_luUpperInv {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentVandermonde lam m hd * luUpperInv lam m hd = luLower lam m hd :=
  confluentVandermonde_mul_of_polyCoeffVec lam m hd (newtonPrefixPoly lam m hd)
    (degree_newtonPrefixPoly_lt lam m hd)

/-- `luLower` is lower triangular: every entry strictly above the main diagonal vanishes. -/
theorem isLowerTriangular_luLower {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (luLower lam m hd).IsLowerTriangular := by
  intro s₁ s₂ hs
  change s₁ < s₂ at hs
  obtain ⟨⟨k₁, r₁⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s₁
  obtain ⟨⟨k₂, r₂⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s₂
  rw [confluentIndexEquiv_lt_iff] at hs
  rw [luLower_apply, confluentEval_apply_block, newtonPrefixPoly_apply_block]
  rcases hs with hk | ⟨rfl, hr⟩
  · have hmem : k₁ ∈ Finset.Iio k₂ := Finset.mem_Iio.mpr hk
    rw [← Finset.mul_prod_erase (Finset.Iio k₂)
      (fun i ↦ (Polynomial.X - Polynomial.C (lam i)) ^ (m i)) hmem, mul_assoc]
    exact eval_hasseDeriv_X_sub_C_pow_mul_of_lt _ (lam k₁) r₁.isLt
  · rw [mul_comm]
    exact eval_hasseDeriv_X_sub_C_pow_mul_of_lt _ (lam k₁) hr

/-- On block row `⟨k, r⟩`, the diagonal entry of `luLower` equals
$\prod_{i < k} (\lambda_k - \lambda_i)^{m_i}$ (independent of the local derivative order
$0 \le r < m_k$). -/
theorem luLower_apply_diag_block {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) (k : Fin q) (r : Fin (m k)) :
    luLower lam m hd (confluentIndexEquiv m hd ⟨k, r⟩) (confluentIndexEquiv m hd ⟨k, r⟩) =
      ∏ i ∈ Finset.Iio k, (lam k - lam i) ^ (m i) := by
  rw [luLower_apply, confluentEval_apply_block, newtonPrefixPoly_apply_block, mul_comm,
    eval_hasseDeriv_X_sub_C_pow_mul_of_le _ (lam k) le_rfl, Nat.sub_self,
    Polynomial.hasseDeriv_zero, LinearMap.id_apply, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- LU factorization $V_\Lambda = L U$ of the confluent Vandermonde matrix into the
lower-triangular matrix `luLower` and the upper-unitriangular matrix `luUpper`. -/
theorem confluentVandermonde_eq_luLower_mul_luUpper {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    confluentVandermonde lam m hd = luLower lam m hd * luUpper lam m hd := by
  rw [← confluentVandermonde_mul_luUpperInv lam m hd, Matrix.mul_assoc,
    luUpperInv_mul_luUpper, Matrix.mul_one]

/-! ### Confluent Vandermonde determinant and invertibility -/

/-- Closed-form determinant of the confluent Vandermonde matrix over any commutative ring:
$$\det(V_\Lambda) = \prod_{i < j} (\lambda_j - \lambda_i)^{m_i m_j}.$$ -/
theorem det_confluentVandermonde {R : Type*} [CommRing R] {q d : ℕ}
    (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (confluentVandermonde lam m hd).det =
      ∏ i : Fin q, ∏ j ∈ Finset.Ioi i, (lam j - lam i) ^ (m i * m j) := by
  rw [confluentVandermonde_eq_luLower_mul_luUpper lam m hd, Matrix.det_mul, det_luUpper, mul_one,
    Matrix.det_of_isLowerTriangular (luLower lam m hd) (isLowerTriangular_luLower lam m hd),
    ← (confluentIndexEquiv m hd).prod_comp
      (fun s ↦ luLower lam m hd s s), Fintype.prod_sigma]
  simp_rw [luLower_apply_diag_block, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.prod_pow, ← pow_mul]
  have hIio : ∀ j : Fin q,
      ∏ i ∈ Finset.Iio j, (lam j - lam i) ^ (m i * m j) =
        ∏ i : Fin q, if i < j then (lam j - lam i) ^ (m i * m j) else 1 := by
    intro j
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext i
    simp
  have hIoi : ∀ i : Fin q,
      ∏ j ∈ Finset.Ioi i, (lam j - lam i) ^ (m i * m j) =
        ∏ j : Fin q, if i < j then (lam j - lam i) ^ (m i * m j) else 1 := by
    intro i
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  simp_rw [hIio, hIoi]
  exact Finset.prod_comm

/-- Over an integral domain, if the nodes `lam : Fin q → R` are pairwise distinct, then the
confluent Vandermonde determinant is nonzero. -/
theorem det_confluentVandermonde_ne_zero {R : Type*} [CommRing R] [IsDomain R] {q d : ℕ}
    {lam : Fin q → R} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    (confluentVandermonde lam m hd).det ≠ 0 := by
  rw [det_confluentVandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  exact pow_ne_zero _ (sub_ne_zero.mpr (hlam.ne (Finset.mem_Ioi.mp hj).ne'))

/-- Over any commutative ring, if `lam j - lam i` is a unit whenever `i < j`, then the confluent
Vandermonde matrix `confluentVandermonde lam m hd` is invertible. -/
theorem isUnit_confluentVandermonde_of_pairwise_isUnit_sub {R : Type*} [CommRing R] {q d : ℕ}
    {lam : Fin q → R} (hlam : ∀ i j : Fin q, i < j → IsUnit (lam j - lam i))
    (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    IsUnit (confluentVandermonde lam m hd) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_confluentVandermonde]
  exact IsUnit.prod_iff.mpr fun i _ ↦
    IsUnit.prod_iff.mpr fun j hj ↦ (hlam i j (Finset.mem_Ioi.mp hj)).pow _

/-- Over a field, if `lam : Fin q → F` is injective, then `confluentVandermonde lam m hd` is
invertible. -/
theorem isUnit_confluentVandermonde {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    IsUnit (confluentVandermonde lam m hd) :=
  isUnit_confluentVandermonde_of_pairwise_isUnit_sub
    (fun _ _ hij ↦ (sub_ne_zero.mpr (hlam.ne hij.ne')).isUnit) m hd

/-! ### Worked numerical example for $\Lambda = \{1^{(1)}, 3^{(2)}, 6^{(2)}\}$ -/

private theorem prime_cast_eq_zero_iff_ringChar_eq {F : Type*} [Field F] {p : ℕ} (hp : p.Prime) :
    (p : F) = 0 ↔ ringChar F = p :=
  ⟨CharP.ringChar_of_prime_eq_zero hp, fun h ↦ h ▸ ringChar.Nat.cast_ringChar⟩

/-- Over a field `F`, the three nodes `1, 3, 6` are pairwise distinct if and only if
`ringChar F ≠ 2`, `ringChar F ≠ 3`, and `ringChar F ≠ 5`. -/
theorem injective_example_nodes_iff {F : Type*} [Field F] :
    Function.Injective (![(1 : F), 3, 6] : Fin 3 → F) ↔
      ringChar F ≠ 2 ∧ ringChar F ≠ 3 ∧ ringChar F ≠ 5 := by
  have hprime5 : Nat.Prime 5 := by decide
  constructor
  · intro hinj
    refine ⟨fun h2 ↦ ?_, fun h3 ↦ ?_, fun h5 ↦ ?_⟩
    · have hc : ((2 : ℕ) : F) = 0 := (prime_cast_eq_zero_iff_ringChar_eq Nat.prime_two).mpr h2
      apply hinj.ne (by decide : (0 : Fin 3) ≠ 1)
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      norm_num at hc ⊢
      linear_combination -hc
    · have hc : ((3 : ℕ) : F) = 0 := (prime_cast_eq_zero_iff_ringChar_eq Nat.prime_three).mpr h3
      apply hinj.ne (by decide : (1 : Fin 3) ≠ 2)
      change (3 : F) = 6
      norm_num at hc ⊢
      linear_combination -hc
    · have hc : ((5 : ℕ) : F) = 0 := (prime_cast_eq_zero_iff_ringChar_eq hprime5).mpr h5
      apply hinj.ne (by decide : (0 : Fin 3) ≠ 2)
      change (1 : F) = 6
      norm_num at hc ⊢
      linear_combination -hc
  · rintro ⟨h2, h3, h5⟩ i j hij
    have hc2 : ((2 : ℕ) : F) ≠ 0 :=
      mt (prime_cast_eq_zero_iff_ringChar_eq Nat.prime_two).mp h2
    have hc3 : ((3 : ℕ) : F) ≠ 0 :=
      mt (prime_cast_eq_zero_iff_ringChar_eq Nat.prime_three).mp h3
    have hc5 : ((5 : ℕ) : F) ≠ 0 :=
      mt (prime_cast_eq_zero_iff_ringChar_eq hprime5).mp h5
    norm_num at hc2 hc3 hc5
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hij ⊢
    · exact (hc2 (by linear_combination -hij)).elim
    · exact (hc5 (by linear_combination -hij)).elim
    · exact (hc2 (by linear_combination hij)).elim
    · exact (hc3 (by linear_combination -hij)).elim
    · exact (hc5 (by linear_combination hij)).elim
    · exact (hc3 (by linear_combination hij)).elim

/-- Explicit Newton-type prefix polynomials $p_0, p_1, p_2, p_3, p_4$ for nodes `![1, 3, 6]` and
multiplicities `![1, 2, 2]`. -/
theorem newtonPrefixPoly_example_136 {R : Type*} [CommRing R] (s : Fin 5) :
    newtonPrefixPoly ![(1 : R), 3, 6] ![1, 2, 2] (by decide) s =
      match s with
      | 0 => 1
      | 1 => Polynomial.X - 1
      | 2 => (Polynomial.X - 1) * (Polynomial.X - 3)
      | 3 => (Polynomial.X - 1) * (Polynomial.X - 3) ^ 2
      | 4 => (Polynomial.X - 1) * (Polynomial.X - 3) ^ 2 * (Polynomial.X - 6) := by
  have e0 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨0, ⟨0, by decide⟩⟩ = 0 := by
    decide
  have e1 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨1, ⟨0, by decide⟩⟩ = 1 := by
    decide
  have e2 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨1, ⟨1, by decide⟩⟩ = 2 := by
    decide
  have e3 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨2, ⟨0, by decide⟩⟩ = 3 := by
    decide
  have e4 : confluentIndexEquiv (d := 5) ![1, 2, 2] (by decide) ⟨2, ⟨1, by decide⟩⟩ = 4 := by
    decide
  have hI0 : (Finset.Iio (0 : Fin 3)) = ∅ := by decide
  have hI1 : (Finset.Iio (1 : Fin 3)) = {0} := by decide
  have hI2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by decide
  fin_cases s
  · change newtonPrefixPoly ![(1 : R), 3, 6] ![1, 2, 2] _ 0 = 1
    rw [← e0, newtonPrefixPoly_apply_block, hI0]
    simp
  · change newtonPrefixPoly ![(1 : R), 3, 6] ![1, 2, 2] _ 1 = Polynomial.X - 1
    rw [← e1, newtonPrefixPoly_apply_block, hI1]
    simp
  · change newtonPrefixPoly ![(1 : R), 3, 6] ![1, 2, 2] _ 2 =
      (Polynomial.X - 1) * (Polynomial.X - 3)
    rw [← e2, newtonPrefixPoly_apply_block, hI1]
    simp [map_ofNat]
  · change newtonPrefixPoly ![(1 : R), 3, 6] ![1, 2, 2] _ 3 =
      (Polynomial.X - 1) * (Polynomial.X - 3) ^ 2
    rw [← e3, newtonPrefixPoly_apply_block, hI2, Finset.prod_pair (by decide)]
    simp [map_ofNat]
  · change newtonPrefixPoly ![(1 : R), 3, 6] ![1, 2, 2] _ 4 =
      (Polynomial.X - 1) * (Polynomial.X - 3) ^ 2 * (Polynomial.X - 6)
    rw [← e4, newtonPrefixPoly_apply_block, hI2, Finset.prod_pair (by decide)]
    simp [map_ofNat]

/-- Explicit $5 \times 5$ confluent Vandermonde matrix for nodes `![1, 3, 6]` and multiplicities
`![1, 2, 2]`. -/
theorem confluentVandermonde_example_136 {R : Type*} [CommRing R] :
    confluentVandermonde (d := 5) ![(1 : R), 3, 6] ![1, 2, 2] (by decide) =
      Matrix.of fun i : Fin 5 ↦
        match i with
        | 0 => ![(1 : R), 1, 1, 1, 1]
        | 1 => ![(1 : R), 3, 9, 27, 81]
        | 2 => ![(0 : R), 1, 6, 27, 108]
        | 3 => ![(1 : R), 6, 36, 216, 1296]
        | 4 => ![(0 : R), 1, 12, 108, 864] := by
  rw [confluentVandermonde_example_basic]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit $5 \times 5$ upper-unitriangular matrix `luUpperInv` for nodes `![1, 3, 6]` and
multiplicities `![1, 2, 2]`. -/
theorem luUpperInv_example_136 {R : Type*} [CommRing R] :
    luUpperInv (d := 5) ![(1 : R), 3, 6] ![1, 2, 2] (by decide) =
      Matrix.of fun i : Fin 5 ↦
        match i with
        | 0 => ![(1 : R), -1, 3, -9, 54]
        | 1 => ![(0 : R), 1, -4, 15, -99]
        | 2 => ![(0 : R), 0, 1, -7, 57]
        | 3 => ![(0 : R), 0, 0, 1, -13]
        | 4 => ![(0 : R), 0, 0, 0, 1] := by
  have hp2 : ((Polynomial.X : R[X]) - 1) * (Polynomial.X - 3) =
      Polynomial.C 3 + Polynomial.C (-4) * Polynomial.X + Polynomial.X ^ 2 := by
    simp [map_neg, map_ofNat]
    ring
  have hp3 : ((Polynomial.X : R[X]) - 1) * (Polynomial.X - 3) ^ 2 =
      Polynomial.C (-9) + Polynomial.C 15 * Polynomial.X +
        Polynomial.C (-7) * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    simp [map_neg, map_ofNat]
    ring
  have hp4 : ((Polynomial.X : R[X]) - 1) * (Polynomial.X - 3) ^ 2 * (Polynomial.X - 6) =
      Polynomial.C 54 + Polynomial.C (-99) * Polynomial.X +
        Polynomial.C 57 * Polynomial.X ^ 2 + Polynomial.C (-13) * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
    simp [map_neg, map_ofNat]
    ring
  ext i j
  rw [luUpperInv_apply, newtonPrefixPoly_example_136]
  fin_cases j
  · dsimp only
    fin_cases i <;> simp [Polynomial.coeff_one]
  · dsimp only
    fin_cases i <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  · dsimp only
    rw [hp2]
    fin_cases i <;> simp
  · dsimp only
    rw [hp3]
    fin_cases i <;> simp
  · dsimp only
    rw [hp4]
    fin_cases i <;> simp

/-- Explicit $5 \times 5$ lower-triangular matrix `luLower` for nodes `![1, 3, 6]` and
multiplicities `![1, 2, 2]`. -/
theorem luLower_example_136 {R : Type*} [CommRing R] :
    luLower (d := 5) ![(1 : R), 3, 6] ![1, 2, 2] (by decide) =
      Matrix.of fun i : Fin 5 ↦
        match i with
        | 0 => ![(1 : R), 0, 0, 0, 0]
        | 1 => ![(1 : R), 2, 0, 0, 0]
        | 2 => ![(0 : R), 1, 2, 0, 0]
        | 3 => ![(1 : R), 5, 15, 45, 0]
        | 4 => ![(0 : R), 1, 8, 39, 45] := by
  rw [← confluentVandermonde_mul_luUpperInv, confluentVandermonde_example_136,
    luUpperInv_example_136]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

/-- Determinant evaluation for the confluent Vandermonde matrix with nodes `![1, 3, 6]` and
multiplicities `![1, 2, 2]`:
$\det(V_\Lambda) = \det(L) = (3 - 1)^2 (6 - 1)^2 (6 - 3)^4$. -/
theorem det_confluentVandermonde_example_136 {F : Type*} [Field F] :
    (confluentVandermonde (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)).det =
      ((3 : F) - 1) ^ 2 * ((6 : F) - 1) ^ 2 * ((6 : F) - 3) ^ 4 := by
  have hI0 : (Finset.Ioi (0 : Fin 3)) = {1, 2} := by decide
  have hI1 : (Finset.Ioi (1 : Fin 3)) = {2} := by decide
  have hI2 : (Finset.Ioi (2 : Fin 3)) = ∅ := by decide
  rw [det_confluentVandermonde, Fin.prod_univ_three, hI0, hI1, hI2,
    Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Over any field `F` in which `1, 3, 6` are pairwise distinct, the determinant of
`confluentVandermonde (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)` (and of the corresponding
`luLower` factor) is nonzero. -/
theorem det_confluentVandermonde_example_136_ne_zero {F : Type*} [Field F]
    (h : Function.Injective (![(1 : F), 3, 6] : Fin 3 → F)) :
    (confluentVandermonde (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)).det ≠ 0 ∧
      (luLower (d := 5) ![(1 : F), 3, 6] ![1, 2, 2] (by decide)).det ≠ 0 := by
  have hdet := det_confluentVandermonde_ne_zero (d := 5) h ![1, 2, 2] (by decide)
  refine ⟨hdet, ?_⟩
  rwa [← confluentVandermonde_mul_luUpperInv, Matrix.det_mul, det_luUpperInv, mul_one]

/-! ### Chinese Remainder Theorem equivalence -/

/-- A polynomial `f : R[X]` is divisible by $(X - a)^m$ if and only if all of its Hasse derivatives
of order strictly less than `m` vanish at `a`. -/
theorem X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero {R : Type*} [CommRing R]
    (a : R) (m : ℕ) (f : R[X]) :
    (Polynomial.X - Polynomial.C a) ^ m ∣ f ↔
      ∀ r < m, (Polynomial.hasseDeriv r f).eval a = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ r hr
    exact eval_hasseDeriv_X_sub_C_pow_mul_of_lt g a hr
  · intro h
    let n : ℕ := max m (f.natDegree + 1)
    have hdeg : f.degree < n := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.mpr ?_)
      exact lt_of_lt_of_le (Nat.lt_succ_self f.natDegree) (Nat.le_max_right m _)
    rw [← sum_hasseDeriv_X_sub_C_pow_eq a hdeg]
    refine Finset.dvd_sum fun i hi ↦ ?_
    by_cases him : i < m
    · rw [h i him, map_zero, zero_mul]
      exact dvd_zero _
    · have hle : m ≤ i := Nat.le_of_not_lt him
      refine ⟨Polynomial.C ((Polynomial.hasseDeriv i f).eval a) *
        (Polynomial.X - Polynomial.C a) ^ (i - m), ?_⟩
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hle]

/-- Congruence of polynomials modulo `(X - C a) ^ m` is equivalent to agreement of all Hasse
derivatives of order `< m` at `a`. -/
theorem smodEq_span_X_sub_C_pow_iff {R : Type*} [CommRing R]
    (a : R) (m : ℕ) (p q : R[X]) :
    p ≡ q [SMOD Ideal.span {(Polynomial.X - Polynomial.C a) ^ m}] ↔
      ∀ r < m, (Polynomial.hasseDeriv r p).eval a = (Polynomial.hasseDeriv r q).eval a := by
  rw [SModEq.sub_mem, Ideal.mem_span_singleton,
    X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
  refine forall₂_congr fun r _ ↦ ?_
  rw [map_sub, Polynomial.eval_sub, sub_eq_zero]

/-- Over a field `F`, if `lam : Fin q → F` is injective, then the primary polynomials
`(X - C (lam i)) ^ (m i)` are pairwise coprime. -/
theorem pairwise_isCoprime_X_sub_C_pow {F : Type*} [Field F] {q : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) :
    Pairwise fun i j : Fin q ↦
      IsCoprime ((Polynomial.X - Polynomial.C (lam i)) ^ (m i))
        ((Polynomial.X - Polynomial.C (lam j)) ^ (m j)) := by
  intro i j hij
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.mpr (hlam.ne hij)).isUnit).pow

/-- Over a field `F` with distinct nodes `lam`, the intersection of the principal ideals generated
by `(X - C (lam i)) ^ (m i)` equals the principal ideal generated by `nodalPoly lam m`. -/
theorem iInf_span_X_sub_C_pow {F : Type*} [Field F] {q : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) :
    (⨅ i : Fin q, Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)}) =
      Ideal.span {nodalPoly lam m} :=
  Ideal.iInf_span_singleton (pairwise_isCoprime_X_sub_C_pow hlam m)

/-- Chinese Remainder Theorem ring isomorphism between the quotient by `nodalPoly lam m` and the
product of quotients by `(X - C (lam i)) ^ (m i)` for distinct nodes over a field `F`. -/
noncomputable def nodalQuotientEquivPi {F : Type*} [Field F] {q : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) :
    (F[X] ⧸ Ideal.span {nodalPoly lam m}) ≃+*
      ∀ i : Fin q, F[X] ⧸ Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)} :=
  (Ideal.quotEquivOfEq (iInf_span_X_sub_C_pow hlam m).symm).trans
    (Ideal.quotientInfRingEquivPiQuotient
      (fun i : Fin q ↦ Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)})
      (fun _ _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr
        (pairwise_isCoprime_X_sub_C_pow hlam m hij)))

/-- Evaluating `nodalQuotientEquivPi` on the class of `p` at index `i` gives the residue class of
`p` modulo `(X - C (lam i)) ^ (m i)`. -/
@[simp, grind =]
theorem nodalQuotientEquivPi_mk_apply {F : Type*} [Field F] {q : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ)
    (p : F[X]) (i : Fin q) :
    nodalQuotientEquivPi hlam m (Ideal.Quotient.mk (Ideal.span {nodalPoly lam m}) p) i =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)}) p :=
  rfl

/-- Over a field `F` with distinct nodes `lam`, two polynomials are congruent modulo
`nodalPoly lam m` if and only if they have the same confluent evaluation vector. -/
theorem smodEq_span_nodalPoly_iff_confluentEval_eq {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (p₁ p₂ : F[X]) :
    p₁ ≡ p₂ [SMOD Ideal.span {nodalPoly lam m}] ↔
      confluentEval lam m hd p₁ = confluentEval lam m hd p₂ := by
  rw [SModEq.sub_mem, ← iInf_span_X_sub_C_pow hlam m, Submodule.mem_iInf]
  simp_rw [← SModEq.sub_mem, smodEq_span_X_sub_C_pow_iff]
  constructor
  · intro h
    ext s
    obtain ⟨⟨i, r⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
    rw [confluentEval_apply_block, confluentEval_apply_block]
    exact h i r.val r.isLt
  · intro h i r hr
    have hs := congr_fun h (confluentIndexEquiv m hd ⟨i, ⟨r, hr⟩⟩)
    simpa [confluentEval_apply_block] using hs

/-- The `F`-linear isomorphism `Polynomial.degreeLT F d ≃ₗ[F] (Fin d → F)` induced by
`confluentEval` when the nodes `lam : Fin q → F` are pairwise distinct. -/
noncomputable def confluentEvalDegreeLTEquiv {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    Polynomial.degreeLT F d ≃ₗ[F] (Fin d → F) where
  toFun p := confluentEval lam m hd p.1
  map_add' p₁ p₂ := by exact confluentEval_add lam m hd p₁.1 p₂.1
  map_smul' c p := by exact confluentEval_smul lam m hd c p.1
  invFun y := (Polynomial.degreeLTEquiv F d).symm ((confluentVandermonde lam m hd)⁻¹ *ᵥ y)
  left_inv p := by
    dsimp only
    have hdet : IsUnit (confluentVandermonde lam m hd).det :=
      (det_confluentVandermonde_ne_zero hlam m hd).isUnit
    apply (Polynomial.degreeLTEquiv F d).injective
    rw [LinearEquiv.apply_symm_apply, degreeLTEquiv_apply_eq_polyCoeffVec,
      ← confluentVandermonde_mulVec_polyCoeffVec lam m hd (Polynomial.mem_degreeLT.mp p.2),
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  right_inv y := by
    dsimp only
    have hdet : IsUnit (confluentVandermonde lam m hd).det :=
      (det_confluentVandermonde_ne_zero hlam m hd).isUnit
    have hdeg : (((Polynomial.degreeLTEquiv F d).symm
        ((confluentVandermonde lam m hd)⁻¹ *ᵥ y) : Polynomial.degreeLT F d) : F[X]).degree < d :=
      Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F d).symm _).2
    rw [← confluentVandermonde_mulVec_polyCoeffVec lam m hd hdeg,
      ← degreeLTEquiv_apply_eq_polyCoeffVec, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Applying `confluentEvalDegreeLTEquiv` evaluates `confluentEval` on the underlying polynomial. -/
@[simp]
theorem confluentEvalDegreeLTEquiv_apply {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (p : Polynomial.degreeLT F d) :
    confluentEvalDegreeLTEquiv hlam m hd p = confluentEval lam m hd p.1 :=
  rfl

/-- Applying the inverse of `confluentEvalDegreeLTEquiv` reconstructs the polynomial from
`(confluentVandermonde lam m hd)⁻¹ *ᵥ y`. -/
@[simp]
theorem confluentEvalDegreeLTEquiv_symm_apply {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (y : Fin d → F) :
    (confluentEvalDegreeLTEquiv hlam m hd).symm y =
      (Polynomial.degreeLTEquiv F d).symm ((confluentVandermonde lam m hd)⁻¹ *ᵥ y) :=
  rfl

private theorem forall_smodEq_span_X_sub_C_pow_iff_confluentEval_eq {R : Type*} [CommRing R]
    {q d : ℕ} (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (p : R[X]) (r : Fin q → R[X]) :
    (∀ i : Fin q, p ≡ r i [SMOD Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)}]) ↔
      confluentEval lam m hd p = fun s ↦
        let ir := (confluentIndexEquiv m hd).symm s
        (Polynomial.hasseDeriv ir.2.val (r ir.1)).eval (lam ir.1) := by
  simp_rw [smodEq_span_X_sub_C_pow_iff]
  constructor
  · intro h
    ext s
    obtain ⟨⟨i, c⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
    rw [confluentEval_apply_block, Equiv.symm_apply_apply]
    exact h i c.val c.isLt
  · intro h i c hc
    have hs := congr_fun h (confluentIndexEquiv m hd ⟨i, ⟨c, hc⟩⟩)
    rw [confluentEval_apply_block] at hs
    change _ = (Polynomial.hasseDeriv ((confluentIndexEquiv m hd).symm
      (confluentIndexEquiv m hd ⟨i, ⟨c, hc⟩⟩)).2.val (r ((confluentIndexEquiv m hd).symm
      (confluentIndexEquiv m hd ⟨i, ⟨c, hc⟩⟩)).1)).eval (lam ((confluentIndexEquiv m hd).symm
      (confluentIndexEquiv m hd ⟨i, ⟨c, hc⟩⟩)).1) at hs
    rwa [Equiv.symm_apply_apply] at hs

/-- Equivalence between invertibility of the confluent Vandermonde matrix $V_\Lambda$ and the
Chinese Remainder Theorem existence-and-uniqueness property in `Polynomial.degreeLT R d` for the
moduli `(X - C (lam i)) ^ (m i)`. -/
theorem isUnit_confluentVandermonde_iff_forall_existsUnique_smodEq {R : Type*} [CommRing R]
    {q d : ℕ} (lam : Fin q → R) (m : Fin q → ℕ) (hd : ∑ i, m i = d) :
    IsUnit (confluentVandermonde lam m hd) ↔
      ∀ r : Fin q → R[X], ∃! p : Polynomial.degreeLT R d,
        ∀ i : Fin q,
          p.1 ≡ r i [SMOD Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)}] := by
  let V := confluentVandermonde lam m hd
  have hbridge : ∀ (p : Polynomial.degreeLT R d) (r : Fin q → R[X]),
      (∀ i : Fin q,
          p.1 ≡ r i [SMOD Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)}]) ↔
        V *ᵥ Polynomial.degreeLTEquiv R d p = fun s ↦
          let ir := (confluentIndexEquiv m hd).symm s
          (Polynomial.hasseDeriv ir.2.val (r ir.1)).eval (lam ir.1) := by
    intro p r
    rw [forall_smodEq_span_X_sub_C_pow_iff_confluentEval_eq lam m hd p.1 r,
      ← confluentVandermonde_mulVec_polyCoeffVec lam m hd (Polynomial.mem_degreeLT.mp p.2),
      degreeLTEquiv_apply_eq_polyCoeffVec]
  constructor
  · intro hV r
    have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    let y : Fin d → R := fun s ↦
      let ir := (confluentIndexEquiv m hd).symm s
      (Polynomial.hasseDeriv ir.2.val (r ir.1)).eval (lam ir.1)
    refine ⟨(Polynomial.degreeLTEquiv R d).symm (V⁻¹ *ᵥ y), ?_, ?_⟩
    · dsimp only
      rw [hbridge, LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv V hdet, Matrix.one_mulVec]
    · intro p hp
      rw [hbridge] at hp
      change V *ᵥ Polynomial.degreeLTEquiv R d p = y at hp
      apply (Polynomial.degreeLTEquiv R d).injective
      rw [LinearEquiv.apply_symm_apply, ← hp, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec]
  · intro hcrt
    have hsurj : ∀ y : Fin d → R, ∃ c : Fin d → R, V *ᵥ c = y := by
      intro y
      let r : Fin q → R[X] := fun i ↦
        ∑ k ∈ Finset.range (m i),
          Polynomial.C (if hk : k < m i then y (confluentIndexEquiv m hd ⟨i, ⟨k, hk⟩⟩) else 0) *
            (Polynomial.X - Polynomial.C (lam i)) ^ k
      obtain ⟨p, hp, _⟩ := hcrt r
      rw [hbridge] at hp
      refine ⟨Polynomial.degreeLTEquiv R d p, hp.trans ?_⟩
      ext s
      obtain ⟨⟨i, c⟩, rfl⟩ := (confluentIndexEquiv m hd).surjective s
      dsimp only
      rw [Equiv.symm_apply_apply]
      have heval := eval_hasseDeriv_sum_X_sub_C_pow (lam i)
        (fun k ↦ if hk : k < m i then y (confluentIndexEquiv m hd ⟨i, ⟨k, hk⟩⟩) else 0) c.isLt
      simpa [r, c.isLt] using heval
    choose Wcol hWcol using fun j : Fin d ↦ hsurj (Pi.single j 1)
    let W : Matrix (Fin d) (Fin d) R := Matrix.of fun i j ↦ Wcol j i
    have hVW : V * W = 1 := by
      ext i j
      change (V *ᵥ Wcol j) i = (1 : Matrix (Fin d) (Fin d) R) i j
      rw [hWcol j, Pi.single_apply, Matrix.one_apply]
    rw [Matrix.isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one W.det (by rw [← Matrix.det_mul, hVW, Matrix.det_one])

/-- Over a field `F` with distinct nodes `lam : Fin q → F` and multiplicities summing to `d`, for
every family of residue polynomials `r : Fin q → F[X]` there exists a unique polynomial
`p : Polynomial.degreeLT F d` congruent to `r i` modulo `(X - C (lam i)) ^ (m i)` for all `i`. -/
theorem existsUnique_degreeLT_modByMonic_X_sub_C_pow {F : Type*} [Field F] {q d : ℕ}
    {lam : Fin q → F} (hlam : Function.Injective lam) (m : Fin q → ℕ) (hd : ∑ i, m i = d)
    (r : Fin q → F[X]) :
    ∃! p : Polynomial.degreeLT F d,
      ∀ i : Fin q,
        p.1 ≡ r i [SMOD Ideal.span {(Polynomial.X - Polynomial.C (lam i)) ^ (m i)}] :=
  (isUnit_confluentVandermonde_iff_forall_existsUnique_smodEq lam m hd).mp
    (isUnit_confluentVandermonde hlam m hd) r

end Papers.arxiv_2403_01474
