module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05657.ParikhMatrix

/-!
# Minors of $q$-Parikh Matrices and $q$-Cauchy Inequalities (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms positivity of order-preserving minors of
$q$-Parikh matrices,
sign-adjusted inverse entries, the $2 \times 2$ Cauchy minor polynomial, and the dual
$q$-Cauchy inequality, following Renard, Rigo, and Whiteland (*$q$-Parikh matrices and
$q$-deformed binomial coefficients of words*, `arXiv:2402.05657`).

## Main declarations

- `Papers.arxiv_2402_05657.IsNonnegPoly`, `Papers.arxiv_2402_05657.isNonnegPoly_iff_exists_nat`:
  nonnegative-coefficient predicate on `Polynomial ℤ` and equivalence with lifted `Polynomial ℕ`.
- `Papers.arxiv_2402_05657.IsNonnegLaurent`,
  `Papers.arxiv_2402_05657.isNonnegLaurent_toLaurent_iff`:
  nonnegative-coefficient predicate on `LaurentPolynomial ℤ` and compatibility with `toLaurent`.
- `Papers.arxiv_2402_05657.matrixMinor`: order-preserving $k \times k$ minor of a matrix.
- `Papers.arxiv_2402_05657.isNonnegPoly_matrixMinor_parikhMatrixInt`,
  `Papers.arxiv_2402_05657.exists_natPoly_matrixMinor_parikhMatrixInt`:
  every order-preserving minor of `parikhMatrixInt z u` lies in $\mathbb{N}[q]$.
- `Papers.arxiv_2402_05657.isNonnegPoly_sign_mul_inv_parikhMatrixInt`:
  sign-adjusted entries $(-1)^{i+j} (\mathcal{P}_z(u))^{-1}_{i,j}$ lie in $\mathbb{N}[q]$.
- `Papers.arxiv_2402_05657.qCauchyMinorPoly`,
  `Papers.arxiv_2402_05657.qCauchyMinorPoly_eq_minor`,
  `Papers.arxiv_2402_05657.isNonnegPoly_qCauchyMinorPoly`,
  `Papers.arxiv_2402_05657.cauchy_qBinomialEval_one`:
  $2 \times 2$ Cauchy minor polynomial, realization inside $\mathcal{P}_{pvwxs}(u)$,
  nonnegativity, and classical $q = 1$ Cauchy inequality.
- `Papers.arxiv_2402_05657.qCauchyMinorPoly_ababba_bba`,
  `Papers.arxiv_2402_05657.qCauchyMinorPoly_ababba_bba_coeffs`:
  non-unimodal benchmark $q^{13} + q^{12} + q^{10}$ for $u = ababba$ and $z = bba$.
- `Papers.arxiv_2402_05657.isNonnegPoly_dualCauchy`,
  `Papers.arxiv_2402_05657.dualCauchy_qBinomialEval_one`:
  dual $q$-Cauchy inequality and its $q = 1$ specialization.

## Source correspondence

- `parikh.tex`, Section 4.1:
  - Proposition on minors of $\mathcal{P}_z(u)$ (lines 1094–1102):
    `isNonnegPoly_matrixMinor_parikhMatrixInt`, `exists_natPoly_matrixMinor_parikhMatrixInt`.
  - Corollary on inverse entries of $\mathcal{P}_z(u)$ (lines 1106–1108):
    `isNonnegPoly_sign_mul_inv_parikhMatrixInt`.
  - Display `\label{eq:minor2}` and $q$-Cauchy inequality (lines 1110–1127):
    `qCauchyMinorPoly`, `qCauchyMinorPoly_eq_minor`, `isNonnegPoly_qCauchyMinorPoly`,
    `cauchy_qBinomialEval_one`.
  - Concrete non-unimodality example $u = ababba, z = bba$ (lines 1130–1132):
    `qCauchyMinorPoly_ababba_bba`, `qCauchyMinorPoly_ababba_bba_coeffs`.
  - Dual Cauchy Proposition (lines 1135–1150):
    `isNonnegPoly_dualCauchy`, `dualCauchy_qBinomialEval_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05657

open scoped LaurentPolynomial Matrix Polynomial

/-! ### Nonnegative-coefficient polynomials, Laurent polynomials, and matrix minors -/

section NonnegAndMinors

/-- Predicate asserting that an integer polynomial has all coefficients $\ge 0$. -/
def IsNonnegPoly (p : Polynomial ℤ) : Prop := ∀ d : ℕ, 0 ≤ p.coeff d

lemma isNonnegPoly_def (p : Polynomial ℤ) : IsNonnegPoly p ↔ ∀ d : ℕ, 0 ≤ p.coeff d := Iff.rfl

@[simp, grind =] lemma isNonnegPoly_iff (p : Polynomial ℤ) :
    IsNonnegPoly p ↔ ∀ d : ℕ, 0 ≤ p.coeff d := Iff.rfl

/-- The zero polynomial has nonnegative coefficients. -/
lemma isNonnegPoly_zero : IsNonnegPoly 0 := fun _ ↦ by simp

/-- The constant polynomial $1$ has nonnegative coefficients. -/
lemma isNonnegPoly_one : IsNonnegPoly 1 := fun d ↦ by
  simp only [Polynomial.coeff_one]; split_ifs <;> norm_num

/-- Every monomial $q^n$ has nonnegative coefficients. -/
lemma isNonnegPoly_X_pow (n : ℕ) : IsNonnegPoly (Polynomial.X ^ n) := fun d ↦ by
  simp only [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

/-- Sums of nonnegative-coefficient polynomials have nonnegative coefficients. -/
lemma IsNonnegPoly.add {p q : Polynomial ℤ} (hp : IsNonnegPoly p) (hq : IsNonnegPoly q) :
    IsNonnegPoly (p + q) := fun d ↦ by
  rw [Polynomial.coeff_add]; exact add_nonneg (hp d) (hq d)

/-- Products of nonnegative-coefficient polynomials have nonnegative coefficients. -/
lemma IsNonnegPoly.mul {p q : Polynomial ℤ} (hp : IsNonnegPoly p) (hq : IsNonnegPoly q) :
    IsNonnegPoly (p * q) := fun d ↦ by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun ij _ ↦ mul_nonneg (hp ij.1) (hq ij.2)

/-- Finite sums of nonnegative-coefficient polynomials have nonnegative coefficients. -/
lemma isNonnegPoly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, IsNonnegPoly (f i)) : IsNonnegPoly (∑ i ∈ s, f i) := fun d ↦ by
  rw [Polynomial.finsetSum_coeff]; exact Finset.sum_nonneg fun i hi ↦ hf i hi d

/-- Finite products of nonnegative-coefficient polynomials have nonnegative coefficients. -/
lemma isNonnegPoly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, IsNonnegPoly (f i)) : IsNonnegPoly (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegPoly_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any polynomial cast from $\mathbb{N}[q]$ to $\mathbb{Z}[q]$ has nonnegative coefficients. -/
lemma isNonnegPoly_map_natCast (p : Polynomial ℕ) :
    IsNonnegPoly (p.map (Nat.castRingHom ℤ)) := fun d ↦ by simp

/-- Every integer $q$-binomial polynomial `qBinomialInt u v` has nonnegative coefficients. -/
lemma isNonnegPoly_qBinomialInt {α : Type*} [DecidableEq α] (u v : List α) :
    IsNonnegPoly (qBinomialInt u v) := by
  rw [qBinomialInt_def]; exact isNonnegPoly_map_natCast (qBinomial u v)

/-- A polynomial in $\mathbb{Z}[q]$ has nonnegative coefficients iff it is the cast image of a
polynomial in $\mathbb{N}[q]$. -/
theorem isNonnegPoly_iff_exists_nat (p : Polynomial ℤ) :
    IsNonnegPoly p ↔ ∃ q : Polynomial ℕ, q.map (Nat.castRingHom ℤ) = p := by
  constructor
  · intro hp
    refine ⟨∑ d ∈ p.support, Polynomial.monomial d (p.coeff d).toNat, ?_⟩
    ext n
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finset.sum_ite_eq', eq_natCast]
    split_ifs with hn
    · simp [Int.toNat_of_nonneg (hp n)]
    · simp [Polynomial.notMem_support_iff.mp hn]
  · rintro ⟨q, rfl⟩; exact isNonnegPoly_map_natCast q

/-- Evaluation of a nonnegative-coefficient integer polynomial at any $x \ge 0$ is $\ge 0$. -/
lemma IsNonnegPoly.eval_nonneg {p : Polynomial ℤ} (hp : IsNonnegPoly p) {x : ℤ} (hx : 0 ≤ x) :
    0 ≤ p.eval x := by
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (hp d) (pow_nonneg hx d)

/-- Predicate asserting that an integer Laurent polynomial has all coefficients $\ge 0$. -/
def IsNonnegLaurent (f : LaurentPolynomial ℤ) : Prop := ∀ d : ℤ, 0 ≤ f.coeff d

lemma isNonnegLaurent_def (f : LaurentPolynomial ℤ) :
    IsNonnegLaurent f ↔ ∀ d : ℤ, 0 ≤ f.coeff d := Iff.rfl

@[simp, grind =] lemma isNonnegLaurent_iff (f : LaurentPolynomial ℤ) :
    IsNonnegLaurent f ↔ ∀ d : ℤ, 0 ≤ f.coeff d := Iff.rfl

/-- The zero Laurent polynomial has nonnegative coefficients. -/
lemma isNonnegLaurent_zero : IsNonnegLaurent 0 := fun _ ↦ by simp

/-- The constant Laurent polynomial $1$ has nonnegative coefficients. -/
lemma isNonnegLaurent_one : IsNonnegLaurent 1 := fun d ↦ by
  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; split_ifs <;> norm_num

/-- Every Laurent monomial $T^k$ ($k \in \mathbb{Z}$) has nonnegative coefficients. -/
lemma isNonnegLaurent_T (k : ℤ) : IsNonnegLaurent (LaurentPolynomial.T k) := fun d ↦ by
  rw [LaurentPolynomial.T_apply]; split_ifs <;> norm_num

/-- Sums of nonnegative-coefficient Laurent polynomials have nonnegative coefficients. -/
lemma IsNonnegLaurent.add {f g : LaurentPolynomial ℤ}
    (hf : IsNonnegLaurent f) (hg : IsNonnegLaurent g) : IsNonnegLaurent (f + g) := fun d ↦ by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  exact add_nonneg (hf d) (hg d)

/-- Products of nonnegative-coefficient Laurent polynomials have nonnegative coefficients. -/
lemma IsNonnegLaurent.mul {f g : LaurentPolynomial ℤ}
    (hf : IsNonnegLaurent f) (hg : IsNonnegLaurent g) : IsNonnegLaurent (f * g) := fun d ↦ by
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
  dsimp only; split_ifs
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

/-- Finite sums of nonnegative-coefficient Laurent polynomials have nonnegative coefficients. -/
lemma isNonnegLaurent_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ)
    (hf : ∀ i ∈ s, IsNonnegLaurent (f i)) : IsNonnegLaurent (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma coeff_toLaurent_natCast (p : Polynomial ℤ) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

private lemma coeff_toLaurent_of_neg (p : Polynomial ℤ) {d : ℤ} (hd : d < 0) :
    (Polynomial.toLaurent p).coeff d = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  have hnonneg : (0 : ℤ) ≤ Nat.castEmbedding n := Int.natCast_nonneg n
  omega

/-- Embedding `Polynomial ℤ` into `LaurentPolynomial ℤ` preserves and reflects coefficient
nonnegativity. -/
theorem isNonnegLaurent_toLaurent_iff (p : Polynomial ℤ) :
    IsNonnegLaurent (Polynomial.toLaurent p) ↔ IsNonnegPoly p := by
  constructor
  · intro hp n; rw [← coeff_toLaurent_natCast]; exact hp (n : ℤ)
  · intro hp d
    rcases le_or_gt 0 d with hd | hd
    · lift d to ℕ using hd; rw [coeff_toLaurent_natCast]; exact hp d
    · rw [coeff_toLaurent_of_neg p hd]

/-- Embedding a nonnegative-coefficient polynomial into `LaurentPolynomial ℤ` preserves coefficient
nonnegativity. -/
lemma IsNonnegPoly.toLaurent {p : Polynomial ℤ} (hp : IsNonnegPoly p) :
    IsNonnegLaurent (Polynomial.toLaurent p) :=
  (isNonnegLaurent_toLaurent_iff p).mpr hp

/-- Order-preserving $k \times k$ minor of an $m \times n$ matrix $M$, defined as the determinant
of the submatrix selected by `r : Fin k ↪o Fin m` and `c : Fin k ↪o Fin n`. -/
def matrixMinor {m n k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin n) R)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) : R :=
  (M.submatrix r c).det

lemma matrixMinor_def {m n k : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin m) (Fin n) R)
    (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n) :
    matrixMinor M r c = (M.submatrix r c).det := rfl

end NonnegAndMinors

/-! ### Nonnegativity of minors and inverse entries of `parikhMatrixInt` -/

section MatrixMinors

private lemma det_submatrix_one_self {m k : ℕ} {R : Type*} [CommRing R]
    (r : Fin k ↪o Fin m) : ((1 : Matrix (Fin m) (Fin m) R).submatrix r r).det = 1 := by
  have hsub : (1 : Matrix (Fin m) (Fin m) R).submatrix r r = 1 := by
    ext i j; simp [Matrix.one_apply, r.injective.eq_iff]
  rw [hsub, Matrix.det_one]

private lemma det_submatrix_one_ne {m k : ℕ} {R : Type*} [CommRing R]
    {r c : Fin k ↪o Fin m} (hrc : r ≠ c) :
    ((1 : Matrix (Fin m) (Fin m) R).submatrix r c).det = 0 := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ r i ≠ c i
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hE; apply hrc; ext i
    have hi : i ∉ S := hE ▸ Finset.notMem_empty i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact congrArg Fin.val hi
  let i₀ := S.min' hS
  have hi₀_ne : r i₀ ≠ c i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hi₀_min : ∀ j : Fin k, j < i₀ → r j = c j := by
    intro j hj; by_contra hne
    exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) (not_le.mpr hj)
  rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
  · refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    rw [Matrix.submatrix_apply]; apply Matrix.one_apply_ne
    rcases lt_or_ge j i₀ with hj | hj
    · have hlt_r : r j < r i₀ := r.strictMono hj
      rw [hi₀_min j hj] at hlt_r; exact hlt_r.ne'
    · exact (lt_of_lt_of_le hlt (c.monotone hj)).ne
  · refine Matrix.det_eq_zero_of_column_eq_zero i₀ fun j ↦ ?_
    rw [Matrix.submatrix_apply]; apply Matrix.one_apply_ne
    rcases lt_or_ge j i₀ with hj | hj
    · have hlt_c : c j < c i₀ := c.strictMono hj
      rw [← hi₀_min j hj] at hlt_c; exact hlt_c.ne
    · exact (lt_of_lt_of_le hgt (r.monotone hj)).ne'

private def nextRow (n : ℕ) (p : Fin (n + 1)) : Fin (n + 1) :=
  if h : (p : ℕ) + 1 < n + 1 then ⟨(p : ℕ) + 1, h⟩ else p

private lemma nextRow_ge (n : ℕ) (p : Fin (n + 1)) : (p : ℕ) ≤ (nextRow n p : ℕ) := by
  dsimp [nextRow]; split_ifs <;> simp

private lemma nextRow_le_succ (n : ℕ) (p : Fin (n + 1)) : (nextRow n p : ℕ) ≤ (p : ℕ) + 1 := by
  dsimp [nextRow]; split_ifs <;> simp

private lemma elemMatrixInt_mul_apply {α : Type*} [DecidableEq α] (z : List α) (a : α) (j : ℕ)
    (A : Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ))
    (p q : Fin (z.length + 1)) :
    (elemMatrixInt z a j * A) p q =
      A p q + if z[(p : ℕ)]? = some a then Polynomial.X ^ j * A (nextRow z.length p) q else 0 := by
  rw [Matrix.mul_apply]
  by_cases hp : (p : ℕ) < z.length
  · have hnext : nextRow z.length p = ⟨(p : ℕ) + 1, Nat.succ_lt_succ hp⟩ := by
      simp [nextRow, Nat.succ_lt_succ hp]
    let p1 := nextRow z.length p
    have hpp1 : p ≠ p1 := Fin.ne_of_val_ne (by simp [p1, hnext])
    have hrest : ∀ t ∈ (Finset.univ : Finset (Fin (z.length + 1))),
        t ∉ ({p, p1} : Finset (Fin (z.length + 1))) → elemMatrixInt z a j p t * A t q = 0 := by
      intro t _ ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hne2 : (t : ℕ) ≠ (p : ℕ) + 1 := fun h ↦ ht.2 (Fin.ext (by simp [p1, hnext, h]))
      simp [elemMatrixInt_apply, Ne.symm ht.1, hne2]
    rw [← Finset.sum_subset (Finset.subset_univ {p, p1}) hrest, Finset.sum_pair hpp1]
    have hval1 : (p1 : ℕ) = (p : ℕ) + 1 := by simp [p1, hnext]
    simp only [elemMatrixInt_apply, ↓reduceIte, one_mul, hpp1, hval1, true_and]
    split_ifs <;> simp [p1]
  · have hpeq : (p : ℕ) = z.length := by have := p.isLt; omega
    have hnone : z[(p : ℕ)]? = none := List.getElem?_eq_none (by omega)
    have hrest : ∀ t ∈ (Finset.univ : Finset (Fin (z.length + 1))),
        t ≠ p → elemMatrixInt z a j p t * A t q = 0 := by
      intro t _ ht; have hne2 : (t : ℕ) ≠ (p : ℕ) + 1 := by have := t.isLt; omega
      simp [elemMatrixInt_apply, Ne.symm ht, hne2]
    rw [Finset.sum_eq_single p hrest fun h ↦ absurd (Finset.mem_univ p) h]
    simp [elemMatrixInt_apply, hnone]

private lemma det_add_rows_aux {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (T : Finset n) (f g : n → n → R) :
    (Matrix.of fun i s ↦ if i ∈ T then f i s + g i s else f i s).det =
      ∑ S ∈ T.powerset, (Matrix.of fun i s ↦ if i ∈ S then g i s else f i s).det := by
  classical
  induction T using Finset.induction_on generalizing f g with
  | empty => simp
  | insert i₀ T hi₀ ih =>
    let B : Matrix n n R := Matrix.of fun i s ↦ if i ∈ T then f i s + g i s else f i s
    have hM : (Matrix.of fun i s ↦ if i ∈ insert i₀ T then f i s + g i s else f i s) =
        B.updateRow i₀ (f i₀ + g i₀) := by
      ext i s; by_cases hi : i = i₀ <;> simp [B, hi, Finset.mem_insert]
    have hB0 : B.updateRow i₀ (f i₀) = B := by
      ext i s; by_cases hi : i = i₀ <;> simp [B, hi, hi₀]
    let f' : n → n → R := Function.update f i₀ (g i₀)
    let g' : n → n → R := Function.update g i₀ 0
    have hBg : B.updateRow i₀ (g i₀) =
        Matrix.of fun i s ↦ if i ∈ T then f' i s + g' i s else f' i s := by
      ext i s; by_cases hi : i = i₀ <;> simp [B, hi, hi₀, f', g']
    rw [hM, Matrix.det_updateRow_add, hB0, hBg, ih f g, ih f' g', Finset.powerset_insert,
      Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS ↦ congrArg Matrix.det ?_
        ext i s
        have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_powerset.mp hS h)
        by_cases hi : i = i₀ <;> simp [hi, hi₀S, f', g']
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1 : i₀ ∉ S₁ := fun h ↦ hi₀ (Finset.mem_powerset.mp hS₁ h)
        have h2 : i₀ ∉ S₂ := fun h ↦ hi₀ (Finset.mem_powerset.mp hS₂ h)
        exact (Finset.erase_insert h1).symm.trans
          ((congrArg (fun s ↦ s.erase i₀) hEq).trans (Finset.erase_insert h2))
    · rw [Finset.disjoint_left]
      intro S hS1 hS2; obtain ⟨S', _, rfl⟩ := Finset.mem_image.mp hS2
      exact hi₀ (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self i₀ S'))

private lemma det_add_rows {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (f g : n → n → R) :
    (Matrix.of fun i s ↦ f i s + g i s).det =
      ∑ S : Finset n, (Matrix.of fun i s ↦ if i ∈ S then g i s else f i s).det := by
  simpa using det_add_rows_aux Finset.univ f g

private lemma isNonnegPoly_matrixMinor_elemMatrixInt_mul {α : Type*} [DecidableEq α]
    (z : List α) (a : α) (j k : ℕ)
    (A : Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ))
    (hA : ∀ r' c' : Fin k ↪o Fin (z.length + 1), IsNonnegPoly (matrixMinor A r' c'))
    (r c : Fin k ↪o Fin (z.length + 1)) :
    IsNonnegPoly (matrixMinor (elemMatrixInt z a j * A) r c) := by
  rw [matrixMinor_def]
  let f : Fin k → Fin k → Polynomial ℤ := fun i s ↦ A (r i) (c s)
  let g : Fin k → Fin k → Polynomial ℤ := fun i s ↦
    if z[(r i : ℕ)]? = some a then Polynomial.X ^ j * A (nextRow z.length (r i)) (c s) else 0
  have hsub : (elemMatrixInt z a j * A).submatrix r c = Matrix.of fun i s ↦ f i s + g i s :=
    Matrix.ext fun i s ↦ elemMatrixInt_mul_apply z a j A (r i) (c s)
  rw [hsub, det_add_rows]
  refine isNonnegPoly_sum Finset.univ _ fun S _ ↦ ?_
  by_cases hact : ∀ i ∈ S, z[(r i : ℕ)]? = some a
  · let shiftRows : Fin k → Fin (z.length + 1) :=
      fun i ↦ if i ∈ S then nextRow z.length (r i) else r i
    let v : Fin k → Polynomial ℤ := fun i ↦ if i ∈ S then Polynomial.X ^ j else 1
    have hmat : (Matrix.of fun i s ↦ if i ∈ S then g i s else f i s) =
        Matrix.of fun i s ↦ v i * (A.submatrix shiftRows c) i s := by
      refine Matrix.ext fun i s ↦ ?_
      by_cases hi : i ∈ S <;> simp [g, f, v, shiftRows, hi, hact]
    rw [hmat, Matrix.det_mul_column]
    have hv : IsNonnegPoly (∏ i : Fin k, v i) :=
      isNonnegPoly_prod Finset.univ v fun i _ ↦ by
        dsimp only [v]; split_ifs; exacts [isNonnegPoly_X_pow j, isNonnegPoly_one]
    have hmono : Monotone shiftRows := by
      intro i₁ i₂ hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hr_lt : (r i₁ : ℕ) < (r i₂ : ℕ) := r.strictMono hlt
        have h1 : (shiftRows i₁ : ℕ) ≤ (r i₁ : ℕ) + 1 := by
          dsimp only [shiftRows]; split_ifs; exacts [nextRow_le_succ z.length (r i₁), by omega]
        have h2 : (r i₂ : ℕ) ≤ (shiftRows i₂ : ℕ) := by
          dsimp only [shiftRows]; split_ifs; exacts [nextRow_ge z.length (r i₂), le_rfl]
        exact Fin.le_def.mpr (by omega)
    by_cases hstrict : StrictMono shiftRows
    · exact hv.mul (hA (OrderEmbedding.ofStrictMono shiftRows hstrict) c)
    · have hrep : ∃ i₁ i₂ : Fin k, i₁ ≠ i₂ ∧ shiftRows i₁ = shiftRows i₂ := by
        simp only [StrictMono, not_forall, not_lt] at hstrict
        obtain ⟨i₁, i₂, hij, hle⟩ := hstrict
        exact ⟨i₁, i₂, hij.ne, le_antisymm (hmono hij.le) hle⟩
      obtain ⟨i₁, i₂, hne, heq⟩ := hrep
      rw [Matrix.det_zero_of_row_eq hne (funext fun s ↦ by simp [heq]), mul_zero]
      exact isNonnegPoly_zero
  · push Not at hact; obtain ⟨i₀, hi₀, hne⟩ := hact
    rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun s ↦ by simp [g, hi₀, hne]]
    exact isNonnegPoly_zero

/-- Every order-preserving minor of `parikhMatrixInt z u` is a polynomial with nonnegative
integer coefficients, for arbitrary words `z` and `u` (including when `z` contains consecutive
equal letters). -/
theorem isNonnegPoly_matrixMinor_parikhMatrixInt {α : Type*} [DecidableEq α]
    (z u : List α) {k : ℕ} (r c : Fin k ↪o Fin (z.length + 1)) :
    IsNonnegPoly (matrixMinor (parikhMatrixInt z u) r c) := by
  classical
  induction u generalizing r c with
  | nil =>
    rw [matrixMinor_def, parikhMatrixInt_nil]
    by_cases hrc : r = c
    · subst hrc; rw [det_submatrix_one_self]; exact isNonnegPoly_one
    · rw [det_submatrix_one_ne hrc]; exact isNonnegPoly_zero
  | cons a u' ih =>
    rw [parikhMatrixInt_cons]
    exact isNonnegPoly_matrixMinor_elemMatrixInt_mul z a u'.length k (parikhMatrixInt z u')
      (fun r' c' ↦ ih r' c') r c

/-- Every order-preserving minor of `parikhMatrixInt z u` is the cast image of a polynomial in
$\mathbb{N}[q]$. -/
theorem exists_natPoly_matrixMinor_parikhMatrixInt {α : Type*} [DecidableEq α]
    (z u : List α) {k : ℕ} (r c : Fin k ↪o Fin (z.length + 1)) :
    ∃ p : Polynomial ℕ, p.map (Nat.castRingHom ℤ) = matrixMinor (parikhMatrixInt z u) r c :=
  (isNonnegPoly_iff_exists_nat _).mp (isNonnegPoly_matrixMinor_parikhMatrixInt z u r c)

/-- For all words `z, u` and all matrix coordinates `i, j`, the sign-adjusted inverse entry
$(-1)^{i+j} (\mathcal{P}_z(u))^{-1}_{i,j}$ has nonnegative integer coefficients. -/
theorem isNonnegPoly_sign_mul_inv_parikhMatrixInt {α : Type*} [DecidableEq α]
    (z u : List α) (i j : Fin (z.length + 1)) :
    IsNonnegPoly ((-1 : Polynomial ℤ) ^ ((i : ℕ) + (j : ℕ)) * (parikhMatrixInt z u)⁻¹ i j) := by
  have hinv : (parikhMatrixInt z u)⁻¹ = (parikhMatrixInt z u).adjugate := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_adjugate, det_parikhMatrixInt, one_smul]
  rw [hinv, Matrix.adjugate_fin_succ_eq_det_submatrix]
  have hsign : (-1 : Polynomial ℤ) ^ ((i : ℕ) + (j : ℕ)) *
      ((-1 : Polynomial ℤ) ^ ((j : ℕ) + (i : ℕ)) *
        ((parikhMatrixInt z u).submatrix j.succAbove i.succAbove).det) =
      ((parikhMatrixInt z u).submatrix j.succAbove i.succAbove).det := by
    rw [← mul_assoc, add_comm (j : ℕ) (i : ℕ), ← mul_pow]; simp
  rw [hsign]
  exact isNonnegPoly_matrixMinor_parikhMatrixInt z u
    (Fin.succAboveOrderEmb j) (Fin.succAboveOrderEmb i)

end MatrixMinors

/-! ### Cauchy $2 \times 2$ minor (`eq:minor2`), $q$-Cauchy inequality, and `ababba` witness -/

section CauchyInequality

/-- The $2 \times 2$ Cauchy minor polynomial associated to words `u, v, w, x`:
$q^{\mathsf{s}(|vw|-1) + \mathsf{s}(|wx|-1)} \binom{u}{vw}_q \binom{u}{wx}_q -
 q^{\mathsf{s}(|w|-1) + \mathsf{s}(|vwx|-1)} \binom{u}{w}_q \binom{u}{vwx}_q$. -/
noncomputable def qCauchyMinorPoly {α : Type*} [DecidableEq α] (u v w x : List α) :
    Polynomial ℤ :=
  Polynomial.X ^ (triNat ((v ++ w).length - 1) + triNat ((w ++ x).length - 1)) *
      qBinomialInt u (v ++ w) * qBinomialInt u (w ++ x) -
    Polynomial.X ^ (triNat (w.length - 1) + triNat ((v ++ w ++ x).length - 1)) *
      qBinomialInt u w * qBinomialInt u (v ++ w ++ x)

lemma qCauchyMinorPoly_def {α : Type*} [DecidableEq α] (u v w x : List α) :
    qCauchyMinorPoly u v w x =
      Polynomial.X ^ (triNat ((v ++ w).length - 1) + triNat ((w ++ x).length - 1)) *
          qBinomialInt u (v ++ w) * qBinomialInt u (w ++ x) -
        Polynomial.X ^ (triNat (w.length - 1) + triNat ((v ++ w ++ x).length - 1)) *
          qBinomialInt u w * qBinomialInt u (v ++ w ++ x) := rfl

private lemma list_slice_eq {α : Type*} (a b c : List α) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_left', List.take_left'] <;> rfl

/-- Realization of `qCauchyMinorPoly u v w x` as the $2 \times 2$ minor of
`parikhMatrixInt z u` at rows `[|p|, |p| + |v|]` and columns
`[|p| + |v| + |w|, |p| + |v| + |w| + |x|]` whenever `z = p ++ v ++ w ++ x ++ s`. -/
theorem qCauchyMinorPoly_eq_minor {α : Type*} [DecidableEq α]
    {z p v w x s : List α} (hz : z = p ++ v ++ w ++ x ++ s) (u : List α)
    (r c : Fin 2 ↪o Fin (z.length + 1))
    (hr0 : (r 0 : ℕ) = p.length) (hr1 : (r 1 : ℕ) = p.length + v.length)
    (hc0 : (c 0 : ℕ) = p.length + v.length + w.length)
    (hc1 : (c 1 : ℕ) = p.length + v.length + w.length + x.length) :
    qCauchyMinorPoly u v w x = matrixMinor (parikhMatrixInt z u) r c := by
  have hv_pos : 0 < v.length := by have : (r 0 : ℕ) < (r 1 : ℕ) := r.strictMono (by decide); omega
  have hx_pos : 0 < x.length := by have : (c 0 : ℕ) < (c 1 : ℕ) := c.strictMono (by decide); omega
  have h00 : r 0 < c 0 := Fin.lt_def.mpr (by omega)
  have h01 : r 0 < c 1 := Fin.lt_def.mpr (by omega)
  have h11 : r 1 < c 1 := Fin.lt_def.mpr (by omega)
  have hs00 : (z.drop (r 0 : ℕ)).take ((c 0 : ℕ) - (r 0 : ℕ)) = v ++ w := by
    rw [hr0, hc0, show p.length + v.length + w.length - p.length = (v ++ w).length by simp; omega,
      hz, show p ++ v ++ w ++ x ++ s = p ++ (v ++ w) ++ (x ++ s) by simp [List.append_assoc]]
    exact list_slice_eq p (v ++ w) (x ++ s)
  have hs01 : (z.drop (r 0 : ℕ)).take ((c 1 : ℕ) - (r 0 : ℕ)) = v ++ w ++ x := by
    rw [hr0, hc1, show p.length + v.length + w.length + x.length - p.length =
        (v ++ w ++ x).length by simp; omega,
      hz, show p ++ v ++ w ++ x ++ s = p ++ (v ++ w ++ x) ++ s by simp [List.append_assoc]]
    exact list_slice_eq p (v ++ w ++ x) s
  have hs11 : (z.drop (r 1 : ℕ)).take ((c 1 : ℕ) - (r 1 : ℕ)) = w ++ x := by
    rw [hr1, hc1, show p.length + v.length + w.length + x.length - (p.length + v.length) =
        (w ++ x).length by simp; omega,
      hz, show p ++ v ++ w ++ x ++ s = (p ++ v) ++ (w ++ x) ++ s by simp [List.append_assoc],
      show p.length + v.length = (p ++ v).length by simp]
    exact list_slice_eq (p ++ v) (w ++ x) s
  have he00 : parikhMatrixInt z u (r 0) (c 0) =
      Polynomial.X ^ triNat ((v ++ w).length - 1) * qBinomialInt u (v ++ w) := by
    rw [parikhMatrixInt_apply_of_lt z u h00, hs00, hr0, hc0,
      show p.length + v.length + w.length - p.length = (v ++ w).length by simp; omega]
  have he01 : parikhMatrixInt z u (r 0) (c 1) =
      Polynomial.X ^ triNat ((v ++ w ++ x).length - 1) * qBinomialInt u (v ++ w ++ x) := by
    rw [parikhMatrixInt_apply_of_lt z u h01, hs01, hr0, hc1,
      show p.length + v.length + w.length + x.length - p.length = (v ++ w ++ x).length by
        simp; omega]
  have he11 : parikhMatrixInt z u (r 1) (c 1) =
      Polynomial.X ^ triNat ((w ++ x).length - 1) * qBinomialInt u (w ++ x) := by
    rw [parikhMatrixInt_apply_of_lt z u h11, hs11, hr1, hc1,
      show p.length + v.length + w.length + x.length - (p.length + v.length) =
        (w ++ x).length by simp; omega]
  have he10 : parikhMatrixInt z u (r 1) (c 0) =
      Polynomial.X ^ triNat (w.length - 1) * qBinomialInt u w := by
    by_cases hw : w = []
    · subst hw
      have hrc : r 1 = c 0 := Fin.ext (by simp at hc0; omega)
      rw [hrc, parikhMatrixInt_def, parikhMatrixOver_apply_diag]; simp
    · have hw_pos : 0 < w.length := List.length_pos_of_ne_nil hw
      have h10 : r 1 < c 0 := Fin.lt_def.mpr (by omega)
      have hsub10 : (c 0 : ℕ) - (r 1 : ℕ) = w.length := by omega
      have hs10 : (z.drop (r 1 : ℕ)).take ((c 0 : ℕ) - (r 1 : ℕ)) = w := by
        rw [hsub10, hr1, hz,
          show p ++ v ++ w ++ x ++ s = (p ++ v) ++ w ++ (x ++ s) by simp [List.append_assoc],
          show p.length + v.length = (p ++ v).length by simp]
        exact list_slice_eq (p ++ v) w (x ++ s)
      rw [parikhMatrixInt_apply_of_lt z u h10, hs10, hsub10]
  rw [matrixMinor_def, Matrix.det_fin_two, Matrix.submatrix_apply, Matrix.submatrix_apply,
    Matrix.submatrix_apply, Matrix.submatrix_apply, he00, he11, he01, he10, qCauchyMinorPoly_def]
  simp only [pow_add]; ring

/-- The $q$-Cauchy inequality: for all words `u, v, w, x`, `qCauchyMinorPoly u v w x` has
nonnegative integer coefficients. -/
theorem isNonnegPoly_qCauchyMinorPoly {α : Type*} [DecidableEq α] (u v w x : List α) :
    IsNonnegPoly (qCauchyMinorPoly u v w x) := by
  by_cases hv : v = []
  · subst hv; rw [qCauchyMinorPoly_def]; simp only [List.nil_append, sub_self]
    exact isNonnegPoly_zero
  · by_cases hx : x = []
    · subst hx; rw [qCauchyMinorPoly_def]; simp only [List.append_nil]
      rw [show Polynomial.X ^ (triNat ((v ++ w).length - 1) + triNat (w.length - 1)) *
          qBinomialInt u (v ++ w) * qBinomialInt u w -
        Polynomial.X ^ (triNat (w.length - 1) + triNat ((v ++ w).length - 1)) *
          qBinomialInt u w * qBinomialInt u (v ++ w) = 0 by ring]
      exact isNonnegPoly_zero
    · have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
      have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
      let z := ([] : List α) ++ v ++ w ++ x ++ []
      let r : Fin 2 ↪o Fin (z.length + 1) :=
        OrderEmbedding.ofStrictMono ![⟨0, by simp⟩, ⟨v.length, by simp [z]⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hv_pos)
      let c : Fin 2 ↪o Fin (z.length + 1) :=
        OrderEmbedding.ofStrictMono
          ![⟨v.length + w.length, by simp [z]⟩,
            ⟨v.length + w.length + x.length, by simp [z]; omega⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp; omega)
      rw [qCauchyMinorPoly_eq_minor (z := z) rfl u r c (by simp [r]) (by simp [r])
        (by simp [c]) (by simp [c])]
      exact isNonnegPoly_matrixMinor_parikhMatrixInt z u r c

private lemma qBinomialInt_eval_one {α : Type*} [DecidableEq α] (u v : List α) :
    (qBinomialInt u v).eval (1 : ℤ) = ((qBinomialEval (1 : ℕ) u v : ℕ) : ℤ) := by
  rw [qBinomialInt_def, Polynomial.eval_map]
  change qBinomialEval (1 : ℤ) u v = ((qBinomialEval (1 : ℕ) u v : ℕ) : ℤ)
  rw [qBinomialEval_one_cast, qBinomialEval_one]

/-- Classical $q = 1$ Cauchy inequality for word binomial coefficients:
$\binom{u}{w} \binom{u}{vwx} \le \binom{u}{vw} \binom{u}{wx}$. -/
theorem cauchy_qBinomialEval_one {α : Type*} [DecidableEq α] (u v w x : List α) :
    qBinomialEval (1 : ℕ) u w * qBinomialEval (1 : ℕ) u (v ++ w ++ x) ≤
      qBinomialEval (1 : ℕ) u (v ++ w) * qBinomialEval (1 : ℕ) u (w ++ x) := by
  have hnonneg := (isNonnegPoly_qCauchyMinorPoly u v w x).eval_nonneg zero_le_one
  rw [qCauchyMinorPoly_def] at hnonneg
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, one_mul, qBinomialInt_eval_one] at hnonneg
  exact Int.ofNat_le.mp (by omega)

/-- Concrete non-unimodality witness:
for $u = ababba$ (`[false, true, false, true, true, false]`) and $z = bba$ with
$v = [true]$, $w = [true]$, $x = [false]$, `qCauchyMinorPoly u v w x` equals
$q^{13} + q^{12} + q^{10}$. -/
theorem qCauchyMinorPoly_ababba_bba :
    qCauchyMinorPoly [false, true, false, true, true, false] [true] [true] [false] =
      Polynomial.X ^ 13 + Polynomial.X ^ 12 + Polynomial.X ^ 10 := by
  rw [qCauchyMinorPoly_def]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    Nat.add_one_sub_one, tsub_self, triNat_def, Nat.zero_div, zero_add,
    Nat.mul_one, Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd]
  simp only [qBinomialInt_cons_cons, qBinomialInt_nil_right, qBinomialInt_nil_cons]
  norm_num [qBinomialInt_cons_cons]; ring

/-- Non-unimodality coefficients of `qCauchyMinorPoly ababba [b] [b] [a]`: coefficients at degrees
$10$, $11$, and $12$ are $1$, $0$, and $1$, respectively. -/
theorem qCauchyMinorPoly_ababba_bba_coeffs :
    (qCauchyMinorPoly
        [false, true, false, true, true, false] [true] [true] [false]).coeff 10 = 1 ∧
    (qCauchyMinorPoly
        [false, true, false, true, true, false] [true] [true] [false]).coeff 11 = 0 ∧
    (qCauchyMinorPoly
        [false, true, false, true, true, false] [true] [true] [false]).coeff 12 = 1 := by
  rw [qCauchyMinorPoly_ababba_bba]; simp [Polynomial.coeff_X_pow]

end CauchyInequality

/-! ### Dual $q$-Cauchy inequality -/

section DualCauchy

private lemma drop_take_append_take {α : Type*} (w : List α) {i j : ℕ} (hij : i ≤ j) :
    w.take i ++ (w.drop i).take (j - i) = w.take j := by
  have h1 : (w.take j).take i = w.take i := by rw [List.take_take, min_eq_left hij]
  have h2 : (w.take j).drop i = (w.drop i).take (j - i) := by rw [List.drop_take]
  rw [← h1, ← h2, List.take_append_drop]

private lemma drop_take_append_drop {α : Type*} (w : List α) {i j : ℕ} (hij : i ≤ j) :
    (w.drop i).take (j - i) ++ w.drop j = w.drop i := by
  rw [show w.drop j = (w.drop i).drop (j - i) by rw [List.drop_drop, show i + (j - i) = j by omega],
    List.take_append_drop]

private lemma dualCauchy_term_identity {α : Type*} [DecidableEq α] (x y z w : List α)
    {i j : ℕ} (hij : i ≤ j) (hjw : j ≤ w.length) :
    LaurentPolynomial.T
        ((i : ℤ) * ((y.length : ℤ) - ((w.length : ℤ) - i)) +
          (j : ℤ) * ((z.length : ℤ) - ((w.length : ℤ) - j))) *
        Polynomial.toLaurent (qBinomialInt x (w.take i)) *
        Polynomial.toLaurent (qBinomialInt y (w.drop i)) *
        Polynomial.toLaurent (qBinomialInt y (w.take j)) *
        Polynomial.toLaurent (qBinomialInt z (w.drop j)) -
      LaurentPolynomial.T
        ((i : ℤ) * ((y.length : ℤ) + (z.length : ℤ) - ((w.length : ℤ) - i)) +
          ((j : ℤ) - i) * ((z.length : ℤ) - (((w.length : ℤ) - i) - ((j : ℤ) - i)))) *
        Polynomial.toLaurent (qBinomialInt x (w.take i)) *
        Polynomial.toLaurent (qBinomialInt y ((w.drop i).take (j - i))) *
        Polynomial.toLaurent (qBinomialInt z (w.drop j)) *
        Polynomial.toLaurent (qBinomialInt y w) =
      LaurentPolynomial.T
          ((i : ℤ) * ((y.length : ℤ) - ((w.length : ℤ) - i)) +
            (j : ℤ) * ((z.length : ℤ) - ((w.length : ℤ) - j)) -
            ((triNat ((w.take j).length - 1) : ℤ) + (triNat ((w.drop i).length - 1) : ℤ))) *
        Polynomial.toLaurent (qBinomialInt x (w.take i)) *
        Polynomial.toLaurent (qBinomialInt z (w.drop j)) *
        Polynomial.toLaurent
          (qCauchyMinorPoly y (w.take i) ((w.drop i).take (j - i)) (w.drop j)) := by
  let v₀ := w.take i
  let w₀ := (w.drop i).take (j - i)
  let x₀ := w.drop j
  have hv₀w₀ : v₀ ++ w₀ = w.take j := drop_take_append_take w hij
  have hw₀x₀ : w₀ ++ x₀ = w.drop i := drop_take_append_drop w hij
  have hv₀w₀x₀ : v₀ ++ w₀ ++ x₀ = w := by rw [hv₀w₀, List.take_append_drop]
  have hlen_w : w₀.length = j - i := by simp [w₀, List.length_drop]; omega
  have hlen_vw : (v₀ ++ w₀).length = j := by rw [hv₀w₀]; simp; omega
  have hlen_wx : (w₀ ++ x₀).length = w.length - i := by rw [hw₀x₀]; simp [List.length_drop]
  have hexp_diff :
      ((triNat (w₀.length - 1) : ℤ) + (triNat ((v₀ ++ w₀ ++ x₀).length - 1) : ℤ)) -
        ((triNat ((v₀ ++ w₀).length - 1) : ℤ) + (triNat ((w₀ ++ x₀).length - 1) : ℤ)) =
        (i : ℤ) * ((w.length : ℤ) - (j : ℤ)) := by
    have htri := tri_cauchy_exponent (i : ℤ) ((j - i : ℕ) : ℤ) ((w.length - j : ℕ) : ℤ)
    rw [← tri_natCast_sub_one, ← tri_natCast_sub_one, ← tri_natCast_sub_one,
      ← tri_natCast_sub_one, hlen_w, hv₀w₀x₀, hlen_vw, hlen_wx]
    have h1 : (i : ℤ) + ((j - i : ℕ) : ℤ) - 1 = (j : ℤ) - 1 := by omega
    have h2 : ((j - i : ℕ) : ℤ) + ((w.length - j : ℕ) : ℤ) - 1 =
        ((w.length - i : ℕ) : ℤ) - 1 := by omega
    have h3 : (i : ℤ) + ((j - i : ℕ) : ℤ) + ((w.length - j : ℕ) : ℤ) - 1 =
        (w.length : ℤ) - 1 := by omega
    rw [h1, h2, h3] at htri
    rw [show (w.length : ℤ) - (j : ℤ) = ((w.length - j : ℕ) : ℤ) by omega]; linarith
  let E₁ : ℤ := (i : ℤ) * ((y.length : ℤ) - ((w.length : ℤ) - i)) +
    (j : ℤ) * ((z.length : ℤ) - ((w.length : ℤ) - j))
  let E₂ : ℤ := (i : ℤ) * ((y.length : ℤ) + (z.length : ℤ) - ((w.length : ℤ) - i)) +
    ((j : ℤ) - i) * ((z.length : ℤ) - (((w.length : ℤ) - i) - ((j : ℤ) - i)))
  let S₁ : ℤ := (triNat ((v₀ ++ w₀).length - 1) : ℤ) + (triNat ((w₀ ++ x₀).length - 1) : ℤ)
  let S₂ : ℤ := (triNat (w₀.length - 1) : ℤ) + (triNat ((v₀ ++ w₀ ++ x₀).length - 1) : ℤ)
  have hE₂ : E₁ - S₁ + S₂ = E₂ := by
    calc E₁ - S₁ + S₂ = E₁ + (S₂ - S₁) := by ring
      _ = E₁ + (i : ℤ) * ((w.length : ℤ) - (j : ℤ)) := by rw [show S₂ - S₁ = _ from hexp_diff]
      _ = E₂ := by dsimp only [E₁, E₂]; ring
  have hS₁ : E₁ - S₁ + S₁ = E₁ := sub_add_cancel E₁ S₁
  have hS₁_rw :
      (triNat ((w.take j).length - 1) : ℤ) + (triNat ((w.drop i).length - 1) : ℤ) = S₁ := by
    dsimp only [S₁]; rw [hv₀w₀, hw₀x₀]
  have hS₁_nat :
      ((triNat ((List.take j w).length - 1) + triNat ((List.drop i w).length - 1) : ℕ) : ℤ) =
        S₁ := by
    dsimp only [S₁]; rw [hv₀w₀, hw₀x₀]; push_cast; rfl
  have hS₂_nat : ((triNat (w₀.length - 1) + triNat (w.length - 1) : ℕ) : ℤ) = S₂ := by
    dsimp only [S₂]; rw [hv₀w₀x₀]; push_cast; rfl
  change LaurentPolynomial.T E₁ * Polynomial.toLaurent (qBinomialInt x v₀) *
      Polynomial.toLaurent (qBinomialInt y (w.drop i)) *
      Polynomial.toLaurent (qBinomialInt y (w.take j)) *
      Polynomial.toLaurent (qBinomialInt z x₀) -
    LaurentPolynomial.T E₂ * Polynomial.toLaurent (qBinomialInt x v₀) *
      Polynomial.toLaurent (qBinomialInt y w₀) *
      Polynomial.toLaurent (qBinomialInt z x₀) *
      Polynomial.toLaurent (qBinomialInt y w) =
    LaurentPolynomial.T (E₁ - ((triNat ((w.take j).length - 1) : ℤ) +
      (triNat ((w.drop i).length - 1) : ℤ))) *
      Polynomial.toLaurent (qBinomialInt x v₀) * Polynomial.toLaurent (qBinomialInt z x₀) *
      Polynomial.toLaurent (qCauchyMinorPoly y v₀ w₀ x₀)
  rw [hS₁_rw, qCauchyMinorPoly_def, map_sub, map_mul, map_mul, map_mul, map_mul,
    Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, hv₀w₀, hw₀x₀,
    show List.take j w ++ x₀ = w from List.take_append_drop j w, hS₁_nat, hS₂_nat, mul_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [show LaurentPolynomial.T (E₁ - S₁) * Polynomial.toLaurent (qBinomialInt x v₀) *
        Polynomial.toLaurent (qBinomialInt z x₀) * (LaurentPolynomial.T S₁ *
          Polynomial.toLaurent (qBinomialInt y (w.take j)) *
          Polynomial.toLaurent (qBinomialInt y (w.drop i))) =
        (LaurentPolynomial.T (E₁ - S₁) * LaurentPolynomial.T S₁) *
          Polynomial.toLaurent (qBinomialInt x v₀) *
          Polynomial.toLaurent (qBinomialInt y (w.drop i)) *
          Polynomial.toLaurent (qBinomialInt y (w.take j)) *
          Polynomial.toLaurent (qBinomialInt z x₀) by ring,
      ← LaurentPolynomial.T_add, hS₁]
  · rw [show LaurentPolynomial.T (E₁ - S₁) * Polynomial.toLaurent (qBinomialInt x v₀) *
        Polynomial.toLaurent (qBinomialInt z x₀) * (LaurentPolynomial.T S₂ *
          Polynomial.toLaurent (qBinomialInt y w₀) * Polynomial.toLaurent (qBinomialInt y w)) =
        (LaurentPolynomial.T (E₁ - S₁) * LaurentPolynomial.T S₂) *
          Polynomial.toLaurent (qBinomialInt x v₀) * Polynomial.toLaurent (qBinomialInt y w₀) *
          Polynomial.toLaurent (qBinomialInt z x₀) * Polynomial.toLaurent (qBinomialInt y w) by
        ring,
      ← LaurentPolynomial.T_add, hE₂]

/-- Dual $q$-Cauchy inequality: for all words `x, y, z, w`, the difference
$\binom{xy}{w}_q \binom{yz}{w}_q - \binom{xyz}{w}_q \binom{y}{w}_q$ has nonnegative
integer coefficients. -/
theorem isNonnegPoly_dualCauchy {α : Type*} [DecidableEq α] (x y z w : List α) :
    IsNonnegPoly (qBinomialInt (x ++ y) w * qBinomialInt (y ++ z) w -
      qBinomialInt (x ++ y ++ z) w * qBinomialInt y w) := by
  rw [← isNonnegLaurent_toLaurent_iff, map_sub, map_mul, map_mul]
  let W := w.length
  let termL : Fin (W + 1) → Fin (W + 1) → LaurentPolynomial ℤ := fun i j ↦
    LaurentPolynomial.T ((i : ℤ) * ((y.length : ℤ) - ((W : ℤ) - i)) +
        (j : ℤ) * ((z.length : ℤ) - ((W : ℤ) - j))) *
      Polynomial.toLaurent (qBinomialInt x (w.take i)) *
      Polynomial.toLaurent (qBinomialInt y (w.drop i)) *
      Polynomial.toLaurent (qBinomialInt y (w.take j)) *
      Polynomial.toLaurent (qBinomialInt z (w.drop j))
  let termR : Fin (W + 1) → Fin (W + 1) → LaurentPolynomial ℤ := fun i j ↦
    LaurentPolynomial.T ((i : ℤ) * ((y.length : ℤ) + (z.length : ℤ) - ((W : ℤ) - i)) +
        ((j : ℤ) - i) * ((z.length : ℤ) - (((W : ℤ) - i) - ((j : ℤ) - i)))) *
      Polynomial.toLaurent (qBinomialInt x (w.take i)) *
      Polynomial.toLaurent (qBinomialInt y ((w.drop i).take ((j : ℕ) - (i : ℕ)))) *
      Polynomial.toLaurent (qBinomialInt z (w.drop j)) *
      Polynomial.toLaurent (qBinomialInt y w)
  have hLHS :
      Polynomial.toLaurent (qBinomialInt (x ++ y) w) *
        Polynomial.toLaurent (qBinomialInt (y ++ z) w) =
        ∑ i : Fin (W + 1), ∑ j : Fin (W + 1), termL i j := by
    rw [toLaurent_qBinomialInt_append x y w, toLaurent_qBinomialInt_append y z w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [termL]; rw [LaurentPolynomial.T_add]; ring
  have hRHS :
      Polynomial.toLaurent (qBinomialInt (x ++ y ++ z) w) *
        Polynomial.toLaurent (qBinomialInt y w) =
        ∑ i : Fin (W + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (W + 1) ↦ i ≤ j), termR i j := by
    rw [List.append_assoc, toLaurent_qBinomialInt_append x (y ++ z) w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toLaurent_qBinomialInt_append y z (w.drop i), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij'
      (fun k _ ↦ ⟨(i : ℕ) + (k : ℕ), by
        have hk : (k : ℕ) < (w.drop i).length + 1 := k.isLt
        have hi : (i : ℕ) ≤ W := Nat.lt_succ_iff.mp i.isLt
        simp only [List.length_drop] at hk; omega⟩)
      (fun j hj ↦ ⟨(j : ℕ) - (i : ℕ), by
        have hle : i ≤ j := (Finset.mem_filter.mp hj).2
        have hj_lt : (j : ℕ) < W + 1 := j.isLt
        simp only [List.length_drop]; omega⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    · intro _ _; exact Finset.mem_univ _
    · intro k _; apply Fin.ext; dsimp; omega
    · intro j hj; have hle : i ≤ j := (Finset.mem_filter.mp hj).2; apply Fin.ext; dsimp; omega
    · intro k _
      have hi : (i : ℕ) ≤ W := Nat.lt_succ_iff.mp i.isLt
      have hk : (k : ℕ) < (w.drop i).length + 1 := k.isLt
      have hdrop_len : ((w.drop i).length : ℤ) = (W : ℤ) - (i : ℤ) := by
        simp only [List.length_drop]; omega
      have hdrop_drop : (w.drop (i : ℕ)).drop (k : ℕ) = w.drop ((i : ℕ) + (k : ℕ)) := by
        rw [List.drop_drop, add_comm]
      have hsub : (((⟨(i : ℕ) + (k : ℕ), by
          simp only [List.length_drop] at hk; omega⟩ : Fin (W + 1)) : ℕ) : ℤ) - (i : ℤ) =
          (k : ℤ) := by dsimp; omega
      have hsub_nat : ((⟨(i : ℕ) + (k : ℕ), by
          simp only [List.length_drop] at hk; omega⟩ : Fin (W + 1)) : ℕ) - (i : ℕ) =
          (k : ℕ) := by dsimp; omega
      dsimp only [termR]
      rw [hdrop_len, hdrop_drop, hsub, hsub_nat, List.length_append, Nat.cast_add,
        LaurentPolynomial.T_add]; ring
  have hsplit :
      (∑ i : Fin (W + 1), ∑ j : Fin (W + 1), termL i j) -
        (∑ i : Fin (W + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (W + 1) ↦ i ≤ j), termR i j) =
        (∑ i : Fin (W + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (W + 1) ↦ i ≤ j), (termL i j - termR i j)) +
        (∑ i : Fin (W + 1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin (W + 1) ↦ ¬ i ≤ j), termL i j) := by
    have hL_split :
        (∑ i : Fin (W + 1), ∑ j : Fin (W + 1), termL i j) =
          (∑ i : Fin (W + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin (W + 1) ↦ i ≤ j), termL i j) +
          (∑ i : Fin (W + 1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin (W + 1) ↦ ¬ i ≤ j), termL i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (W + 1) ↦ i ≤ j)
        (termL i)).symm
    rw [hL_split, add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_sub_distrib]
  rw [hLHS, hRHS, hsplit]
  refine IsNonnegLaurent.add ?_ ?_
  · refine isNonnegLaurent_sum Finset.univ _ fun i _ ↦ isNonnegLaurent_sum _ _ fun j hj ↦ ?_
    rw [dualCauchy_term_identity x y z w (Finset.mem_filter.mp hj).2 (Nat.lt_succ_iff.mp j.isLt)]
    exact (((isNonnegLaurent_T _).mul (isNonnegPoly_qBinomialInt _ _).toLaurent).mul
      (isNonnegPoly_qBinomialInt _ _).toLaurent).mul
      (isNonnegPoly_qCauchyMinorPoly _ _ _ _).toLaurent
  · refine isNonnegLaurent_sum Finset.univ _ fun i _ ↦ isNonnegLaurent_sum _ _ fun j _ ↦ ?_
    exact ((((isNonnegLaurent_T _).mul (isNonnegPoly_qBinomialInt _ _).toLaurent).mul
      (isNonnegPoly_qBinomialInt _ _).toLaurent).mul
      (isNonnegPoly_qBinomialInt _ _).toLaurent).mul (isNonnegPoly_qBinomialInt _ _).toLaurent

/-- Classical $q = 1$ dual Cauchy inequality for word binomial coefficients:
$\binom{xyz}{w} \binom{y}{w} \le \binom{xy}{w} \binom{yz}{w}$. -/
theorem dualCauchy_qBinomialEval_one {α : Type*} [DecidableEq α] (x y z w : List α) :
    qBinomialEval (1 : ℕ) (x ++ y ++ z) w * qBinomialEval (1 : ℕ) y w ≤
      qBinomialEval (1 : ℕ) (x ++ y) w * qBinomialEval (1 : ℕ) (y ++ z) w := by
  have hnonneg := (isNonnegPoly_dualCauchy x y z w).eval_nonneg zero_le_one
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, qBinomialInt_eval_one] at hnonneg
  exact Int.ofNat_le.mp (by omega)

end DualCauchy

end Papers.arxiv_2402_05657
