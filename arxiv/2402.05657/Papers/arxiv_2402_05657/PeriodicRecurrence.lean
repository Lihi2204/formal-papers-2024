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

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2402_05657.ParikhMatrix
public import Papers.arxiv_2402_05657.PrefixSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum

/-!
# Periodic Word Powers, Rational Generating Series, and Linear Recurrences (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms Section 3.2 of Renard, Rigo, and Whiteland
(*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*, `arXiv:2402.05657`),
establishing the shift-product factorization of $\mathcal{P}_z(u^n)$, the constructive rational
decomposition of $\binom{u^n}{z}_q$ and its formal power series limit $\mathfrak{s}_{\mathbf{u},z}$,
linear recurrence relations with polynomial and integer coefficients generalizing Salomaa's
theorem, and the complete worked benchmark examples for $u = 0110$ and $z = 01$.

## Main declarations

- `Papers.arxiv_2402_05657.wordPow`, `Papers.arxiv_2402_05657.parikhMatrixOver_wordPow`,
  `Papers.arxiv_2402_05657.cor_matH`, `Papers.arxiv_2402_05657.cor_matH_int`:
  finite word powers $u^n$ and shifted Hadamard product factorizations of $\mathcal{P}_z(u^n)$.
- `Papers.arxiv_2402_05657.parikhLastCol`, `Papers.arxiv_2402_05657.parikhLastCol_succ`,
  `Papers.arxiv_2402_05657.IsCyclotomicBlockProd`, `Papers.arxiv_2402_05657.unzRatTerms`,
  `Papers.arxiv_2402_05657.thm_unz`, `Papers.arxiv_2402_05657.thm_unz_qBinomialInt`,
  `Papers.arxiv_2402_05657.tendsto_qBinomial_wordPow`,
  `Papers.arxiv_2402_05657.thm_unz_joint`, `Papers.arxiv_2402_05657.thm_unz_series`:
  last-column recurrence, constructive cyclotomic-block rational decomposition of $\binom{u^n}{z}_q$
  in `FractionRing (Polynomial ℤ)`, convergence in `PowerSeries.WithPiTopology`, and rational unit
  representation of $\mathfrak{s}_{\mathbf{u}, z}$ in `PowerSeries ℤ`.
- `Papers.arxiv_2402_05657.elemSymmQPow`, `Papers.arxiv_2402_05657.lem_rec`,
  `Papers.arxiv_2402_05657.recCoeffExt`, `Papers.arxiv_2402_05657.cor_rec_repaired`,
  `Papers.arxiv_2402_05657.cor_rec_repaired_rat`,
  `Papers.arxiv_2402_05657.cor_rec_printed_false`,
  `Papers.arxiv_2402_05657.cor_gen_sal`, `Papers.arxiv_2402_05657.cor_gen_sal_eval_one`:
  elementary symmetric $q$-power polynomials $\mathfrak{D}_k$, linear recurrences for exponential
  and partial geometric sums, counterexample to the printed index in Corollary 3.11, and
  polynomial and constant-coefficient linear recurrences for $(\binom{u^n}{z}_q)_{n \ge 0}$ and
  $(\binom{u^n}{z})_{n \ge 0}$.
- `Papers.arxiv_2402_05657.u0110`, `Papers.arxiv_2402_05657.z01`,
  `Papers.arxiv_2402_05657.exa_powunz_parikhMatrix`,
  `Papers.arxiv_2402_05657.exa_powunz_qBinomialInt_one`,
  `Papers.arxiv_2402_05657.exa_powunz_closed_form`,
  `Papers.arxiv_2402_05657.exa_powunz_poly_recurrence`,
  `Papers.arxiv_2402_05657.exa_powunz_eval_one`,
  `Papers.arxiv_2402_05657.exa_powunz_first_eleven`,
  `Papers.arxiv_2402_05657.exa_powunz_int_recurrence`,
  `Papers.arxiv_2402_05657.exa_powunz_series_eq`,
  `Papers.arxiv_2402_05657.exa_powunz_coeff_recurrence`:
  worked benchmark examples for $u = 0110$ and $z = 01$.

## Source correspondence

- `parikh.tex`:
  - Section 3.2 (Corollary 3.7, lines 854–866):
    `wordPow`, `parikhMatrixOver_wordPow_succ`, `parikhMatrix_wordPow_succ`,
    `parikhMatrixInt_wordPow_succ`, `parikhMatrixOver_wordPow`, `cor_matH`, `cor_matH_int`.
  - Section 3.2 (Theorem 3.8, lines 868–934):
    `parikhLastCol`, `parikhLastCol_succ`, `IsCyclotomicBlockProd`, `unzRatTerms`, `thm_unz`,
    `thm_unz_qBinomialInt`, `tendsto_qBinomial_wordPow`, `tendsto_qBinomialInt_wordPow`,
    `thm_unz_joint`, `thm_unz_series`.
  - Section 3.2 (Example 3.9, lines 936–977):
    `u0110`, `z01`, `exaPowunzDenom`, `exa_powunz_parikhMatrix`, `exa_powunz_qBinomialInt_one`,
    `exa_powunz_closed_form`, `exa_powunz_denom_expand`, `exa_powunz_series_eq`,
    `exa_powunz_coeff_recurrence`.
  - Section 3.2 (Lemma 3.10, lines 981–991):
    `elemSymmQPow`, `lem_rec`.
  - Section 3.2 (Corollary 3.11, lines 993–1004):
    `recCoeffExt`, `cor_rec_repaired`, `cor_rec_repaired_rat`, `cor_rec_printed_false`.
  - Section 3.2 (Corollary 3.12, lines 1006–1010):
    `cor_gen_sal`, `cor_gen_sal_eval_one`.
  - Section 3.2 (Example 3.13, lines 1012–1018):
    `exa_powunz_poly_recurrence`, `exa_powunz_eval_one`, `exa_powunz_first_eleven`,
    `exa_powunz_int_recurrence`.

## Formalization Notes

- In `parikh.tex`, Section 3.2, Corollary 3.11 (
  line 998), the recurrence for $p_n = \sum_{j=1}^s R_j(q) \sum_{i=0}^n q^{c_j i}$ is printed
  with ascending index $p_{n+k}$ instead of descending index $p_{n+s+1-k}$. Under the standing
  assumptions ($s = 2$, pairwise distinct $c = (4, 8)$, $R_1 = R_2 = 1$), at $n = 0$ the printed
  right-hand side has degree $36$ whereas $p_3$ has degree $24$, and fails already at $q = 2$
  (`cor_rec_printed_false`). Replacing $p_{n+k}$ by $p_{n+s+1-k}$ (matching line 1014) yields the
  valid recurrence proved in `cor_rec_repaired` and `cor_rec_repaired_rat`.
-/

public section

namespace Papers.arxiv_2402_05657

open scoped Matrix PowerSeries.WithPiTopology

/-! ### Finite word powers and shifted Hadamard product factorization -/

section WordPowers

/-- The $n$-fold concatenation power $u^n$ of a finite word $u$. -/
def wordPow {α : Type*} (u : List α) (n : ℕ) : List α :=
  (List.replicate n u).flatten

/-- Definitional unfolding of `wordPow`. -/
lemma wordPow_def {α : Type*} (u : List α) (n : ℕ) :
    wordPow u n = (List.replicate n u).flatten := by rfl

@[simp, grind =] lemma wordPow_zero {α : Type*} (u : List α) : wordPow u 0 = [] := by rfl

lemma wordPow_one {α : Type*} (u : List α) : wordPow u 1 = u := by simp [wordPow_def]

@[simp, grind =]
lemma wordPow_succ {α : Type*} (u : List α) (n : ℕ) :
    wordPow u (n + 1) = u ++ wordPow u n := by simp [wordPow_def, List.replicate_succ]

/-- Addition of exponents in `wordPow` corresponds to word concatenation. -/
lemma wordPow_add {α : Type*} (u : List α) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

@[simp, grind =]
lemma wordPow_nil {α : Type*} (n : ℕ) : wordPow ([] : List α) n = [] := by
  induction n with | zero => rfl | succ n ih => simp [ih]

@[simp, grind =]
lemma length_wordPow {α : Type*} (u : List α) (n : ℕ) :
    (wordPow u n).length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, add_comm]

/-- The length-$(n |u|)$ left prefix of $\cdots uuu$ equals `wordPow u n`. -/
theorem leftPrefix_periodicLeftWord_eq_wordPow {α : Type*} (u : List α) (hu : u ≠ []) (n : ℕ) :
    leftPrefix (periodicLeftWord u hu) (n * u.length) = wordPow u n := by
  rw [leftPrefix_periodicLeftWord_mul, wordPow_def]

/-- Step identity $\mathcal{P}_z(u^{n+1}) = H_{z, n|u|}(u) \cdot \mathcal{P}_z(u^n)$ over any
semiring $R$. -/
theorem parikhMatrixOver_wordPow_succ {α R : Type*} [DecidableEq α] [Semiring R] (q : R)
    (z u : List α) (n : ℕ) :
    parikhMatrixOver q z (wordPow u (n + 1)) =
      hMatrixOver q z u (n * u.length) * parikhMatrixOver q z (wordPow u n) := by
  rw [wordPow_succ, parikhMatrixOver_append, length_wordPow]

/-- Step identity $\mathcal{P}_z(u^{n+1}) = H_{z, n|u|}(u) \cdot \mathcal{P}_z(u^n)$ over
$\mathbb{N}[q]$. -/
theorem parikhMatrix_wordPow_succ {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhMatrix z (wordPow u (n + 1)) =
      hMatrix z u (n * u.length) * parikhMatrix z (wordPow u n) := by
  simp only [parikhMatrix_def, hMatrix_eq_hMatrixOver]
  exact parikhMatrixOver_wordPow_succ (Polynomial.X : Polynomial ℕ) z u n

/-- Step identity $\mathcal{P}_z(u^{n+1}) = H_{z, n|u|}(u) \cdot \mathcal{P}_z(u^n)$ over
$\mathbb{Z}[q]$. -/
theorem parikhMatrixInt_wordPow_succ {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhMatrixInt z (wordPow u (n + 1)) =
      hMatrixInt z u (n * u.length) * parikhMatrixInt z (wordPow u n) := by
  simp only [parikhMatrixInt_def, hMatrixInt_eq_hMatrixOver]
  exact parikhMatrixOver_wordPow_succ (Polynomial.X : Polynomial ℤ) z u n

/-- Shifted Hadamard product factorization of $\mathcal{P}_z(u^n)$ over any semiring $R$:
$\mathcal{P}_z(u^n) = H_{z, (n-1)|u|}(u) \cdots H_{z, |u|}(u) \cdot H_{z, 0}(u)$. -/
theorem parikhMatrixOver_wordPow {α R : Type*} [DecidableEq α] [Semiring R] (q : R)
    (z u : List α) (n : ℕ) :
    parikhMatrixOver q z (wordPow u n) =
      ((List.finRange n).map fun i : Fin n ↦
        hMatrixOver q z u ((n - 1 - (i : ℕ)) * u.length)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [parikhMatrixOver_wordPow_succ, ih, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map]
    simp only [Fin.val_zero, Nat.add_sub_cancel_right, tsub_zero]; congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Fin.val_succ]; congr 2; omega

/-- Shifted Hadamard product factorization of $\mathcal{P}_z(u^n)$ over $\mathbb{N}[q]$:
$\mathcal{P}_z(u^n) = H_{z, (n-1)|u|}(u) \cdots H_{z, |u|}(u) \cdot H_{z, 0}(u)$. -/
theorem cor_matH {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhMatrix z (wordPow u n) =
      ((List.finRange n).map fun i : Fin n ↦ hMatrix z u ((n - 1 - (i : ℕ)) * u.length)).prod := by
  rw [parikhMatrix_def]; simp [hMatrix_eq_hMatrixOver, parikhMatrixOver_wordPow]

/-- Shifted Hadamard product factorization of $\mathcal{P}_z(u^n)$ over $\mathbb{Z}[q]$:
$\mathcal{P}_z(u^n) = H_{z, (n-1)|u|}(u) \cdots H_{z, |u|}(u) \cdot H_{z, 0}(u)$. -/
theorem cor_matH_int {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhMatrixInt z (wordPow u n) =
      ((List.finRange n).map fun i : Fin n ↦
        hMatrixInt z u ((n - 1 - (i : ℕ)) * u.length)).prod := by
  rw [parikhMatrixInt_def]; simp [hMatrixInt_eq_hMatrixOver, parikhMatrixOver_wordPow]

end WordPowers

/-! ### Rational decomposition of $\binom{u^n}{z}_q$ and limit formal power series -/

section RationalDecomposition

/-- The last column $\overrightarrow{p_n}$ of $\mathcal{P}_z(u^n)$ over $\mathbb{Z}[q]$. -/
noncomputable def parikhLastCol {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    Fin (z.length + 1) → Polynomial ℤ :=
  fun i ↦ parikhMatrixInt z (wordPow u n) i (Fin.last z.length)

/-- Definitional unfolding of `parikhLastCol`. -/
lemma parikhLastCol_def {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhLastCol z u n = fun i ↦ parikhMatrixInt z (wordPow u n) i (Fin.last z.length) := by rfl

@[simp, grind =]
lemma parikhLastCol_apply {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ)
    (i : Fin (z.length + 1)) :
    parikhLastCol z u n i = parikhMatrixInt z (wordPow u n) i (Fin.last z.length) := by rfl

/-- At $n = 0$, $\overrightarrow{p_0}$ has $1$ in the last position and $0$ elsewhere. -/
lemma parikhLastCol_zero {α : Type*} [DecidableEq α] (z u : List α) (i : Fin (z.length + 1)) :
    parikhLastCol z u 0 i = if i = Fin.last z.length then 1 else 0 := by
  simp [parikhLastCol_apply, Matrix.one_apply]

/-- The bottom entry of $\overrightarrow{p_n}$ equals $1$ for every $n$. -/
lemma parikhLastCol_last {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhLastCol z u n (Fin.last z.length) = 1 := by
  rw [parikhLastCol_apply, parikhMatrixInt_def, parikhMatrixOver_apply_diag]

/-- For $i < |z|$, the $i$-th entry of $\overrightarrow{p_n}$ equals
$q^{\mathsf{s}(|z| - i - 1)} \binom{u^n}{z_{i+1} \cdots z_{|z|}}_q$. -/
theorem parikhLastCol_of_lt {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ)
    {i : Fin (z.length + 1)} (hi : i < Fin.last z.length) :
    parikhLastCol z u n i =
      Polynomial.X ^ triNat (z.length - (i : ℕ) - 1) *
        qBinomialInt (wordPow u n) (z.drop (i : ℕ)) := by
  rw [parikhLastCol_apply, parikhMatrixInt_apply_of_lt z (wordPow u n) hi, Fin.val_last,
    List.take_of_length_le (by simp)]

/-- When $z$ is non-empty, the top entry of $\overrightarrow{p_n}$ equals
$q^{\mathsf{s}(|z| - 1)} \binom{u^n}{z}_q$. -/
theorem parikhLastCol_zero_idx {α : Type*} [DecidableEq α] {z : List α} (hz : z ≠ [])
    (u : List α) (n : ℕ) :
    parikhLastCol z u n 0 =
      Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u n) z := by
  rw [parikhLastCol_of_lt z u n (Fin.lt_def.mpr (List.length_pos_iff.mpr hz))]; simp

/-- Matrix-vector recurrence $\overrightarrow{p_{n+1}} = H_{z, n|u|}(u) \cdot \overrightarrow{p_n}$
for the last column of $\mathcal{P}_z(u^n)$. -/
theorem parikhLastCol_succ {α : Type*} [DecidableEq α] (z u : List α) (n : ℕ) :
    parikhLastCol z u (n + 1) = hMatrixInt z u (n * u.length) *ᵥ parikhLastCol z u n := by
  ext i; simp only [parikhLastCol_apply, parikhMatrixInt_wordPow_succ, Matrix.mulVec, dotProduct,
    Matrix.mul_apply]

/-- Predicate asserting that $D \in \mathbb{Z}[q]$ is a product of at most $k$ factors of the form
$1 - q^{t L}$ with $t \ge 1$. -/
def IsCyclotomicBlockProd (L k : ℕ) (D : Polynomial ℤ) : Prop :=
  ∃ ts : List ℕ, ts.length ≤ k ∧ (∀ t ∈ ts, 0 < t) ∧
    D = (ts.map fun t ↦ (1 - Polynomial.X ^ (t * L) : Polynomial ℤ)).prod

/-- Definitional unfolding of `IsCyclotomicBlockProd`. -/
lemma IsCyclotomicBlockProd_def (L k : ℕ) (D : Polynomial ℤ) :
    IsCyclotomicBlockProd L k D =
      (∃ ts : List ℕ, ts.length ≤ k ∧ (∀ t ∈ ts, 0 < t) ∧
        D = (ts.map fun t ↦ (1 - Polynomial.X ^ (t * L) : Polynomial ℤ)).prod) := by rfl

@[simp, grind =]
lemma isCyclotomicBlockProd_iff (L k : ℕ) (D : Polynomial ℤ) :
    IsCyclotomicBlockProd L k D ↔
      ∃ ts : List ℕ, ts.length ≤ k ∧ (∀ t ∈ ts, 0 < t) ∧
        D = (ts.map fun t ↦ (1 - Polynomial.X ^ (t * L) : Polynomial ℤ)).prod := by rfl

/-- The constant polynomial $1$ satisfies `IsCyclotomicBlockProd L k 1` for every $L, k$. -/
lemma IsCyclotomicBlockProd.one (L k : ℕ) : IsCyclotomicBlockProd L k 1 :=
  ⟨[], Nat.zero_le k, by simp, by simp⟩

/-- A single factor $1 - q^{t L}$ with $t > 0$ satisfies `IsCyclotomicBlockProd L 1`. -/
lemma IsCyclotomicBlockProd.single {L t : ℕ} (ht : 0 < t) :
    IsCyclotomicBlockProd L 1 (1 - Polynomial.X ^ (t * L)) :=
  ⟨[t], le_rfl, by simp [ht], by simp⟩

/-- Monotonicity of `IsCyclotomicBlockProd` in the factor-count bound $k$. -/
lemma IsCyclotomicBlockProd.mono {L k₁ k₂ : ℕ} {D : Polynomial ℤ}
    (h : IsCyclotomicBlockProd L k₁ D) (hle : k₁ ≤ k₂) : IsCyclotomicBlockProd L k₂ D := by
  rcases h with ⟨ts, hlen, hpos, rfl⟩; exact ⟨ts, hlen.trans hle, hpos, rfl⟩

/-- Closure of `IsCyclotomicBlockProd` under multiplication, adding factor bounds $k_1 + k_2$. -/
lemma IsCyclotomicBlockProd.mul {L k₁ k₂ : ℕ} {D₁ D₂ : Polynomial ℤ}
    (h₁ : IsCyclotomicBlockProd L k₁ D₁) (h₂ : IsCyclotomicBlockProd L k₂ D₂) :
    IsCyclotomicBlockProd L (k₁ + k₂) (D₁ * D₂) := by
  rcases h₁ with ⟨ts₁, hlen₁, hpos₁, rfl⟩; rcases h₂ with ⟨ts₂, hlen₂, hpos₂, rfl⟩
  refine ⟨ts₁ ++ ts₂, by rw [List.length_append]; exact Nat.add_le_add hlen₁ hlen₂,
    fun t ht ↦ (List.mem_append.mp ht).elim (hpos₁ t) (hpos₂ t),
    by rw [List.map_append, List.prod_append]⟩

private lemma coeff_zero_one_sub_X_pow {m : ℕ} (hm : 0 < m) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ m).coeff 0 = 1 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]; simp [hm.ne]

private lemma one_sub_X_pow_ne_zero {m : ℕ} (hm : 0 < m) :
    (1 - (Polynomial.X : Polynomial ℤ) ^ m) ≠ 0 := fun h ↦ by
  have hc := coeff_zero_one_sub_X_pow hm; rw [h, Polynomial.coeff_zero] at hc; exact zero_ne_one hc

/-- When $L > 0$, every polynomial satisfying `IsCyclotomicBlockProd L k D` has constant term
$1$. -/
lemma IsCyclotomicBlockProd.coeff_zero {L k : ℕ} {D : Polynomial ℤ} (hL : 0 < L)
    (h : IsCyclotomicBlockProd L k D) : D.coeff 0 = 1 := by
  rcases h with ⟨ts, -, hpos, rfl⟩; rw [← Polynomial.constantCoeff_apply]
  induction ts with
  | nil => simp
  | cons t ts' ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Polynomial.constantCoeff_apply,
      coeff_zero_one_sub_X_pow (Nat.mul_pos (hpos t (List.mem_cons_self ..)) hL), one_mul]
    exact ih fun s hs ↦ hpos s (List.mem_cons_of_mem _ hs)

/-- When $L > 0$, every polynomial satisfying `IsCyclotomicBlockProd L k D` is non-zero. -/
lemma IsCyclotomicBlockProd.ne_zero {L k : ℕ} {D : Polynomial ℤ} (hL : 0 < L)
    (h : IsCyclotomicBlockProd L k D) : D ≠ 0 := fun h0 ↦ by
  have hc := h.coeff_zero hL; rw [h0, Polynomial.coeff_zero] at hc; exact zero_ne_one hc

private lemma algebraMap_poly_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) :
    algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) P ≠ 0 :=
  (map_ne_zero_iff (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)))
    (IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ)))).mpr hP

/-- Constructive recursive list of rational-term triples $(N, D, c)$ computing the $j$-th entry
from the bottom of $\overrightarrow{p_n}$. -/
noncomputable def unzRatTerms {α : Type*} [DecidableEq α] (z u : List α) :
    ℕ → List (Polynomial ℤ × Polynomial ℤ × ℕ)
  | 0 => []
  | j + 1 =>
      let pref (k : ℕ) : Polynomial ℤ :=
        Polynomial.X ^ triNat (k - 1) * qBinomialInt u ((z.drop (z.length - (j + 1))).take k)
      (pref (j + 1), 1, j + 1) ::
        ((List.range j).flatMap fun k ↦
          (unzRatTerms z u (j - k)).flatMap fun t ↦
            let N' := pref (k + 1) * t.1
            let D' := t.2.1 * (1 - Polynomial.X ^ (t.2.2 * u.length))
            [(N', D', k + 1), (-N', D', t.2.2 + (k + 1))])

@[simp]
lemma unzRatTerms_zero {α : Type*} [DecidableEq α] (z u : List α) :
    unzRatTerms z u 0 = [] := by simp [unzRatTerms]

private lemma unzRatTerms_ne_nil {α : Type*} [DecidableEq α] (z u : List α) {j : ℕ} (hj : 0 < j) :
    unzRatTerms z u j ≠ [] := by cases j with | zero => omega | succ j => simp [unzRatTerms]

private lemma unzRatTerms_props {α : Type*} [DecidableEq α] (z u : List α) :
    ∀ j : ℕ, ∀ t ∈ unzRatTerms z u j,
      0 < t.2.2 ∧ IsCyclotomicBlockProd u.length (j - 1) t.2.1 := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => intro t ht; simp at ht
    | succ j =>
      intro t ht
      simp only [unzRatTerms, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        List.mem_range] at ht
      rcases ht with rfl | ⟨k, hk, s, hs, rfl | rfl⟩
      · exact ⟨Nat.succ_pos j, IsCyclotomicBlockProd.one u.length j⟩
      · obtain ⟨hsc, hsD⟩ := ih (j - k) (by omega) s hs
        exact ⟨Nat.succ_pos k,
          (hsD.mul (IsCyclotomicBlockProd.single (L := u.length) hsc)).mono (by omega)⟩
      · obtain ⟨hsc, hsD⟩ := ih (j - k) (by omega) s hs
        exact ⟨Nat.add_pos_left hsc (k + 1),
          (hsD.mul (IsCyclotomicBlockProd.single (L := u.length) hsc)).mono (by omega)⟩

private noncomputable def evalRatTerm (L n : ℕ) (t : Polynomial ℤ × Polynomial ℤ × ℕ) :
    FractionRing (Polynomial ℤ) :=
  let φ := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  (φ t.1 / φ t.2.1) * (φ (1 - Polynomial.X ^ (t.2.2 * n * L)) / φ (1 - Polynomial.X ^ (t.2.2 * L)))

private lemma geom_sum_qpow_rat {L c : ℕ} (hL : 0 < L) (hc : 0 < c) (n : ℕ) :
    (∑ r ∈ Finset.range n,
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (Polynomial.X ^ (c * r * L))) =
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (1 - Polynomial.X ^ (c * n * L)) /
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (1 - Polynomial.X ^ (c * L)) := by
  let φ := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  rw [eq_div_iff (algebraMap_poly_ne_zero (one_sub_X_pow_ne_zero (Nat.mul_pos hc hL)))]
  have hpoly : (∑ r ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ (c * r * L)) *
      (1 - Polynomial.X ^ (c * L)) = 1 - Polynomial.X ^ (c * n * L) := by
    have hpow : ∀ r : ℕ, (Polynomial.X : Polynomial ℤ) ^ (c * r * L) =
        ((Polynomial.X : Polynomial ℤ) ^ (c * L)) ^ r :=
      fun r ↦ by rw [← pow_mul, show c * L * r = c * r * L by ring]
    simp_rw [hpow]; rw [geom_sum_mul_neg, ← pow_mul, show c * L * n = c * n * L by ring]
  simpa [φ, map_mul, map_sum] using congrArg φ hpoly

private lemma geom_sum_shifted_diff_rat {L k c : ℕ} (hL : 0 < L) (hk : 0 < k) (hc : 0 < c)
    (P : Polynomial ℤ) (t : Polynomial ℤ × Polynomial ℤ × ℕ) (htc : t.2.2 = c) (n : ℕ) :
    (∑ r ∈ Finset.range n,
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
          (Polynomial.X ^ (k * r * L) * P) * evalRatTerm L r t) =
      evalRatTerm L n (P * t.1, t.2.1 * (1 - Polynomial.X ^ (c * L)), k) +
        evalRatTerm L n (-(P * t.1), t.2.1 * (1 - Polynomial.X ^ (c * L)), c + k) := by
  subst htc; let φ := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  have hstep : ∀ r : ℕ, φ (Polynomial.X ^ (k * r * L) * P) * evalRatTerm L r t =
      (φ (P * t.1) / φ (t.2.1 * (1 - Polynomial.X ^ (t.2.2 * L)))) *
        (φ (Polynomial.X ^ (k * r * L)) - φ (Polynomial.X ^ ((t.2.2 + k) * r * L))) := fun r ↦ by
    dsimp only [evalRatTerm, φ]
    have hmap : φ (Polynomial.X ^ (k * r * L)) * φ (1 - Polynomial.X ^ (t.2.2 * r * L)) =
        φ (Polynomial.X ^ (k * r * L)) - φ (Polynomial.X ^ ((t.2.2 + k) * r * L)) := by
      rw [← map_mul, mul_sub, mul_one, ← pow_add,
        show k * r * L + t.2.2 * r * L = (t.2.2 + k) * r * L by ring, map_sub]
    have hnum : φ (Polynomial.X ^ (k * r * L) * P) *
        (φ t.1 * φ (1 - Polynomial.X ^ (t.2.2 * r * L))) =
        φ (P * t.1) * (φ (Polynomial.X ^ (k * r * L)) *
          φ (1 - Polynomial.X ^ (t.2.2 * r * L))) := by simp only [φ, map_mul]; ring
    change φ (Polynomial.X ^ (k * r * L) * P) * ((φ t.1 / φ t.2.1) *
        (φ (1 - Polynomial.X ^ (t.2.2 * r * L)) / φ (1 - Polynomial.X ^ (t.2.2 * L)))) = _
    rw [div_mul_div_comm, ← mul_div_assoc, hnum, hmap,
      map_mul φ t.2.1 (1 - Polynomial.X ^ (t.2.2 * L))]
    ring
  rw [Finset.sum_congr rfl fun r _ ↦ hstep r, ← Finset.mul_sum, Finset.sum_sub_distrib,
    geom_sum_qpow_rat hL hk n, geom_sum_qpow_rat hL (Nat.add_pos_left hc k) n]
  dsimp only [evalRatTerm, φ]; simp only [map_neg]; ring

private lemma parikhLastCol_step_diff {α : Type*} [DecidableEq α] (z u : List α) {j : ℕ}
    (hj : j < z.length) (r : ℕ) :
    parikhLastCol z u (r + 1) ⟨z.length - (j + 1), by omega⟩ -
        parikhLastCol z u r ⟨z.length - (j + 1), by omega⟩ =
      Polynomial.X ^ ((j + 1) * r * u.length) *
          (Polynomial.X ^ triNat j * qBinomialInt u ((z.drop (z.length - (j + 1))).take (j + 1))) +
        ∑ k : Fin j, Polynomial.X ^ (((k : ℕ) + 1) * r * u.length) *
          (Polynomial.X ^ triNat (k : ℕ) *
            qBinomialInt u ((z.drop (z.length - (j + 1))).take ((k : ℕ) + 1))) *
          parikhLastCol z u r ⟨z.length - (j - (k : ℕ)), by omega⟩ := by
  let r₀ : Fin (z.length + 1) := ⟨z.length - (j + 1), by omega⟩
  rw [parikhLastCol_succ]
  change (∑ s : Fin (z.length + 1), hMatrixInt z u (r * u.length) r₀ s * parikhLastCol z u r s) -
      parikhLastCol z u r r₀ = _
  let S_hi : Finset (Fin (z.length + 1)) := Finset.univ.filter fun s ↦ r₀ < s
  have hsplit : (∑ s : Fin (z.length + 1),
        hMatrixInt z u (r * u.length) r₀ s * parikhLastCol z u r s) =
      parikhLastCol z u r r₀ +
        ∑ s ∈ S_hi, hMatrixInt z u (r * u.length) r₀ s * parikhLastCol z u r s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hMatrixInt_eq_hMatrixOver,
      hMatrixOver_apply_diag, one_mul]
    congr 1
    refine (Finset.sum_subset (fun s hs ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hs).2.ne', Finset.mem_univ s⟩) fun s hs hnot ↦ ?_).symm
    have hne : s ≠ r₀ := (Finset.mem_erase.mp hs).1
    have hle : ¬ r₀ < s := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hlt⟩)
    rw [hMatrixOver_apply_of_lt _ _ _ _ (lt_of_le_of_ne (not_lt.mp hle) hne), zero_mul]
  rw [hsplit, add_sub_cancel_left]
  let emb : Fin (j + 1) → Fin (z.length + 1) :=
    fun k ↦ ⟨z.length - (j + 1) + ((k : ℕ) + 1), by have := k.isLt; omega⟩
  have hbij : (∑ s ∈ S_hi, hMatrixInt z u (r * u.length) r₀ s * parikhLastCol z u r s) =
      ∑ k : Fin (j + 1), hMatrixInt z u (r * u.length) r₀ (emb k) *
        parikhLastCol z u r (emb k) := by
    refine Finset.sum_bij (fun s hs ↦ ⟨(s : ℕ) - (z.length - (j + 1)) - 1, by
        have hlt : z.length - (j + 1) < (s : ℕ) := (Finset.mem_filter.mp hs).2
        have := s.isLt; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        have h1 : z.length - (j + 1) < (s₁ : ℕ) := (Finset.mem_filter.mp hs₁).2
        have h2 : z.length - (j + 1) < (s₂ : ℕ) := (Finset.mem_filter.mp hs₂).2
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun k _ ↦ ⟨emb k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr (by dsimp [r₀, emb]; omega)⟩, Fin.ext (by dsimp [emb]; omega)⟩)
      fun s hs ↦ by
        have hlt : z.length - (j + 1) < (s : ℕ) := (Finset.mem_filter.mp hs).2
        rw [show emb ⟨(s : ℕ) - (z.length - (j + 1)) - 1, by have := s.isLt; omega⟩ = s from
          Fin.ext (by dsimp [emb]; omega)]
  rw [hbij, Fin.sum_univ_castSucc, add_comm]; congr 1
  · have hlast : emb (Fin.last j) = Fin.last z.length := Fin.ext (by dsimp [emb]; omega)
    have hlt : r₀ < Fin.last z.length := Fin.lt_def.mpr (by dsimp [r₀]; omega)
    rw [hlast, parikhLastCol_last, mul_one, hMatrixInt_apply_of_lt z u (r * u.length) hlt]
    have hsub : (Fin.last z.length : ℕ) - (r₀ : ℕ) = j + 1 := by dsimp [r₀]; omega
    rw [hsub, show (j + 1) * (r * u.length) + triNat (j + 1 - 1) =
        (j + 1) * r * u.length + triNat j by simp [mul_assoc], pow_add, mul_assoc]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_lt : (k : ℕ) < j := k.isLt
    have hemb : emb k.castSucc = ⟨z.length - (j - (k : ℕ)), by omega⟩ :=
      Fin.ext (by dsimp [emb]; omega)
    have hlt : r₀ < ⟨z.length - (j - (k : ℕ)), by omega⟩ := Fin.lt_def.mpr (by dsimp [r₀]; omega)
    rw [hemb, hMatrixInt_apply_of_lt z u (r * u.length) hlt]
    have hsub : z.length - (j - (k : ℕ)) - (r₀ : ℕ) = (k : ℕ) + 1 := by dsimp [r₀]; omega
    simp only [hsub, Nat.add_sub_cancel]
    rw [show ((k : ℕ) + 1) * (r * u.length) + triNat (k : ℕ) =
        ((k : ℕ) + 1) * r * u.length + triNat (k : ℕ) by ring, pow_add]
    dsimp only [r₀]; ring

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma list_sum_mul_left {α R : Type*} [Semiring R] (a : R) (l : List α) (g : α → R) :
    a * (l.map g).sum = (l.map fun x ↦ a * g x).sum := by
  induction l with | nil => simp | cons x l ih => simp [mul_add, ih]

private lemma list_range_map_sum {β : Type*} [AddCommMonoid β] (m : ℕ) (g : ℕ → β) :
    ((List.range m).map g).sum = ∑ k : Fin m, g (k : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

private lemma parikhLastCol_eq_unzRatTerms {α : Type*} [DecidableEq α] (z : List α)
    {u : List α} (hu : u ≠ []) :
    ∀ j : ℕ, 1 ≤ j → j ≤ z.length → ∀ n : ℕ,
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
          (parikhLastCol z u n ⟨z.length - j, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) =
        ((unzRatTerms z u j).map (evalRatTerm u.length n)).sum := by
  have hL : 0 < u.length := List.length_pos_iff.mpr hu
  let φ := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => intro hj1; omega
    | succ j₀ =>
      intro _ hjz n
      have hj₀ : j₀ < z.length := by omega
      let r₀ : Fin (z.length + 1) := ⟨z.length - (j₀ + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
      have hp0 : parikhLastCol z u 0 r₀ = 0 := by
        rw [parikhLastCol_zero, ite_eq_right_iff]
        intro h; have hv := congrArg Fin.val h; dsimp [r₀] at hv; omega
      have htele : parikhLastCol z u n r₀ =
          ∑ r ∈ Finset.range n, (parikhLastCol z u (r + 1) r₀ - parikhLastCol z u r r₀) := by
        induction n with
        | zero => rw [Finset.range_zero, Finset.sum_empty, hp0]
        | succ m ihm => rw [Finset.sum_range_succ, ← ihm]; ring
      let pref (k : ℕ) : Polynomial ℤ :=
        Polynomial.X ^ triNat (k - 1) * qBinomialInt u ((z.drop (z.length - (j₀ + 1))).take k)
      have hdiff_r : ∀ r : ℕ, φ (parikhLastCol z u (r + 1) r₀ - parikhLastCol z u r r₀) =
          φ (Polynomial.X ^ ((j₀ + 1) * r * u.length) * pref (j₀ + 1)) +
            ∑ k : Fin j₀, φ (Polynomial.X ^ (((k : ℕ) + 1) * r * u.length) * pref ((k : ℕ) + 1) *
              parikhLastCol z u r ⟨z.length - (j₀ - (k : ℕ)), by omega⟩) := fun r ↦ by
        dsimp only [r₀, pref]
        rw [parikhLastCol_step_diff z u hj₀ r, map_add, map_sum]; simp only [Nat.add_sub_cancel]
      change φ (parikhLastCol z u n r₀) = _
      rw [htele, map_sum, Finset.sum_congr rfl fun r _ ↦ hdiff_r r, Finset.sum_add_distrib,
        Finset.sum_comm]
      have hhead : (∑ r ∈ Finset.range n,
            φ (Polynomial.X ^ ((j₀ + 1) * r * u.length) * pref (j₀ + 1))) =
          evalRatTerm u.length n (pref (j₀ + 1), 1, j₀ + 1) := by
        simp_rw [map_mul]; rw [← Finset.sum_mul, geom_sum_qpow_rat hL (Nat.succ_pos j₀) n]
        dsimp only [evalRatTerm]; rw [map_one, div_one, mul_comm]
      have htail : (∑ k : Fin j₀, ∑ r ∈ Finset.range n,
            φ (Polynomial.X ^ (((k : ℕ) + 1) * r * u.length) * pref ((k : ℕ) + 1) *
              parikhLastCol z u r ⟨z.length - (j₀ - (k : ℕ)), by omega⟩)) =
          (((List.range j₀).flatMap fun k ↦
            (unzRatTerms z u (j₀ - k)).flatMap fun t ↦
              [(pref (k + 1) * t.1, t.2.1 * (1 - Polynomial.X ^ (t.2.2 * u.length)), k + 1),
               (-(pref (k + 1) * t.1), t.2.1 * (1 - Polynomial.X ^ (t.2.2 * u.length)),
                 t.2.2 + (k + 1))]).map (evalRatTerm u.length n)).sum := by
        rw [List.map_flatMap, list_sum_flatMap, list_range_map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_lt : (k : ℕ) < j₀ := k.isLt
        have hinner : ∀ r : ℕ,
            φ (Polynomial.X ^ (((k : ℕ) + 1) * r * u.length) * pref ((k : ℕ) + 1) *
                parikhLastCol z u r ⟨z.length - (j₀ - (k : ℕ)), by omega⟩) =
              ((unzRatTerms z u (j₀ - (k : ℕ))).map fun t ↦
                φ (Polynomial.X ^ (((k : ℕ) + 1) * r * u.length) * pref ((k : ℕ) + 1)) *
                  evalRatTerm u.length r t).sum := fun r ↦ by
          rw [map_mul, ih (j₀ - (k : ℕ)) (by omega) (by omega) (by omega) r, list_sum_mul_left]
        simp_rw [hinner]; clear hinner; rw [List.map_flatMap, list_sum_flatMap]
        set ts := unzRatTerms z u (j₀ - (k : ℕ)) with hts_def
        have hts_pos : ∀ t ∈ ts, 0 < t.2.2 :=
          fun t ht ↦ (unzRatTerms_props z u (j₀ - (k : ℕ)) t (hts_def ▸ ht)).1
        clear_value ts; clear hts_def
        induction ts with
        | nil => simp
        | cons t ts' iht =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          rw [iht (fun s hs ↦ hts_pos s (List.mem_cons_of_mem _ hs)),
            geom_sum_shifted_diff_rat hL (Nat.succ_pos (k : ℕ))
              (hts_pos t (List.mem_cons_self ..)) (pref ((k : ℕ) + 1)) t rfl n]
          simp [Nat.succ_eq_add_one, add_assoc]
      simp only [unzRatTerms, List.map_cons, List.sum_cons]
      exact congrArg₂ (· + ·) hhead htail

private lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (l : List α) (g : α → β) :
    (l.map g).sum = ∑ k : Fin l.length, g l[k] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change g a + ∑ k : Fin l.length, g l[k] = ∑ k : Fin (l.length + 1), g (a :: l)[k]
    rw [Fin.sum_univ_succ]; simp

/-- Constructive rational-function representation of $q^{\mathsf{s}(|z|-1)} \binom{u^n}{z}_q$ in
`FractionRing (Polynomial ℤ)` with cyclotomic-block denominators $(1 - q^{t|u|})$. -/
theorem thm_unz {α : Type*} [DecidableEq α] {u z : List α} (hu : u ≠ []) (hz : z ≠ []) :
    ∃ m : ℕ, 0 < m ∧
      ∃ (N D : Fin m → Polynomial ℤ) (c : Fin m → ℕ),
        (∀ k, 0 < c k) ∧
        (∀ k, IsCyclotomicBlockProd u.length (z.length - 1) (D k)) ∧
        ∀ n : ℕ,
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
              (Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u n) z) =
            ∑ k : Fin m,
              (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (N k) /
                algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (D k)) *
              (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                  (1 - Polynomial.X ^ (c k * n * u.length)) /
                algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                  (1 - Polynomial.X ^ (c k * u.length))) := by
  have hz_pos : 0 < z.length := List.length_pos_iff.mpr hz
  let ts := unzRatTerms z u z.length
  refine ⟨ts.length, List.length_pos_iff.mpr (unzRatTerms_ne_nil z u hz_pos),
    fun k ↦ (ts[k]).1, fun k ↦ (ts[k]).2.1, fun k ↦ (ts[k]).2.2,
    fun k ↦ (unzRatTerms_props z u z.length ts[k] (List.getElem_mem k.isLt)).1,
    fun k ↦ (unzRatTerms_props z u z.length ts[k] (List.getElem_mem k.isLt)).2, fun n ↦ ?_⟩
  have htop := parikhLastCol_eq_unzRatTerms z hu z.length hz_pos le_rfl n
  have h0 : (⟨z.length - z.length, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (z.length + 1)) =
      0 := Fin.ext (by simp)
  rw [h0, parikhLastCol_zero_idx hz u n] at htop
  exact htop.trans (list_map_sum_eq_fin_sum ts (evalRatTerm u.length n))

/-- Divided rational-function representation of $\binom{u^n}{z}_q$ in `FractionRing (Polynomial ℤ)`
obtained by dividing `thm_unz` by $q^{\mathsf{s}(|z|-1)}$. -/
theorem thm_unz_qBinomialInt {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) :
    ∃ m : ℕ, 0 < m ∧
      ∃ (N D : Fin m → Polynomial ℤ) (c : Fin m → ℕ),
        (∀ k, 0 < c k) ∧
        (∀ k, IsCyclotomicBlockProd u.length (z.length - 1) (D k)) ∧
        ∀ n : ℕ,
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
              (qBinomialInt (wordPow u n) z) =
            (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                (Polynomial.X ^ triNat (z.length - 1)))⁻¹ *
              ∑ k : Fin m,
                (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (N k) /
                  algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (D k)) *
                (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                    (1 - Polynomial.X ^ (c k * n * u.length)) /
                  algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                    (1 - Polynomial.X ^ (c k * u.length))) := by
  obtain ⟨m, hm, N, D, c, hc, hD, hfn⟩ := thm_unz hu hz
  refine ⟨m, hm, N, D, c, hc, hD, fun n ↦ ?_⟩
  have hX : algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
      (Polynomial.X ^ triNat (z.length - 1)) ≠ 0 :=
    algebraMap_poly_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
  have h := hfn n; rw [map_mul] at h; rw [← h, inv_mul_cancel_left₀ hX]

/-- Coefficientwise convergence of $(\binom{u^n}{z}_q)_{n \ge 0}$ in $\mathbb{N}\llbracket q
\rrbracket$ (`PowerSeries.WithPiTopology`) to $\mathfrak{s}_{\mathbf{u}, z}$. -/
theorem tendsto_qBinomial_wordPow {α : Type*} [DecidableEq α] {u : List α} (hu : u ≠ [])
    (z : List α) :
    Filter.Tendsto (fun n ↦ (qBinomial (wordPow u n) z : PowerSeries ℕ))
      Filter.atTop (nhds (qBinSeries (periodicLeftWord u hu) z)) := by
  have hL : 1 ≤ u.length := List.length_pos_iff.mpr hu
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun r ↦ tendsto_atTop_of_eventually_const (i₀ := r + z.length) fun n hn ↦ by
    rw [Polynomial.coeff_coe, ← leftPrefix_periodicLeftWord_eq_wordPow u hu n,
      coeff_qBinSeries_eq_of_le (periodicLeftWord u hu) z
        (hn.trans (Nat.le_mul_of_pos_right n hL))]

/-- Coefficientwise convergence of $(\binom{u^n}{z}_q)_{n \ge 0}$ in $\mathbb{Z}\llbracket q
\rrbracket$ (`PowerSeries.WithPiTopology`) to `qBinSeriesInt (periodicLeftWord u hu) z`. -/
theorem tendsto_qBinomialInt_wordPow {α : Type*} [DecidableEq α] {u : List α} (hu : u ≠ [])
    (z : List α) :
    Filter.Tendsto (fun n ↦ (qBinomialInt (wordPow u n) z : PowerSeries ℤ))
      Filter.atTop (nhds (qBinSeriesInt (periodicLeftWord u hu) z)) := by
  have hL : 1 ≤ u.length := List.length_pos_iff.mpr hu
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun r ↦ tendsto_atTop_of_eventually_const (i₀ := r + z.length) fun n hn ↦ by
    rw [Polynomial.coeff_coe, coeff_qBinomialInt, coeff_qBinSeriesInt,
      ← leftPrefix_periodicLeftWord_eq_wordPow u hu n,
      coeff_qBinSeries_eq_of_le (periodicLeftWord u hu) z
        (hn.trans (Nat.le_mul_of_pos_right n hL))]

/-- Every cyclotomic-block product $D \in \mathbb{Z}[q]$ with $L > 0$ embeds as a unit in
$\mathbb{Z}\llbracket q \rrbracket$ with constant coefficient $1$. -/
lemma IsCyclotomicBlockProd.isUnit_powerSeries {L k : ℕ} {D : Polynomial ℤ} (hL : 0 < L)
    (h : IsCyclotomicBlockProd L k D) : IsUnit (D : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe, h.coeff_zero hL]
  exact isUnit_one

/-- For every $m > 0$, $1 - q^m$ is a unit in $\mathbb{Z}\llbracket q \rrbracket$. -/
lemma isUnit_one_sub_X_pow_powerSeries {m : ℕ} (hm : 0 < m) :
    IsUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
    zero_pow hm.ne', sub_zero]
  exact isUnit_one

private lemma coe_poly_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((∏ i ∈ s, f i : Polynomial ℤ) : PowerSeries ℤ) = ∏ i ∈ s, (f i : PowerSeries ℤ) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

private lemma cleared_denom_poly_unz {m L n : ℕ} (hL : 0 < L)
    (N D : Fin m → Polynomial ℤ) (c : Fin m → ℕ) (hc : ∀ k, 0 < c k)
    (hD : ∀ k, D k ≠ 0) (P : Polynomial ℤ)
    (hfrac : algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) P =
      ∑ k : Fin m,
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (N k) /
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (D k)) *
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
            (1 - Polynomial.X ^ (c k * n * L)) /
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
            (1 - Polynomial.X ^ (c k * L)))) :
    (∏ k : Fin m, (D k * (1 - Polynomial.X ^ (c k * L)))) * P =
      ∑ k : Fin m, N k * (1 - Polynomial.X ^ (c k * n * L)) *
        ∏ j ∈ Finset.univ.erase k, (D j * (1 - Polynomial.X ^ (c j * L))) := by
  let φ := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  let B : Fin m → Polynomial ℤ := fun k ↦ D k * (1 - Polynomial.X ^ (c k * L))
  apply IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  change φ ((∏ k : Fin m, B k) * P) =
    φ (∑ k : Fin m, N k * (1 - Polynomial.X ^ (c k * n * L)) * ∏ j ∈ Finset.univ.erase k, B j)
  rw [map_mul, hfrac, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hBk : φ (B k) ≠ 0 := by
    simp only [B, map_mul]
    exact mul_ne_zero (algebraMap_poly_ne_zero (hD k))
      (algebraMap_poly_ne_zero (one_sub_X_pow_ne_zero (Nat.mul_pos (hc k) hL)))
  have hsplit : ∏ j : Fin m, B j = B k * ∏ j ∈ Finset.univ.erase k, B j :=
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ k)).symm
  have hterm : (φ (N k) / φ (D k)) *
      (φ (1 - Polynomial.X ^ (c k * n * L)) / φ (1 - Polynomial.X ^ (c k * L))) =
      φ (N k) * φ (1 - Polynomial.X ^ (c k * n * L)) * (φ (B k))⁻¹ := by
    simp only [B, map_mul, div_eq_mul_inv, mul_inv]; ring
  rw [hsplit, map_mul, hterm]
  calc (φ (B k) * φ (∏ j ∈ Finset.univ.erase k, B j)) *
        (φ (N k) * φ (1 - Polynomial.X ^ (c k * n * L)) * (φ (B k))⁻¹)
      = (φ (B k) * (φ (B k))⁻¹) *
          (φ (N k) * φ (1 - Polynomial.X ^ (c k * n * L)) *
            φ (∏ j ∈ Finset.univ.erase k, B j)) := by ring
    _ = φ (N k * (1 - Polynomial.X ^ (c k * n * L)) * ∏ j ∈ Finset.univ.erase k, B j) := by
        rw [mul_inv_cancel₀ hBk, one_mul, map_mul, map_mul]

/-- Joint rational decomposition and formal power series limit (Theorem 3.8): for non-empty
words $u, z$, there exist $m > 0$, $N_k, D_k \in \mathbb{Z}[q]$, and $c_k > 0$ such that
simultaneously for the same $(m, N, D, c)$: (1) $D_k$ is a product of at most $|z| - 1$ factors
$1 - q^{t|u|}$ and $D_k, 1 - q^{c_k|u|}$ are units in $\mathbb{Z}\llbracket q \rrbracket$; (2) for
all $n \ge 0$, $q^{\mathsf{s}(|z|-1)} \binom{u^n}{z}_q$ (and $\binom{u^n}{z}_q$) expands in
`FractionRing (Polynomial ℤ)` via $(N_k, D_k, c_k)$; (3) $\binom{u^n}{z}_q$ converges
coefficientwise to $\mathfrak{s}_{\mathbf{u}, z}$; and (4)
$q^{\mathsf{s}(|z|-1)} \mathfrak{s}_{\mathbf{u}, z} =
\sum_{k=1}^m N_k(q) D_k(q)^{-1} (1 - q^{c_k |u|})^{-1}$ in $\mathbb{Z}\llbracket q \rrbracket$. -/
theorem thm_unz_joint {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) :
    ∃ m : ℕ, 0 < m ∧
      ∃ (N D : Fin m → Polynomial ℤ) (c : Fin m → ℕ)
        (hD_unit : ∀ k, IsUnit (D k : PowerSeries ℤ))
        (hc_unit : ∀ k, IsUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ (c k * u.length))),
        (∀ k, 0 < c k) ∧
        (∀ k, IsCyclotomicBlockProd u.length (z.length - 1) (D k)) ∧
        (∀ n : ℕ,
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
              (Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u n) z) =
            ∑ k : Fin m,
              (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (N k) /
                algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (D k)) *
              (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                  (1 - Polynomial.X ^ (c k * n * u.length)) /
                algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                  (1 - Polynomial.X ^ (c k * u.length)))) ∧
        (∀ n : ℕ,
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
              (qBinomialInt (wordPow u n) z) =
            (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                (Polynomial.X ^ triNat (z.length - 1)))⁻¹ *
              ∑ k : Fin m,
                (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (N k) /
                  algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (D k)) *
                (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                    (1 - Polynomial.X ^ (c k * n * u.length)) /
                  algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                    (1 - Polynomial.X ^ (c k * u.length)))) ∧
        Filter.Tendsto (fun n ↦ (qBinomial (wordPow u n) z : PowerSeries ℕ))
          Filter.atTop (nhds (qBinSeries (periodicLeftWord u hu) z)) ∧
        (PowerSeries.X : PowerSeries ℤ) ^ triNat (z.length - 1) *
            qBinSeriesInt (periodicLeftWord u hu) z =
          ∑ k : Fin m, (N k : PowerSeries ℤ) * ↑((IsUnit.unit (hD_unit k))⁻¹) *
            ↑((IsUnit.unit (hc_unit k))⁻¹) := by
  have hL : 0 < u.length := List.length_pos_iff.mpr hu
  obtain ⟨m, hm, N, D, c, hc, hD, hfn⟩ := thm_unz hu hz
  have hD_unit : ∀ k, IsUnit (D k : PowerSeries ℤ) := fun k ↦ (hD k).isUnit_powerSeries hL
  have hc_unit : ∀ k, IsUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ (c k * u.length)) :=
    fun k ↦ isUnit_one_sub_X_pow_powerSeries (Nat.mul_pos (hc k) hL)
  refine ⟨m, hm, N, D, c, hD_unit, hc_unit, hc, hD, hfn, ?_,
    tendsto_qBinomial_wordPow hu z, ?_⟩
  · intro n
    have hX : algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
        (Polynomial.X ^ triNat (z.length - 1)) ≠ 0 :=
      algebraMap_poly_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    have h := hfn n; rw [map_mul] at h; rw [← h, inv_mul_cancel_left₀ hX]
  let B : Fin m → Polynomial ℤ := fun k ↦ D k * (1 - Polynomial.X ^ (c k * u.length))
  have hpoly_n : ∀ n : ℕ,
      (∏ k : Fin m, B k) *
          (Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u n) z) =
        ∑ k : Fin m, N k * (1 - Polynomial.X ^ (c k * n * u.length)) *
          ∏ j ∈ Finset.univ.erase k, B j := fun n ↦
    cleared_denom_poly_unz hL N D c hc (fun k ↦ (hD k).ne_zero hL) _ (hfn n)
  have hps_cleared :
      ((∏ k : Fin m, B k : Polynomial ℤ) : PowerSeries ℤ) *
          ((PowerSeries.X : PowerSeries ℤ) ^ triNat (z.length - 1) *
            qBinSeriesInt (periodicLeftWord u hu) z) =
        ∑ k : Fin m, (N k : PowerSeries ℤ) *
          ∏ j ∈ Finset.univ.erase k, (B j : PowerSeries ℤ) := by
    ext r
    let n := r + z.length + 1
    have hn_le : n ≤ n * u.length := Nat.le_mul_of_pos_right n hL
    have hlhs : PowerSeries.coeff r
          (((∏ k : Fin m, B k : Polynomial ℤ) : PowerSeries ℤ) *
            ((PowerSeries.X : PowerSeries ℤ) ^ triNat (z.length - 1) *
              qBinSeriesInt (periodicLeftWord u hu) z)) =
        ((∏ k : Fin m, B k) *
          (Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u n) z)).coeff r := by
      rw [← Polynomial.coeff_coe]
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← mul_assoc]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      congr 1
      have hp2 : p.2 ≤ r := Finset.mem_antidiagonal.mp hp ▸ Nat.le_add_left p.2 p.1
      rw [Polynomial.coeff_coe, coeff_qBinomialInt, coeff_qBinSeriesInt,
        ← leftPrefix_periodicLeftWord_eq_wordPow u hu n,
        coeff_qBinSeries_eq_of_le (periodicLeftWord u hu) z (n := n * u.length) (by omega)]
    rw [hlhs, hpoly_n n, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_gt : r < c k * n * u.length :=
      calc r < n := by omega
        _ = 1 * n * 1 := by ring
        _ ≤ c k * n * u.length := Nat.mul_le_mul (Nat.mul_le_mul_right n (hc k)) hL
    have hexpand : N k * (1 - Polynomial.X ^ (c k * n * u.length)) *
          (∏ j ∈ Finset.univ.erase k, B j) =
        N k * (∏ j ∈ Finset.univ.erase k, B j) -
          Polynomial.X ^ (c k * n * u.length) * (N k * ∏ j ∈ Finset.univ.erase k, B j) := by ring
    rw [hexpand, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    simp only [not_le.mpr hexp_gt, ↓reduceIte, sub_zero, ← Polynomial.coeff_coe]
    congr 1; rw [Polynomial.coe_mul, coe_poly_prod]
  let uB : Fin m → (PowerSeries ℤ)ˣ := fun k ↦ IsUnit.unit (hD_unit k) * IsUnit.unit (hc_unit k)
  have huB_val : ∀ k : Fin m, ((uB k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      (B k : PowerSeries ℤ) := fun k ↦ by
    simp [uB, B, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
  have hBprod_val : ((∏ k : Fin m, uB k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ((∏ k : Fin m, B k : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [← Units.coeHom_apply, map_prod, coe_poly_prod]
    exact Finset.prod_congr rfl fun k _ ↦ huB_val k
  have hmul_inv := congrArg (fun S : PowerSeries ℤ ↦ ↑((∏ k : Fin m, uB k)⁻¹) * S) hps_cleared
  rw [show (↑((∏ k : Fin m, uB k)⁻¹) : PowerSeries ℤ) *
        (((∏ k : Fin m, B k : Polynomial ℤ) : PowerSeries ℤ) *
          ((PowerSeries.X : PowerSeries ℤ) ^ triNat (z.length - 1) *
            qBinSeriesInt (periodicLeftWord u hu) z)) =
      (PowerSeries.X : PowerSeries ℤ) ^ triNat (z.length - 1) *
        qBinSeriesInt (periodicLeftWord u hu) z by
        rw [← hBprod_val, ← mul_assoc, Units.inv_mul, one_mul], Finset.mul_sum] at hmul_inv
  rw [hmul_inv]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : (∏ j : Fin m, uB j) = uB k * ∏ j ∈ Finset.univ.erase k, uB j :=
    (Finset.mul_prod_erase Finset.univ uB (Finset.mem_univ k)).symm
  have herase : (∏ j ∈ Finset.univ.erase k, (B j : PowerSeries ℤ)) =
      ((∏ j ∈ Finset.univ.erase k, uB j : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
    rw [← Units.coeHom_apply, map_prod]; exact Finset.prod_congr rfl fun j _ ↦ (huB_val j).symm
  let uRest : (PowerSeries ℤ)ˣ := ∏ j ∈ Finset.univ.erase k, uB j
  rw [herase, hsplit, mul_inv_rev, Units.val_mul]
  calc (↑(uRest⁻¹) : PowerSeries ℤ) * ↑((uB k)⁻¹) * ((N k : PowerSeries ℤ) * ↑uRest)
      = (N k : PowerSeries ℤ) * ↑((uB k)⁻¹) * (↑(uRest⁻¹) * ↑uRest) := by ring
    _ = (N k : PowerSeries ℤ) * ↑((IsUnit.unit (hD_unit k))⁻¹) *
          ↑((IsUnit.unit (hc_unit k))⁻¹) := by
        rw [Units.inv_mul, mul_one]; simp only [uB, mul_inv_rev, Units.val_mul]; ring

/-- Rational formal power series representation of $\mathfrak{s}_{\mathbf{u}, z}$ in
`PowerSeries ℤ`: using the same constructive data $(m, N, D, c)$ as `thm_unz`, each denominator
factor is a unit in `PowerSeries ℤ` with constant coefficient $1$ and
$q^{\mathsf{s}(|z|-1)} \mathfrak{s}_{\mathbf{u}, z} =
\sum_{k=1}^m N_k(q) D_k(q)^{-1} (1 - q^{c_k |u|})^{-1}$. -/
theorem thm_unz_series {α : Type*} [DecidableEq α] {u z : List α}
    (hu : u ≠ []) (hz : z ≠ []) :
    ∃ m : ℕ, 0 < m ∧
      ∃ (N D : Fin m → Polynomial ℤ) (c : Fin m → ℕ)
        (hD_unit : ∀ k, IsUnit (D k : PowerSeries ℤ))
        (hc_unit : ∀ k, IsUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ (c k * u.length))),
        (∀ k, 0 < c k) ∧
        (∀ k, IsCyclotomicBlockProd u.length (z.length - 1) (D k)) ∧
        (PowerSeries.X : PowerSeries ℤ) ^ triNat (z.length - 1) *
            qBinSeriesInt (periodicLeftWord u hu) z =
          ∑ k : Fin m, (N k : PowerSeries ℤ) * ↑((IsUnit.unit (hD_unit k))⁻¹) *
            ↑((IsUnit.unit (hc_unit k))⁻¹) := by
  obtain ⟨m, hm, N, D, c, hD_unit, hc_unit, hc, hD, _, _, _, hser⟩ := thm_unz_joint hu hz
  exact ⟨m, hm, N, D, c, hD_unit, hc_unit, hc, hD, hser⟩

end RationalDecomposition

/-! ### Linear recurrences with polynomial and constant coefficients -/

section LinearRecurrences

/-- Signed elementary symmetric $q$-power polynomial
$\mathfrak{D}_k = (-1)^{k-1} \sum_{|I| = k} q^{\sum_{i \in I} c_i} \in \mathbb{Z}[q]$. -/
noncomputable def elemSymmQPow {s : ℕ} (c : Fin s → ℕ) (k : ℕ) : Polynomial ℤ :=
  (-1 : Polynomial ℤ) ^ (k - 1) *
    ∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard k, Polynomial.X ^ (∑ i ∈ I, c i)

/-- Definitional unfolding of `elemSymmQPow`. -/
lemma elemSymmQPow_def {s : ℕ} (c : Fin s → ℕ) (k : ℕ) :
    elemSymmQPow c k = (-1 : Polynomial ℤ) ^ (k - 1) *
      ∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard k, Polynomial.X ^ (∑ i ∈ I, c i) := by rfl

private lemma vieta_qpow_identity {s : ℕ} (c : Fin s → ℕ) (t : Polynomial ℤ) :
    (∏ j : Fin s, (t - Polynomial.X ^ c j)) =
      t ^ s - ∑ k ∈ Finset.Icc 1 s, elemSymmQPow c k * t ^ (s - k) := by
  have hexp : (∏ j : Fin s, (t - Polynomial.X ^ c j)) =
      ∑ I ∈ (Finset.univ : Finset (Fin s)).powerset,
        (∏ j ∈ I, (-Polynomial.X ^ c j)) * ∏ _j ∈ Finset.univ \ I, t := by
    have hcomm : ∀ j : Fin s, t - (Polynomial.X : Polynomial ℤ) ^ c j =
        -Polynomial.X ^ c j + t := fun _ ↦ by ring
    simp_rw [hcomm]
    exact Finset.prod_add (fun j : Fin s ↦ -Polynomial.X ^ c j) (fun _ ↦ t) Finset.univ
  have hpart : (Finset.univ : Finset (Fin s)).powerset =
      (Finset.range (s + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin s)).powersetCard k := by
    ext I; simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, true_and]
    exact ⟨I.card, Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin s)), rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (s + 1)) : Set ℕ)
      fun k ↦ (Finset.univ : Finset (Fin s)).powersetCard k :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  rw [hexp, hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      (∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard k,
          (∏ j ∈ I, (-Polynomial.X ^ c j)) * ∏ _j ∈ Finset.univ \ I, t) =
        (-1 : Polynomial ℤ) ^ k *
          (∑ I ∈ (Finset.univ : Finset (Fin s)).powersetCard k, Polynomial.X ^ (∑ i ∈ I, c i)) *
          t ^ (s - k) := fun k _ ↦ by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hcard : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have hsdiff : (Finset.univ \ I).card = s - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
    have hprod1 : (∏ j ∈ I, (-Polynomial.X ^ c j : Polynomial ℤ)) =
        (-1 : Polynomial ℤ) ^ k * Polynomial.X ^ (∑ j ∈ I, c j) := by
      have hneg : ∀ j : Fin s, (-Polynomial.X ^ c j : Polynomial ℤ) =
          (-1 : Polynomial ℤ) * Polynomial.X ^ c j := fun _ ↦ by ring
      simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard, Finset.prod_pow_eq_pow_sum]
    rw [hprod1, Finset.prod_const, hsdiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.sum_empty, pow_zero, one_mul,
    tsub_zero]
  have hIcc : Finset.Icc 1 s = (Finset.range s).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Nat.succ_eq_add_one]
    exact ⟨fun ⟨h1, hs⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨m, hm, hk⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [add_comm, hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, elemSymmQPow_def, Nat.succ_eq_add_one,
    add_tsub_cancel_right]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ (-1 : Polynomial ℤ)]; ring

private lemma qpow_satisfies_vieta {s : ℕ} (c : Fin s → ℕ) (j : Fin s) (n : ℕ) :
    (Polynomial.X : Polynomial ℤ) ^ (c j * (n + s)) =
      ∑ k ∈ Finset.Icc 1 s, elemSymmQPow c k * Polynomial.X ^ (c j * (n + s - k)) := by
  have h0 : (∏ i : Fin s, ((Polynomial.X : Polynomial ℤ) ^ c j - Polynomial.X ^ c i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  rw [vieta_qpow_identity c (Polynomial.X ^ c j)] at h0
  have hmul := congrArg (· * (Polynomial.X : Polynomial ℤ) ^ (c j * n)) (sub_eq_zero.mp h0)
  simp only [← pow_mul, ← pow_add, show c j * s + c j * n = c j * (n + s) by ring,
    Finset.sum_mul] at hmul
  rw [hmul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
  rw [mul_assoc, ← pow_add, ← mul_add, show s - k + n = n + s - k by omega]

/-- Linear recurrence of order $s$ with polynomial coefficients $\mathfrak{D}_k$ for exponential
sums $p_n = \sum_{j=1}^s R_j q^{c_j n}$ over any $\mathbb{Z}[q]$-algebra $A$. -/
theorem lem_rec {s : ℕ} {A : Type*} [CommRing A] [Algebra (Polynomial ℤ) A]
    (R : Fin s → A) (c : Fin s → ℕ) (n : ℕ) :
    (∑ j : Fin s, R j * algebraMap (Polynomial ℤ) A (Polynomial.X ^ (c j * (n + s)))) =
      ∑ k ∈ Finset.Icc 1 s, algebraMap (Polynomial ℤ) A (elemSymmQPow c k) *
        ∑ j : Fin s, R j * algebraMap (Polynomial ℤ) A (Polynomial.X ^ (c j * (n + s - k))) := by
  simp_rw [qpow_satisfies_vieta c _ n, map_sum, map_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Extended symmetric coefficient sequence setting $\mathfrak{D}_0 = -1$, $\mathfrak{D}_k =
\mathrm{elemSymmQPow}\ c\ k$ for $1 \le k \le s$, and $\mathfrak{D}_k = 0$ for $k > s$. -/
noncomputable def recCoeffExt {s : ℕ} (c : Fin s → ℕ) (k : ℕ) : Polynomial ℤ :=
  if k = 0 then -1 else if k ≤ s then elemSymmQPow c k else 0

/-- Definitional unfolding of `recCoeffExt`. -/
lemma recCoeffExt_def {s : ℕ} (c : Fin s → ℕ) (k : ℕ) :
    recCoeffExt c k = if k = 0 then -1 else if k ≤ s then elemSymmQPow c k else 0 := by rfl

@[simp, grind =] lemma recCoeffExt_zero {s : ℕ} (c : Fin s → ℕ) : recCoeffExt c 0 = -1 := by rfl

lemma recCoeffExt_of_mem_Icc {s : ℕ} (c : Fin s → ℕ) {k : ℕ} (hk : k ∈ Finset.Icc 1 s) :
    recCoeffExt c k = elemSymmQPow c k := by
  obtain ⟨h1, hs⟩ := Finset.mem_Icc.mp hk; have hk0 : k ≠ 0 := by omega
  simp [recCoeffExt_def, hk0, hs]

@[simp] lemma recCoeffExt_succ_self {s : ℕ} (c : Fin s → ℕ) : recCoeffExt c (s + 1) = 0 := by
  simp [recCoeffExt_def]

/-- Repaired linear recurrence of order $s + 1$ with descending index $P_{n+s+1-k}$ for the
partial geometric sums $P_n = \sum_{j=1}^s R_j \sum_{i=0}^n q^{c_j i}$ over any
$\mathbb{Z}[q]$-algebra $A$. -/
theorem cor_rec_repaired {s : ℕ} {A : Type*} [CommRing A] [Algebra (Polynomial ℤ) A]
    (R : Fin s → A) (c : Fin s → ℕ) (n : ℕ) :
    let P (m : ℕ) : A :=
      ∑ j : Fin s, R j * ∑ i ∈ Finset.range (m + 1),
        algebraMap (Polynomial ℤ) A (Polynomial.X ^ (c j * i))
    P (n + s + 1) =
      ∑ k ∈ Finset.Icc 1 (s + 1),
        algebraMap (Polynomial ℤ) A (recCoeffExt c k - recCoeffExt c (k - 1)) *
          P (n + s + 1 - k) := by
  intro P
  let p (m : ℕ) : A := ∑ j : Fin s, R j * algebraMap (Polynomial ℤ) A (Polynomial.X ^ (c j * m))
  have hP_step : ∀ m : ℕ, P (m + 1) = P m + p (m + 1) := fun m ↦ by
    dsimp only [P, p]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_range_succ, mul_add]
  let d (k : ℕ) : A := algebraMap (Polynomial ℤ) A (recCoeffExt c k)
  have hsplit_sub : (∑ k ∈ Finset.Icc 1 (s + 1),
      algebraMap (Polynomial ℤ) A (recCoeffExt c k - recCoeffExt c (k - 1)) * P (n + s + 1 - k)) =
      (∑ k ∈ Finset.Icc 1 (s + 1), d k * P (n + s + 1 - k)) -
        ∑ k ∈ Finset.Icc 1 (s + 1), d (k - 1) * P (n + s + 1 - k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [d, map_sub, sub_mul]
  have hsum1 : (∑ k ∈ Finset.Icc 1 (s + 1), d k * P (n + s + 1 - k)) =
      ∑ k ∈ Finset.Icc 1 s, d k * P (n + s + 1 - k) := by
    have hins : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]; simp [d]
  have hsum2 : (∑ k ∈ Finset.Icc 1 (s + 1), d (k - 1) * P (n + s + 1 - k)) =
      -P (n + s) + ∑ k ∈ Finset.Icc 1 s, d k * P (n + s - k) := by
    have hins : Finset.Icc 1 (s + 1) =
        insert 1 ((Finset.Icc 1 s).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, hs⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
        (fun _ ↦ Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩),
        fun h ↦ by rcases h with rfl | ⟨m, ⟨hm1, hms⟩, rfl⟩ <;> omega⟩
    rw [hins, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Nat.sub_self, d, recCoeffExt_zero, map_neg, map_one, neg_one_mul,
      Nat.add_sub_cancel_right, Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
    rw [show n + s + 1 - (k + 1) = n + s - k by omega]
  have halg : ∀ a b c : A, a - (-b + c) = b + (a - c) := fun _ _ _ ↦ by ring
  rw [hsplit_sub, hsum1, hsum2, halg, ← Finset.sum_sub_distrib]
  have hdiff : (∑ k ∈ Finset.Icc 1 s, (d k * P (n + s + 1 - k) - d k * P (n + s - k))) =
      p (n + s + 1) := by
    have hterm : ∀ k ∈ Finset.Icc 1 s, d k * P (n + s + 1 - k) - d k * P (n + s - k) =
        algebraMap (Polynomial ℤ) A (elemSymmQPow c k) * p ((n + 1) + s - k) := fun k hk ↦ by
      have hks : k ≤ s := (Finset.mem_Icc.mp hk).2
      rw [← mul_sub, show n + s + 1 - k = (n + s - k) + 1 by omega, hP_step (n + s - k),
        add_sub_cancel_left, show (n + s - k) + 1 = (n + 1) + s - k by omega]
      simp only [d, recCoeffExt_of_mem_Icc c hk]
    rw [Finset.sum_congr rfl hterm, ← lem_rec R c (n + 1)]
    dsimp only [p]; rw [show (n + 1) + s = n + s + 1 by omega]
  rw [hdiff, ← hP_step (n + s)]

/-- Geometric-quotient form of `cor_rec_repaired` in `FractionRing (Polynomial ℤ)` when every
exponent step $c_j$ is positive. -/
theorem cor_rec_repaired_rat {s : ℕ} (R : Fin s → FractionRing (Polynomial ℤ))
    (c : Fin s → ℕ) (hc : ∀ j, 0 < c j) (n : ℕ) :
    let Q (m : ℕ) : FractionRing (Polynomial ℤ) :=
      ∑ j : Fin s, R j *
        (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
            (1 - Polynomial.X ^ (c j * (m + 1))) /
          algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (1 - Polynomial.X ^ c j))
    Q (n + s + 1) =
      ∑ k ∈ Finset.Icc 1 (s + 1),
        algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
            (recCoeffExt c k - recCoeffExt c (k - 1)) * Q (n + s + 1 - k) := by
  intro Q
  have hQP : ∀ m : ℕ, Q m = ∑ j : Fin s, R j * ∑ i ∈ Finset.range (m + 1),
      algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (Polynomial.X ^ (c j * i)) :=
    fun m ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (R j * ·)
      (by simpa [mul_one] using (geom_sum_qpow_rat Nat.one_pos (hc j) (m + 1)).symm)
  simp_rw [hQP]; exact cor_rec_repaired R c n

/-- Non-degenerate counterexample to the printed ascending index $p_{n+k}$ in the partial-sum
corollary: for $s = 2$, pairwise distinct $c = (4, 8)$, and $R_1 = R_2 = 1$ at $n = 0$, the
printed right-hand side does not equal $P_3$. -/
theorem cor_rec_printed_false :
    Function.Injective (![4, 8] : Fin 2 → ℕ) ∧
      let c : Fin 2 → ℕ := ![4, 8]
      let P (m : ℕ) : Polynomial ℤ :=
        ∑ j : Fin 2, (1 : Polynomial ℤ) * ∑ i ∈ Finset.range (m + 1), Polynomial.X ^ (c j * i)
      P (0 + 2 + 1) ≠
        ∑ k ∈ Finset.Icc 1 3, (recCoeffExt c k - recCoeffExt c (k - 1)) * P (0 + k) := by
  refine ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢, ?_⟩
  intro c P h
  have hev := congrArg (Polynomial.eval 2) h
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hpow1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hpow2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  have hr1 : recCoeffExt c 1 = Polynomial.X ^ 4 + Polynomial.X ^ 8 := by
    rw [recCoeffExt_of_mem_Icc c (k := 1) (by decide), elemSymmQPow_def, hpow1]; simp [c]
  have hr2 : recCoeffExt c 2 = -Polynomial.X ^ 12 := by
    rw [recCoeffExt_of_mem_Icc c (k := 2) (by decide), elemSymmQPow_def, hpow2]; simp [c]
  have hr3 : recCoeffExt c 3 = 0 := recCoeffExt_succ_self c
  rw [hIcc] at hev
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton, zero_add,
    Nat.reduceSub, hr1, hr2, hr3, recCoeffExt_zero] at hev
  simp only [P, Fin.sum_univ_two, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero] at hev
  norm_num at hev

/-- For every pair of finite words $u, z$, the polynomial sequence $(\binom{u^n}{z}_q)_{n \ge 0}$
satisfies a linear recurrence relation with constant polynomial coefficients in $\mathbb{Z}[q]$. -/
theorem cor_gen_sal {α : Type*} [DecidableEq α] (u z : List α) :
    ∃ d : ℕ, 0 < d ∧ ∃ coeff : Fin d → Polynomial ℤ,
      ∀ n : ℕ, qBinomialInt (wordPow u (n + d)) z =
        ∑ k : Fin d, coeff k * qBinomialInt (wordPow u (n + (k : ℕ))) z := by
  by_cases hz : z = []
  · subst hz; exact ⟨1, Nat.one_pos, ![1], fun n ↦ by simp⟩
  · by_cases hu : u = []
    · subst hu; exact ⟨1, Nat.one_pos, ![1], fun n ↦ by simp [qBinomialInt_nil_left hz]⟩
    · obtain ⟨m, _, N, D, c, _, _, hfn⟩ := thm_unz hu hz
      let φ := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
      let Q : Fin m → FractionRing (Polynomial ℤ) := fun k ↦
        (φ (N k) / φ (D k)) / φ (1 - Polynomial.X ^ (c k * u.length))
      let c_ext : Fin (m + 1) → ℕ := Fin.cons 0 (fun k ↦ c k * u.length)
      let R_ext : Fin (m + 1) → FractionRing (Polynomial ℤ) :=
        Fin.cons (∑ k : Fin m, Q k) (fun k ↦ -Q k)
      have hp_eq : ∀ r : ℕ,
          (∑ j : Fin (m + 1), R_ext j *
              algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))
                (Polynomial.X ^ (c_ext j * r))) =
            φ (Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u r) z) := fun r ↦ by
        rw [Fin.sum_univ_succ]
        change R_ext 0 * φ (Polynomial.X ^ (c_ext 0 * r)) +
            (∑ k : Fin m, R_ext k.succ * φ (Polynomial.X ^ (c_ext k.succ * r))) =
          φ (Polynomial.X ^ triNat (z.length - 1) * qBinomialInt (wordPow u r) z)
        rw [hfn r]
        simp only [R_ext, c_ext, Fin.cons_zero, Fin.cons_succ, zero_mul, pow_zero, map_one,
          mul_one, neg_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Q, φ, div_eq_mul_inv, show c k * u.length * r = c k * r * u.length by ring,
          map_sub, map_one]
        ring
      let d := m + 1
      let coeff : Fin d → Polynomial ℤ := fun k ↦ elemSymmQPow c_ext (d - (k : ℕ))
      refine ⟨d, Nat.succ_pos m, coeff, fun n ↦ ?_⟩
      have hrec := lem_rec R_ext c_ext n
      simp_rw [hp_eq] at hrec
      have hbij : (∑ r ∈ Finset.Icc 1 d,
            algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) (elemSymmQPow c_ext r) *
              φ (Polynomial.X ^ triNat (z.length - 1) *
                qBinomialInt (wordPow u (n + d - r)) z)) =
          φ (Polynomial.X ^ triNat (z.length - 1) *
            ∑ k : Fin d, coeff k * qBinomialInt (wordPow u (n + (k : ℕ))) z) := by
        dsimp only [φ]; rw [map_mul, map_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun r hr ↦ ⟨d - r, by
            obtain ⟨h1, hd⟩ := Finset.mem_Icc.mp hr; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ h ↦ by
            have h1 := (Finset.mem_Icc.mp hr₁).2; have h2 := (Finset.mem_Icc.mp hr₂).2
            have hv := congrArg Fin.val h; dsimp at hv; omega)
          (fun k _ ↦ ⟨d - (k : ℕ), Finset.mem_Icc.mpr ⟨by have := k.isLt; omega, by omega⟩,
            Fin.ext (by have := k.isLt; dsimp only; omega)⟩) fun r hr ↦ ?_
        obtain ⟨h1, hd⟩ := Finset.mem_Icc.mp hr
        simp only [coeff, show d - (d - r) = r by omega, show n + d - r = n + (d - r) by omega,
          map_mul]; ring
      rw [hbij] at hrec
      exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
        (IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ)) hrec)

private lemma eval_one_qBinomialInt {α : Type*} [DecidableEq α] (w z : List α) :
    (qBinomialInt w z).eval 1 = qBinomialEval (1 : ℤ) w z := by
  rw [qBinomialInt_def, Polynomial.eval_map, qBinomialEval_def]

/-- Salomaa specialization at $q = 1$: for every pair of finite words $u, z$, the integer binomial
sequence $(\binom{u^n}{z})_{n \ge 0}$ satisfies a linear recurrence relation with constant integer
coefficients. -/
theorem cor_gen_sal_eval_one {α : Type*} [DecidableEq α] (u z : List α) :
    ∃ d : ℕ, 0 < d ∧ ∃ coeff : Fin d → ℤ,
      ∀ n : ℕ, qBinomialEval (1 : ℤ) (wordPow u (n + d)) z =
        ∑ k : Fin d, coeff k * qBinomialEval (1 : ℤ) (wordPow u (n + (k : ℕ))) z := by
  obtain ⟨d, hd, coeff, hrec⟩ := cor_gen_sal u z
  refine ⟨d, hd, fun k ↦ (coeff k).eval 1, fun n ↦ ?_⟩
  let ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  have hev := congrArg ev (hrec n); rw [map_sum] at hev
  simpa [ev, eval_one_qBinomialInt] using hev

end LinearRecurrences

/-! ### Worked benchmark examples for $u = 0110$ and $z = 01$ -/

section WorkedExample

/-- The benchmark period word $u = 0110$ (`[false, true, true, false]`). -/
abbrev u0110 : List Bool := [false, true, true, false]

/-- Definitional unfolding of `u0110`. -/
lemma u0110_def : u0110 = [false, true, true, false] := rfl

/-- The benchmark subword $z = 01$ (`[false, true]`). -/
abbrev z01 : List Bool := [false, true]

/-- Definitional unfolding of `z01`. -/
lemma z01_def : z01 = [false, true] := rfl

/-- The rational-series denominator polynomial
$D(q) = (q - 1)^2 (q^2 + 1)^2 (q^4 + 1) \in \mathbb{Z}[q]$ for $u = 0110$ and $z = 01$. -/
noncomputable def exaPowunzDenom : Polynomial ℤ :=
  (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 1) ^ 2 * (Polynomial.X ^ 4 + 1)

/-- Definitional unfolding of `exaPowunzDenom`. -/
lemma exaPowunzDenom_def :
    exaPowunzDenom =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 + 1) ^ 2 * (Polynomial.X ^ 4 + 1) := by rfl

/-- Expanded degree-$10$ palindromic form of `exaPowunzDenom`. -/
theorem exa_powunz_denom_expand :
    exaPowunzDenom =
      Polynomial.X ^ 10 - 2 * Polynomial.X ^ 9 + 3 * Polynomial.X ^ 8 - 4 * Polynomial.X ^ 7 +
        4 * Polynomial.X ^ 6 - 4 * Polynomial.X ^ 5 + 4 * Polynomial.X ^ 4 -
        4 * Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 - 2 * Polynomial.X + 1 := by
  rw [exaPowunzDenom_def]; ring

private lemma exa_powunz_denom_ne_zero : exaPowunzDenom ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  rw [exa_powunz_denom_expand] at hc; simp at hc

/-- Explicit $3 \times 3$ $q$-Parikh matrix $\mathcal{P}_{01}(0110)$ over $\mathbb{N}[q]$. -/
theorem exa_powunz_parikhMatrix :
    parikhMatrix z01 u0110 =
      Matrix.of fun i j : Fin 3 ↦
        match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 => 1
        | 0, 1 => Polynomial.X ^ 3 + 1
        | 0, 2 => Polynomial.X ^ 5 + Polynomial.X ^ 4
        | 1, 2 => Polynomial.X ^ 2 + Polynomial.X
        | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [parikhMatrix_apply_of_lt z01 u0110 hij]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (simp only [z01_def, u0110_def, Nat.reduceSub, Nat.reduceAdd, List.drop_zero,
             List.drop_succ_cons, List.take_zero, List.take_succ_cons, triNat_def, Nat.mul_one,
             Nat.reduceDiv, pow_zero, pow_one, one_mul, qBinomial_cons_cons,
             qBinomial_nil_right, qBinomial_nil_cons]
           norm_num [qBinomial_cons_cons]; first | done | ring)
  · rw [parikhMatrix_def, parikhMatrixOver_apply_diag]; fin_cases i <;> rfl
  · rw [parikhMatrix_def, parikhMatrixOver_apply_of_lt _ _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

private lemma qBinomialInt_u0110_false :
    qBinomialInt u0110 [false] = Polynomial.X ^ 3 + 1 := by
  simp only [u0110_def, qBinomialInt_cons_cons, qBinomialInt_nil_right, qBinomialInt_nil_cons]
  norm_num; ring

private lemma qBinomialInt_u0110_true :
    qBinomialInt u0110 [true] = Polynomial.X ^ 2 + Polynomial.X := by
  simp only [u0110_def, qBinomialInt_cons_cons, qBinomialInt_nil_right, qBinomialInt_nil_cons]
  norm_num; ring

private lemma qBinomialInt_u0110_z01 :
    qBinomialInt u0110 z01 = Polynomial.X ^ 4 + Polynomial.X ^ 3 := by
  simp only [u0110_def, z01_def, qBinomialInt_cons_cons, qBinomialInt_nil_right,
    qBinomialInt_nil_cons]; norm_num; ring

private lemma exa_powunz_qBinomialInt_one_all (n : ℕ) :
    (1 - Polynomial.X ^ 4) * qBinomialInt (wordPow u0110 n) [true] =
      (Polynomial.X ^ 2 + Polynomial.X) * (1 - Polynomial.X ^ (4 * n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : parikhLastCol z01 u0110 (n + 1) (1 : Fin 3) =
        ∑ x : Fin 3, hMatrixInt z01 u0110 (n * u0110.length) 1 x * parikhLastCol z01 u0110 n x :=
      congrFun (parikhLastCol_succ z01 u0110 n) (1 : Fin 3)
    have hp1 : ∀ m : ℕ,
        parikhLastCol z01 u0110 m (1 : Fin 3) = qBinomialInt (wordPow u0110 m) [true] := fun m ↦ by
      rw [parikhLastCol_of_lt z01 u0110 m (i := (1 : Fin 3)) (by decide)]; simp [z01_def]
    have hp2 : parikhLastCol z01 u0110 n (2 : Fin 3) = 1 := parikhLastCol_last z01 u0110 n
    have h10 : hMatrixInt z01 u0110 (n * u0110.length) 1 0 = 0 := by
      rw [hMatrixInt_eq_hMatrixOver]
      exact hMatrixOver_apply_of_lt Polynomial.X z01 u0110 _ (by decide)
    have h11 : hMatrixInt z01 u0110 (n * u0110.length) 1 1 = 1 := by
      rw [hMatrixInt_eq_hMatrixOver]; exact hMatrixOver_apply_diag Polynomial.X z01 u0110 _ 1
    have h12 : hMatrixInt z01 u0110 (n * u0110.length) 1 2 =
        Polynomial.X ^ (4 * n) * (Polynomial.X ^ 2 + Polynomial.X) := by
      rw [hMatrixInt_apply_of_lt z01 u0110 _ (by decide)]
      change Polynomial.X ^ ((2 - 1) * (n * 4) + triNat (2 - 1 - 1)) *
          qBinomialInt u0110 [true] = _
      rw [qBinomialInt_u0110_true,
        show (2 - 1) * (n * 4) + triNat (2 - 1 - 1) = 4 * n by simp [mul_comm]]
    rw [Fin.sum_univ_three, hp1 (n + 1), hp1 n, hp2, h10, h11, h12, zero_mul, zero_add,
      one_mul, mul_one] at hstep
    rw [hstep, mul_add, ih, show 4 * (n + 1) = 4 * n + 4 by ring, pow_add]; ring

/-- Explicit rational-numerator identity $(1 - q^4) \binom{(0110)^{n+1}}{1}_q =
(q^2 + q)(1 - q^{4(n+1)})$ for all $n \ge 0$. -/
theorem exa_powunz_qBinomialInt_one (n : ℕ) :
    (1 - Polynomial.X ^ 4) * qBinomialInt (wordPow u0110 (n + 1)) [true] =
      (Polynomial.X ^ 2 + Polynomial.X) * (1 - Polynomial.X ^ (4 * (n + 1))) :=
  exa_powunz_qBinomialInt_one_all (n + 1)

private lemma exa_powunz_denom_mul_closed_form (n : ℕ) :
    exaPowunzDenom * qBinomialInt (wordPow u0110 n) z01 =
      Polynomial.X ^ 3 -
        (Polynomial.X ^ 2 - Polynomial.X + 1) * (Polynomial.X ^ 4 + 1) * Polynomial.X ^ (4 * n) +
        (Polynomial.X ^ 6 - Polynomial.X ^ 5 + Polynomial.X ^ 4 - Polynomial.X ^ 3 +
          Polynomial.X ^ 2 - Polynomial.X + 1) * Polynomial.X ^ (8 * n) := by
  induction n with
  | zero =>
    rw [wordPow_zero, z01_def, qBinomialInt_nil_cons, mul_zero]
    simp only [Nat.mul_zero, pow_zero]; ring
  | succ n ih =>
    have hstep : parikhLastCol z01 u0110 (n + 1) (0 : Fin 3) =
        ∑ x : Fin 3, hMatrixInt z01 u0110 (n * u0110.length) 0 x * parikhLastCol z01 u0110 n x :=
      congrFun (parikhLastCol_succ z01 u0110 n) (0 : Fin 3)
    have hp0 : ∀ m : ℕ, parikhLastCol z01 u0110 m (0 : Fin 3) =
        Polynomial.X * qBinomialInt (wordPow u0110 m) z01 := fun m ↦ by
      rw [parikhLastCol_zero_idx (by decide : z01 ≠ []) u0110 m]; simp [z01_def, triNat_def]
    have hp1 : parikhLastCol z01 u0110 n (1 : Fin 3) = qBinomialInt (wordPow u0110 n) [true] := by
      rw [parikhLastCol_of_lt z01 u0110 n (i := (1 : Fin 3)) (by decide)]; simp [z01_def]
    have hp2 : parikhLastCol z01 u0110 n (2 : Fin 3) = 1 := parikhLastCol_last z01 u0110 n
    have h00 : hMatrixInt z01 u0110 (n * u0110.length) 0 0 = 1 := by
      rw [hMatrixInt_eq_hMatrixOver]; exact hMatrixOver_apply_diag Polynomial.X z01 u0110 _ 0
    have h01 : hMatrixInt z01 u0110 (n * u0110.length) 0 1 =
        Polynomial.X ^ (4 * n) * (Polynomial.X ^ 3 + 1) := by
      rw [hMatrixInt_apply_of_lt z01 u0110 _ (by decide)]
      change Polynomial.X ^ ((1 - 0) * (n * 4) + triNat (1 - 0 - 1)) *
          qBinomialInt u0110 [false] = _
      rw [qBinomialInt_u0110_false, show (1 - 0) * (n * 4) + triNat 0 = 4 * n by simp [mul_comm]]
    have h02 : hMatrixInt z01 u0110 (n * u0110.length) 0 2 =
        Polynomial.X ^ (8 * n + 1) * (Polynomial.X ^ 4 + Polynomial.X ^ 3) := by
      rw [hMatrixInt_apply_of_lt z01 u0110 _ (by decide)]
      change Polynomial.X ^ ((2 - 0) * (n * 4) + triNat (2 - 0 - 1)) *
          qBinomialInt u0110 z01 = _
      rw [qBinomialInt_u0110_z01,
        show (2 - 0) * (n * 4) + triNat 1 = 8 * n + 1 by simp [triNat_def]; ring]
    rw [Fin.sum_univ_three, hp0 (n + 1), hp0 n, hp1, hp2, h00, h01, h02, one_mul, mul_one] at hstep
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
    have hX : Polynomial.X * (exaPowunzDenom * qBinomialInt (wordPow u0110 (n + 1)) z01) =
        exaPowunzDenom * (Polynomial.X * qBinomialInt (wordPow u0110 (n + 1)) z01) := by ring
    rw [hX, hstep, mul_add, mul_add,
      show exaPowunzDenom * (Polynomial.X * qBinomialInt (wordPow u0110 n) z01) =
        Polynomial.X * (exaPowunzDenom * qBinomialInt (wordPow u0110 n) z01) by ring, ih]
    have hmid : exaPowunzDenom *
          (Polynomial.X ^ (4 * n) * (Polynomial.X ^ 3 + 1) *
            qBinomialInt (wordPow u0110 n) [true]) =
        (1 - Polynomial.X) * (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 4 + 1) *
          (Polynomial.X ^ 2 - Polynomial.X + 1) * Polynomial.X ^ (4 * n) *
          ((1 - Polynomial.X ^ 4) * qBinomialInt (wordPow u0110 n) [true]) := by
      rw [exaPowunzDenom_def]; ring
    rw [hmid, exa_powunz_qBinomialInt_one_all n, exaPowunzDenom_def,
      show 4 * (n + 1) = 4 * n + 4 by ring, show 8 * (n + 1) = 8 * n + 8 by ring]
    simp only [pow_add]; ring

/-- Closed-form polynomial identity for $(1 - q^4)^2 (1 + q^4) \binom{(0110)^n}{01}_q$ holding for
every $n \ge 0$. -/
theorem exa_powunz_closed_form (n : ℕ) :
    (1 - Polynomial.X ^ 4) ^ 2 * (1 + Polynomial.X ^ 4) * qBinomialInt (wordPow u0110 n) z01 =
      (Polynomial.X + 1) ^ 2 *
        (Polynomial.X ^ 3 -
          (Polynomial.X ^ 2 - Polynomial.X + 1) * (Polynomial.X ^ 4 + 1) * Polynomial.X ^ (4 * n) +
          (Polynomial.X ^ 6 - Polynomial.X ^ 5 + Polynomial.X ^ 4 - Polynomial.X ^ 3 +
            Polynomial.X ^ 2 - Polynomial.X + 1) * Polynomial.X ^ (8 * n)) := by
  have hfac : (1 - (Polynomial.X : Polynomial ℤ) ^ 4) ^ 2 * (1 + Polynomial.X ^ 4) =
      (Polynomial.X + 1) ^ 2 * exaPowunzDenom := by rw [exaPowunzDenom_def]; ring
  rw [hfac, mul_assoc, exa_powunz_denom_mul_closed_form n]

/-- Order-$3$ polynomial recurrence for $p_n = \binom{(0110)^n}{01}_q$:
$p_{n+3} = (1 + q^4 + q^8) p_{n+2} - (q^4 + q^8 + q^{12}) p_{n+1} + q^{12} p_n$. -/
theorem exa_powunz_poly_recurrence (n : ℕ) :
    qBinomialInt (wordPow u0110 (n + 3)) z01 =
      (1 + Polynomial.X ^ 4 + Polynomial.X ^ 8) * qBinomialInt (wordPow u0110 (n + 2)) z01 -
        (Polynomial.X ^ 4 + Polynomial.X ^ 8 + Polynomial.X ^ 12) *
          qBinomialInt (wordPow u0110 (n + 1)) z01 +
        Polynomial.X ^ 12 * qBinomialInt (wordPow u0110 n) z01 := by
  apply mul_left_cancel₀ exa_powunz_denom_ne_zero
  calc exaPowunzDenom * qBinomialInt (wordPow u0110 (n + 3)) z01
      = _ := exa_powunz_denom_mul_closed_form (n + 3)
    _ = (1 + Polynomial.X ^ 4 + Polynomial.X ^ 8) *
            (exaPowunzDenom * qBinomialInt (wordPow u0110 (n + 2)) z01) -
          (Polynomial.X ^ 4 + Polynomial.X ^ 8 + Polynomial.X ^ 12) *
            (exaPowunzDenom * qBinomialInt (wordPow u0110 (n + 1)) z01) +
          Polynomial.X ^ 12 * (exaPowunzDenom * qBinomialInt (wordPow u0110 n) z01) := by
        rw [exa_powunz_denom_mul_closed_form n, exa_powunz_denom_mul_closed_form (n + 1),
          exa_powunz_denom_mul_closed_form (n + 2)]
        simp only [Nat.mul_add, pow_add]; ring
    _ = exaPowunzDenom *
          ((1 + Polynomial.X ^ 4 + Polynomial.X ^ 8) * qBinomialInt (wordPow u0110 (n + 2)) z01 -
            (Polynomial.X ^ 4 + Polynomial.X ^ 8 + Polynomial.X ^ 12) *
              qBinomialInt (wordPow u0110 (n + 1)) z01 +
            Polynomial.X ^ 12 * qBinomialInt (wordPow u0110 n) z01) := by ring

/-- Order-$3$ integer recurrence $b_{n+3} = 3 b_{n+2} - 3 b_{n+1} + b_n$ for
$b_n = \binom{(0110)^n}{01}$ over $\mathbb{Z}$. -/
theorem exa_powunz_int_recurrence (n : ℕ) :
    let b (m : ℕ) : ℤ := qBinomialEval (1 : ℤ) (wordPow u0110 m) z01
    b (n + 3) = 3 * b (n + 2) - 3 * b (n + 1) + b n := by
  intro b
  have hrec := congrArg (Polynomial.eval 1) (exa_powunz_poly_recurrence n)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, eval_one_qBinomialInt] at hrec
  dsimp only [b]; rw [hrec]; ring

/-- Exact integer binomial evaluation $\binom{(0110)^n}{01} = 2 n^2$ for every $n \ge 0$. -/
theorem exa_powunz_eval_one (n : ℕ) :
    qBinomialEval (1 : ℕ) (wordPow u0110 n) z01 = 2 * n ^ 2 := by
  suffices hint : ∀ m : ℕ, qBinomialEval (1 : ℤ) (wordPow u0110 m) z01 = 2 * (m : ℤ) ^ 2 by
    have hcast : ((qBinomialEval (1 : ℕ) (wordPow u0110 n) z01 : ℕ) : ℤ) =
        qBinomialEval (1 : ℤ) (wordPow u0110 n) z01 := by simp [qBinomialEval_def]
    exact Nat.cast_injective (by rw [hcast, hint n]; push_cast; ring)
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [z01_def]
    | 1 => rw [wordPow_one, ← eval_one_qBinomialInt, qBinomialInt_u0110_z01]; norm_num
    | 2 =>
      rw [show wordPow u0110 2 = u0110 ++ u0110 by simp, ← eval_one_qBinomialInt]
      simp [u0110_def, z01_def, qBinomialInt_cons_cons]
    | k + 3 =>
      have hrec := exa_powunz_int_recurrence k; dsimp only at hrec
      rw [hrec, ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)]; push_cast; ring

/-- First eleven terms `0, 2, 8, 18, 32, 50, 72, 98, 128, 162, 200` of
$(\binom{(0110)^n}{01})_{n \ge 0}$. -/
theorem exa_powunz_first_eleven :
    List.ofFn (fun n : Fin 11 ↦ qBinomialEval (1 : ℕ) (wordPow u0110 (n : ℕ)) z01) =
      [0, 2, 8, 18, 32, 50, 72, 98, 128, 162, 200] := by
  have hfn : (fun n : Fin 11 ↦ qBinomialEval (1 : ℕ) (wordPow u0110 (n : ℕ)) z01) =
      fun n : Fin 11 ↦ 2 * (n : ℕ) ^ 2 := funext fun n ↦ exa_powunz_eval_one (n : ℕ)
  rw [hfn]; decide

/-- Exact rational formal power series identity
$D(q) \cdot \mathfrak{s}_{\mathbf{u}, 01}(q) = q^3$ in $\mathbb{Z}\llbracket q \rrbracket$ for
$\mathbf{u} = \cdots (0110)(0110)$. -/
theorem exa_powunz_series_eq :
    (exaPowunzDenom : PowerSeries ℤ) *
        qBinSeriesInt (periodicLeftWord u0110 (by decide)) z01 =
      (PowerSeries.X : PowerSeries ℤ) ^ 3 := by
  ext r; let n := r + 3
  have hlhs : PowerSeries.coeff r
        ((exaPowunzDenom : PowerSeries ℤ) *
          qBinSeriesInt (periodicLeftWord u0110 (by decide)) z01) =
      (exaPowunzDenom * qBinomialInt (wordPow u0110 n) z01).coeff r := by
    rw [← Polynomial.coeff_coe, Polynomial.coe_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; congr 1
    have hp2 : p.2 ≤ r := Finset.mem_antidiagonal.mp hp ▸ Nat.le_add_left p.2 p.1
    have hmul : p.2 + z01.length ≤ n * u0110.length := by
      simp only [z01_def, u0110_def, List.length_cons, List.length_nil]; dsimp [n]; omega
    rw [Polynomial.coeff_coe, coeff_qBinomialInt, coeff_qBinSeriesInt,
      ← leftPrefix_periodicLeftWord_eq_wordPow u0110 (by decide) n,
      coeff_qBinSeries_eq_of_le (periodicLeftWord u0110 (by decide)) z01 hmul]
  rw [hlhs, exa_powunz_denom_mul_closed_form n]
  have h4 : ¬ 4 * n ≤ r := by dsimp [n]; omega
  have h8 : ¬ 8 * n ≤ r := by dsimp [n]; omega
  have hrw : (Polynomial.X ^ 3 -
      (Polynomial.X ^ 2 - Polynomial.X + 1) * (Polynomial.X ^ 4 + 1) * Polynomial.X ^ (4 * n) +
      (Polynomial.X ^ 6 - Polynomial.X ^ 5 + Polynomial.X ^ 4 - Polynomial.X ^ 3 +
        Polynomial.X ^ 2 - Polynomial.X + 1) * Polynomial.X ^ (8 * n) : Polynomial ℤ) =
    Polynomial.X ^ 3 -
      Polynomial.X ^ (4 * n) * ((Polynomial.X ^ 2 - Polynomial.X + 1) * (Polynomial.X ^ 4 + 1)) +
      Polynomial.X ^ (8 * n) * (Polynomial.X ^ 6 - Polynomial.X ^ 5 + Polynomial.X ^ 4 -
        Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1) := by ring
  rw [hrw, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_X_pow_mul']
  simp [h4, h8, Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]

/-- Order-$10$ integer linear recurrence for the coefficients $c_n = [q^n]\mathfrak{s}_{\mathbf{u},
01}$: $c_{n+10} = 2 c_{n+9} - 3 c_{n+8} + 4 c_{n+7} - 4 c_{n+6} + 4 c_{n+5} - 4 c_{n+4} +
4 c_{n+3} - 3 c_{n+2} + 2 c_{n+1} - c_n$. -/
theorem exa_powunz_coeff_recurrence (n : ℕ) :
    let c (m : ℕ) : ℤ :=
      PowerSeries.coeff m (qBinSeriesInt (periodicLeftWord u0110 (by decide)) z01)
    c (n + 10) = 2 * c (n + 9) - 3 * c (n + 8) + 4 * c (n + 7) - 4 * c (n + 6) +
      4 * c (n + 5) - 4 * c (n + 4) + 4 * c (n + 3) - 3 * c (n + 2) + 2 * c (n + 1) - c n := by
  intro c
  let S := qBinSeriesInt (periodicLeftWord u0110 (by decide)) z01
  have hps := congrArg (PowerSeries.coeff (n + 10)) exa_powunz_series_eq
  have hrhs : PowerSeries.coeff (n + 10) ((PowerSeries.X : PowerSeries ℤ) ^ 3) = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp
  have hexp : (exaPowunzDenom : PowerSeries ℤ) * S =
      PowerSeries.C 1 * (PowerSeries.X ^ 10 * S) - PowerSeries.C 2 * (PowerSeries.X ^ 9 * S) +
        PowerSeries.C 3 * (PowerSeries.X ^ 8 * S) - PowerSeries.C 4 * (PowerSeries.X ^ 7 * S) +
        PowerSeries.C 4 * (PowerSeries.X ^ 6 * S) - PowerSeries.C 4 * (PowerSeries.X ^ 5 * S) +
        PowerSeries.C 4 * (PowerSeries.X ^ 4 * S) - PowerSeries.C 4 * (PowerSeries.X ^ 3 * S) +
        PowerSeries.C 3 * (PowerSeries.X ^ 2 * S) - PowerSeries.C 2 * (PowerSeries.X ^ 1 * S) +
        PowerSeries.C 1 * (PowerSeries.X ^ 0 * S) := by
    change Polynomial.coeToPowerSeries.ringHom exaPowunzDenom * S = _
    rw [exa_powunz_denom_expand]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]; ring
  change PowerSeries.coeff (n + 10) ((exaPowunzDenom : PowerSeries ℤ) * S) = _ at hps
  rw [hexp, hrhs] at hps
  have hterm : ∀ (a : ℤ) (k : ℕ) (hk : k ≤ 10),
      PowerSeries.coeff (n + 10) (PowerSeries.C a * ((PowerSeries.X : PowerSeries ℤ) ^ k * S)) =
        a * c (n + (10 - k)) := fun a k hk ↦ by
    rw [PowerSeries.coeff_C_mul, show n + 10 = (n + (10 - k)) + k by omega,
      PowerSeries.coeff_X_pow_mul]
  simp only [map_add, map_sub,
    hterm 1 10 (by decide), hterm 2 9 (by decide), hterm 3 8 (by decide), hterm 4 7 (by decide),
    hterm 4 6 (by decide), hterm 4 5 (by decide), hterm 4 4 (by decide), hterm 4 3 (by decide),
    hterm 3 2 (by decide), hterm 2 1 (by decide), hterm 1 0 (by decide),
    Nat.reduceSub, Nat.add_zero] at hps
  omega

end WorkedExample

end Papers.arxiv_2402_05657
