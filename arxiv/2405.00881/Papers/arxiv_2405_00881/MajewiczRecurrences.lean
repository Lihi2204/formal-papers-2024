module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Kalai, Doron Zeilberger, "Bijective and
   Automated Approaches to Abel Sums", arXiv:2405.00881, https://arxiv.org/abs/2405.00881v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2405_00881.SisterCeline

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Majewicz's Abel–Celine Technique and Explicit Functional Recurrences

This module formalizes Majewicz's adaptation of Sister Celine's method to generalized Abel-type
sums and its sample outputs in Part II of Gil Kalai and Doron Zeilberger, *Bijective and Automated
Approaches to Abel Sums* (`arXiv:2405.00881v1`), under standard Lean axioms:

1. **Majewicz's Abel–Celine technique**: general Abel-type summands and sums (`majewiczSummand`,
   `majewiczSum`), bilateral finitely supported sum representation (`majewiczSum_eq_finsum`),
   forward and backward shifted summation theorems (`majewiczSum_recurrence_eq_zero`,
   `majewiczSum_backward_recurrence_eq_zero`), the `(p, q)`-independent kernel shift ratio
   (`majewiczKernel_shift_div`), cleared kernel polynomials and linear degree bound
   (`majewiczClearedKernelPoly`, `eval_majewiczClearedKernelPoly`,
   `majewiczClearedKernelPoly_natDegree_le`), and universal operator existence
   (`exists_majewicz_operator`).
2. **Sample Outputs 1 and 2**: explicit functional recurrences for the binomial Abel–Celine sum
   `binomAbelSum` ($F_{n,k} = \binom{n}{k}$) and inverse-factorial (Bessel-type) Abel–Celine sum
   `besselAbelSum` ($F_{n,k} = \frac{1}{k!^2 (n - k)!}$) across general integer exponents
   (`binomAbelSum_recurrence`, `besselAbelSum_recurrence`), the unconditional polynomial-exponent
   regime $1 \le p$, $0 \le q$ (`binomAbelSum_recurrence_of_nonneg`,
   `besselAbelSum_recurrence_of_nonneg`), and formal rational functions $\mathbb{Q}(R, S, X)$
   (`FormalAbelField`, `binomAbelSum_formal_recurrence`, `besselAbelSum_formal_recurrence`).

## Main declarations

* `Papers.arxiv_2405_00881.majewiczSummand`, `Papers.arxiv_2405_00881.majewiczSum`,
  `Papers.arxiv_2405_00881.majewiczSum_eq_finsum`: generalized Abel–Celine summand and sum.
* `Papers.arxiv_2405_00881.majewiczSum_recurrence_eq_zero`,
  `Papers.arxiv_2405_00881.majewiczSum_backward_recurrence_eq_zero`: forward and backward
  shifted summation theorems.
* `Papers.arxiv_2405_00881.majewiczKernel_shift_div`,
  `Papers.arxiv_2405_00881.majewiczClearedKernelPoly`,
  `Papers.arxiv_2405_00881.majewiczClearedKernelPoly_natDegree_le`,
  `Papers.arxiv_2405_00881.exists_majewicz_operator`: `(p, q)`-free kernel shift ratio, cleared
  kernel polynomial, linear degree bound, and operator existence.
* `Papers.arxiv_2405_00881.binomAbelSum`,
  `Papers.arxiv_2405_00881.binomAbelSum_recurrence`,
  `Papers.arxiv_2405_00881.binomAbelSum_recurrence_of_nonneg`,
  `Papers.arxiv_2405_00881.binomAbelSum_formal_recurrence`: Sample Output 1 (binomial
  Abel–Celine functional recurrence).
* `Papers.arxiv_2405_00881.besselAbelSum`,
  `Papers.arxiv_2405_00881.besselAbelSum_recurrence`,
  `Papers.arxiv_2405_00881.besselAbelSum_recurrence_of_nonneg`,
  `Papers.arxiv_2405_00881.besselAbelSum_formal_recurrence`: Sample Output 2 (inverse-factorial
  Abel–Celine functional recurrence).
* `Papers.arxiv_2405_00881.FormalAbelField`, `Papers.arxiv_2405_00881.formalVarR`,
  `Papers.arxiv_2405_00881.formalVarS`, `Papers.arxiv_2405_00881.formalVarX`: field
  $\mathbb{Q}(R, S, X)$ of formal rational functions in three indeterminates.

## Source correspondence

* Part II, Majewicz's Abel–Celine technique, Equations (12)–(14) (`main.tex`, lines 209–233):
  `majewiczSummand`, `majewiczSum`, `majewiczSum_eq_finsum`, `majewiczSum_recurrence_eq_zero`,
  `majewiczSum_backward_recurrence_eq_zero`, `majewiczKernel_shift_div`,
  `majewiczClearedKernelPoly`, `eval_majewiczClearedKernelPoly`,
  `majewiczClearedKernelPoly_natDegree_le`, `exists_majewicz_operator`.
* Part II, Sample Output 1 (`main.tex`, lines 258–266): `binomAbelSum`, `binomAbelSum_recurrence`,
  `binomAbelSum_recurrence_of_nonneg`, `binomAbelSum_formal_recurrence`.
* Part II, Sample Output 2 (`main.tex`, lines 272–286): `besselAbelSum`,
  `besselAbelSum_recurrence`, `besselAbelSum_recurrence_of_nonneg`,
  `besselAbelSum_formal_recurrence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00881

open scoped Polynomial

/-! ### Part 3: Majewicz's Abel–Celine Technique -/

section MajewiczCore

variable {K : Type*} [Field K]

/-- Extended Abel–Celine summand
$\overline{F}_{n,k}(r, s) = F(n, k) (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$ for
$0 \le k \le n$, and $0$ outside $0 \le k \le n$. -/
def majewiczSummand (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (k : ℤ) (r s : K) : K :=
  if 0 ≤ k ∧ k ≤ (n : ℤ) then
    F n k.toNat * (r + (k : K)) ^ (k - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - k + q) * x ^ k
  else 0

/-- Definitional unfolding of `majewiczSummand`. -/
theorem majewiczSummand_def (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (k : ℤ) (r s : K) :
    majewiczSummand F p q x n k r s =
      if 0 ≤ k ∧ k ≤ (n : ℤ) then
        F n k.toNat * (r + (k : K)) ^ (k - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - k + q) * x ^ k
      else 0 := by
  rfl

@[simp, grind =]
theorem majewiczSummand_of_neg {F : ℕ → ℕ → K} {p q : ℤ} {x : K} {n : ℕ} {k : ℤ}
    (hk : k < 0) (r s : K) :
    majewiczSummand F p q x n k r s = 0 := by
  rw [majewiczSummand, ite_eq_right]; omega

@[simp, grind =]
theorem majewiczSummand_of_gt {F : ℕ → ℕ → K} {p q : ℤ} {x : K} {n : ℕ} {k : ℤ}
    (hk : (n : ℤ) < k) (r s : K) :
    majewiczSummand F p q x n k r s = 0 := by
  rw [majewiczSummand, ite_eq_right]; omega

@[simp, grind =]
theorem majewiczSummand_natCast_of_le (F : ℕ → ℕ → K) (p q : ℤ) (x : K) {n k : ℕ}
    (hk : k ≤ n) (r s : K) :
    majewiczSummand F p q x n (k : ℤ) r s =
      F n k * (r + (k : K)) ^ ((k : ℤ) - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) *
        x ^ (k : ℤ) := by
  rw [majewiczSummand, ite_eq_left ⟨Nat.cast_nonneg k, Nat.cast_le.mpr hk⟩]; simp

/-- General Abel-type sum
$a_n(r, s) = \sum_{k=0}^n F(n, k) (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$ studied in
Majewicz's adaptation of Sister Celine's method. -/
def majewiczSum (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (r s : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    F n k * (r + (k : K)) ^ ((k : ℤ) - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) *
      x ^ (k : ℤ)

/-- Definitional unfolding of `majewiczSum` as a finite sum over `Finset.range (n + 1)`. -/
theorem majewiczSum_def (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    majewiczSum F p q x n r s =
      ∑ k ∈ Finset.range (n + 1),
        F n k * (r + (k : K)) ^ ((k : ℤ) - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - (k : ℤ) + q) *
          x ^ (k : ℤ) := by
  rfl

private lemma majewiczSummand_support_subset (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    Function.support (fun k : ℤ ↦ majewiczSummand F p q x n k r s) ⊆
      (((Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) := by
  intro k hk
  have hbounds : 0 ≤ k ∧ k ≤ (n : ℤ) := by
    by_contra hnot
    exact Function.mem_support.mp hk (by rw [majewiczSummand, ite_eq_right hnot])
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨k.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hbounds.1⟩

private lemma majewiczSummand_finiteSupport (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    Function.HasFiniteSupport (fun k : ℤ ↦ majewiczSummand F p q x n k r s) :=
  ((Finset.range (n + 1)).image (Nat.cast : ℕ → ℤ)).finite_toSet.subset
    (majewiczSummand_support_subset F p q x n r s)

/-- Representation of `majewiczSum` as the bilateral finitely supported sum of `majewiczSummand`
over all $k \in \mathbb{Z}$. -/
theorem majewiczSum_eq_finsum (F : ℕ → ℕ → K) (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    majewiczSum F p q x n r s = ∑ᶠ k : ℤ, majewiczSummand F p q x n k r s := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (majewiczSummand_support_subset F p q x n r s),
    Finset.sum_image (fun _ _ _ _ hab ↦ Nat.cast_injective hab), majewiczSum_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact (majewiczSummand_natCast_of_le F p q x (by omega) r s).symm

/-- **Majewicz's Abel–Celine summation theorem** (forward shifts): if coefficients $b_{i, j}$
independent of $k$ satisfy
$\sum_{i=0}^L \sum_{j=0}^M b_{i,j} \overline{F}_{n + i, k + j}(r - j, s + j) = 0$ for every
$k \in \mathbb{Z}$, then the Abel-type sums $a_m(r, s)$ satisfy the functional recurrence
$\sum_{i=0}^L \sum_{j=0}^M b_{i,j} a_{n + i}(r - j, s + j) = 0$. -/
theorem majewiczSum_recurrence_eq_zero (F : ℕ → ℕ → K) (p q : ℤ) (x : K)
    {L M : ℕ} (n : ℕ) (r s : K) (b : Fin (L + 1) → Fin (M + 1) → K)
    (hrec : ∀ k : ℤ,
      ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
        b i j * majewiczSummand F p q x (n + i.1) (k + j.1) (r - (j.1 : K)) (s + (j.1 : K)) = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
      b i j * majewiczSum F p q x (n + i.1) (r - (j.1 : K)) (s + (j.1 : K)) = 0 := by
  have h := finsum_double_shift_eq_zero b
    (fun i j k ↦ majewiczSummand F p q x (n + i.1) k (r - (j.1 : K)) (s + (j.1 : K)))
    (fun j ↦ (j.1 : ℤ))
    (fun i j ↦ majewiczSummand_finiteSupport F p q x (n + i.1) (r - (j.1 : K)) (s + (j.1 : K)))
    hrec
  simpa [← majewiczSum_eq_finsum] using h

/-- Backward-shift formulation of Majewicz's Abel–Celine summation theorem: if
$\sum_{i=0}^L \sum_{j=0}^M b_{i,j} \overline{F}_{n - i, k - j}(r + j, s - j) = 0$ for every
$k \in \mathbb{Z}$, then
$\sum_{i=0}^L \sum_{j=0}^M b_{i,j} a_{n - i}(r + j, s - j) = 0$. -/
theorem majewiczSum_backward_recurrence_eq_zero (F : ℕ → ℕ → K) (p q : ℤ) (x : K)
    {L M : ℕ} (n : ℕ) (r s : K) (b : Fin (L + 1) → Fin (M + 1) → K)
    (hrec : ∀ k : ℤ,
      ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
        b i j * majewiczSummand F p q x (n - i.1) (k - j.1) (r + (j.1 : K)) (s - (j.1 : K)) = 0) :
    ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
      b i j * majewiczSum F p q x (n - i.1) (r + (j.1 : K)) (s - (j.1 : K)) = 0 := by
  have h := finsum_double_shift_eq_zero b
    (fun i j k ↦ majewiczSummand F p q x (n - i.1) k (r + (j.1 : K)) (s - (j.1 : K)))
    (fun j ↦ -(j.1 : ℤ))
    (fun i j ↦ majewiczSummand_finiteSupport F p q x (n - i.1) (r + (j.1 : K)) (s - (j.1 : K)))
    (fun k ↦ by simpa only [← sub_eq_add_neg] using hrec k)
  simpa [← majewiczSum_eq_finsum] using h

/-- **Majewicz's shifted-ratio identity**: under the compensated shift
$(n, k, r, s) \mapsto (n + i, k + j, r - j, s + j)$, the Abel kernel ratio simplifies to
$(r + k)^j (s - k)^{i - j} x^j$, which is rational in $k$ and completely independent of the integer
parameters $p$ and $q$. -/
theorem majewiczKernel_shift_div (p q : ℤ) {x r s : K} {n i j : ℕ} {k : ℤ}
    (hrk : r + (k : K) ≠ 0) (hsk : s - (k : K) ≠ 0) (hx : x ≠ 0) :
    ((r - (j : K) + ((k + (j : ℤ) : ℤ) : K)) ^ (k + (j : ℤ) - 1 + p) *
        (s + (j : K) - ((k + (j : ℤ) : ℤ) : K)) ^ (((n + i : ℕ) : ℤ) - (k + (j : ℤ)) + q) *
        x ^ (k + (j : ℤ))) /
      ((r + (k : K)) ^ (k - 1 + p) * (s - (k : K)) ^ ((n : ℤ) - k + q) * x ^ k) =
      (r + (k : K)) ^ j * (s - (k : K)) ^ ((i : ℤ) - (j : ℤ)) * x ^ j := by
  rw [show r - (j : K) + ((k + (j : ℤ) : ℤ) : K) = r + (k : K) by push_cast; ring,
    show s + (j : K) - ((k + (j : ℤ) : ℤ) : K) = s - (k : K) by push_cast; ring,
    show k + (j : ℤ) - 1 + p = (k - 1 + p) + (j : ℤ) by omega,
    show ((n + i : ℕ) : ℤ) - (k + (j : ℤ)) + q = ((n : ℤ) - k + q) + ((i : ℤ) - (j : ℤ)) by omega,
    zpow_add₀ hrk, zpow_add₀ hsk, zpow_add₀ hx, zpow_natCast, zpow_natCast]
  field_simp [zpow_ne_zero _ hrk, zpow_ne_zero _ hsk, zpow_ne_zero _ hx]

/-- Cleared polynomial factor $(r + X)^j (s - X)^{M + i - j} x^j \in K[X]$ obtained by multiplying
Majewicz's kernel shift ratio $(r + k)^j (s - k)^{i - j} x^j$ by the common denominator
$(s - X)^M$. -/
noncomputable def majewiczClearedKernelPoly (r s x : K) (L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) : K[X] :=
  (Polynomial.C r + Polynomial.X) ^ j.1 *
    (Polynomial.C s - Polynomial.X) ^ (M + i.1 - j.1) *
    Polynomial.C (x ^ j.1)

/-- Definitional unfolding of `majewiczClearedKernelPoly`. -/
theorem majewiczClearedKernelPoly_def (r s x : K) (L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) :
    majewiczClearedKernelPoly r s x L M i j =
      (Polynomial.C r + Polynomial.X) ^ j.1 *
        (Polynomial.C s - Polynomial.X) ^ (M + i.1 - j.1) *
        Polynomial.C (x ^ j.1) := by
  rfl

@[simp, grind =]
theorem eval_majewiczClearedKernelPoly (r s x : K) (L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) (y : K) :
    (majewiczClearedKernelPoly r s x L M i j).eval y =
      (r + y) ^ j.1 * (s - y) ^ (M + i.1 - j.1) * x ^ j.1 := by
  simp [majewiczClearedKernelPoly_def]

/-- The cleared Majewicz kernel polynomial has degree at most $M + i \le L + M$ (linear in the
shift orders $L$ and $M$, and independent of $p$ and $q$). -/
theorem majewiczClearedKernelPoly_natDegree_le (r s x : K) (L M : ℕ)
    (i : Fin (L + 1)) (j : Fin (M + 1)) :
    (majewiczClearedKernelPoly r s x L M i j).natDegree ≤ L + M := by
  rw [majewiczClearedKernelPoly_def]
  have h1 : ((Polynomial.C r + Polynomial.X) ^ j.1).natDegree ≤ j.1 := by
    have hd : (Polynomial.C r + Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, max_eq_right (Nat.zero_le 1)])
    exact Polynomial.natDegree_pow_le.trans (by nlinarith)
  have h2 : ((Polynomial.C s - Polynomial.X) ^ (M + i.1 - j.1)).natDegree ≤ M + i.1 - j.1 := by
    have hd : (Polynomial.C s - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, max_eq_right (Nat.zero_le 1)])
    exact Polynomial.natDegree_pow_le.trans (by nlinarith)
  have h3 : (Polynomial.C (x ^ j.1)).natDegree = 0 := Polynomial.natDegree_C _
  have hm1 := Polynomial.natDegree_mul_le
    (p := (Polynomial.C r + Polynomial.X) ^ j.1)
    (q := (Polynomial.C s - Polynomial.X) ^ (M + i.1 - j.1))
  have hm2 := Polynomial.natDegree_mul_le
    (p := (Polynomial.C r + Polynomial.X) ^ j.1 *
      (Polynomial.C s - Polynomial.X) ^ (M + i.1 - j.1))
    (q := Polynomial.C (x ^ j.1))
  omega

/-- **Majewicz's Abel–Celine solvability theorem**: for any cleared hypergeometric numerator family
$H_{L, M}(i, j) \in K[X]$ of degree at most $A (L + M) + B$, multiplying by the cleared Abel kernel
polynomial `majewiczClearedKernelPoly` produces total degree at most $(A + 1)(L + M) + B$, so there
always exist orders $(L, M)$ admitting a nonzero Majewicz operator $b \ne 0$. -/
theorem exists_majewicz_operator (r s x : K) (A B : ℕ)
    (H : ∀ L M : ℕ, Fin (L + 1) → Fin (M + 1) → K[X])
    (hdeg : ∀ L M (i : Fin (L + 1)) (j : Fin (M + 1)),
      (H L M i j).natDegree ≤ A * (L + M) + B) :
    ∃ L M : ℕ, ∃ b : Fin (L + 1) → Fin (M + 1) → K,
      b ≠ 0 ∧
        ∑ i : Fin (L + 1), ∑ j : Fin (M + 1),
          Polynomial.C (b i j) * (H L M i j * majewiczClearedKernelPoly r s x L M i j) = 0 :=
  exists_celine_poly_operator_linear (A + 1) B
    (fun L M i j ↦ H L M i j * majewiczClearedKernelPoly r s x L M i j) fun L M i j ↦
      Polynomial.natDegree_mul_le.trans <|
        (Nat.add_le_add (hdeg L M i j)
          (majewiczClearedKernelPoly_natDegree_le r s x L M i j)).trans_eq (by ring)

end MajewiczCore

/-! ### Part 4: Sample Outputs 1 and 2 (Binomial and Inverse-Factorial Abel Sums) -/

section SampleOutputs

private lemma zpow_add_one_of_ne_neg_one {K : Type*} [Field K] (a : K) {m : ℤ}
    (hm : m ≠ -1 ∨ a ≠ 0) : a ^ (m + 1) = a * a ^ m := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases hm with hm1 | ha0
    · by_cases h0 : m = 0
      · subst h0; simp
      · rw [zero_zpow _ (by omega), zero_mul]
    · exact absurd rfl ha0
  · rw [zpow_add_one₀ ha, mul_comm]

private lemma zpow_add_two_of_ne {K : Type*} [Field K] (a : K) {m : ℤ}
    (hm1 : m ≠ -1 ∨ a ≠ 0) (hm2 : m + 1 ≠ -1 ∨ a ≠ 0) :
    a ^ (m + 2) = a ^ 2 * a ^ m := by
  rw [show m + 2 = (m + 1) + 1 by omega, zpow_add_one_of_ne_neg_one a hm2,
    zpow_add_one_of_ne_neg_one a hm1]
  ring

private lemma mul_zpow_pred_nat {K : Type*} [Field K] (x : K) {k : ℕ} (hk1 : 1 ≤ k) :
    x * x ^ ((k - 1 : ℕ) : ℤ) = x ^ (k : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_mul, zero_zpow _ (by omega)]
  · rw [show (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 by omega, zpow_add_one₀ hx0, mul_comm]

private lemma majewiczSummand_shift1_natCast {K : Type*} [Field K] (F : ℕ → ℕ → K) (p q : ℤ)
    (x : K) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k - 1 ≤ m) (r s : K) :
    majewiczSummand F p q x m ((k : ℤ) - 1) (r + 1) (s - 1) =
      F m (k - 1) * (r + (k : K)) ^ (((k - 1 : ℕ) : ℤ) - 1 + p) *
        (s - (k : K)) ^ ((m : ℤ) - ((k - 1 : ℕ) : ℤ) + q) * x ^ ((k - 1 : ℕ) : ℤ) := by
  rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega, majewiczSummand_natCast_of_le F p q x hkm,
    show r + 1 + ((k - 1 : ℕ) : K) = r + (k : K) by rw [Nat.cast_sub hk1, Nat.cast_one]; ring,
    show s - 1 - ((k - 1 : ℕ) : K) = s - (k : K) by rw [Nat.cast_sub hk1, Nat.cast_one]; ring]

private lemma factor_four_mul_zpow {K : Type*} [Field K] (x : K) {k : ℕ}
    (hxk : x * x ^ ((k - 1 : ℕ) : ℤ) = x ^ (k : ℤ))
    (t₀ t₁ t₂ t₃ c₁ c₂ c₃ w : K)
    (h : t₀ - c₁ * t₁ - c₂ * t₂ + c₃ * t₃ = 0) :
    t₀ * w * x ^ (k : ℤ) - c₁ * x * (t₁ * w * x ^ ((k - 1 : ℕ) : ℤ)) -
        c₂ * (t₂ * w * x ^ (k : ℤ)) - (-c₃ * x) * (t₃ * w * x ^ ((k - 1 : ℕ) : ℤ)) = 0 := by
  calc t₀ * w * x ^ (k : ℤ) - c₁ * x * (t₁ * w * x ^ ((k - 1 : ℕ) : ℤ)) -
          c₂ * (t₂ * w * x ^ (k : ℤ)) - (-c₃ * x) * (t₃ * w * x ^ ((k - 1 : ℕ) : ℤ))
      = (t₀ * x ^ (k : ℤ) - c₁ * t₁ * (x * x ^ ((k - 1 : ℕ) : ℤ)) -
          c₂ * t₂ * x ^ (k : ℤ) + c₃ * t₃ * (x * x ^ ((k - 1 : ℕ) : ℤ))) * w := by ring
    _ = (t₀ - c₁ * t₁ - c₂ * t₂ + c₃ * t₃) * (x ^ (k : ℤ) * w) := by rw [hxk]; ring
    _ = 0 := by rw [h, zero_mul]

private lemma factor_six_mul_zpow {K : Type*} [Field K] (x : K) {k : ℕ}
    (hxk : x * x ^ ((k - 1 : ℕ) : ℤ) = x ^ (k : ℤ))
    (α₀ α₁ α₂ α₃ α₄ α₅ u₀ u₁ u₂ u₃ u₄ u₅ w : K)
    (h : α₀ * u₀ - α₁ * u₁ - α₂ * u₂ + α₃ * u₃ + α₄ * u₄ - α₅ * u₅ = 0) :
    α₀ * (u₀ * w * x ^ (k : ℤ)) - α₁ * x * (u₁ * w * x ^ ((k - 1 : ℕ) : ℤ)) -
        α₂ * (u₂ * w * x ^ (k : ℤ)) + α₃ * x * (u₃ * w * x ^ ((k - 1 : ℕ) : ℤ)) +
        α₄ * (u₄ * w * x ^ (k : ℤ)) - α₅ * x * (u₅ * w * x ^ ((k - 1 : ℕ) : ℤ)) = 0 := by
  calc α₀ * (u₀ * w * x ^ (k : ℤ)) - α₁ * x * (u₁ * w * x ^ ((k - 1 : ℕ) : ℤ)) -
          α₂ * (u₂ * w * x ^ (k : ℤ)) + α₃ * x * (u₃ * w * x ^ ((k - 1 : ℕ) : ℤ)) +
          α₄ * (u₄ * w * x ^ (k : ℤ)) - α₅ * x * (u₅ * w * x ^ ((k - 1 : ℕ) : ℤ))
      = (α₀ * u₀ * x ^ (k : ℤ) - α₁ * u₁ * (x * x ^ ((k - 1 : ℕ) : ℤ)) -
          α₂ * u₂ * x ^ (k : ℤ) + α₃ * u₃ * (x * x ^ ((k - 1 : ℕ) : ℤ)) +
          α₄ * u₄ * x ^ (k : ℤ) - α₅ * u₅ * (x * x ^ ((k - 1 : ℕ) : ℤ))) * w := by ring
    _ = (α₀ * u₀ - α₁ * u₁ - α₂ * u₂ + α₃ * u₃ + α₄ * u₄ - α₅ * u₅) * (x ^ (k : ℤ) * w) := by
          rw [hxk]; ring
    _ = 0 := by rw [h, zero_mul]

/-- Binomial Abel–Celine sum
$a_n(r, s) = \sum_{k=0}^n \binom{n}{k} (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$. -/
def binomAbelSum {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) : K :=
  majewiczSum (fun m j ↦ (m.choose j : K)) p q x n r s

/-- Definitional unfolding of `binomAbelSum` as `majewiczSum` specialized to binomial weights. -/
theorem binomAbelSum_def {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    binomAbelSum p q x n r s = majewiczSum (fun m j ↦ (m.choose j : K)) p q x n r s := by
  rfl

private lemma binom_poly_core {K : Type*} [Field K] {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) (r s : K) :
    (n.choose k : K) * (r + (k : K)) * (s - (k : K)) -
      ((n : K) + r) * ((n - 1).choose (k - 1) : K) * (s - (k : K)) -
      s * ((n - 1).choose k : K) * (r + (k : K)) +
      ((n : K) - 1) * (r + s) * ((n - 2).choose (k - 1) : K) = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hsum : (n.choose k : K) = ((n - 1).choose (k - 1) : K) + ((n - 1).choose k : K) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn1
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    simpa [Nat.add_sub_cancel, add_comm] using
      congr_arg (Nat.cast (R := K)) (Nat.choose_succ_succ' n' k')
  have habs_l : (k : K) * (n.choose k : K) = (n : K) * ((n - 1).choose (k - 1) : K) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn1
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have hcast := congr_arg (Nat.cast (R := K)) (Nat.add_one_mul_choose_eq n' k').symm
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast ⊢
    rw [mul_comm, hcast]
  have habs_2 : (((n : K) - 1) - ((k : K) - 1)) * ((n - 1).choose (k - 1) : K) =
      ((n : K) - 1) * ((n - 2).choose (k - 1) : K) := by
    obtain ⟨n'', hn''⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - 1)
    have hcast := congr_arg (Nat.cast (R := K)) (Nat.choose_mul_succ_eq n'' (k - 1)).symm
    rw [← hn'', show n'' = n - 2 by omega, Nat.cast_mul,
      Nat.cast_sub (by omega : k - 1 ≤ n - 1), Nat.cast_mul,
      Nat.cast_sub hn1, Nat.cast_sub hk1, Nat.cast_one] at hcast
    rw [mul_comm, hcast, mul_comm]
  have hk_id : (k : K) * ((n - 1).choose k : K) =
      ((n : K) - (k : K)) * ((n - 1).choose (k - 1) : K) := by
    rw [hsum] at habs_l
    calc (k : K) * ((n - 1).choose k : K)
        = (k : K) * (((n - 1).choose (k - 1) : K) + ((n - 1).choose k : K)) -
            (k : K) * ((n - 1).choose (k - 1) : K) := by ring
      _ = ((n : K) - (k : K)) * ((n - 1).choose (k - 1) : K) := by rw [habs_l]; ring
  calc (n.choose k : K) * (r + (k : K)) * (s - (k : K)) -
        ((n : K) + r) * ((n - 1).choose (k - 1) : K) * (s - (k : K)) -
        s * ((n - 1).choose k : K) * (r + (k : K)) +
        ((n : K) - 1) * (r + s) * ((n - 2).choose (k - 1) : K)
      = (((n - 1).choose (k - 1) : K) + ((n - 1).choose k : K)) * (r + (k : K)) * (s - (k : K)) -
          ((n : K) + r) * ((n - 1).choose (k - 1) : K) * (s - (k : K)) -
          s * ((n - 1).choose k : K) * (r + (k : K)) +
          (r + s) * (((n : K) - 1) * ((n - 2).choose (k - 1) : K)) := by rw [hsum]; ring
    _ = -(r + (k : K)) * ((k : K) * ((n - 1).choose k : K) -
          ((n : K) - (k : K)) * ((n - 1).choose (k - 1) : K)) := by rw [← habs_2]; ring
    _ = 0 := by rw [hk_id, sub_self, mul_zero]

private lemma binomAbelSummand_recurrence {K : Type*} [Field K] {p q : ℤ} (x : K)
    {n : ℕ} (hn : 2 ≤ n) {r s : K}
    (hr : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) - 2 + p = -1 → r + (k : K) ≠ 0)
    (hs : ∀ k : ℕ, k ≤ n - 1 → (n : ℤ) - 1 - (k : ℤ) + q = -1 → s - (k : K) ≠ 0)
    (k : ℤ) :
    let Fb : ℕ → ℕ → K := fun m j ↦ (m.choose j : K)
    majewiczSummand Fb p q x n k r s -
      ((n : K) * x + r * x) * majewiczSummand Fb p q x (n - 1) (k - 1) (r + 1) (s - 1) -
      s * majewiczSummand Fb p q x (n - 1) k r s -
      (-(n : K) * r * x - (n : K) * s * x + r * x + s * x) *
        majewiczSummand Fb p q x (n - 2) (k - 1) (r + 1) (s - 1) = 0 := by
  intro Fb
  by_cases hk0 : k < 0
  · rw [majewiczSummand_of_neg hk0, majewiczSummand_of_neg (by omega),
      majewiczSummand_of_neg hk0, majewiczSummand_of_neg (by omega)]; ring
  push Not at hk0
  by_cases hkn : (n : ℤ) < k
  · rw [majewiczSummand_of_gt hkn, majewiczSummand_of_gt (by omega),
      majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega)]; ring
  push Not at hkn
  lift k to ℕ using hk0
  have hkn_nat : k ≤ n := Int.ofNat_le.mp hkn
  rcases eq_or_ne k 0 with rfl | hk_nz
  · rw [majewiczSummand_natCast_of_le Fb p q x hkn_nat, majewiczSummand_of_neg (by omega),
      majewiczSummand_natCast_of_le Fb p q x (by omega), majewiczSummand_of_neg (by omega),
      show (n : ℤ) - ((0 : ℕ) : ℤ) + q = (((n - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + q) + 1 by omega,
      zpow_add_one_of_ne_neg_one _ (or_iff_not_imp_left.mpr fun h ↦ hs 0 (by omega) (by omega))]
    simp only [Fb, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero]; ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_nz
    have hrk : ((k - 1 : ℕ) : ℤ) - 1 + p ≠ -1 ∨ r + (k : K) ≠ 0 :=
      or_iff_not_imp_left.mpr fun h ↦ hr k hk1 hkn_nat (by omega)
    have hxk := mul_zpow_pred_nat x hk1
    rcases eq_or_lt_of_le hkn_nat with rfl | hk_lt_n
    · rw [majewiczSummand_natCast_of_le Fb p q x le_rfl,
        majewiczSummand_shift1_natCast Fb p q x hk1 le_rfl,
        majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega),
        show ((k : ℤ) - 1 + p) = (((k - 1 : ℕ) : ℤ) - 1 + p) + 1 by omega,
        zpow_add_one_of_ne_neg_one _ hrk,
        show ((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q = (k : ℤ) - (k : ℤ) + q by omega]
      simp only [Fb, Nat.choose_self, Nat.cast_one, mul_zero, sub_zero, one_mul]
      set Rp := (r + (k : K)) ^ (((k - 1 : ℕ) : ℤ) - 1 + p)
      set Sp := (s - (k : K)) ^ ((k : ℤ) - (k : ℤ) + q)
      calc (r + (k : K)) * Rp * Sp * x ^ (k : ℤ) -
            ((k : K) * x + r * x) * (Rp * Sp * x ^ ((k - 1 : ℕ) : ℤ))
          = (r + (k : K)) * Rp * Sp * (x ^ (k : ℤ) - x * x ^ ((k - 1 : ℕ) : ℤ)) := by ring
        _ = 0 := by rw [hxk, sub_self, mul_zero]
    · have hkn1 : k ≤ n - 1 := by omega
      have hsk : ((n - 1 : ℕ) : ℤ) - (k : ℤ) + q ≠ -1 ∨ s - (k : K) ≠ 0 :=
        or_iff_not_imp_left.mpr fun h ↦ hs k hkn1 (by omega)
      rw [majewiczSummand_natCast_of_le Fb p q x hkn_nat,
        majewiczSummand_shift1_natCast Fb p q x hk1 (by omega),
        majewiczSummand_natCast_of_le Fb p q x hkn1,
        majewiczSummand_shift1_natCast Fb p q x hk1 (by omega),
        show ((k : ℤ) - 1 + p) = (((k - 1 : ℕ) : ℤ) - 1 + p) + 1 by omega,
        zpow_add_one_of_ne_neg_one _ hrk,
        show (n : ℤ) - (k : ℤ) + q = (((n - 1 : ℕ) : ℤ) - (k : ℤ) + q) + 1 by omega,
        show ((n - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
          (((n - 1 : ℕ) : ℤ) - (k : ℤ) + q) + 1 by omega,
        show ((n - 2 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
          ((n - 1 : ℕ) : ℤ) - (k : ℤ) + q by omega,
        zpow_add_one_of_ne_neg_one _ hsk]
      set Rp := (r + (k : K)) ^ (((k - 1 : ℕ) : ℤ) - 1 + p)
      set Sp := (s - (k : K)) ^ (((n - 1 : ℕ) : ℤ) - (k : ℤ) + q)
      have hc := factor_four_mul_zpow x hxk
        (Fb n k * (r + (k : K)) * (s - (k : K))) (Fb (n - 1) (k - 1) * (s - (k : K)))
        (Fb (n - 1) k * (r + (k : K))) (Fb (n - 2) (k - 1))
        ((n : K) + r) s (((n : K) - 1) * (r + s)) (Rp * Sp)
        (by simpa [Fb, mul_assoc, mul_left_comm, mul_comm] using binom_poly_core hn hk1 hkn1 r s)
      convert hc using 1; ring

/-- **Binomial Abel–Celine recurrence** (general integer exponents $p, q \in \mathbb{Z}$):
for $n \ge 2$, whenever the single exponent $-1 \mapsto 0$ transitions avoid zero bases,
$a_n(r, s) = (n x + r x) a_{n-1}(r + 1, s - 1) + s a_{n-1}(r, s) +
(-n r x - n s x + r x + s x) a_{n-2}(r + 1, s - 1)$. -/
theorem binomAbelSum_recurrence {K : Type*} [Field K] (p q : ℤ) (x : K)
    {n : ℕ} (hn : 2 ≤ n) {r s : K}
    (hr : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) - 2 + p = -1 → r + (k : K) ≠ 0)
    (hs : ∀ k : ℕ, k ≤ n - 1 → (n : ℤ) - 1 - (k : ℤ) + q = -1 → s - (k : K) ≠ 0) :
    binomAbelSum p q x n r s =
      ((n : K) * x + r * x) * binomAbelSum p q x (n - 1) (r + 1) (s - 1) +
        s * binomAbelSum p q x (n - 1) r s +
        (-(n : K) * r * x - (n : K) * s * x + r * x + s * x) *
          binomAbelSum p q x (n - 2) (r + 1) (s - 1) := by
  let Fb : ℕ → ℕ → K := fun m j ↦ (m.choose j : K)
  let c₁ : K := (n : K) * x + r * x
  let c₂ : K := -(n : K) * r * x - (n : K) * s * x + r * x + s * x
  let b : Fin 3 → Fin 2 → K := ![![1, 0], ![-s, -c₁], ![0, -c₂]]
  have hsum := majewiczSum_backward_recurrence_eq_zero Fb p q x n r s b fun k ↦ by
    rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, sub_zero,
      Nat.cast_zero, add_zero, Nat.cast_one, b]
    have hcl := binomAbelSummand_recurrence x hn hr hs k
    dsimp [Fb] at hcl
    change majewiczSummand Fb p q x n k r s -
        c₁ * majewiczSummand Fb p q x (n - 1) (k - 1) (r + 1) (s - 1) -
        s * majewiczSummand Fb p q x (n - 1) k r s -
        c₂ * majewiczSummand Fb p q x (n - 2) (k - 1) (r + 1) (s - 1) = 0 at hcl
    convert hcl using 1; ring
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, Nat.cast_zero,
    add_zero, sub_zero, Nat.cast_one, b, Fb, ← binomAbelSum_def] at hsum
  change binomAbelSum p q x n r s =
    c₁ * binomAbelSum p q x (n - 1) (r + 1) (s - 1) + s * binomAbelSum p q x (n - 1) r s +
      c₂ * binomAbelSum p q x (n - 2) (r + 1) (s - 1)
  rw [← zero_add (c₁ * _ + _ + _), ← hsum]; ring

/-- Unconditional binomial Abel–Celine recurrence in the polynomial-exponent regime $1 \le p$ and
$0 \le q$: holds over every field $K$ for all $r, s, x \in K$ with zero pole restrictions. -/
theorem binomAbelSum_recurrence_of_nonneg {K : Type*} [Field K] {p q : ℤ}
    (hp : 1 ≤ p) (hq : 0 ≤ q) (x : K) {n : ℕ} (hn : 2 ≤ n) (r s : K) :
    binomAbelSum p q x n r s =
      ((n : K) * x + r * x) * binomAbelSum p q x (n - 1) (r + 1) (s - 1) +
        s * binomAbelSum p q x (n - 1) r s +
        (-(n : K) * r * x - (n : K) * s * x + r * x + s * x) *
          binomAbelSum p q x (n - 2) (r + 1) (s - 1) :=
  binomAbelSum_recurrence p q x hn (fun _ hk1 _ h ↦ by omega) (fun _ hkn1 h ↦ by omega)

/-- Inverse-factorial (Bessel-type) Abel–Celine sum
$a_n(r, s) = \sum_{k=0}^n \frac{1}{k!^2 (n - k)!} (r + k)^{k - 1 + p} (s - k)^{n - k + q} x^k$. -/
def besselAbelSum {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) : K :=
  majewiczSum (fun m j ↦ 1 / (((j.factorial : K) ^ 2) * ((m - j).factorial : K))) p q x n r s

/-- Definitional unfolding of `besselAbelSum` as `majewiczSum` specialized to inverse-factorial
weights. -/
theorem besselAbelSum_def {K : Type*} [Field K] (p q : ℤ) (x : K) (n : ℕ) (r s : K) :
    besselAbelSum p q x n r s =
      majewiczSum (fun m j ↦ 1 / (((j.factorial : K) ^ 2) * ((m - j).factorial : K)))
        p q x n r s := by
  rfl

private lemma besselWeight_step_k {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk1 : 1 ≤ k)
    (m : ℕ) :
    1 / ((((k - 1).factorial : K) ^ 2) * (m.factorial : K)) =
      (k : K) ^ 2 * (1 / (((k.factorial : K) ^ 2) * (m.factorial : K))) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k'),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), Nat.cast_ne_zero.mpr (by omega : k' + 1 ≠ 0)]

private lemma besselWeight_step_m {K : Type*} [Field K] [CharZero K] (j : ℕ) {m : ℕ}
    (hm1 : 1 ≤ m) :
    1 / (((j.factorial : K) ^ 2) * (((m - 1).factorial : K))) =
      (m : K) * (1 / (((j.factorial : K) ^ 2) * (m.factorial : K))) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
  have hjf : ((j.factorial : K) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hjf, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m'),
    Nat.cast_ne_zero.mpr (by omega : m' + 1 ≠ 0)]

private lemma bessel_poly_core {K : Type*} [CommRing K] (n k r s : K) :
    (n - 1 - s) * n ^ 2 * (r + k) * (s - k) ^ 2 -
      (n - 1 - s) * (n + r) * k ^ 2 * (s - k) ^ 2 -
      (2 * n ^ 2 - 2 * n * s - 2 * n + s) * s * (n - k) * (r + k) * (s - k) +
      (n ^ 2 + 2 * n * r - 2 * r * s - s ^ 2 - n - r) * k ^ 2 * (n - k) * (s - k) +
      (n - s) * s ^ 2 * (n - k) * (n - 1 - k) * (r + k) -
      (n * r + n * s - r * s - s ^ 2) * k ^ 2 * (n - k) * (n - 1 - k) = 0 := by
  ring

private lemma besselAbelSummand_cleared_recurrence {K : Type*} [Field K] [CharZero K]
    {p q : ℤ} (x : K) {n : ℕ} (hn : 3 ≤ n) {r s : K}
    (hr : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) - 2 + p = -1 → r + (k : K) ≠ 0)
    (hs1 : ∀ k : ℕ, k ≤ n - 2 → (n : ℤ) - 2 - (k : ℤ) + q = -1 → s - (k : K) ≠ 0)
    (hs2 : ∀ k : ℕ, k ≤ n - 1 → (n : ℤ) - 1 - (k : ℤ) + q = -1 → s - (k : K) ≠ 0)
    (k : ℤ) :
    let F2 : ℕ → ℕ → K := fun m j ↦ 1 / (((j.factorial : K) ^ 2) * ((m - j).factorial : K))
    ((n : K) - 1 - s) * (n : K) ^ 2 * majewiczSummand F2 p q x n k r s -
      ((n : K) - 1 - s) * x * ((n : K) + r) *
        majewiczSummand F2 p q x (n - 1) (k - 1) (r + 1) (s - 1) -
      (2 * (n : K) ^ 2 - 2 * (n : K) * s - 2 * (n : K) + s) * s *
        majewiczSummand F2 p q x (n - 1) k r s +
      ((n : K) ^ 2 + 2 * (n : K) * r - 2 * r * s - s ^ 2 - (n : K) - r) * x *
        majewiczSummand F2 p q x (n - 2) (k - 1) (r + 1) (s - 1) +
      ((n : K) - s) * s ^ 2 * majewiczSummand F2 p q x (n - 2) k r s -
      ((n : K) * r + (n : K) * s - r * s - s ^ 2) * x *
        majewiczSummand F2 p q x (n - 3) (k - 1) (r + 1) (s - 1) = 0 := by
  intro F2
  let α₀ : K := ((n : K) - 1 - s) * (n : K) ^ 2
  let α₁ : K := ((n : K) - 1 - s) * ((n : K) + r)
  let α₂ : K := (2 * (n : K) ^ 2 - 2 * (n : K) * s - 2 * (n : K) + s) * s
  let α₃ : K := (n : K) ^ 2 + 2 * (n : K) * r - 2 * r * s - s ^ 2 - (n : K) - r
  let α₄ : K := ((n : K) - s) * s ^ 2
  let α₅ : K := (n : K) * r + (n : K) * s - r * s - s ^ 2
  have hα₁_mul : ((n : K) - 1 - s) * x * ((n : K) + r) = α₁ * x := by dsimp [α₁]; ring
  rw [hα₁_mul]
  change α₀ * majewiczSummand F2 p q x n k r s -
      α₁ * x * majewiczSummand F2 p q x (n - 1) (k - 1) (r + 1) (s - 1) -
      α₂ * majewiczSummand F2 p q x (n - 1) k r s +
      α₃ * x * majewiczSummand F2 p q x (n - 2) (k - 1) (r + 1) (s - 1) +
      α₄ * majewiczSummand F2 p q x (n - 2) k r s -
      α₅ * x * majewiczSummand F2 p q x (n - 3) (k - 1) (r + 1) (s - 1) = 0
  by_cases hk0 : k < 0
  · rw [majewiczSummand_of_neg hk0, majewiczSummand_of_neg (by omega),
      majewiczSummand_of_neg hk0, majewiczSummand_of_neg (by omega),
      majewiczSummand_of_neg hk0, majewiczSummand_of_neg (by omega)]; ring
  push Not at hk0
  by_cases hkn : (n : ℤ) < k
  · rw [majewiczSummand_of_gt hkn, majewiczSummand_of_gt (by omega),
      majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega),
      majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega)]; ring
  push Not at hkn
  lift k to ℕ using hk0
  have hkn_nat : k ≤ n := Int.ofNat_le.mp hkn
  rcases eq_or_ne k 0 with rfl | hk_nz
  · rw [majewiczSummand_natCast_of_le F2 p q x hkn_nat, majewiczSummand_of_neg (by omega),
      majewiczSummand_natCast_of_le F2 p q x (by omega), majewiczSummand_of_neg (by omega),
      majewiczSummand_natCast_of_le F2 p q x (by omega), majewiczSummand_of_neg (by omega),
      show (n : ℤ) - ((0 : ℕ) : ℤ) + q = (((n - 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + q) + 2 by omega,
      show ((n - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + q =
        (((n - 2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) + q) + 1 by omega,
      zpow_add_two_of_ne _ (or_iff_not_imp_left.mpr fun h ↦ hs1 0 (by omega) (by omega))
        (or_iff_not_imp_left.mpr fun h ↦ hs2 0 (by omega) (by omega)),
      zpow_add_one_of_ne_neg_one _ (or_iff_not_imp_left.mpr fun h ↦ hs1 0 (by omega) (by omega))]
    have hf1 : F2 (n - 1) 0 = (n : K) * F2 n 0 := by
      simpa [F2] using besselWeight_step_m (K := K) 0 (m := n) (by omega)
    have hf2 : F2 (n - 2) 0 = ((n : K) - 1) * (n : K) * F2 n 0 := by
      have hs := besselWeight_step_m (K := K) 0 (m := n - 1) (by omega)
      rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hs
      change F2 (n - 2) 0 = ((n : K) - 1) * F2 (n - 1) 0 at hs
      rw [hs, hf1]; ring
    rw [hf1, hf2]; dsimp [α₀, α₂, α₄]
    simp only [Nat.cast_zero, sub_zero, zpow_zero, mul_one]; ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_nz
    have hrk : ((k - 1 : ℕ) : ℤ) - 1 + p ≠ -1 ∨ r + (k : K) ≠ 0 :=
      or_iff_not_imp_left.mpr fun h ↦ hr k hk1 hkn_nat (by omega)
    have hxk := mul_zpow_pred_nat x hk1
    rcases eq_or_lt_of_le hkn_nat with rfl | hk_lt_n
    · rw [majewiczSummand_natCast_of_le F2 p q x le_rfl,
        majewiczSummand_shift1_natCast F2 p q x hk1 le_rfl,
        majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega),
        majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega),
        show ((k : ℤ) - 1 + p) = (((k - 1 : ℕ) : ℤ) - 1 + p) + 1 by omega,
        zpow_add_one_of_ne_neg_one _ hrk,
        show ((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q = (k : ℤ) - (k : ℤ) + q by omega]
      have hf_prev : F2 (k - 1) (k - 1) = (k : K) ^ 2 * F2 k k := by
        dsimp [F2]; rw [Nat.sub_self, Nat.sub_self]; exact besselWeight_step_k hk1 0
      rw [hf_prev]
      have hc := factor_six_mul_zpow x hxk α₀ α₁ α₂ α₃ α₄ α₅
        (r + (k : K)) ((k : K) ^ 2) 0 0 0 0
        (F2 k k * (r + (k : K)) ^ (((k - 1 : ℕ) : ℤ) - 1 + p) *
          (s - (k : K)) ^ ((k : ℤ) - (k : ℤ) + q))
        (by dsimp [α₀, α₁]; ring)
      convert hc using 1; ring
    · have hkn1 : k ≤ n - 1 := by omega
      have hf_1 : F2 (n - 1) (k - 1) = (k : K) ^ 2 * F2 n k := by
        dsimp [F2]; rw [show n - 1 - (k - 1) = n - k by omega]
        exact besselWeight_step_k hk1 (n - k)
      have hf_2 : F2 (n - 1) k = ((n : K) - (k : K)) * F2 n k := by
        have hs := besselWeight_step_m (K := K) k (m := n - k) (by omega)
        rw [show n - k - 1 = n - 1 - k by omega, Nat.cast_sub hkn_nat] at hs; exact hs
      have hf_3 : F2 (n - 2) (k - 1) = (k : K) ^ 2 * ((n : K) - (k : K)) * F2 n k := by
        have hs : F2 (n - 2) (k - 1) = (k : K) ^ 2 * F2 (n - 1) k := by
          dsimp [F2]; rw [show n - 2 - (k - 1) = n - 1 - k by omega]
          exact besselWeight_step_k hk1 (n - 1 - k)
        rw [hs, hf_2]; ring
      rcases eq_or_lt_of_le hkn1 with hkeq1 | hk_lt_n1
      · rw [majewiczSummand_natCast_of_le F2 p q x hkn_nat,
          majewiczSummand_shift1_natCast F2 p q x hk1 (by omega),
          majewiczSummand_natCast_of_le F2 p q x hkn1,
          majewiczSummand_shift1_natCast F2 p q x hk1 (by omega),
          majewiczSummand_of_gt (by omega), majewiczSummand_of_gt (by omega),
          show ((k : ℤ) - 1 + p) = (((k - 1 : ℕ) : ℤ) - 1 + p) + 1 by omega,
          zpow_add_one_of_ne_neg_one _ hrk,
          show (n : ℤ) - (k : ℤ) + q = (((n - 1 : ℕ) : ℤ) - (k : ℤ) + q) + 1 by omega,
          show ((n - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
            (((n - 1 : ℕ) : ℤ) - (k : ℤ) + q) + 1 by omega,
          show ((n - 2 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
            ((n - 1 : ℕ) : ℤ) - (k : ℤ) + q by omega,
          zpow_add_one_of_ne_neg_one _
            (or_iff_not_imp_left.mpr fun h ↦ hs2 k hkn1 (by omega)),
          hf_1, hf_2, hf_3]
        set Rp := (r + (k : K)) ^ (((k - 1 : ℕ) : ℤ) - 1 + p)
        set Sp := (s - (k : K)) ^ (((n - 1 : ℕ) : ℤ) - (k : ℤ) + q)
        have hc := factor_six_mul_zpow x hxk α₀ α₁ α₂ α₃ α₄ α₅
          ((r + (k : K)) * (s - (k : K))) ((k : K) ^ 2 * (s - (k : K)))
          (((n : K) - (k : K)) * (r + (k : K))) ((k : K) ^ 2 * ((n : K) - (k : K))) 0 0
          (F2 n k * Rp * Sp) (by
            dsimp [α₀, α₁, α₂, α₃]
            have hn_eq : n = k + 1 := by omega
            subst hn_eq; push_cast; ring)
        convert hc using 1; ring
      · have hkn2 : k ≤ n - 2 := by omega
        have hm1 : ((n - 2 : ℕ) : ℤ) - (k : ℤ) + q ≠ -1 ∨ s - (k : K) ≠ 0 :=
          or_iff_not_imp_left.mpr fun h ↦ hs1 k hkn2 (by omega)
        have hm2 : (((n - 2 : ℕ) : ℤ) - (k : ℤ) + q) + 1 ≠ -1 ∨ s - (k : K) ≠ 0 :=
          or_iff_not_imp_left.mpr fun h ↦ hs2 k hkn1 (by omega)
        have hf_4 : F2 (n - 2) k =
            ((n : K) - (k : K)) * ((n : K) - 1 - (k : K)) * F2 n k := by
          have hs := besselWeight_step_m (K := K) k (m := n - 1 - k) (by omega)
          rw [show n - 1 - k - 1 = n - 2 - k by omega, Nat.cast_sub hkn1,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hs
          change F2 (n - 2) k = ((n : K) - 1 - (k : K)) * F2 (n - 1) k at hs
          rw [hs, hf_2]; ring
        have hf_5 : F2 (n - 3) (k - 1) =
            (k : K) ^ 2 * ((n : K) - (k : K)) * ((n : K) - 1 - (k : K)) * F2 n k := by
          have hs : F2 (n - 3) (k - 1) = (k : K) ^ 2 * F2 (n - 2) k := by
            dsimp [F2]; rw [show n - 3 - (k - 1) = n - 2 - k by omega]
            exact besselWeight_step_k hk1 (n - 2 - k)
          rw [hs, hf_4]; ring
        rw [majewiczSummand_natCast_of_le F2 p q x hkn_nat,
          majewiczSummand_shift1_natCast F2 p q x hk1 (by omega),
          majewiczSummand_natCast_of_le F2 p q x hkn1,
          majewiczSummand_shift1_natCast F2 p q x hk1 (by omega),
          majewiczSummand_natCast_of_le F2 p q x hkn2,
          majewiczSummand_shift1_natCast F2 p q x hk1 (by omega),
          show ((k : ℤ) - 1 + p) = (((k - 1 : ℕ) : ℤ) - 1 + p) + 1 by omega,
          zpow_add_one_of_ne_neg_one _ hrk,
          show (n : ℤ) - (k : ℤ) + q = (((n - 2 : ℕ) : ℤ) - (k : ℤ) + q) + 2 by omega,
          show ((n - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
            (((n - 2 : ℕ) : ℤ) - (k : ℤ) + q) + 2 by omega,
          show ((n - 1 : ℕ) : ℤ) - (k : ℤ) + q = (((n - 2 : ℕ) : ℤ) - (k : ℤ) + q) + 1 by omega,
          show ((n - 2 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
            (((n - 2 : ℕ) : ℤ) - (k : ℤ) + q) + 1 by omega,
          show ((n - 3 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) + q =
            ((n - 2 : ℕ) : ℤ) - (k : ℤ) + q by omega,
          zpow_add_two_of_ne _ hm1 hm2, zpow_add_one_of_ne_neg_one _ hm1,
          hf_1, hf_2, hf_3, hf_4, hf_5]
        set Rp := (r + (k : K)) ^ (((k - 1 : ℕ) : ℤ) - 1 + p)
        set Sp := (s - (k : K)) ^ (((n - 2 : ℕ) : ℤ) - (k : ℤ) + q)
        have hc := factor_six_mul_zpow x hxk α₀ α₁ α₂ α₃ α₄ α₅
          ((r + (k : K)) * (s - (k : K)) ^ 2) ((k : K) ^ 2 * (s - (k : K)) ^ 2)
          (((n : K) - (k : K)) * (r + (k : K)) * (s - (k : K)))
          ((k : K) ^ 2 * ((n : K) - (k : K)) * (s - (k : K)))
          (((n : K) - (k : K)) * ((n : K) - 1 - (k : K)) * (r + (k : K)))
          ((k : K) ^ 2 * ((n : K) - (k : K)) * ((n : K) - 1 - (k : K)))
          (F2 n k * Rp * Sp)
          (by simpa [α₀, α₁, α₂, α₃, α₄, α₅, mul_assoc] using bessel_poly_core (n : K) (k : K) r s)
        convert hc using 1; ring

/-- **Inverse-factorial Abel–Celine recurrence** (general integer exponents $p, q \in \mathbb{Z}$):
over any characteristic-zero field $K$, for $n \ge 3$ and $n - 1 - s \ne 0$, under minimal
$-1 \mapsto 0$ pole-avoidance guards, `besselAbelSum` satisfies the 5-term functional recurrence in
$n - 1, n - 2, n - 3$. -/
theorem besselAbelSum_recurrence {K : Type*} [Field K] [CharZero K] (p q : ℤ) (x : K)
    {n : ℕ} (hn : 3 ≤ n) {r s : K} (hns : (n : K) - 1 - s ≠ 0)
    (hr : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) - 2 + p = -1 → r + (k : K) ≠ 0)
    (hs1 : ∀ k : ℕ, k ≤ n - 2 → (n : ℤ) - 2 - (k : ℤ) + q = -1 → s - (k : K) ≠ 0)
    (hs2 : ∀ k : ℕ, k ≤ n - 1 → (n : ℤ) - 1 - (k : ℤ) + q = -1 → s - (k : K) ≠ 0) :
    besselAbelSum p q x n r s =
      x * ((n : K) + r) * besselAbelSum p q x (n - 1) (r + 1) (s - 1) / (n : K) ^ 2 +
        (2 * (n : K) ^ 2 - 2 * (n : K) * s - 2 * (n : K) + s) * s *
          besselAbelSum p q x (n - 1) r s / (((n : K) - 1 - s) * (n : K) ^ 2) -
        ((n : K) ^ 2 + 2 * (n : K) * r - 2 * r * s - s ^ 2 - (n : K) - r) * x *
          besselAbelSum p q x (n - 2) (r + 1) (s - 1) / (((n : K) - 1 - s) * (n : K) ^ 2) -
        ((n : K) - s) * s ^ 2 * besselAbelSum p q x (n - 2) r s /
          (((n : K) - 1 - s) * (n : K) ^ 2) +
        ((n : K) * r + (n : K) * s - r * s - s ^ 2) * x *
          besselAbelSum p q x (n - 3) (r + 1) (s - 1) / (((n : K) - 1 - s) * (n : K) ^ 2) := by
  let F2 : ℕ → ℕ → K := fun m j ↦ 1 / (((j.factorial : K) ^ 2) * ((m - j).factorial : K))
  let D : K := ((n : K) - 1 - s) * (n : K) ^ 2
  let β₁₀ : K := (2 * (n : K) ^ 2 - 2 * (n : K) * s - 2 * (n : K) + s) * s
  let β₁₁ : K := ((n : K) - 1 - s) * x * ((n : K) + r)
  let β₂₀ : K := ((n : K) - s) * s ^ 2
  let β₂₁ : K := ((n : K) ^ 2 + 2 * (n : K) * r - 2 * r * s - s ^ 2 - (n : K) - r) * x
  let β₃₁ : K := ((n : K) * r + (n : K) * s - r * s - s ^ 2) * x
  let b : Fin 4 → Fin 2 → K := ![![D, 0], ![-β₁₀, -β₁₁], ![β₂₀, β₂₁], ![0, -β₃₁]]
  have hsum := majewiczSum_backward_recurrence_eq_zero F2 p q x n r s b fun k ↦ by
    rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, sub_zero, Nat.cast_zero, add_zero,
      Nat.cast_one, b]
    have hcl := besselAbelSummand_cleared_recurrence x hn hr hs1 hs2 k
    dsimp [F2] at hcl
    change D * majewiczSummand F2 p q x n k r s -
        β₁₁ * majewiczSummand F2 p q x (n - 1) (k - 1) (r + 1) (s - 1) -
        β₁₀ * majewiczSummand F2 p q x (n - 1) k r s +
        β₂₁ * majewiczSummand F2 p q x (n - 2) (k - 1) (r + 1) (s - 1) +
        β₂₀ * majewiczSummand F2 p q x (n - 2) k r s -
        β₃₁ * majewiczSummand F2 p q x (n - 3) (k - 1) (r + 1) (s - 1) = 0 at hcl
    convert hcl using 1; ring
  rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two] at hsum
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Nat.sub_zero, Nat.cast_zero, add_zero, sub_zero,
    Nat.cast_one, b, F2, ← besselAbelSum_def] at hsum
  have hn_nz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2_nz : (n : K) ^ 2 ≠ 0 := pow_ne_zero 2 hn_nz
  apply mul_right_cancel₀ (mul_ne_zero hns hn2_nz)
  change besselAbelSum p q x n r s * D =
    (x * ((n : K) + r) * besselAbelSum p q x (n - 1) (r + 1) (s - 1) / (n : K) ^ 2 +
      β₁₀ * besselAbelSum p q x (n - 1) r s / D -
      β₂₁ * besselAbelSum p q x (n - 2) (r + 1) (s - 1) / D -
      β₂₀ * besselAbelSum p q x (n - 2) r s / D +
      β₃₁ * besselAbelSum p q x (n - 3) (r + 1) (s - 1) / D) * D
  have hrhs :
      (x * ((n : K) + r) * besselAbelSum p q x (n - 1) (r + 1) (s - 1) / (n : K) ^ 2 +
          β₁₀ * besselAbelSum p q x (n - 1) r s / D -
          β₂₁ * besselAbelSum p q x (n - 2) (r + 1) (s - 1) / D -
          β₂₀ * besselAbelSum p q x (n - 2) r s / D +
          β₃₁ * besselAbelSum p q x (n - 3) (r + 1) (s - 1) / D) * D =
      β₁₁ * besselAbelSum p q x (n - 1) (r + 1) (s - 1) +
        β₁₀ * besselAbelSum p q x (n - 1) r s -
        β₂₁ * besselAbelSum p q x (n - 2) (r + 1) (s - 1) -
        β₂₀ * besselAbelSum p q x (n - 2) r s +
        β₃₁ * besselAbelSum p q x (n - 3) (r + 1) (s - 1) := by
    dsimp [D, β₁₁]; field_simp [hn_nz, hn2_nz, hns]
  rw [hrhs, ← zero_add (β₁₁ * _ + _ - _ - _ + _), ← hsum]; ring

/-- Inverse-factorial Abel–Celine recurrence in the polynomial-exponent regime $1 \le p$ and
$0 \le q$: holds for all $r, s, x \in K$ with $n \ge 3$ and $n - 1 - s \ne 0$ (zero pole guards on
$r + k$ or $s - k$). -/
theorem besselAbelSum_recurrence_of_nonneg {K : Type*} [Field K] [CharZero K] {p q : ℤ}
    (hp : 1 ≤ p) (hq : 0 ≤ q) (x : K) {n : ℕ} (hn : 3 ≤ n)
    {r s : K} (hns : (n : K) - 1 - s ≠ 0) :
    besselAbelSum p q x n r s =
      x * ((n : K) + r) * besselAbelSum p q x (n - 1) (r + 1) (s - 1) / (n : K) ^ 2 +
        (2 * (n : K) ^ 2 - 2 * (n : K) * s - 2 * (n : K) + s) * s *
          besselAbelSum p q x (n - 1) r s / (((n : K) - 1 - s) * (n : K) ^ 2) -
        ((n : K) ^ 2 + 2 * (n : K) * r - 2 * r * s - s ^ 2 - (n : K) - r) * x *
          besselAbelSum p q x (n - 2) (r + 1) (s - 1) / (((n : K) - 1 - s) * (n : K) ^ 2) -
        ((n : K) - s) * s ^ 2 * besselAbelSum p q x (n - 2) r s /
          (((n : K) - 1 - s) * (n : K) ^ 2) +
        ((n : K) * r + (n : K) * s - r * s - s ^ 2) * x *
          besselAbelSum p q x (n - 3) (r + 1) (s - 1) / (((n : K) - 1 - s) * (n : K) ^ 2) :=
  besselAbelSum_recurrence p q x hn hns (fun _ hk1 _ h ↦ by omega)
    (fun _ hkn2 h ↦ by omega) (fun _ hkn1 h ↦ by omega)

/-- Field of formal rational functions $\mathbb{Q}(R, S, X)$ in three indeterminates, in which
symbolic recurrences hold for all integer exponents $p, q \in \mathbb{Z}$ with zero side
conditions. -/
abbrev FormalAbelField := FractionRing (MvPolynomial (Fin 3) ℚ)

/-- Formal indeterminate $R \in \mathbb{Q}(R, S, X)$. -/
noncomputable def formalVarR : FormalAbelField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) FormalAbelField (MvPolynomial.X 0)

/-- Formal indeterminate $S \in \mathbb{Q}(R, S, X)$. -/
noncomputable def formalVarS : FormalAbelField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) FormalAbelField (MvPolynomial.X 1)

/-- Formal indeterminate $X \in \mathbb{Q}(R, S, X)$. -/
noncomputable def formalVarX : FormalAbelField :=
  algebraMap (MvPolynomial (Fin 3) ℚ) FormalAbelField (MvPolynomial.X 2)

private lemma formalVar_ne_zero_of_eval {P : MvPolynomial (Fin 3) ℚ} {y : FormalAbelField}
    (hy : algebraMap (MvPolynomial (Fin 3) ℚ) FormalAbelField P = y)
    (v : Fin 3 → ℚ) (hv : MvPolynomial.eval v P ≠ 0) : y ≠ 0 := fun h ↦ by
  have hp : P = 0 := IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) FormalAbelField
    (by rw [hy, h, map_zero])
  exact hv (by rw [hp, map_zero])

private lemma formalVarR_add_nat_ne_zero (k : ℕ) : formalVarR + (k : FormalAbelField) ≠ 0 :=
  formalVar_ne_zero_of_eval (P := MvPolynomial.X 0 + (k : MvPolynomial (Fin 3) ℚ))
    (by simp [formalVarR]) ![(1 : ℚ), 0, 0]
    (by simp only [Fin.isValue, map_add, MvPolynomial.eval_X, Matrix.cons_val_zero, map_natCast];
        positivity)

private lemma formalVarS_sub_nat_ne_zero (k : ℕ) : formalVarS - (k : FormalAbelField) ≠ 0 :=
  formalVar_ne_zero_of_eval (P := MvPolynomial.X 1 - (k : MvPolynomial (Fin 3) ℚ))
    (by simp [formalVarS]) ![0, (k : ℚ) + 1, 0] (by simp)

private lemma nat_sub_one_sub_formalVarS_ne_zero (n : ℕ) :
    (n : FormalAbelField) - 1 - formalVarS ≠ 0 :=
  formalVar_ne_zero_of_eval (P := (n : MvPolynomial (Fin 3) ℚ) - 1 - MvPolynomial.X 1)
    (by simp [formalVarS]) ![0, (n : ℚ), 0] (by simp)

/-- **Symbolic binomial Abel–Celine recurrence** in $\mathbb{Q}(R, S, X)$: holds unconditionally for
all $n \ge 2$ and all $p, q \in \mathbb{Z}$. -/
theorem binomAbelSum_formal_recurrence (p q : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    binomAbelSum p q formalVarX n formalVarR formalVarS =
      ((n : FormalAbelField) * formalVarX + formalVarR * formalVarX) *
          binomAbelSum p q formalVarX (n - 1) (formalVarR + 1) (formalVarS - 1) +
        formalVarS * binomAbelSum p q formalVarX (n - 1) formalVarR formalVarS +
        (-(n : FormalAbelField) * formalVarR * formalVarX -
            (n : FormalAbelField) * formalVarS * formalVarX +
            formalVarR * formalVarX + formalVarS * formalVarX) *
          binomAbelSum p q formalVarX (n - 2) (formalVarR + 1) (formalVarS - 1) :=
  binomAbelSum_recurrence p q formalVarX hn
    (fun k _ _ _ ↦ formalVarR_add_nat_ne_zero k)
    (fun k _ _ ↦ formalVarS_sub_nat_ne_zero k)

/-- **Symbolic inverse-factorial Abel–Celine recurrence** in $\mathbb{Q}(R, S, X)$: holds
unconditionally for all $n \ge 3$ and all $p, q \in \mathbb{Z}$. -/
theorem besselAbelSum_formal_recurrence (p q : ℤ) {n : ℕ} (hn : 3 ≤ n) :
    besselAbelSum p q formalVarX n formalVarR formalVarS =
      formalVarX * ((n : FormalAbelField) + formalVarR) *
          besselAbelSum p q formalVarX (n - 1) (formalVarR + 1) (formalVarS - 1) /
          (n : FormalAbelField) ^ 2 +
        (2 * (n : FormalAbelField) ^ 2 - 2 * (n : FormalAbelField) * formalVarS -
            2 * (n : FormalAbelField) + formalVarS) * formalVarS *
          besselAbelSum p q formalVarX (n - 1) formalVarR formalVarS /
          (((n : FormalAbelField) - 1 - formalVarS) * (n : FormalAbelField) ^ 2) -
        ((n : FormalAbelField) ^ 2 + 2 * (n : FormalAbelField) * formalVarR -
            2 * formalVarR * formalVarS - formalVarS ^ 2 -
            (n : FormalAbelField) - formalVarR) * formalVarX *
          besselAbelSum p q formalVarX (n - 2) (formalVarR + 1) (formalVarS - 1) /
          (((n : FormalAbelField) - 1 - formalVarS) * (n : FormalAbelField) ^ 2) -
        ((n : FormalAbelField) - formalVarS) * formalVarS ^ 2 *
          besselAbelSum p q formalVarX (n - 2) formalVarR formalVarS /
          (((n : FormalAbelField) - 1 - formalVarS) * (n : FormalAbelField) ^ 2) +
        ((n : FormalAbelField) * formalVarR + (n : FormalAbelField) * formalVarS -
            formalVarR * formalVarS - formalVarS ^ 2) * formalVarX *
          besselAbelSum p q formalVarX (n - 3) (formalVarR + 1) (formalVarS - 1) /
          (((n : FormalAbelField) - 1 - formalVarS) * (n : FormalAbelField) ^ 2) := by
  have : CharZero (MvPolynomial (Fin 3) ℚ) :=
    charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin 3) ℚ)
  have : CharZero FormalAbelField :=
    charZero_of_injective_algebraMap
      (IsFractionRing.injective (MvPolynomial (Fin 3) ℚ) FormalAbelField)
  exact besselAbelSum_recurrence p q formalVarX hn (nat_sub_one_sub_formalVarS_ne_zero n)
    (fun k _ _ _ ↦ formalVarR_add_nat_ne_zero k)
    (fun k _ _ ↦ formalVarS_sub_nat_ne_zero k)
    (fun k _ _ ↦ formalVarS_sub_nat_ne_zero k)

end SampleOutputs

end Papers.arxiv_2405_00881
