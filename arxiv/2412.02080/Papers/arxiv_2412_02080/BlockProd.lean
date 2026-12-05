module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Gao, "Lower bounds for negative
   moments of Dirichlet $L$-functions to a fixed modulus", arXiv:2412.02080,
   https://arxiv.org/abs/2412.02080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.TruncExpBounds
public import PaperLib.NumberTheory.EulerProduct.PrimeSupport
public import PaperLib.NumberTheory.SelbergDelange.PrimeFactorWeights
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Block Euler-Product Polynomials, Short-Sum Orthogonality, and Diagonal Weights

Reusable paper-local infrastructure for the prime-block mollifiers and Dirichlet polynomial
approximations in Peng Gao's paper *Lower bounds for negative moments of Dirichlet $L$-functions
to a fixed modulus* (`arXiv:2412.02080v1`) under standard Lean axioms:
1. The factorial multiplicity weight `wWeight` ($w(n) = \prod_{p^a \parallel n} a!$) and the
   block-support indicator `blockInd`.
2. Finite block supports `blockSupport` and `powerSupport`, exact Dirichlet polynomial expansions
   of prime-sum powers and truncated exponentials `truncExp`, and length bounds.
3. Pairwise-disjoint prime-block splitting via `blockPart`, product-to-sum expansion over
   `factoredProdFinset` and `multiBlockSupport`.
4. Exact $L^2$ orthogonality and Cauchy–Schwarz bounds for short Dirichlet character polynomials,
   together with primitive-character extraction for prime moduli.
5. Truncated exponential upper bounds and Euler-product upper and lower bounds for the diagonal
   weights `diagWeight C n = C^{Ω(n)} / (n w(n)^2)`.

## Main declarations

- `Papers.arxiv_2412_02080.wWeight`, `Papers.arxiv_2412_02080.blockInd`,
  `Papers.arxiv_2412_02080.blockSupport`, `Papers.arxiv_2412_02080.powerSupport`.
- `Papers.arxiv_2412_02080.primeSum_pow_eq_sum_powerSupport`,
  `Papers.arxiv_2412_02080.truncExp_primeSum_eq_sum_blockSupport`,
  `Papers.arxiv_2412_02080.truncExp_primeSum_eq_sum_prod_pow`.
- `Papers.arxiv_2412_02080.blockPart`, `Papers.arxiv_2412_02080.factoredProdFinset`,
  `Papers.arxiv_2412_02080.multiBlockSupport`,
  `Papers.arxiv_2412_02080.prod_sum_factoredNumbers_eq_sum_base`,
  `Papers.arxiv_2412_02080.prod_sum_factoredNumbers_eq_sum`,
  `Papers.arxiv_2412_02080.prod_truncExp_primeSum_eq_sum`,
  `Papers.arxiv_2412_02080.prod_truncExp_primeSum_const_eq_sum`.
- `Papers.arxiv_2412_02080.sum_dirichletCharacter_norm_sq_short`,
  `Papers.arxiv_2412_02080.sum_dirichletCharacter_norm_sq_short_le`,
  `Papers.arxiv_2412_02080.sum_dirichletCharacter_norm_sq_short_of_prime`,
  `Papers.arxiv_2412_02080.sum_dirichletCharacter_isPrimitive_eq_sub`,
  `Papers.arxiv_2412_02080.norm_sum_dirichletCharacter_sq_le`.
- `Papers.arxiv_2412_02080.norm_truncExp_mul_le_of_norm_le_of_le`,
  `Papers.arxiv_2412_02080.diagWeight`,
  `Papers.arxiv_2412_02080.sum_blockSupport_diagWeight_le`,
  `Papers.arxiv_2412_02080.sum_blockSupport_diagWeight_ge`,
  `Papers.arxiv_2412_02080.sum_powerSupport_sq_coeff_le`.

## Source correspondence

- `LowerBoundsNMDirichletLfcnsmodq_020.tex` (`arXiv:2412.02080v1`),
  Section 2: `wWeight`, `blockInd`, Dirichlet polynomial expansion of `truncExp`, orthogonality
  over short Dirichlet polynomials, large/small-argument `truncExp` bounds, and diagonal
  Euler-product bounds.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_02080

open scoped ArithmeticFunction.Omega

/-! ### Factorial Multiplicity Weight `wWeight` and Block Indicator `blockInd` -/

/-- Factorial multiplicity weight $w(n) = \prod_{p^a \parallel n} a!$ for $n \ge 1$, guarded to $0$
at $n = 0$. -/
def wWeight (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.factorization.prod fun _ k ↦ k.factorial

/-- Definitional formula for `wWeight`. -/
theorem wWeight_def (n : ℕ) :
    wWeight n = if n = 0 then 0 else n.factorization.prod fun _ k ↦ k.factorial := rfl

/-- At `n = 0`, `wWeight 0 = 0`. -/
@[simp, grind =]
theorem wWeight_zero : wWeight 0 = 0 := rfl

/-- For `n ≠ 0`, `wWeight n = n.factorization.prod fun _ k ↦ k.factorial`. -/
theorem wWeight_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    wWeight n = n.factorization.prod fun _ k ↦ k.factorial := ite_eq_right hn

/-- Evaluation `wWeight 1 = 1`. -/
@[simp, grind =]
theorem wWeight_one : wWeight 1 = 1 := by simp [wWeight_def]

/-- Evaluation `wWeight (p ^ k) = k!` at any prime power $p^k$. -/
@[simp, grind =]
theorem wWeight_prime_pow {p k : ℕ} (hp : p.Prime) : wWeight (p ^ k) = k.factorial := by
  rw [wWeight_apply_of_ne_zero (pow_ne_zero k hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index Nat.factorial_zero]

/-- Evaluation `wWeight p = 1` at any prime $p$. -/
@[simp, grind =]
theorem wWeight_prime {p : ℕ} (hp : p.Prime) : wWeight p = 1 := by
  simpa using wWeight_prime_pow hp (k := 1)

/-- Coprime multiplicativity of `wWeight`. -/
theorem wWeight_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    wWeight (m * n) = wWeight m * wWeight n := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  rw [wWeight_apply_of_ne_zero (mul_ne_zero hm hn), wWeight_apply_of_ne_zero hm,
    wWeight_apply_of_ne_zero hn, Nat.factorization_mul hm hn]
  have hdisj : Disjoint m.factorization.support n.factorization.support := by
    rw [Nat.support_factorization, Nat.support_factorization]
    exact hmn.disjoint_primeFactors
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finsupp.support_add_eq hdisj,
    Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hp)]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hp)]

/-- Positivity `0 < wWeight n` for every nonzero `n`. -/
theorem wWeight_pos {n : ℕ} (hn : n ≠ 0) : 0 < wWeight n := by
  rw [wWeight_apply_of_ne_zero hn]
  exact Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Evaluation of `wWeight` on a finite product of powers of distinct primes. -/
theorem wWeight_prod_prime_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    wWeight (∏ p ∈ P, p ^ k p) = ∏ p ∈ P, (k p).factorial := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | insert p P' hpP' ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ k p).Coprime (∏ q ∈ P', q ^ k q) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun q hq ↦ Nat.Coprime.pow_right _
        ((Nat.coprime_primes hp (hP' q hq)).mpr fun h ↦ hpP' (h ▸ hq)))
    rw [Finset.prod_insert hpP', Finset.prod_insert hpP', wWeight_mul_of_coprime hcop,
      wWeight_prime_pow hp, ih hP']

/-- Block indicator $b_{P,\ell}(n) \in \{0, 1\}$, equal to $1$ iff $n$ is supported on primes in
$P$ and satisfies $\Omega(n) \le \ell$. -/
def blockInd (P : Finset ℕ) (ℓ n : ℕ) : ℝ :=
  if n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ then 1 else 0

/-- Definitional formula for `blockInd`. -/
theorem blockInd_def (P : Finset ℕ) (ℓ n : ℕ) :
    blockInd P ℓ n = if n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ then 1 else 0 := rfl

/-- At `n = 0`, `blockInd P ℓ 0 = 0`. -/
@[simp, grind =]
theorem blockInd_zero (P : Finset ℕ) (ℓ : ℕ) : blockInd P ℓ 0 = 0 := by
  simp [blockInd_def, Nat.mem_factoredNumbers]

/-- At `n = 1`, `blockInd P ℓ 1 = 1`. -/
@[simp, grind =]
theorem blockInd_one (P : Finset ℕ) (ℓ : ℕ) : blockInd P ℓ 1 = 1 := by
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers P :=
    Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp)
  simp [blockInd_def, h1]

/-- Characterization of `blockInd P ℓ n = 1`. -/
theorem blockInd_eq_one_iff {P : Finset ℕ} {ℓ n : ℕ} :
    blockInd P ℓ n = 1 ↔ n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ := by
  rw [blockInd_def]; split_ifs with h <;> simp [h]

/-- Characterization of `blockInd P ℓ n = 0`. -/
theorem blockInd_eq_zero_iff {P : Finset ℕ} {ℓ n : ℕ} :
    blockInd P ℓ n = 0 ↔ ¬ (n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ) := by
  rw [blockInd_def]; split_ifs with h <;> simp [h]

/-- Nonnegativity `0 ≤ blockInd P ℓ n`. -/
theorem blockInd_nonneg (P : Finset ℕ) (ℓ n : ℕ) : 0 ≤ blockInd P ℓ n := by
  rw [blockInd_def]; split_ifs <;> norm_num

/-- Upper bound `blockInd P ℓ n ≤ 1`. -/
theorem blockInd_le_one (P : Finset ℕ) (ℓ n : ℕ) : blockInd P ℓ n ≤ 1 := by
  rw [blockInd_def]; split_ifs <;> norm_num

/-! ### Block Support Finsets and `truncExp` Dirichlet Polynomial Expansion -/

/-- Finite support of positive integers factored over `P` with total prime multiplicity
$\Omega(n) \le \ell$. -/
def blockSupport (P : Finset ℕ) (ℓ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (max 1 (P.sup id) ^ ℓ)).filter fun n ↦ n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ

/-- Finite support of positive integers factored over `P` with exact total prime multiplicity
$\Omega(n) = m$. -/
def powerSupport (P : Finset ℕ) (m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (max 1 (P.sup id) ^ m)).filter fun n ↦ n ∈ Nat.factoredNumbers P ∧ Ω n = m

private lemma cardFactors_eq_sum_primeFactors {n : ℕ} :
    Ω n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

/-- Upper length bound: every `n ∈ Nat.factoredNumbers P` with `Ω n ≤ ℓ` satisfies
`1 ≤ n` and `n ≤ max 1 (P.sup id) ^ ℓ`. -/
theorem le_max_one_sup_pow_of_mem_factoredNumbers {P : Finset ℕ} {ℓ n : ℕ}
    (hn : n ∈ Nat.factoredNumbers P) (hΩ : Ω n ≤ ℓ) :
    1 ≤ n ∧ n ≤ max 1 (P.sup id) ^ ℓ := by
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hn
  refine ⟨Nat.pos_of_ne_zero hn0, ?_⟩
  have hsub : n.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Nat.prod_factorization_pow_eq_self hn0).symm
    _ ≤ ∏ p ∈ n.primeFactors, (max 1 (P.sup id)) ^ n.factorization p :=
        Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left
          ((Finset.le_sup (f := id) (hsub hp)).trans (le_max_right 1 _)) _
    _ = max 1 (P.sup id) ^ ∑ p ∈ n.primeFactors, n.factorization p := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = max 1 (P.sup id) ^ Ω n := by rw [cardFactors_eq_sum_primeFactors]
    _ ≤ max 1 (P.sup id) ^ ℓ := Nat.pow_le_pow_right (le_max_left 1 _) hΩ

/-- When `P` is nonempty, every `n ∈ Nat.factoredNumbers P` with `Ω n ≤ ℓ` satisfies
`n ≤ P.sup id ^ ℓ`. -/
theorem le_sup_pow_of_mem_factoredNumbers {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hPne : P.Nonempty) {ℓ n : ℕ} (hn : n ∈ Nat.factoredNumbers P) (hΩ : Ω n ≤ ℓ) :
    n ≤ P.sup id ^ ℓ := by
  obtain ⟨p₀, hp₀⟩ := hPne
  have h1 : 1 ≤ P.sup id := (hP p₀ hp₀).one_le.trans (Finset.le_sup (f := id) hp₀)
  simpa [max_eq_right h1] using (le_max_one_sup_pow_of_mem_factoredNumbers hn hΩ).2

/-- Every `n ∈ Nat.factoredNumbers P` with `Ω n ≤ ℓ` divides `∏ p ∈ P, p ^ ℓ`. -/
theorem dvd_prod_pow_of_mem_factoredNumbers {P : Finset ℕ} {ℓ n : ℕ}
    (hn : n ∈ Nat.factoredNumbers P) (hΩ : Ω n ≤ ℓ) :
    n ∣ ∏ p ∈ P, p ^ ℓ := by
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hn
  have hsub : n.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  rw [← Nat.prod_factorization_pow_eq_self hn0]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ Nat.pow_dvd_pow p ?_).trans
    (Finset.prod_dvd_prod_of_subset n.primeFactors P _ hsub)
  calc n.factorization p ≤ ∑ q ∈ n.primeFactors, n.factorization q :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
    _ = Ω n := cardFactors_eq_sum_primeFactors.symm
    _ ≤ ℓ := hΩ

/-- Membership characterization for `blockSupport`. -/
@[simp, grind =]
theorem mem_blockSupport {P : Finset ℕ} {ℓ n : ℕ} :
    n ∈ blockSupport P ℓ ↔ n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ := by
  rw [blockSupport, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨le_max_one_sup_pow_of_mem_factoredNumbers h1 h2, h1, h2⟩⟩

/-- Membership characterization for `powerSupport`. -/
@[simp, grind =]
theorem mem_powerSupport {P : Finset ℕ} {m n : ℕ} :
    n ∈ powerSupport P m ↔ n ∈ Nat.factoredNumbers P ∧ Ω n = m := by
  rw [powerSupport, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2,
    fun ⟨h1, h2⟩ ↦ ⟨le_max_one_sup_pow_of_mem_factoredNumbers h1 h2.le, h1, h2⟩⟩

/-- Inclusion `powerSupport P m ⊆ blockSupport P ℓ` whenever `m ≤ ℓ`. -/
theorem powerSupport_subset_blockSupport {P : Finset ℕ} {m ℓ : ℕ} (hm : m ≤ ℓ) :
    powerSupport P m ⊆ blockSupport P ℓ := fun _ hn ↦ by
  rw [mem_powerSupport] at hn; exact mem_blockSupport.mpr ⟨hn.1, hn.2 ▸ hm⟩

/-- Length inclusion `blockSupport P ℓ ⊆ Finset.Icc 1 (max 1 (P.sup id) ^ ℓ)`. -/
theorem blockSupport_subset_Icc (P : Finset ℕ) (ℓ : ℕ) :
    blockSupport P ℓ ⊆ Finset.Icc 1 (max 1 (P.sup id) ^ ℓ) := Finset.filter_subset _ _

/-- Any cutoff `N ≥ max 1 (P.sup id) ^ ℓ` yields the same filtered `Icc` support as
`blockSupport P ℓ`. -/
theorem blockSupport_eq_filter_Icc_of_le {P : Finset ℕ} {ℓ N : ℕ}
    (hN : max 1 (P.sup id) ^ ℓ ≤ N) :
    (Finset.Icc 1 N).filter (fun n ↦ n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ) = blockSupport P ℓ := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, mem_blockSupport]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨⟨(le_max_one_sup_pow_of_mem_factoredNumbers h1 h2).1,
    (le_max_one_sup_pow_of_mem_factoredNumbers h1 h2).2.trans hN⟩, h1, h2⟩⟩

/-- Filtered `Icc 1 (∏ p ∈ P, p ^ ℓ)` agrees with `blockSupport P ℓ` when `P` consists of
primes. -/
theorem blockSupport_eq_filter_Icc_prod_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (ℓ : ℕ) :
    (Finset.Icc 1 (∏ p ∈ P, p ^ ℓ)).filter (fun n ↦ n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ) =
      blockSupport P ℓ := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, mem_blockSupport]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.pos_of_ne_zero h1.1, ?_⟩, h1, h2⟩⟩
  exact Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).pos _)
    (dvd_prod_pow_of_mem_factoredNumbers h1 h2)

/-- `blockSupport P ℓ` is a subset of `(∏ p ∈ P, p ^ ℓ).divisors` when `P` consists of primes. -/
theorem blockSupport_subset_divisors_prod_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (ℓ : ℕ) :
    blockSupport P ℓ ⊆ (∏ p ∈ P, p ^ ℓ).divisors := fun _ hn ↦ by
  rw [mem_blockSupport] at hn
  exact Nat.mem_divisors.mpr ⟨dvd_prod_pow_of_mem_factoredNumbers hn.1 hn.2,
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero⟩

private lemma prod_pow_mem_factoredNumbers {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    (∏ p ∈ P, p ^ k p) ∈ Nat.factoredNumbers P := by
  refine Nat.mem_factoredNumbers_of_primeFactors_subset
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero) fun q hq ↦ ?_
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_prime, hq_dvd, _⟩
  rcases hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd with ⟨p, hp, hqp⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hq_prime (hP p hp)).mp (hq_prime.dvd_of_dvd_pow hqp)]

private lemma factorization_prod_pow_apply {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ)
    (q : ℕ) : (∏ p ∈ P, p ^ k p).factorization q = if q ∈ P then k q else 0 := by
  rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero, Finsupp.finsetSum_apply]
  have hterm : ∑ p ∈ P, (p ^ k p).factorization q = ∑ p ∈ P, if p = q then k p else 0 :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hP p hp).factorization,
        Finsupp.single_apply]
      split_ifs <;> simp
  rw [hterm, Finset.sum_ite_eq']

private lemma sum_compositionSimplex_eq_sum_powerSupport {A : Type*} [AddCommMonoid A]
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) (g : (ℕ → ℕ) → A) (h : ℕ → A)
    (hgh : ∀ k ∈ AnalyticNumberTheory.compositionSimplex P m, g k = h (∏ p ∈ P, p ^ k p)) :
    ∑ k ∈ AnalyticNumberTheory.compositionSimplex P m, g k = ∑ n ∈ powerSupport P m, h n := by
  classical
  refine Finset.sum_nbij' (fun k ↦ ∏ p ∈ P, p ^ k p)
    (fun n p ↦ if p ∈ P then n.factorization p else 0) ?_ ?_ ?_ ?_ hgh
  · intro k hk
    rcases AnalyticNumberTheory.mem_compositionSimplex.mp hk with ⟨hsum, _⟩
    rw [mem_powerSupport]
    refine ⟨prod_pow_mem_factoredNumbers hP k, ?_⟩
    have hsub : (∏ p ∈ P, p ^ k p).primeFactors ⊆ P :=
      Nat.primeFactors_subset_of_mem_factoredNumbers (prod_pow_mem_factoredNumbers hP k)
    rw [cardFactors_eq_sum_primeFactors]
    calc ∑ p ∈ (∏ p ∈ P, p ^ k p).primeFactors, (∏ p ∈ P, p ^ k p).factorization p
        = ∑ p ∈ P, (∏ p ∈ P, p ^ k p).factorization p := Finset.sum_subset hsub fun p _ hp ↦ by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp; exact hp
      _ = ∑ p ∈ P, k p := Finset.sum_congr rfl fun p hp ↦ by
          rw [factorization_prod_pow_apply hP k p, ite_eq_left hp]
      _ = m := hsum
  · intro n hn
    rw [mem_powerSupport] at hn
    rw [AnalyticNumberTheory.mem_compositionSimplex]
    refine ⟨?_, fun p hp ↦ by split_ifs at hp with hpP <;> [exact hpP; exact absurd rfl hp]⟩
    have hsub : n.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers hn.1
    calc ∑ p ∈ P, (if p ∈ P then n.factorization p else 0)
        = ∑ p ∈ P, n.factorization p := Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp
      _ = ∑ p ∈ n.primeFactors, n.factorization p := (Finset.sum_subset hsub fun p _ hp ↦ by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp; exact hp).symm
      _ = Ω n := cardFactors_eq_sum_primeFactors.symm
      _ = m := hn.2
  · intro k hk
    rcases AnalyticNumberTheory.mem_compositionSimplex.mp hk with ⟨_, hsupp⟩
    ext p; rw [factorization_prod_pow_apply hP k p]
    by_cases hp : p ∈ P
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp]; exact (not_imp_comm.mp (hsupp p) hp).symm
  · intro n hn
    rw [mem_powerSupport] at hn
    have hsub : n.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers hn.1
    calc ∏ p ∈ P, p ^ (if p ∈ P then n.factorization p else 0)
        = ∏ p ∈ P, p ^ n.factorization p := Finset.prod_congr rfl fun p hp ↦ by rw [ite_eq_left hp]
      _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (Finset.prod_subset hsub fun p _ hp ↦ by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp
          rw [hp, pow_zero]).symm
      _ = n := Nat.prod_factorization_pow_eq_self (Nat.ne_zero_of_mem_factoredNumbers hn.1)

private lemma multinomialCoeff_eq_factorial_div_wWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {m : ℕ} {k : ℕ → ℕ} (hk : k ∈ AnalyticNumberTheory.compositionSimplex P m) :
    (AnalyticNumberTheory.multinomialCoeff P k : ℝ) =
      (m.factorial : ℝ) / (wWeight (∏ p ∈ P, p ^ k p) : ℝ) := by
  have hspec := Nat.multinomial_spec P k
  rw [(AnalyticNumberTheory.mem_compositionSimplex.mp hk).1,
    ← AnalyticNumberTheory.multinomialCoeff_def] at hspec
  have hspecR : (∏ p ∈ P, ((k p).factorial : ℝ)) *
      (AnalyticNumberTheory.multinomialCoeff P k : ℝ) = (m.factorial : ℝ) := by exact_mod_cast hspec
  have hw : (wWeight (∏ p ∈ P, p ^ k p) : ℝ) = ∏ p ∈ P, ((k p).factorial : ℝ) := by
    exact_mod_cast wWeight_prod_prime_pow hP k
  have hw_ne : (wWeight (∏ p ∈ P, p ^ k p) : ℝ) ≠ 0 := by
    rw [hw]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hw] at hspecR
  exact eq_div_of_mul_eq hw_ne (by linarith)

private lemma map_pow_of_pos_mul {M : Type*} [Monoid M] {f : ℕ → M} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) {a : ℕ} (ha : 0 < a) (k : ℕ) :
    f (a ^ k) = f a ^ k := by
  induction k with
  | zero => simpa using hf1
  | succ k ih => rw [pow_succ, hfmul (pow_pos ha k) ha, ih, pow_succ]

private lemma map_prod_pow_of_pos_mul {M : Type*} [CommMonoid M] {f : ℕ → M} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b)
    {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (k : ℕ → ℕ) :
    f (∏ p ∈ P, p ^ k p) = ∏ p ∈ P, f p ^ k p := by
  classical
  induction P using Finset.induction with
  | empty => simpa using hf1
  | insert p P' hpP' ih =>
    have hp : 0 < p := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', 0 < q := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpP', Finset.prod_insert hpP',
      hfmul (pow_pos hp _) (Finset.prod_pos fun q hq ↦ pow_pos (hP' q hq) _),
      map_pow_of_pos_mul hf1 hfmul hp, ih hP']

/-- Exact Dirichlet polynomial expansion of `(∑ p ∈ P, p^{-1/2} * f p) ^ m` over
`powerSupport P m`. -/
theorem primeSum_pow_eq_sum_powerSupport {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ)
    {f : ℕ → ℂ} (hf1 : f 1 = 1) (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) :
    (∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) ^ m =
      ∑ n ∈ powerSupport P m,
        ((((m.factorial : ℝ) / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n := by
  rw [AnalyticNumberTheory.sum_multinomialCoeff_mul_prod]
  refine sum_compositionSimplex_eq_sum_powerSupport hP m _ _ fun k hk ↦ ?_
  set n : ℕ := ∏ p ∈ P, p ^ k p
  have hrpow : (∏ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ^ k p) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    have hreal : (∏ p ∈ P, ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k p) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hterm : ∀ p ∈ P, ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ k p =
          ((p ^ k p : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := fun p _ ↦ by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-(1 / 2 : ℝ))) (k p),
          ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
          Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
      rw [Finset.prod_congr rfl hterm, Real.finsetProd_rpow P _ fun p _ ↦ by positivity]
      congr 1; dsimp [n]; rw [Nat.cast_prod]
    rw [← hreal, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [Complex.ofReal_pow]
  have hf_prod : ∏ p ∈ P, f p ^ k p = f n :=
    (map_prod_pow_of_pos_mul hf1 hfmul (fun p hp ↦ (hP p hp).pos) k).symm
  have hm_cast : (AnalyticNumberTheory.multinomialCoeff P k : ℂ) =
      (((m.factorial : ℝ) / (wWeight n : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast multinomialCoeff_eq_factorial_div_wWeight hP hk
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [← mul_assoc, hm_cast, mul_assoc, hrpow, hf_prod, ← mul_assoc, ← Complex.ofReal_mul]

/-- Exact Dirichlet polynomial expansion of `truncExp ℓ (α * ∑ p ∈ P, p^{-1/2} * f p)`
over `blockSupport P ℓ`. -/
theorem truncExp_primeSum_eq_sum_blockSupport {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (α : ℝ) (ℓ : ℕ) {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) :
    AnalyticNumberTheory.truncExp ℓ
        ((α : ℂ) * ∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) =
      ∑ n ∈ blockSupport P ℓ,
        ((((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n) := by
  rw [AnalyticNumberTheory.truncExp_def]
  have hterm : ∀ r ∈ Finset.range (ℓ + 1),
      ((α : ℂ) * ∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) ^ r / (r.factorial : ℂ) =
        ∑ n ∈ powerSupport P r,
          ((((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n) := by
    intro r _
    rw [mul_pow, primeSum_pow_eq_sum_powerSupport hP r hf1 hfmul, mul_div_right_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hΩ : Ω n = r := (mem_powerSupport.mp hn).2
    have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_mul, hΩ]
    congr 2; field_simp [hfac]
  rw [Finset.sum_congr rfl hterm]
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (ℓ + 1)) (powerSupport P) := by
    intro r₁ _ r₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [mem_powerSupport] at hn₁ hn₂
    exact hne (hn₁.2.symm.trans hn₂.2)
  rw [← Finset.sum_biUnion hdisj]
  congr 1; ext n
  rw [Finset.mem_biUnion, mem_blockSupport]
  refine ⟨fun ⟨r, hr, hn⟩ ↦ ?_, fun ⟨hn, hΩ⟩ ↦ ⟨Ω n, Finset.mem_range.mpr (Nat.lt_succ_of_le hΩ),
    mem_powerSupport.mpr ⟨hn, rfl⟩⟩⟩
  rw [Finset.mem_range] at hr; rw [mem_powerSupport] at hn
  exact ⟨hn.1, hn.2 ▸ Nat.le_of_lt_succ hr⟩

/-- `Finset.Icc 1 (∏ p ∈ P, p ^ ℓ)` filtered form of `truncExp_primeSum_eq_sum_blockSupport`. -/
theorem truncExp_primeSum_eq_sum_prod_pow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (α : ℝ) (ℓ : ℕ) {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) :
    AnalyticNumberTheory.truncExp ℓ
        ((α : ℂ) * ∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) =
      ∑ n ∈ (Finset.Icc 1 (∏ p ∈ P, p ^ ℓ)).filter
          (fun n ↦ n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ),
        ((((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n) := by
  rw [blockSupport_eq_filter_Icc_prod_pow hP ℓ]
  exact truncExp_primeSum_eq_sum_blockSupport hP α ℓ hf1 hfmul

/-- `Finset.Icc 1 N` with `blockInd P ℓ n` form of `truncExp_primeSum_eq_sum_blockSupport` for
any cutoff `N ≥ max 1 (P.sup id) ^ ℓ`. -/
theorem truncExp_primeSum_eq_sum_Icc_blockInd {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (α : ℝ) {ℓ N : ℕ} (hN : max 1 (P.sup id) ^ ℓ ≤ N) {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) :
    AnalyticNumberTheory.truncExp ℓ
        ((α : ℂ) * ∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) =
      ∑ n ∈ Finset.Icc 1 N,
        ((((blockInd P ℓ n * (α ^ Ω n / (wWeight n : ℝ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) * f n) := by
  rw [truncExp_primeSum_eq_sum_blockSupport hP α ℓ hf1 hfmul,
    ← blockSupport_eq_filter_Icc_of_le hN, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n ∈ Nat.factoredNumbers P ∧ Ω n ≤ ℓ
  · rw [ite_eq_left hn, blockInd_eq_one_iff.mpr hn, one_mul]
  · rw [ite_eq_right hn, blockInd_eq_zero_iff.mpr hn, zero_mul, zero_mul, Complex.ofReal_zero,
      zero_mul]

/-- Dirichlet character specialization of `truncExp_primeSum_eq_sum_blockSupport`. -/
theorem truncExp_primeSum_dirichletCharacter_eq_sum_blockSupport {q : ℕ}
    (χ : DirichletCharacter ℂ q) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (α : ℝ) (ℓ : ℕ) :
    AnalyticNumberTheory.truncExp ℓ
        ((α : ℂ) * ∑ p ∈ P, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ p) =
      ∑ n ∈ blockSupport P ℓ,
        ((((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ n) :=
  truncExp_primeSum_eq_sum_blockSupport hP α ℓ
    (by simp) (fun _ _ ↦ by rw [Nat.cast_mul, map_mul])

/-! ### Pairwise-Disjoint Prime-Block Decomposition and Product-to-Sum Factorization -/

/-- The `P`-supported prime-power part of `n`: $\prod_{p \mid n,\, p \in P} p^{v_p(n)}$. -/
def blockPart (P : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p ∈ P, p ^ n.factorization p

/-- Definitional formula for `blockPart`. -/
theorem blockPart_def (P : Finset ℕ) (n : ℕ) :
    blockPart P n = ∏ p ∈ n.primeFactors with p ∈ P, p ^ n.factorization p := rfl

/-- `blockPart P n` always lies in `Nat.factoredNumbers P`. -/
theorem blockPart_mem_factoredNumbers (P : Finset ℕ) (n : ℕ) :
    blockPart P n ∈ Nat.factoredNumbers P := by
  have hne : blockPart P n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  refine Nat.mem_factoredNumbers_of_primeFactors_subset hne fun q hq ↦ ?_
  rcases Nat.mem_primeFactors.mp hq with ⟨hq_prime, hq_dvd, _⟩
  rcases hq_prime.prime.dvd_finsetProd_iff _ |>.mp hq_dvd with ⟨p, hp, hqp⟩
  have hm := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hm.1
  rw [(Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hqp)]
  exact hm.2

/-- Positivity `0 < blockPart P n`. -/
theorem blockPart_pos (P : Finset ℕ) (n : ℕ) : 0 < blockPart P n :=
  Nat.pos_of_ne_zero (blockPart_mem_factoredNumbers P n).1

/-- Any `a ∈ Nat.factoredNumbers P` and `b ∈ Nat.factoredNumbers Q` with `Disjoint P Q` are
coprime. -/
theorem coprime_of_mem_factoredNumbers_disjoint {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    {a b : ℕ} (ha : a ∈ Nat.factoredNumbers P) (hb : b ∈ Nat.factoredNumbers Q) :
    a.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ ?_
  have hpP := Nat.primeFactors_subset_of_mem_factoredNumbers ha
    (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.1⟩)
  have hpQ := Nat.primeFactors_subset_of_mem_factoredNumbers hb
    (Nat.mem_primeFactors.mpr ⟨hp, hpb, hb.1⟩)
  exact Finset.disjoint_left.mp hPQ hpP hpQ

/-- `blockPart P n = n` whenever `n ∈ Nat.factoredNumbers P`. -/
theorem blockPart_eq_self_of_mem_factoredNumbers {P : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers P) : blockPart P n = n := by
  have hsub : n.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers hn
  rw [blockPart_def, Finset.filter_true_of_mem fun p hp ↦ hsub hp]
  exact Nat.prod_factorization_pow_eq_self hn.1

/-- `blockPart P (a * b) = a` when `Disjoint P Q`, `a ∈ Nat.factoredNumbers P`, and
`b ∈ Nat.factoredNumbers Q`. -/
theorem blockPart_mul_eq_left {P Q : Finset ℕ} (hPQ : Disjoint P Q) {a b : ℕ}
    (ha : a ∈ Nat.factoredNumbers P) (hb : b ∈ Nat.factoredNumbers Q) :
    blockPart P (a * b) = a := by
  have hfa : a.primeFactors ⊆ P := Nat.primeFactors_subset_of_mem_factoredNumbers ha
  have hfb : b.primeFactors ⊆ Q := Nat.primeFactors_subset_of_mem_factoredNumbers hb
  have hfilt : (a * b).primeFactors.filter (· ∈ P) = a.primeFactors := by
    rw [Nat.primeFactors_mul ha.1 hb.1, Finset.filter_union,
      Finset.filter_true_of_mem fun p hp ↦ hfa hp,
      Finset.filter_false_of_mem fun p hp ↦ Finset.disjoint_right.mp hPQ (hfb hp),
      Finset.union_empty]
  rw [blockPart_def, hfilt]
  calc ∏ p ∈ a.primeFactors, p ^ (a * b).factorization p
      = ∏ p ∈ a.primeFactors, p ^ a.factorization p := Finset.prod_congr rfl fun p hp ↦ by
        have hp_not_b : p ∉ b.primeFactors := fun hpb ↦
          Finset.disjoint_left.mp hPQ (hfa hp) (hfb hpb)
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hp_not_b
        rw [Nat.factorization_mul ha.1 hb.1, Finsupp.add_apply, hp_not_b, add_zero]
    _ = a := Nat.prod_factorization_pow_eq_self ha.1

/-- Membership of a finite product in `Nat.factoredNumbers (K.biUnion P)`. -/
theorem prod_mem_factoredNumbers_biUnion {ι : Type*} (K : Finset ι) (P : ι → Finset ℕ)
    {v : ι → ℕ} (hv : ∀ i ∈ K, v i ∈ Nat.factoredNumbers (P i)) :
    (∏ i ∈ K, v i) ∈ Nat.factoredNumbers (K.biUnion P) := by
  classical
  induction K using Finset.induction with
  | empty => exact Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp)
  | insert i K' hiK' ih =>
    rw [Finset.prod_insert hiK', Finset.biUnion_insert]
    exact Nat.mul_mem_factoredNumbers
      (Nat.factoredNumbers_mono Finset.subset_union_left (hv i (Finset.mem_insert_self i K')))
      (Nat.factoredNumbers_mono Finset.subset_union_right
        (ih fun j hj ↦ hv j (Finset.mem_insert_of_mem hj)))

/-- Extracting the `j`-th block factor via `blockPart (P j)` from a pairwise-disjoint product. -/
theorem blockPart_prod_eq {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {v : ι → ℕ}
    (hv : ∀ i ∈ J, v i ∈ Nat.factoredNumbers (P i)) {j : ι} (hj : j ∈ J) :
    blockPart (P j) (∏ i ∈ J, v i) = v j := by
  classical
  have hdisj_j : Disjoint (P j) ((J.erase j).biUnion P) := by
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact hdisj j hj i (Finset.erase_subset j J hi) (Finset.ne_of_mem_erase hi).symm
  rw [(Finset.mul_prod_erase J v hj).symm]
  exact blockPart_mul_eq_left hdisj_j (hv j hj)
    (prod_mem_factoredNumbers_biUnion (J.erase j) P fun i hi ↦ hv i (Finset.erase_subset j J hi))

/-- Reconstructing `n ∈ Nat.factoredNumbers (J.biUnion P)` as `∏ j ∈ J, blockPart (P j) n`. -/
theorem prod_blockPart_eq_self {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers (J.biUnion P)) :
    ∏ j ∈ J, blockPart (P j) n = n := by
  have hdisj_sub : Set.PairwiseDisjoint ↑J (fun j ↦ n.primeFactors.filter (· ∈ P j)) := by
    intro i hi j hj hij; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hpi hpj
    exact Finset.disjoint_left.mp (hdisj i hi j hj hij)
      (Finset.mem_filter.mp hpi).2 (Finset.mem_filter.mp hpj).2
  have hunion : J.biUnion (fun j ↦ n.primeFactors.filter (· ∈ P j)) = n.primeFactors := by
    ext p; rw [Finset.mem_biUnion]
    refine ⟨fun ⟨_, _, hp⟩ ↦ (Finset.mem_filter.mp hp).1, fun hp ↦ ?_⟩
    obtain ⟨j, hj, hpP⟩ :=
      Finset.mem_biUnion.mp (Nat.primeFactors_subset_of_mem_factoredNumbers hn hp)
    exact ⟨j, hj, Finset.mem_filter.mpr ⟨hp, hpP⟩⟩
  calc ∏ j ∈ J, blockPart (P j) n
      = ∏ p ∈ J.biUnion (fun j ↦ n.primeFactors.filter (· ∈ P j)), p ^ n.factorization p :=
        (Finset.prod_biUnion hdisj_sub).symm
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by rw [hunion]
    _ = n := Nat.prod_factorization_pow_eq_self hn.1

/-- Coprimality of `blockPart P n` and `blockPart Q n` for disjoint `P` and `Q`. -/
theorem blockPart_coprime_of_disjoint {P Q : Finset ℕ} (hPQ : Disjoint P Q) (n : ℕ) :
    (blockPart P n).Coprime (blockPart Q n) :=
  coprime_of_mem_factoredNumbers_disjoint hPQ
    (blockPart_mem_factoredNumbers P n) (blockPart_mem_factoredNumbers Q n)

/-- Multiplicative splitting of `f` over `blockPart (P j) n` for `n ∈ factoredNumbers`. -/
theorem map_eq_prod_map_blockPart {ι M : Type*} [CommMonoid M] {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    {f : ℕ → M} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a * f b)
    {n : ℕ} (hn : n ∈ Nat.factoredNumbers (J.biUnion P)) :
    f n = ∏ j ∈ J, f (blockPart (P j) n) := by
  classical
  have hmap : ∀ K : Finset ι, (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (P i) (P j)) →
      f (∏ j ∈ K, blockPart (P j) n) = ∏ j ∈ K, f (blockPart (P j) n) := by
    intro K hK
    induction K using Finset.induction with
    | empty => simpa using hf1
    | insert i K' hiK' ih =>
      have hK' : ∀ a ∈ K', ∀ b ∈ K', a ≠ b → Disjoint (P a) (P b) :=
        fun a ha b hb hab ↦ hK a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
      have hcop : (blockPart (P i) n).Coprime (∏ j ∈ K', blockPart (P j) n) :=
        Nat.Coprime.prod_right fun j hj ↦ blockPart_coprime_of_disjoint (hK i
          (Finset.mem_insert_self i K') j (Finset.mem_insert_of_mem hj) fun h ↦ hiK' (h ▸ hj)) n
      rw [Finset.prod_insert hiK', Finset.prod_insert hiK',
        hfmul (blockPart_pos (P i) n) (Finset.prod_pos fun j _ ↦ blockPart_pos (P j) n) hcop,
        ih hK']
  nth_rw 1 [← prod_blockPart_eq_self hdisj hn]
  exact hmap J hdisj

/-- Additivity of `Ω` across `blockPart (P j) n` for `n ∈ Nat.factoredNumbers (J.biUnion P)`. -/
theorem cardFactors_eq_sum_blockPart {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers (J.biUnion P)) :
    Ω n = ∑ j ∈ J, Ω (blockPart (P j) n) := by
  classical
  have hsum : ∀ K : Finset ι, Ω (∏ j ∈ K, blockPart (P j) n) = ∑ j ∈ K, Ω (blockPart (P j) n) := by
    intro K
    induction K using Finset.induction with
    | empty => simp
    | insert i K' hiK' ih =>
      rw [Finset.prod_insert hiK', Finset.sum_insert hiK',
        ArithmeticFunction.cardFactors_mul (blockPart_pos (P i) n).ne'
          (Finset.prod_pos fun j _ ↦ blockPart_pos (P j) n).ne', ih]
  nth_rw 1 [← prod_blockPart_eq_self hdisj hn]
  exact hsum J

/-- Multiplicativity of `wWeight` across `blockPart (P j) n`. -/
theorem wWeight_eq_prod_blockPart {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers (J.biUnion P)) :
    wWeight n = ∏ j ∈ J, wWeight (blockPart (P j) n) :=
  map_eq_prod_map_blockPart hdisj wWeight_one (fun _ _ hcop ↦ wWeight_mul_of_coprime hcop) hn

/-- Product finset for a family of supports `S j ⊆ Nat.factoredNumbers (P j)`. -/
def factoredProdFinset {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (S : ι → Finset ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 (∏ j ∈ J, max 1 ((S j).sup id))).filter
    fun n ↦ n ∈ Nat.factoredNumbers (J.biUnion P) ∧ ∀ j ∈ J, blockPart (P j) n ∈ S j

/-- Multi-block support finset for `∏ j ∈ J, truncExp (ℓ j) (...)`. -/
def multiBlockSupport {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (ℓ : ι → ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 (∏ j ∈ J, max 1 ((P j).sup id) ^ (ℓ j))).filter
    fun n ↦ n ∈ Nat.factoredNumbers (J.biUnion P) ∧ ∀ j ∈ J, Ω (blockPart (P j) n) ≤ ℓ j

/-- Membership characterization for `factoredProdFinset`. -/
theorem mem_factoredProdFinset {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {S : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {n : ℕ} :
    n ∈ factoredProdFinset J P S ↔
      n ∈ Nat.factoredNumbers (J.biUnion P) ∧ ∀ j ∈ J, blockPart (P j) n ∈ S j := by
  rw [factoredProdFinset, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hn, hS⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hn.1, ?_⟩, hn, hS⟩⟩
  calc n = ∏ j ∈ J, blockPart (P j) n := (prod_blockPart_eq_self hdisj hn).symm
    _ ≤ ∏ j ∈ J, max 1 ((S j).sup id) := Finset.prod_le_prod fun j hj ↦
        (Finset.le_sup (f := id) (hS j hj)).trans (le_max_right 1 _)

/-- Membership characterization for `multiBlockSupport`. -/
theorem mem_multiBlockSupport {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    {ℓ : ι → ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {n : ℕ} :
    n ∈ multiBlockSupport J P ℓ ↔
      n ∈ Nat.factoredNumbers (J.biUnion P) ∧ ∀ j ∈ J, Ω (blockPart (P j) n) ≤ ℓ j := by
  rw [multiBlockSupport, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hn, hΩ⟩ ↦ ⟨⟨Nat.pos_of_ne_zero hn.1, ?_⟩, hn, hΩ⟩⟩
  calc n = ∏ j ∈ J, blockPart (P j) n := (prod_blockPart_eq_self hdisj hn).symm
    _ ≤ ∏ j ∈ J, max 1 ((P j).sup id) ^ (ℓ j) := Finset.prod_le_prod fun j hj ↦
        (le_max_one_sup_pow_of_mem_factoredNumbers
          (blockPart_mem_factoredNumbers (P j) n) (hΩ j hj)).2

/-- Length inclusion for `multiBlockSupport` into
`Finset.Icc 1 (∏ j ∈ J, max 1 ((P j).sup id) ^ ℓ j)`. -/
theorem multiBlockSupport_subset_Icc_prod {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (ℓ : ι → ℕ) :
    multiBlockSupport J P ℓ ⊆ Finset.Icc 1 (∏ j ∈ J, max 1 ((P j).sup id) ^ (ℓ j)) :=
  Finset.filter_subset _ _

/-- Equality `factoredProdFinset J P (fun j ↦ blockSupport (P j) (ℓ j)) = multiBlockSupport J P ℓ`.
-/
theorem factoredProdFinset_blockSupport_eq_multiBlockSupport {ι : Type*} {J : Finset ι}
    {P : ι → Finset ℕ} (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) (ℓ : ι → ℕ) :
    factoredProdFinset J P (fun j ↦ blockSupport (P j) (ℓ j)) = multiBlockSupport J P ℓ := by
  ext n
  rw [mem_factoredProdFinset hdisj, mem_multiBlockSupport hdisj]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [mem_blockSupport]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨blockPart_mem_factoredNumbers (P j) n, h⟩⟩

/-- General product-to-sum expansion over pairwise-disjoint prime-supported finsets `S j`. -/
theorem prod_sum_factoredNumbers_eq_sum_base {ι A : Type*} [CommSemiring A]
    {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    {S : ι → Finset ℕ} (hS : ∀ j ∈ J, ∀ n ∈ S j, n ∈ Nat.factoredNumbers (P j))
    (g : ι → ℕ → A) :
    ∏ j ∈ J, ∑ n ∈ S j, g j n =
      ∑ n ∈ factoredProdFinset J P S, ∏ j ∈ J, g j (blockPart (P j) n) := by
  classical
  rw [Finset.prod_sum]
  let extV (v : ∀ j ∈ J, ℕ) (j : ι) : ℕ := if hj : j ∈ J then v j hj else 1
  have hext_mem : ∀ v ∈ J.pi S, ∀ j ∈ J, extV v j ∈ Nat.factoredNumbers (P j) := by
    intro v hv j hj; dsimp [extV]; rw [dite_eq_left hj]
    exact hS j hj _ (Finset.mem_pi.mp hv j hj)
  have hext_prod : ∀ v : ∀ j ∈ J, ℕ, ∏ x ∈ J.attach, v x.1 x.2 = ∏ j ∈ J, extV v j := by
    intro v; rw [← Finset.prod_attach J (extV v)]
    exact Finset.prod_congr rfl fun x _ ↦ by dsimp [extV]; rw [dite_eq_left x.2]
  refine Finset.sum_nbij' (fun v ↦ ∏ x ∈ J.attach, v x.1 x.2)
    (fun n j _ ↦ blockPart (P j) n) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    rw [hext_prod v, mem_factoredProdFinset hdisj]
    refine ⟨prod_mem_factoredNumbers_biUnion J P (hext_mem v hv), fun j hj ↦ ?_⟩
    rw [blockPart_prod_eq hdisj (hext_mem v hv) hj]
    dsimp [extV]; rw [dite_eq_left hj]; exact Finset.mem_pi.mp hv j hj
  · intro n hn
    exact Finset.mem_pi.mpr fun j hj ↦ ((mem_factoredProdFinset hdisj).mp hn).2 j hj
  · intro v hv; funext j hj
    rw [hext_prod v, blockPart_prod_eq hdisj (hext_mem v hv) hj]
    dsimp [extV]; rw [dite_eq_left hj]
  · intro n hn
    rw [Finset.prod_attach J (fun j ↦ blockPart (P j) n)]
    exact prod_blockPart_eq_self hdisj ((mem_factoredProdFinset hdisj).mp hn).1
  · intro v hv
    rw [hext_prod v, ← Finset.prod_attach J (fun j ↦ g j (blockPart (P j) (∏ i ∈ J, extV v i)))]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [blockPart_prod_eq hdisj (hext_mem v hv) x.2]
    dsimp [extV]; rw [dite_eq_left x.2]

/-- Product-to-sum expansion with a coprime-multiplicative factor `f`. -/
theorem prod_sum_factoredNumbers_eq_sum {ι A : Type*} [CommSemiring A]
    {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    {S : ι → Finset ℕ} (hS : ∀ j ∈ J, ∀ n ∈ S j, n ∈ Nat.factoredNumbers (P j))
    (c : ι → ℕ → A) {f : ℕ → A} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → a.Coprime b → f (a * b) = f a * f b) :
    ∏ j ∈ J, ∑ n ∈ S j, c j n * f n =
      ∑ n ∈ factoredProdFinset J P S, (∏ j ∈ J, c j (blockPart (P j) n)) * f n := by
  rw [prod_sum_factoredNumbers_eq_sum_base hdisj hS (fun j n ↦ c j n * f n)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.prod_mul_distrib,
    ← map_eq_prod_map_blockPart hdisj hf1 hfmul ((mem_factoredProdFinset hdisj).mp hn).1]

/-- Product-to-sum expansion of `∏ j ∈ J, truncExp (ℓ j) (α j * ∑ p ∈ P j, p^{-1/2} * f p)`
over `multiBlockSupport J P ℓ`. -/
theorem prod_truncExp_primeSum_eq_sum {ι : Type*} {J : Finset ι}
    {P : ι → Finset ℕ} (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) (α : ι → ℝ) (ℓ : ι → ℕ)
    {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) :
    ∏ j ∈ J, AnalyticNumberTheory.truncExp (ℓ j)
        ((α j : ℂ) * ∑ p ∈ P j, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) =
      ∑ n ∈ multiBlockSupport J P ℓ,
        (((((∏ j ∈ J, α j ^ Ω (blockPart (P j) n)) / (wWeight n : ℝ)) *
          (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n) := by
  have hsingle : ∀ j ∈ J,
      AnalyticNumberTheory.truncExp (ℓ j)
        ((α j : ℂ) * ∑ p ∈ P j, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) =
      ∑ n ∈ blockSupport (P j) (ℓ j),
        ((((α j ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n) :=
    fun j hj ↦ truncExp_primeSum_eq_sum_blockSupport (hP j hj) (α j) (ℓ j) hf1 hfmul
  rw [Finset.prod_congr rfl hsingle,
    prod_sum_factoredNumbers_eq_sum hdisj (fun j _ _ hn ↦ (mem_blockSupport.mp hn).1)
      (fun j n ↦ (((α j ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      hf1 (fun ha hb _ ↦ hfmul ha hb),
    factoredProdFinset_blockSupport_eq_multiBlockSupport hdisj ℓ]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_mem : n ∈ Nat.factoredNumbers (J.biUnion P) := (mem_multiBlockSupport hdisj).mp hn |>.1
  congr 1; rw [← Complex.ofReal_prod]; congr 1
  have hrpow : ∏ j ∈ J, ((blockPart (P j) n : ℝ) ^ (-(1 / 2 : ℝ))) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.finsetProd_rpow J _ fun j _ ↦ Nat.cast_nonneg _]
    congr 1; exact_mod_cast prod_blockPart_eq_self hdisj hn_mem
  have hw : (∏ j ∈ J, (wWeight (blockPart (P j) n) : ℝ)) = (wWeight n : ℝ) := by
    exact_mod_cast (wWeight_eq_prod_blockPart hdisj hn_mem).symm
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, hrpow, hw]

/-- Constant-exponent specialization of `prod_truncExp_primeSum_eq_sum`. -/
theorem prod_truncExp_primeSum_const_eq_sum {ι : Type*} {J : Finset ι}
    {P : ι → Finset ℕ} (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) (α : ℝ) (ℓ : ι → ℕ)
    {f : ℕ → ℂ} (hf1 : f 1 = 1)
    (hfmul : ∀ {a b : ℕ}, 0 < a → 0 < b → f (a * b) = f a * f b) :
    ∏ j ∈ J, AnalyticNumberTheory.truncExp (ℓ j)
        ((α : ℂ) * ∑ p ∈ P j, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f p) =
      ∑ n ∈ multiBlockSupport J P ℓ,
        ((((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f n) := by
  rw [prod_truncExp_primeSum_eq_sum hP hdisj (fun _ ↦ α) ℓ hf1 hfmul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_mem : n ∈ Nat.factoredNumbers (J.biUnion P) := (mem_multiBlockSupport hdisj).mp hn |>.1
  rw [Finset.prod_pow_eq_pow_sum, ← cardFactors_eq_sum_blockPart hdisj hn_mem]

/-- Dirichlet character specialization of `prod_truncExp_primeSum_const_eq_sum`. -/
theorem prod_truncExp_primeSum_const_dirichletCharacter_eq_sum {ι : Type*}
    {q : ℕ} (χ : DirichletCharacter ℂ q) {J : Finset ι} {P : ι → Finset ℕ}
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) (α : ℝ) (ℓ : ι → ℕ) :
    ∏ j ∈ J, AnalyticNumberTheory.truncExp (ℓ j)
        ((α : ℂ) * ∑ p ∈ P j, (((p : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ p) =
      ∑ n ∈ multiBlockSupport J P ℓ,
        ((((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * χ n) :=
  prod_truncExp_primeSum_const_eq_sum hP hdisj α ℓ
    (by simp) (fun _ _ ↦ by rw [Nat.cast_mul, map_mul])

/-! ### Short-Sum Orthogonality and Cauchy–Schwarz for Dirichlet Characters -/

/-- Modulus bound `‖χ n‖ ≤ 1` for every Dirichlet character `χ : DirichletCharacter ℂ q`. -/
theorem norm_dirichletCharacter_le_one (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases hunit : IsUnit (n : ZMod q)
  · rcases eq_or_ne q 0 with rfl | hq
    · have h2 : hunit.unit ^ 2 = 1 := by
        rcases Int.units_eq_one_or hunit.unit with h | h <;> rw [h] <;> decide
      have hsq : ‖χ n‖ ^ 2 = 1 := by
        rw [← Complex.norm_pow, ← hunit.unit_spec, ← map_pow, ← Units.val_pow_eq_pow_val,
          h2, Units.val_one, map_one, norm_one]
      nlinarith [norm_nonneg (χ n)]
    · have : NeZero q := ⟨hq⟩
      rw [← hunit.unit_spec]
      exact (Complex.norm_eq_one_of_mem_rootsOfUnity
        (MulChar.apply_mem_rootsOfUnity hunit.unit)).le
  · rw [MulChar.map_nonunit χ hunit, norm_zero]
    exact zero_le_one

/-- Exact $L^2$ orthogonality for Dirichlet character polynomials supported on a set `S` that
injects into `ZMod q`. -/
theorem sum_dirichletCharacter_norm_sq_of_injOn {q : ℕ} [NeZero q] {S : Finset ℕ}
    (hS : Set.InjOn (fun n : ℕ ↦ (n : ZMod q)) S) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 =
      (q.totient : ℝ) * ∑ n ∈ S with n.Coprime q, ‖a n‖ ^ 2 := by
  have hcomplex :
      ((∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 : ℝ) : ℂ) =
        ((q.totient : ℝ) * ∑ n ∈ S with n.Coprime q, ‖a n‖ ^ 2 : ℝ) := by
    have hnorm : ∀ χ : DirichletCharacter ℂ q,
        ((‖∑ n ∈ S, a n * χ n‖ ^ 2 : ℝ) : ℂ) =
          ∑ m ∈ S, ∑ n ∈ S, a n * starRingEnd ℂ (a m) * (χ⁻¹ m * χ n) := fun χ ↦ by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul]
      change a n * χ n * (starRingEnd ℂ (a m) * star (χ m)) = _
      rw [MulChar.star_apply']
      ring
    rw [Complex.ofReal_sum]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hinner : ∀ m ∈ S,
        ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ S, a n * starRingEnd ℂ (a m) * (χ⁻¹ m * χ n) =
          if m.Coprime q then (q.totient : ℂ) * ((‖a m‖ ^ 2 : ℝ) : ℂ) else 0 := fun m hm ↦ by
      rw [Finset.sum_comm]
      have hterm : ∀ n ∈ S,
          ∑ χ : DirichletCharacter ℂ q, a n * starRingEnd ℂ (a m) * (χ⁻¹ m * χ n) =
            a n * starRingEnd ℂ (a m) *
              ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (m : ZMod q) * χ (n : ZMod q) := fun n _ ↦ by
        rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm]
      by_cases hm_cop : m.Coprime q
      · have hm_unit : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hm_cop
        have hinv : Ring.inverse (m : ZMod q) = (m : ZMod q)⁻¹ :=
          hm_unit.mul_left_inj.mp ((Ring.inverse_mul_cancel _ hm_unit).trans
            ((ZMod.inv_mul_eq_one_of_isUnit hm_unit (m : ZMod q)).mpr rfl).symm)
        have hchar : ∀ n : ℕ,
            ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (m : ZMod q) * χ (n : ZMod q) =
              if (m : ZMod q) = (n : ZMod q) then (q.totient : ℂ) else 0 := fun n ↦ by
          have hinv_eq : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (m : ZMod q) = χ (m : ZMod q)⁻¹ :=
            fun χ ↦ by rw [MulChar.inv_apply, hinv]
          simp_rw [hinv_eq]
          exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm_unit (n : ZMod q)
        have hcollapse :
            ∑ n ∈ S, a n * starRingEnd ℂ (a m) *
                ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (m : ZMod q) * χ (n : ZMod q) =
              a m * starRingEnd ℂ (a m) * (q.totient : ℂ) := by
          rw [Finset.sum_eq_single m]
          · simp [hchar m]
          · intro n hn hnm
            rw [hchar n, ite_eq_right (fun h ↦ hnm (hS hn hm h.symm)), mul_zero]
          · intro hmS; exact absurd hm hmS
        rw [hcollapse, ite_eq_left hm_cop, Complex.mul_conj', Complex.ofReal_pow]
        ring
      · have hm_non : ¬ IsUnit (m : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
        have hzero : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (m : ZMod q) = 0 := fun χ ↦
          MulChar.map_nonunit χ⁻¹ hm_non
        simp [hzero, hm_cop]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    push_cast; rw [Finset.mul_sum]
  exact Complex.ofReal_injective hcomplex

/-- Exact $L^2$ orthogonality for Dirichlet character polynomials of length `< q`. -/
theorem sum_dirichletCharacter_norm_sq_short {q : ℕ} [NeZero q] {S : Finset ℕ}
    (hS : ∀ n ∈ S, n < q) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 =
      (q.totient : ℝ) * ∑ n ∈ S with n.Coprime q, ‖a n‖ ^ 2 :=
  sum_dirichletCharacter_norm_sq_of_injOn (fun m hm n hn hmn ↦ by
    have hm_val := ZMod.val_natCast_of_lt (hS m hm)
    have hn_val := ZMod.val_natCast_of_lt (hS n hn)
    dsimp only at hmn
    rw [← hm_val, ← hn_val, hmn]) a

/-- Upper bound dropping the coprimality filter in `sum_dirichletCharacter_norm_sq_short`. -/
theorem sum_dirichletCharacter_norm_sq_short_le {q : ℕ} [NeZero q] {S : Finset ℕ}
    (hS : ∀ n ∈ S, n < q) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 ≤
      (q.totient : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  rw [sum_dirichletCharacter_norm_sq_short hS a]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Exact equality without coprimality filter when `q` is prime and `S ⊆ Finset.Ico 1 q`. -/
theorem sum_dirichletCharacter_norm_sq_short_of_prime {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hS : ∀ n ∈ S, 0 < n ∧ n < q) (a : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ n ∈ S, a n * χ n‖ ^ 2 =
      (q.totient : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [sum_dirichletCharacter_norm_sq_short (fun n hn ↦ (hS n hn).2) a]
  congr 2
  refine Finset.filter_true_of_mem fun n hn ↦ ?_
  exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hS n hn).1 (hS n hn).2)).symm

/-- For prime modulus `q`, a Dirichlet character modulo `q` is primitive iff it is not `1`. -/
theorem isPrimitive_iff_ne_one_of_prime {q : ℕ} (hq : q.Prime) (χ : DirichletCharacter ℂ q) :
    χ.IsPrimitive ↔ χ ≠ 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def, ne_eq, DirichletCharacter.eq_one_iff_conductor_eq_one]
  rcases hq.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | hq'
  · simp [h1, hq.ne_one.symm]
  · simp [hq', hq.ne_one]

/-- Rewriting a sum over primitive characters modulo a prime `q` as total sum minus the `χ = 1`
term. -/
theorem sum_dirichletCharacter_isPrimitive_eq_sub {q : ℕ} (hq : q.Prime)
    [DecidablePred (fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive)]
    (f : DirichletCharacter ℂ q → ℝ) :
    ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, f χ =
      (∑ χ : DirichletCharacter ℂ q, f χ) - f 1 := by
  classical
  have hfilt : (Finset.univ.filter fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive) =
      Finset.univ.erase 1 := by
    ext χ
    rw [Finset.mem_filter, Finset.mem_erase]
    simp [isPrimitive_iff_ne_one_of_prime hq]
  rw [hfilt]
  exact eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 1))

/-- Cauchy–Schwarz bound `‖∑ n ∈ S, a n * χ n‖ ^ 2 ≤ N * ∑ n ∈ S, ‖a n‖ ^ 2` for any
`S ⊆ Finset.Icc 1 N`. -/
theorem norm_sum_dirichletCharacter_sq_le {q N : ℕ} (χ : DirichletCharacter ℂ q) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (a : ℕ → ℂ) :
    ‖∑ n ∈ S, a n * χ n‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have htri : ‖∑ n ∈ S, a n * χ n‖ ≤ ∑ n ∈ S, ‖a n‖ := by
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_dirichletCharacter_le_one q χ n)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a n‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS).trans (by simp)
  calc ‖∑ n ∈ S, a n * χ n‖ ^ 2
      ≤ (∑ n ∈ S, ‖a n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 := hcs
    _ ≤ (N : ℝ) * ∑ n ∈ S, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Product-of-blocks orthogonality upper bound over `DirichletCharacter ℂ q`. -/
theorem sum_dirichletCharacter_norm_sq_prod_le {ι : Type*} {q : ℕ} [NeZero q]
    {J : Finset ι} {P S : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hS : ∀ j ∈ J, ∀ n ∈ S j, n ∈ Nat.factoredNumbers (P j))
    (hlen : ∏ j ∈ J, max 1 ((S j).sup id) < q) (c : ι → ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∏ j ∈ J, ∑ n ∈ S j, c j n * χ n‖ ^ 2 ≤
      (q.totient : ℝ) * ∏ j ∈ J, ∑ n ∈ S j, ‖c j n‖ ^ 2 := by
  have hprod : ∀ χ : DirichletCharacter ℂ q,
      ∏ j ∈ J, ∑ n ∈ S j, c j n * χ n =
        ∑ n ∈ factoredProdFinset J P S, (∏ j ∈ J, c j (blockPart (P j) n)) * χ n := fun χ ↦
    prod_sum_factoredNumbers_eq_sum hdisj hS c (by simp)
      (fun _ _ _ ↦ by rw [Nat.cast_mul, map_mul])
  simp_rw [hprod]
  have hlt : ∀ n ∈ factoredProdFinset J P S, n < q := fun n hn ↦
    (Finset.mem_Icc.mp ((Finset.mem_filter.mp hn).1)).2.trans_lt hlen
  refine (sum_dirichletCharacter_norm_sq_short_le hlt _).trans_eq ?_
  congr 1
  simp_rw [norm_prod, ← Finset.prod_pow]
  exact (prod_sum_factoredNumbers_eq_sum_base hdisj hS (fun j n ↦ ‖c j n‖ ^ 2)).symm

/-- Exact product-of-blocks orthogonality equality when `q` is prime and the product length is
`< q`. -/
theorem sum_dirichletCharacter_norm_sq_prod_of_prime {ι : Type*} {q : ℕ}
    (hq : q.Prime) {J : Finset ι} {P S : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j))
    (hS : ∀ j ∈ J, ∀ n ∈ S j, n ∈ Nat.factoredNumbers (P j))
    (hlen : ∏ j ∈ J, max 1 ((S j).sup id) < q) (c : ι → ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∏ j ∈ J, ∑ n ∈ S j, c j n * χ n‖ ^ 2 =
      (q.totient : ℝ) * ∏ j ∈ J, ∑ n ∈ S j, ‖c j n‖ ^ 2 := by
  have hprod : ∀ χ : DirichletCharacter ℂ q,
      ∏ j ∈ J, ∑ n ∈ S j, c j n * χ n =
        ∑ n ∈ factoredProdFinset J P S, (∏ j ∈ J, c j (blockPart (P j) n)) * χ n := fun χ ↦
    prod_sum_factoredNumbers_eq_sum hdisj hS c (by simp)
      (fun _ _ _ ↦ by rw [Nat.cast_mul, map_mul])
  simp_rw [hprod]
  have hlt : ∀ n ∈ factoredProdFinset J P S, 0 < n ∧ n < q := fun n hn ↦
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans_lt hlen⟩
  rw [sum_dirichletCharacter_norm_sq_short_of_prime hq hlt _]
  congr 1
  simp_rw [norm_prod, ← Finset.prod_pow]
  exact (prod_sum_factoredNumbers_eq_sum_base hdisj hS (fun j n ↦ ‖c j n‖ ^ 2)).symm

/-! ### `truncExp` Norm Bounds and Diagonal Euler-Product Bounds -/

/-- Triangle-inequality norm bound `‖truncExp r z‖ ≤ (truncExp r ‖z‖).re`. -/
theorem norm_truncExp_le_re_truncExp_norm (r : ℕ) (z : ℂ) :
    ‖AnalyticNumberTheory.truncExp r z‖ ≤
      (AnalyticNumberTheory.truncExp r (‖z‖ : ℝ)).re := by
  rw [AnalyticNumberTheory.truncExp_def, AnalyticNumberTheory.re_truncExp_ofReal]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_div, norm_pow, Complex.norm_natCast]

/-- Monotonicity of `(truncExp r (x : ℂ)).re` on `[0, ∞)`. -/
theorem re_truncExp_ofReal_mono (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (AnalyticNumberTheory.truncExp r (x : ℂ)).re ≤
      (AnalyticNumberTheory.truncExp r (y : ℂ)).re := by
  rw [AnalyticNumberTheory.re_truncExp_ofReal, AnalyticNumberTheory.re_truncExp_ofReal]
  exact Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy k)
    (Nat.cast_nonneg _)

/-- Large-argument polynomial bound for `truncExp`: if `1 ≤ ℓ`, `|α| ≤ A` (`0 < A`), `‖z‖ ≤ R`,
and `ℓ / (10 * A) ≤ R`, then `‖truncExp ℓ ((α : ℂ) * z)‖ ≤ (12 * A * R / ℓ) ^ ℓ`. -/
theorem norm_truncExp_mul_le_of_norm_le_of_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {α A R : ℝ}
    (hA : 0 < A) (hα : |α| ≤ A) {z : ℂ} (hzR : ‖z‖ ≤ R)
    (hR : (ℓ : ℝ) / (10 * A) ≤ R) :
    ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z)‖ ≤ (12 * A * R / (ℓ : ℝ)) ^ ℓ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := lt_of_lt_of_le (div_pos hℓ_pos (by positivity)) hR
  let B : ℝ := 10 * A * R / (ℓ : ℝ)
  have hB : 1 ≤ B := by
    dsimp [B]; rw [le_div_iff₀ hℓ_pos, one_mul]; exact (div_le_iff₀' (by positivity)).mp hR
  have hterm : ∀ r ∈ Finset.range (ℓ + 1),
      ‖((α : ℂ) * z) ^ r / (r.factorial : ℂ)‖ ≤
        B ^ ℓ * (((ℓ : ℝ) * |α| / (10 * A)) ^ r / (r.factorial : ℝ)) := fun r hr ↦ by
    have hr_le : r ≤ ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have hpow_z : (|α| * ‖z‖) ^ r ≤ (|α| * R) ^ r :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hzR (abs_nonneg α)) r
    have hpow_B : (|α| * R) ^ r ≤ (|α| * R) ^ r * B ^ (ℓ - r) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)
    have hmul_pow : B ^ r * ((ℓ : ℝ) * |α| / (10 * A)) ^ r = (|α| * R) ^ r := by
      dsimp [B]; rw [← mul_pow]; congr 1; field_simp [hA.ne', hℓ_pos.ne']
    have hid : (|α| * R) ^ r * B ^ (ℓ - r) = B ^ ℓ * ((ℓ : ℝ) * |α| / (10 * A)) ^ r := by
      calc (|α| * R) ^ r * B ^ (ℓ - r)
          = B ^ r * ((ℓ : ℝ) * |α| / (10 * A)) ^ r * B ^ (ℓ - r) := by rw [hmul_pow]
        _ = B ^ r * B ^ (ℓ - r) * ((ℓ : ℝ) * |α| / (10 * A)) ^ r := by ring
        _ = B ^ ℓ * ((ℓ : ℝ) * |α| / (10 * A)) ^ r := by
            rw [← pow_add, add_tsub_cancel_of_le hr_le]
    refine (div_le_div_of_nonneg_right (hpow_z.trans (hpow_B.trans_eq hid))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hexp_sum : ∑ r ∈ Finset.range (ℓ + 1),
      ((ℓ : ℝ) * |α| / (10 * A)) ^ r / (r.factorial : ℝ) ≤ Real.exp ((ℓ : ℝ) / 10) := by
    refine (Real.sum_le_exp_of_nonneg (by positivity) (ℓ + 1)).trans (Real.exp_le_exp.mpr ?_)
    have hdiv : |α| / A ≤ 1 := (div_le_one hA).mpr hα
    calc (ℓ : ℝ) * |α| / (10 * A) = ((ℓ : ℝ) / 10) * (|α| / A) := by ring
      _ ≤ ((ℓ : ℝ) / 10) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (ℓ : ℝ) / 10 := mul_one _
  have h10exp : 10 * Real.exp (1 / 10 : ℝ) ≤ 12 := by
    have hpow : (10 * Real.exp (1 / 10 : ℝ)) ^ 10 < (12 : ℝ) ^ 10 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have he3 : Real.exp ((10 : ℕ) * (1 / 10 : ℝ)) < 3 := by
        rw [show (10 : ℕ) * (1 / 10 : ℝ) = 1 by norm_num]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      calc (10 : ℝ) ^ 10 * Real.exp ((10 : ℕ) * (1 / 10 : ℝ))
          < (10 : ℝ) ^ 10 * 3 := mul_lt_mul_of_pos_left he3 (by positivity)
        _ < (12 : ℝ) ^ 10 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num)).mp hpow.le
  calc ‖AnalyticNumberTheory.truncExp ℓ ((α : ℂ) * z)‖
      ≤ ∑ r ∈ Finset.range (ℓ + 1), ‖((α : ℂ) * z) ^ r / (r.factorial : ℂ)‖ := by
        rw [AnalyticNumberTheory.truncExp_def]; exact norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (ℓ + 1),
          B ^ ℓ * (((ℓ : ℝ) * |α| / (10 * A)) ^ r / (r.factorial : ℝ)) := Finset.sum_le_sum hterm
    _ = B ^ ℓ * ∑ r ∈ Finset.range (ℓ + 1),
          ((ℓ : ℝ) * |α| / (10 * A)) ^ r / (r.factorial : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ B ^ ℓ * Real.exp ((ℓ : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hexp_sum (pow_nonneg (by positivity) ℓ)
    _ = ((10 * Real.exp (1 / 10 : ℝ)) * A * R / (ℓ : ℝ)) ^ ℓ := by
        dsimp [B]
        rw [show ((ℓ : ℝ) / 10 : ℝ) = (ℓ : ℕ) * (1 / 10 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow]
        congr 1; ring
    _ ≤ (12 * A * R / (ℓ : ℝ)) ^ ℓ := pow_le_pow_left₀ (by positivity) (by gcongr) ℓ

/-- Diagonal Euler-product weight $C^{\Omega(n)} / (n w(n)^2)$ for $n \ge 1$, guarded to $0$
at $n = 0$. -/
noncomputable def diagWeight (C : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else C ^ Ω n / ((n : ℝ) * (wWeight n : ℝ) ^ 2)

/-- Definitional formula for `diagWeight`. -/
theorem diagWeight_def (C : ℝ) (n : ℕ) :
    diagWeight C n = if n = 0 then 0 else C ^ Ω n / ((n : ℝ) * (wWeight n : ℝ) ^ 2) := rfl

/-- At `n = 1`, `diagWeight C 1 = 1`. -/
@[simp, grind =]
theorem diagWeight_one (C : ℝ) : diagWeight C 1 = 1 := by simp [diagWeight_def]

/-- Evaluation of `diagWeight C` at a prime power `p ^ a`. -/
@[simp, grind =]
theorem diagWeight_prime_pow (C : ℝ) {p a : ℕ} (hp : p.Prime) :
    diagWeight C (p ^ a) = (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 := by
  rw [diagWeight_def, ite_eq_right (pow_ne_zero a hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp, wWeight_prime_pow hp, Nat.cast_pow, div_pow]
  ring

/-- Coprime multiplicativity of `diagWeight C`. -/
theorem diagWeight_mul_of_coprime (C : ℝ) {m n : ℕ} (hmn : m.Coprime n) :
    diagWeight C (m * n) = diagWeight C m * diagWeight C n := by
  by_cases hm : m = 0
  · subst hm; simp [diagWeight_def]
  by_cases hn : n = 0
  · subst hn; simp [diagWeight_def]
  rw [diagWeight_def, diagWeight_def, diagWeight_def,
    ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn,
    ArithmeticFunction.cardFactors_mul hm hn, wWeight_mul_of_coprime hmn, pow_add,
    Nat.cast_mul, Nat.cast_mul]
  ring

/-- Nonnegativity of `diagWeight C n` for `0 ≤ C`. -/
theorem diagWeight_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ diagWeight C n := by
  rw [diagWeight_def]; split_ifs
  · exact le_rfl
  · positivity

/-- Exact identification of `‖(α^Ω(n) / w(n)) * n^{-1/2}‖^2` with `diagWeight (α^2) n` for
`1 ≤ n`. -/
theorem norm_sq_blockCoeff_eq_diagWeight (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖(((α ^ Ω n / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
      diagWeight (α ^ 2) n := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, diagWeight_def, ite_eq_right hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hrpow_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, div_pow, ← pow_mul, mul_comm (Ω n) 2, pow_mul, hrpow_sq]
  ring

/-- Exact Euler product of `diagWeight C` over `(∏ p ∈ P, p ^ ℓ).divisors`. -/
theorem sum_divisors_diagWeight_eq_prod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (C : ℝ) (ℓ : ℕ) :
    ∑ n ∈ (∏ p ∈ P, p ^ ℓ).divisors, diagWeight C n =
      ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 := by
  rw [EulerProduct.sum_divisors_prod_pow_eq_prod_Iic (diagWeight_one C)
    (fun hcop ↦ diagWeight_mul_of_coprime C hcop) hP (fun _ ↦ ℓ)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [show Finset.Iic ℓ = Finset.range (ℓ + 1) by ext a; simp]
  exact Finset.sum_congr rfl fun a _ ↦ diagWeight_prime_pow C (hP p hp)

/-- Upper bound for `∑ n ∈ blockSupport P ℓ, diagWeight C n` by the truncated Euler product and
by `Real.exp (C * ∑ p ∈ P, 1 / p)`. -/
theorem sum_blockSupport_diagWeight_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {C : ℝ}
    (hC : 0 ≤ C) (ℓ : ℕ) :
    ∑ n ∈ blockSupport P ℓ, diagWeight C n ≤
      ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 ∧
    ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 ≤
      Real.exp (C * ∑ p ∈ P, (1 / (p : ℝ))) := by
  refine ⟨?_, ?_⟩
  · calc ∑ n ∈ blockSupport P ℓ, diagWeight C n
        ≤ ∑ n ∈ (∏ p ∈ P, p ^ ℓ).divisors, diagWeight C n :=
          Finset.sum_le_sum_of_subset_of_nonneg (blockSupport_subset_divisors_prod_pow hP ℓ)
            fun _ _ _ ↦ diagWeight_nonneg hC _
      _ = ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 :=
          sum_divisors_diagWeight_eq_prod hP C ℓ
  · have hfac : ∀ p ∈ P,
        ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 ≤
          Real.exp (C * (1 / (p : ℝ))) := fun p _ ↦ by
      have hterm : ∀ a ∈ Finset.range (ℓ + 1),
          (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 ≤
            (C / (p : ℝ)) ^ a / (a.factorial : ℝ) := fun a _ ↦ by
        have h1 : (1 : ℝ) ≤ (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
        exact div_le_div_of_nonneg_left (pow_nonneg (div_nonneg hC (Nat.cast_nonneg p)) a)
          (by positivity) (by nlinarith)
      refine (Finset.sum_le_sum hterm).trans
        ((Real.sum_le_exp_of_nonneg (div_nonneg hC (Nat.cast_nonneg p)) (ℓ + 1)).trans_eq ?_)
      rw [mul_one_div]
    calc ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2
        ≤ ∏ p ∈ P, Real.exp (C * (1 / (p : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hfac
      _ = Real.exp (∑ p ∈ P, C * (1 / (p : ℝ))) := (Real.exp_sum P _).symm
      _ = Real.exp (C * ∑ p ∈ P, (1 / (p : ℝ))) := by rw [← Finset.mul_sum]

private lemma exp_sub_half_sq_le_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x - x ^ 2 / 2) ≤ 1 + x := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hd1 := ((hasDerivAt_id t).const_add (1 : ℝ)).log ht1
    have hd2 := (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    have hsub := hd1.fun_sub hd2
    convert hsub using 1
    · ext u; dsimp [g]
    · dsimp; field_simp [ht1]; ring
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        exact div_nonneg (sq_nonneg t) (by linarith))
  have hg0 : 0 ≤ g x := by simpa [g] using hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hlog : x - x ^ 2 / 2 ≤ Real.log (1 + x) := by dsimp [g] at hg0; linarith
  calc Real.exp (x - x ^ 2 / 2) ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr hlog
    _ = 1 + x := Real.exp_log (by linarith)

/-- Lower bound for `∏ p ∈ P, ∑ a ≤ ℓ, (C / p)^a / (a!)^2` when `1 ≤ ℓ` and `0 ≤ C`. -/
theorem exp_sub_le_prod_diagWeight {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {C : ℝ}
    (hC : 0 ≤ C) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.exp (C * (∑ p ∈ P, (1 / (p : ℝ))) - (C ^ 2 / 2) * (∑ p ∈ P, (1 / (p : ℝ) ^ 2))) ≤
      ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 := by
  have hfac : ∀ p ∈ P,
      Real.exp (C * (1 / (p : ℝ)) - (C ^ 2 / 2) * (1 / (p : ℝ) ^ 2)) ≤
        ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 := fun p hp ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp).pos
    have hsub : {0, 1} ⊆ Finset.range (ℓ + 1) := by
      intro a ha; rw [Finset.mem_insert, Finset.mem_singleton] at ha; rw [Finset.mem_range]
      rcases ha with rfl | rfl <;> omega
    have hpair : ∑ a ∈ ({0, 1} : Finset ℕ), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 =
        1 + C / (p : ℝ) := by rw [Finset.sum_pair (by decide)]; norm_num
    calc Real.exp (C * (1 / (p : ℝ)) - (C ^ 2 / 2) * (1 / (p : ℝ) ^ 2))
        = Real.exp (C / (p : ℝ) - (C / (p : ℝ)) ^ 2 / 2) := by congr 1; ring
      _ ≤ 1 + C / (p : ℝ) := exp_sub_half_sq_le_one_add (div_nonneg hC hp_pos.le)
      _ = ∑ a ∈ ({0, 1} : Finset ℕ), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 := hpair.symm
      _ ≤ ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  calc Real.exp (C * (∑ p ∈ P, (1 / (p : ℝ))) - (C ^ 2 / 2) * (∑ p ∈ P, (1 / (p : ℝ) ^ 2)))
      = Real.exp (∑ p ∈ P, (C * (1 / (p : ℝ)) - (C ^ 2 / 2) * (1 / (p : ℝ) ^ 2))) := by
        congr 1; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ∏ p ∈ P, Real.exp (C * (1 / (p : ℝ)) - (C ^ 2 / 2) * (1 / (p : ℝ) ^ 2)) :=
        Real.exp_sum P _
    _ ≤ ∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hfac

/-- Rankin-tail lower bound for `∑ n ∈ blockSupport P ℓ, diagWeight C n` with arbitrary
parameter `r ≥ 1`. -/
theorem sum_blockSupport_diagWeight_ge {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {C r : ℝ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (ℓ : ℕ) :
    (∏ p ∈ P, ∑ a ∈ Finset.range (ℓ + 1), (C / (p : ℝ)) ^ a / (a.factorial : ℝ) ^ 2) -
        r ^ (-(ℓ : ℝ)) * Real.exp ((r * C) * ∑ p ∈ P, (1 / (p : ℝ))) ≤
      ∑ n ∈ blockSupport P ℓ, diagWeight C n := by
  let D := (∏ p ∈ P, p ^ ℓ).divisors
  have hsub : blockSupport P ℓ ⊆ D := blockSupport_subset_divisors_prod_pow hP ℓ
  have hsplit : ∑ n ∈ D, diagWeight C n =
      (∑ n ∈ blockSupport P ℓ, diagWeight C n) +
        ∑ n ∈ D \ blockSupport P ℓ, diagWeight C n :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have htail : ∑ n ∈ D \ blockSupport P ℓ, diagWeight C n ≤
      r ^ (-(ℓ : ℝ)) * Real.exp ((r * C) * ∑ p ∈ P, (1 / (p : ℝ))) := by
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hterm : ∀ n ∈ D \ blockSupport P ℓ,
        diagWeight C n ≤ r ^ (-(ℓ : ℝ)) * diagWeight (r * C) n := fun n hn ↦ by
      rw [Finset.mem_sdiff, mem_blockSupport] at hn
      have hn_fact : n ∈ Nat.factoredNumbers P :=
        Nat.mem_factoredNumbers_of_dvd (prod_pow_mem_factoredNumbers hP fun _ ↦ ℓ)
          (Nat.mem_divisors.mp hn.1).1
      have hΩ : ℓ < Ω n := by by_contra! hle; exact hn.2 ⟨hn_fact, hle⟩
      have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers hn_fact
      rw [diagWeight_def, diagWeight_def, ite_eq_right hn0, ite_eq_right hn0]
      have hlhs : C ^ Ω n / ((n : ℝ) * (wWeight n : ℝ) ^ 2) =
          (r ^ ℓ)⁻¹ * ((r ^ ℓ * C ^ Ω n) / ((n : ℝ) * (wWeight n : ℝ) ^ 2)) := by
        field_simp [(pow_pos hr_pos ℓ).ne']
      have hrhs : r ^ (-(ℓ : ℝ)) * ((r * C) ^ Ω n / ((n : ℝ) * (wWeight n : ℝ) ^ 2)) =
          (r ^ ℓ)⁻¹ * ((r ^ Ω n * C ^ Ω n) / ((n : ℝ) * (wWeight n : ℝ) ^ 2)) := by
        rw [mul_pow, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      rw [hlhs, hrhs]
      gcongr
    have hsum_le : ∑ n ∈ D \ blockSupport P ℓ, diagWeight C n ≤
        r ^ (-(ℓ : ℝ)) * ∑ n ∈ D, diagWeight (r * C) n := by
      calc ∑ n ∈ D \ blockSupport P ℓ, diagWeight C n
          ≤ ∑ n ∈ D \ blockSupport P ℓ, r ^ (-(ℓ : ℝ)) * diagWeight (r * C) n :=
            Finset.sum_le_sum hterm
        _ = r ^ (-(ℓ : ℝ)) * ∑ n ∈ D \ blockSupport P ℓ, diagWeight (r * C) n :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ r ^ (-(ℓ : ℝ)) * ∑ n ∈ D, diagWeight (r * C) n :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦
                diagWeight_nonneg (mul_nonneg hr_pos.le hC) _)
              (Real.rpow_nonneg hr_pos.le _)
    refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr_pos.le _))
    rw [show D = (∏ p ∈ P, p ^ ℓ).divisors from rfl, sum_divisors_diagWeight_eq_prod hP (r * C) ℓ]
    exact (sum_blockSupport_diagWeight_le hP (mul_nonneg hr_pos.le hC) ℓ).2
  rw [← sum_divisors_diagWeight_eq_prod hP C ℓ, hsplit]
  linarith

/-- Factorization of `∑ n ∈ multiBlockSupport J P ℓ, diagWeight C n` into block products. -/
theorem sum_multiBlockSupport_diagWeight_eq_prod {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) (C : ℝ) (ℓ : ι → ℕ) :
    ∑ n ∈ multiBlockSupport J P ℓ, diagWeight C n =
      ∏ j ∈ J, ∑ n ∈ blockSupport (P j) (ℓ j), diagWeight C n := by
  rw [← factoredProdFinset_blockSupport_eq_multiBlockSupport hdisj ℓ,
    prod_sum_factoredNumbers_eq_sum_base hdisj (fun j _ _ hn ↦ (mem_blockSupport.mp hn).1)
      (fun _ n ↦ diagWeight C n)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  exact map_eq_prod_map_blockPart hdisj (diagWeight_one C)
    (fun _ _ hcop ↦ diagWeight_mul_of_coprime C hcop)
    ((mem_factoredProdFinset hdisj).mp hn).1

/-- Multi-block upper bound `∑ n ∈ multiBlockSupport J P ℓ, diagWeight C n ≤ ∏ j, exp (C ∑ 1/p)`.
-/
theorem sum_multiBlockSupport_diagWeight_le {ι : Type*} {J : Finset ι} {P : ι → Finset ℕ}
    (hP : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (P i) (P j)) {C : ℝ} (hC : 0 ≤ C)
    (ℓ : ι → ℕ) :
    ∑ n ∈ multiBlockSupport J P ℓ, diagWeight C n ≤
      ∏ j ∈ J, Real.exp (C * ∑ p ∈ P j, (1 / (p : ℝ))) := by
  rw [sum_multiBlockSupport_diagWeight_eq_prod hdisj C ℓ]
  refine Finset.prod_le_prod₀
    (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ diagWeight_nonneg hC _) fun j hj ↦ ?_
  exact (sum_blockSupport_diagWeight_le (hP j hj) hC (ℓ j)).1.trans
    (sum_blockSupport_diagWeight_le (hP j hj) hC (ℓ j)).2

/-- Elementary telescoping bound: `∑ p ∈ P, 1 / p^2 ≤ 1` for every finite prime set `P`. -/
theorem sum_prime_one_div_sq_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ≤ 1 := by
  let N : ℕ := max 2 (P.sup id)
  have hsub : P ⊆ Finset.Ico 2 (N + 1) := fun p hp ↦
    Finset.mem_Ico.mpr ⟨(hP p hp).two_le,
      Nat.lt_succ_of_le ((Finset.le_sup (f := id) hp).trans (le_max_right 2 _))⟩
  have hterm : ∀ n ∈ Finset.Ico 2 (N + 1),
      (1 / (n : ℝ) ^ 2) ≤ (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := fun n hn ↦ by
    have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hdiff : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) =
        1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast]; field_simp [hn_pos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hn1_pos hn_pos) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hn_pos.le
  have htele : ∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
      1 - 1 / (N : ℝ) := by
    induction N, (by dsimp [N]; omega : 2 ≤ N) using Nat.le_induction with
    | base => rw [show Finset.Ico 2 (2 + 1) = {2} by decide, Finset.sum_singleton]; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih, Nat.add_sub_cancel]
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hk0, hk1]; ring
  calc ∑ p ∈ P, (1 / (p : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Ico 2 (N + 1), (1 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ n ∈ Finset.Ico 2 (N + 1), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 - 1 / (N : ℝ) := htele
    _ ≤ 1 := sub_le_self 1 (by positivity)

/-- Diagonal $L^2$ coefficient bound on `powerSupport P m` via
`sum_sq_multinomialCoeff_mul_prod_le`:
`∑ n ∈ powerSupport P m, ((m! / wWeight n) * n^{-1/2})^2 ≤ m! * (∑ p ∈ P, 1 / p)^m`. -/
theorem sum_powerSupport_sq_coeff_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    ∑ n ∈ powerSupport P m,
        (((m.factorial : ℝ) / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
      (m.factorial : ℝ) * (∑ p ∈ P, (1 / (p : ℝ))) ^ m := by
  have heq :
      ∑ k ∈ AnalyticNumberTheory.compositionSimplex P m,
        (AnalyticNumberTheory.multinomialCoeff P k : ℝ) ^ 2 * ∏ p ∈ P, (1 / (p : ℝ)) ^ k p =
      ∑ n ∈ powerSupport P m,
        (((m.factorial : ℝ) / (wWeight n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    refine sum_compositionSimplex_eq_sum_powerSupport hP m _ _ fun k hk ↦ ?_
    set n : ℕ := ∏ p ∈ P, p ^ k p
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos fun p hp ↦ pow_pos (hP p hp).pos _)
    have hrpow_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
      norm_num [Real.rpow_neg_one]
    have hprod_inv : ∏ p ∈ P, (1 / (p : ℝ)) ^ k p = ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hrpow_sq]
      have hterm : ∀ p ∈ P, (1 / (p : ℝ)) ^ k p = ((p ^ k p : ℕ) : ℝ)⁻¹ := fun p _ ↦ by
        rw [one_div, inv_pow, Nat.cast_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib]
      congr 1; dsimp [n]; rw [Nat.cast_prod]
    rw [multinomialCoeff_eq_factorial_div_wWeight hP hk, hprod_inv, mul_pow]
  rw [← heq]
  exact AnalyticNumberTheory.sum_sq_multinomialCoeff_mul_prod_le fun _ _ ↦ by positivity

end Papers.arxiv_2412_02080
