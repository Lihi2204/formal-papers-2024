module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen You, "On Completely multiplicative
   $\pm1$ sequences that omit many consecutive $+1$ values", arXiv:2404.04981,
   https://arxiv.org/abs/2404.04981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
public import PaperLib.NumberTheory.Pretentious.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting

/-!
# Definitions for Completely Multiplicative $\pm 1$ Sequences and Run Extensions

Core definitions and elementary APIs from Yichen You,
*On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$ values*
(`arXiv:2404.04981v1`, Sections 1–2):

* `IsPmOneCompletelyMultiplicative` ($\mathcal{M}'$): completely multiplicative arithmetic
  functions `f : ArithmeticFunction ℂ` taking values in $\{+1, -1\}$ on positive integers,
  with algebraic closure (`one`, `pmul`, `ppow`), prime determination, and unique extension
  `ofPrimeSign` from prime sign assignments.
* `HasPlusOneRun` and `IsLengthFunction`: consecutive $+1$ run attainment and length-$k$
  functions, together with `not_isLengthFunction_one` proving that no length-$1$ function exists.
* `primeFlip` ($\lambda_S \in \mathcal{M}'$): prime-sign flip functions attached to sets of primes
  $S \subseteq \mathcal{P}$, with involution, symmetric-difference multiplication, and prime
  factorization parity formulas.
* `modifiedCharacter` ($\tilde{\chi}_q \in \mathcal{M}'$): modified real Dirichlet characters
  modulo $q \ge 1$ and their local $q$-adic periodicity (`modifiedCharacter_local_periodicity`).
* `minModifiedPrimes` ($\delta_q(\tilde{\chi}_q, k)$), `maxIntervalCharacterSum` ($S_q(k)$), and
  `maxModifiedPrimes` ($\delta(k)$): minimal prime-modification counts and interval character sums.
* `ElliottConjecture`: canonical `Prop` formulation of Elliott's correlation conjecture for
  non-pretentious functions in $\mathcal{M}'$.

## Main declarations

* `Papers.«arxiv-2404.04981».IsPmOneCompletelyMultiplicative`
* `Papers.«arxiv-2404.04981».ofPrimeSign`
* `Papers.«arxiv-2404.04981».HasPlusOneRun`
* `Papers.«arxiv-2404.04981».IsLengthFunction`
* `Papers.«arxiv-2404.04981».not_isLengthFunction_one`
* `Papers.«arxiv-2404.04981».primeFlip`
* `Papers.«arxiv-2404.04981».modifiedCharacter`
* `Papers.«arxiv-2404.04981».modifiedCharacter_local_periodicity`
* `Papers.«arxiv-2404.04981».minModifiedPrimes`
* `Papers.«arxiv-2404.04981».maxIntervalCharacterSum`
* `Papers.«arxiv-2404.04981».maxModifiedPrimes`
* `Papers.«arxiv-2404.04981».ElliottConjecture`

## Source correspondence

* `main.tex` (Section 1, lines 104–197; Section 2, lines 216–288):
  * $\mathcal{M}'$ (line 106): `IsPmOneCompletelyMultiplicative`, `ofPrimeSign`.
  * Length-$k$ function and Footnote 1 (line 120): `HasPlusOneRun`, `IsLengthFunction`,
    `not_isLengthFunction_one`.
  * Modified character $\tilde{\chi}_q$ (lines 162–169): `modifiedCharacter`.
  * $\delta_q(k)$, $\delta(k)$, $S_q(k)$ (lines 170–173, 283–286): `minModifiedPrimes`,
    `maxIntervalCharacterSum`, `maxModifiedPrimes`.
  * Conjecture 1.3 (`\label{conj1.3}`, lines 192–197): `ElliottConjecture`.
  * Prime-sign flip $\lambda_S$ (lines 216–223): `primeFlip`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2404_04981

/-! ### Section 1: The class $\mathcal{M}'$ of $\pm 1$-valued completely multiplicative functions -/

section PmOneCompletelyMultiplicative

/-- The class $\mathcal{M}'$ of completely multiplicative arithmetic functions
$f : \mathrm{ArithmeticFunction}\,\mathbb{C}$ satisfying $f(n) \in \{+1, -1\}$ for all $n \ge 1$. -/
def IsPmOneCompletelyMultiplicative (f : ArithmeticFunction ℂ) : Prop :=
  f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1

/-- Definitional unfolding of `IsPmOneCompletelyMultiplicative`. -/
theorem isPmOneCompletelyMultiplicative_def (f : ArithmeticFunction ℂ) :
    IsPmOneCompletelyMultiplicative f ↔
      f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1 :=
  Iff.rfl

/-- Characterization of `IsPmOneCompletelyMultiplicative`. -/
@[grind =]
theorem isPmOneCompletelyMultiplicative_iff {f : ArithmeticFunction ℂ} :
    IsPmOneCompletelyMultiplicative f ↔
      f.IsCompletelyMultiplicative ∧ ∀ n : ℕ, 1 ≤ n → f n = 1 ∨ f n = -1 :=
  Iff.rfl

/-- Every function in $\mathcal{M}'$ is completely multiplicative. -/
theorem IsPmOneCompletelyMultiplicative.isCompletelyMultiplicative
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) :
    f.IsCompletelyMultiplicative :=
  hf.1

/-- For every `f ∈ M'` and `n ≥ 1`, `f n = 1` or `f n = -1`. -/
theorem IsPmOneCompletelyMultiplicative.apply_eq_one_or_neg_one
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) :
    f n = 1 ∨ f n = -1 :=
  hf.2 n hn

/-- For every `f ∈ M'` and `n ≥ 1`, `f n ^ 2 = 1`. -/
@[simp]
theorem IsPmOneCompletelyMultiplicative.apply_sq
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) :
    f n ^ 2 = 1 := by
  rcases hf.2 n hn with h | h <;> simp [h]

/-- For every `f ∈ M'` and `n ≥ 1`, `‖f n‖ = 1`. -/
@[simp]
theorem IsPmOneCompletelyMultiplicative.norm_apply
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) :
    ‖f n‖ = 1 := by
  rcases hf.2 n hn with h | h <;> simp [h]

/-- Every `f ∈ M'` is `1`-bounded on all `n : ℕ`. -/
theorem IsPmOneCompletelyMultiplicative.norm_apply_le_one
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) (n : ℕ) :
    ‖f n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [hf.norm_apply hn]

/-- Every value of `f ∈ M'` is fixed by complex conjugation. -/
@[simp]
theorem IsPmOneCompletelyMultiplicative.star_apply
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) (n : ℕ) :
    starRingEnd ℂ (f n) = f n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases hf.2 n hn with h | h <;> simp [h]

/-- Every value of `f ∈ M'` is real (`(f n).im = 0`). -/
@[simp]
theorem IsPmOneCompletelyMultiplicative.im_apply
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) (n : ℕ) :
    (f n).im = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases hf.2 n hn with h | h <;> simp [h]

/-- For `f ∈ M'`, `f n ≠ 1` on `n ≥ 1` is equivalent to `f n = -1`. -/
theorem IsPmOneCompletelyMultiplicative.ne_one_iff_eq_neg_one
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) {n : ℕ} (hn : 1 ≤ n) :
    f n ≠ 1 ↔ f n = -1 := by
  rcases hf.2 n hn with h | h <;> simp [h] <;> norm_num

/-- The indicator `ArithmeticFunction.zeta` belongs to $\mathcal{M}'$. -/
theorem isPmOneCompletelyMultiplicative_zeta :
    IsPmOneCompletelyMultiplicative (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  refine ⟨ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp, ?_⟩,
    fun n hn ↦ Or.inl ?_⟩
  · intro m n hm hn
    simp [ArithmeticFunction.zeta_apply, hm, hn]
  · simp [ArithmeticFunction.zeta_apply, Nat.ne_of_gt hn]

/-- Pointwise multiplication preserves $\mathcal{M}'$. -/
theorem IsPmOneCompletelyMultiplicative.pmul
    {f g : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f)
    (hg : IsPmOneCompletelyMultiplicative g) :
    IsPmOneCompletelyMultiplicative (f.pmul g) := by
  refine ⟨hf.1.pmul hg.1, fun n hn ↦ ?_⟩
  rw [ArithmeticFunction.pmul_apply]
  rcases hf.2 n hn with h1 | h1 <;> rcases hg.2 n hn with h2 | h2 <;> simp [h1, h2]

private lemma eq_prod_primeFactors_pow_of_isCompletelyMultiplicative
    {f : ArithmeticFunction ℂ} (hf : f.IsCompletelyMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f p ^ n.factorization p := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn).symm
  nth_rw 1 [← hfac]
  rw [hf.map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ hf.map_pow p (n.factorization p)

/-- Two functions in $\mathcal{M}'$ are equal iff they agree on all primes. -/
theorem IsPmOneCompletelyMultiplicative.ext_iff_prime
    {f g : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f)
    (hg : IsPmOneCompletelyMultiplicative g) :
    f = g ↔ ∀ p : ℕ, p.Prime → f p = g p := by
  refine ⟨fun h p _ ↦ by rw [h], fun h ↦ ?_⟩
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [eq_prod_primeFactors_pow_of_isCompletelyMultiplicative hf.1 hn.ne',
      eq_prod_primeFactors_pow_of_isCompletelyMultiplicative hg.1 hn.ne']
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [h p (Nat.prime_of_mem_primeFactors hp)]

/-- The unique function in $\mathcal{M}'$ extending a prime-value map `ε : ℕ → ℂ` taking values in
`{+1, -1}` on primes. -/
noncomputable def ofPrimeSign (ε : ℕ → ℂ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, ε p ^ n.factorization p
  map_zero' := ite_eq_left rfl

/-- Definitional expansion of `ofPrimeSign`. -/
theorem ofPrimeSign_def (ε : ℕ → ℂ) (n : ℕ) :
    ofPrimeSign ε n = if n = 0 then 0 else ∏ p ∈ n.primeFactors, ε p ^ n.factorization p :=
  rfl

/-- Evaluation of `ofPrimeSign ε` at nonzero `n`. -/
theorem ofPrimeSign_apply_of_ne_zero (ε : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    ofPrimeSign ε n = ∏ p ∈ n.primeFactors, ε p ^ n.factorization p :=
  ite_eq_right hn

/-- Evaluation of `ofPrimeSign ε` at `1`. -/
@[simp]
theorem ofPrimeSign_one (ε : ℕ → ℂ) : ofPrimeSign ε 1 = 1 := by
  simp [ofPrimeSign_apply_of_ne_zero]

/-- Evaluation of `ofPrimeSign ε` at any prime `p`. -/
@[simp]
theorem ofPrimeSign_prime (ε : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    ofPrimeSign ε p = ε p := by
  rw [ofPrimeSign_apply_of_ne_zero ε hp.ne_zero, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]

/-- `ofPrimeSign ε` is always completely multiplicative. -/
theorem isCompletelyMultiplicative_ofPrimeSign (ε : ℕ → ℂ) :
    (ofPrimeSign ε).IsCompletelyMultiplicative := by
  refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨ofPrimeSign_one ε, ?_⟩
  intro m n hm hn
  rw [ofPrimeSign_apply_of_ne_zero ε (mul_ne_zero hm hn),
    ofPrimeSign_apply_of_ne_zero ε hm, ofPrimeSign_apply_of_ne_zero ε hn,
    Nat.primeFactors_mul hm hn]
  have hm_eq : ∏ p ∈ m.primeFactors, ε p ^ m.factorization p =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, ε p ^ m.factorization p := by
    refine Finset.prod_subset Finset.subset_union_left fun p _ hnot ↦ ?_
    have hfac0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    simp [hfac0]
  have hn_eq : ∏ p ∈ n.primeFactors, ε p ^ n.factorization p =
      ∏ p ∈ m.primeFactors ∪ n.primeFactors, ε p ^ n.factorization p := by
    refine Finset.prod_subset Finset.subset_union_right fun p _ hnot ↦ ?_
    have hfac0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    simp [hfac0]
  rw [hm_eq, hn_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add]

/-- If `ε p ∈ {1, -1}` for every prime `p`, then `ofPrimeSign ε ∈ M'`. -/
theorem isPmOneCompletelyMultiplicative_ofPrimeSign {ε : ℕ → ℂ}
    (hε : ∀ p : ℕ, p.Prime → ε p = 1 ∨ ε p = -1) :
    IsPmOneCompletelyMultiplicative (ofPrimeSign ε) := by
  refine ⟨isCompletelyMultiplicative_ofPrimeSign ε, fun n hn ↦ ?_⟩
  rw [ofPrimeSign_apply_of_ne_zero ε (Nat.ne_of_gt hn)]
  have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, ε p = 1 ∨ ε p = -1) →
      (∏ p ∈ S, ε p ^ n.factorization p) = 1 ∨ (∏ p ∈ S, ε p ^ n.factorization p) = -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact Or.inl (by simp)
    | @insert a S ha ih =>
      intro hS
      rw [Finset.prod_insert ha]
      have ha_pow : ε a ^ n.factorization a = 1 ∨ ε a ^ n.factorization a = -1 := by
        rcases hS a (Finset.mem_insert_self a S) with h1 | h2
        · left; simp [h1]
        · rcases Nat.even_or_odd (n.factorization a) with hev | hodd
          · left; rw [h2]; exact hev.neg_one_pow
          · right; rw [h2]; exact hodd.neg_one_pow
      rcases ha_pow with h1 | h1 <;>
        rcases ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)) with h2 | h2 <;>
        simp [h1, h2]
  exact hprod n.primeFactors fun p hp ↦ hε p (Nat.prime_of_mem_primeFactors hp)

end PmOneCompletelyMultiplicative

/-! ### Section 2: Consecutive $+1$ runs and length-$k$ functions -/

section LengthFunctions

/-- `f` attains a consecutive $+1$ run of length `k` if there exists `n : ℕ` such that
`f (n + j) = 1` for every `j ∈ {1, ..., k}`. -/
def HasPlusOneRun (f : ArithmeticFunction ℂ) (k : ℕ) : Prop :=
  ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 k, f (n + j) = 1

/-- Definitional unfolding of `HasPlusOneRun`. -/
theorem hasPlusOneRun_def (f : ArithmeticFunction ℂ) (k : ℕ) :
    HasPlusOneRun f k ↔ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 k, f (n + j) = 1 :=
  Iff.rfl

/-- Characterization of `HasPlusOneRun`. -/
@[simp, grind =]
theorem hasPlusOneRun_iff {f : ArithmeticFunction ℂ} {k : ℕ} :
    HasPlusOneRun f k ↔ ∃ n : ℕ, ∀ j ∈ Finset.Icc 1 k, f (n + j) = 1 :=
  Iff.rfl

/-- Monotonicity of `HasPlusOneRun`: a run of length `k₂` yields a run of length `k₁ ≤ k₂`. -/
theorem HasPlusOneRun.anti {f : ArithmeticFunction ℂ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasPlusOneRun f k₂) : HasPlusOneRun f k₁ := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, fun j hj ↦ hn j (Finset.Icc_subset_Icc_right hk hj)⟩

/-- `f` is a *length-`k` function* (`k ≥ 1`) if `f ∈ M'`, `f` attains a consecutive $+1$ run of
length `k`, and `f` attains no consecutive $+1$ run of length `k + 1`. -/
def IsLengthFunction (f : ArithmeticFunction ℂ) (k : ℕ) : Prop :=
  IsPmOneCompletelyMultiplicative f ∧ 1 ≤ k ∧ HasPlusOneRun f k ∧ ¬ HasPlusOneRun f (k + 1)

/-- Definitional unfolding of `IsLengthFunction`. -/
theorem isLengthFunction_def (f : ArithmeticFunction ℂ) (k : ℕ) :
    IsLengthFunction f k ↔
      IsPmOneCompletelyMultiplicative f ∧ 1 ≤ k ∧ HasPlusOneRun f k ∧ ¬ HasPlusOneRun f (k + 1) :=
  Iff.rfl

/-- Characterization of `IsLengthFunction`. -/
@[simp, grind =]
theorem isLengthFunction_iff {f : ArithmeticFunction ℂ} {k : ℕ} :
    IsLengthFunction f k ↔
      IsPmOneCompletelyMultiplicative f ∧ 1 ≤ k ∧ HasPlusOneRun f k ∧ ¬ HasPlusOneRun f (k + 1) :=
  Iff.rfl

/-- Every function `f ∈ M'` attains a consecutive $+1$ run of length `2`: at least one of
`{1, 2}`, `{4, 5}`, or `{9, 10}` consists solely of `+1` values (Footnote 1 of Section 1). -/
theorem IsPmOneCompletelyMultiplicative.hasPlusOneRun_two
    {f : ArithmeticFunction ℂ} (hf : IsPmOneCompletelyMultiplicative f) :
    HasPlusOneRun f 2 := by
  by_contra hno
  have hpair : ∀ n : ℕ, ¬ (f (n + 1) = 1 ∧ f (n + 2) = 1) := by
    intro n ⟨h1, h2⟩
    refine hno ⟨n, fun j hj ↦ ?_⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> simpa
  have hf1 : f 1 = 1 := hf.1.map_one
  have hf2 : f 2 = -1 := (hf.ne_one_iff_eq_neg_one (by norm_num)).mp fun h ↦ hpair 0 ⟨hf1, h⟩
  have hf4 : f 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, hf.1.map_mul, hf2]
    norm_num
  have hf5 : f 5 = -1 := (hf.ne_one_iff_eq_neg_one (by norm_num)).mp fun h ↦ hpair 3 ⟨hf4, h⟩
  have hf10 : f 10 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, hf.1.map_mul, hf2, hf5]
    norm_num
  have hf9 : f 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 by norm_num, hf.1.map_mul, ← sq, hf.apply_sq (by norm_num)]
  exact hpair 8 ⟨hf9, hf10⟩

/-- There is no length-`1` function in $\mathcal{M}'$ (Footnote 1 of Section 1). -/
theorem not_isLengthFunction_one (f : ArithmeticFunction ℂ) : ¬ IsLengthFunction f 1 := by
  rintro ⟨hf, _, _, hno2⟩
  exact hno2 hf.hasPlusOneRun_two

end LengthFunctions

/-! ### Section 3: Prime-sign flips $\lambda_S$ and modified real characters $\tilde{\chi}_q$ -/

section PrimeFlipsAndModifiedCharacters

/-- Given a set of natural numbers `S : Set ℕ` (representing a set of primes), the prime-sign flip
function $\lambda_S \in \mathcal{M}'$ takes value `-1` at primes `p ∈ S` and `+1` at primes
`p ∉ S`. -/
noncomputable def primeFlip (S : Set ℕ) : ArithmeticFunction ℂ :=
  ofPrimeSign (fun p ↦ by classical exact if p ∈ S then -1 else 1)

/-- Definitional expansion of `primeFlip`. -/
theorem primeFlip_def (S : Set ℕ) :
    primeFlip S = ofPrimeSign (fun p ↦ by classical exact if p ∈ S then -1 else 1) :=
  rfl

/-- Evaluation of `primeFlip S` at a prime `p`. -/
theorem primeFlip_prime (S : Set ℕ) {p : ℕ} (hp : p.Prime) [Decidable (p ∈ S)] :
    primeFlip S p = if p ∈ S then -1 else 1 := by
  classical
  rw [primeFlip_def, ofPrimeSign_prime _ hp]
  split_ifs <;> rfl

/-- `primeFlip S` belongs to $\mathcal{M}'$ for every `S : Set ℕ`. -/
theorem isPmOneCompletelyMultiplicative_primeFlip (S : Set ℕ) :
    IsPmOneCompletelyMultiplicative (primeFlip S) := by
  classical
  refine isPmOneCompletelyMultiplicative_ofPrimeSign fun p _ ↦ ?_
  split_ifs <;> simp

/-- Pointwise squaring of `primeFlip S` gives `ArithmeticFunction.zeta`. -/
@[simp]
theorem primeFlip_pmul_self (S : Set ℕ) :
    (primeFlip S).pmul (primeFlip S) = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
  classical
  refine ((isPmOneCompletelyMultiplicative_primeFlip S).pmul
    (isPmOneCompletelyMultiplicative_primeFlip S)).ext_iff_prime
    isPmOneCompletelyMultiplicative_zeta |>.mpr fun p hp ↦ ?_
  rw [ArithmeticFunction.pmul_apply, primeFlip_prime S hp]
  have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℂ) p = 1 := by
    simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
  rw [hz]
  split_ifs <;> norm_num

/-- If no prime in `S` divides `n ≥ 1`, then `primeFlip S n = 1`. -/
theorem primeFlip_eq_one_of_forall_not_dvd {S : Set ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hnot : ∀ p ∈ S, p.Prime → ¬ p ∣ n) : primeFlip S n = 1 := by
  classical
  rw [primeFlip_def, ofPrimeSign_apply_of_ne_zero _ (Nat.ne_of_gt hn)]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpS : p ∉ S := fun hpS ↦ hnot p hpS hprime (Nat.dvd_of_mem_primeFactors hp)
  simp [hpS]

/-- Evaluation of `primeFlip S` on `n ≥ 1` when `S` is a finite set of primes:
`primeFlip S n = (-1) ^ ∑ p ∈ S, n.factorization p`. -/
theorem primeFlip_eq_neg_one_pow_sum_factorization {S : Finset ℕ}
    (_hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : 1 ≤ n) :
    primeFlip (S : Set ℕ) n = (-1 : ℂ) ^ (∑ p ∈ S, n.factorization p) := by
  let _ : DecidablePred (· ∈ (S : Set ℕ)) := Classical.decPred _
  rw [primeFlip_def, ofPrimeSign_apply_of_ne_zero _ (Nat.ne_of_gt hn)]
  have h1 : ∏ p ∈ n.primeFactors,
      (if p ∈ (S : Set ℕ) then (-1 : ℂ) else 1) ^ n.factorization p =
      ∏ p ∈ n.primeFactors ∩ S, (-1 : ℂ) ^ n.factorization p := by
    rw [← Finset.prod_subset Finset.inter_subset_left]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpS : p ∈ (S : Set ℕ) := (Finset.mem_inter.mp hp).2
      simp [hpS]
    · intro p _ hnot
      have hpS : p ∉ (S : Set ℕ) := fun hpS ↦ hnot (Finset.mem_inter.mpr ⟨‹_›, hpS⟩)
      simp [hpS]
  have h2 : ∏ p ∈ S, (-1 : ℂ) ^ n.factorization p =
      ∏ p ∈ n.primeFactors ∩ S, (-1 : ℂ) ^ n.factorization p := by
    rw [← Finset.prod_subset Finset.inter_subset_right]
    intro p _ hnot
    have hp_not_pf : p ∉ n.primeFactors := fun hpf ↦ hnot (Finset.mem_inter.mpr ⟨hpf, ‹_›⟩)
    have hfac0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not_pf)
    simp [hfac0]
  rw [h1, ← h2, ← Finset.prod_pow_eq_pow_sum]

/-- Given a Dirichlet character `χ : DirichletCharacter ℂ q` and a prime-modification function
`η : ℕ → ℂ`, the *modified character* $\tilde{\chi}_q$ is the completely multiplicative function
agreeing with `χ` on primes `p ∤ q` and with `η` on primes `p ∣ q`. -/
noncomputable def modifiedCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ) :
    ArithmeticFunction ℂ :=
  ofPrimeSign (fun p ↦ if p ∣ q then η p else χ p)

/-- Definitional expansion of `modifiedCharacter`. -/
theorem modifiedCharacter_def {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ) :
    modifiedCharacter χ η = ofPrimeSign (fun p ↦ if p ∣ q then η p else χ p) :=
  rfl

/-- Evaluation of `modifiedCharacter χ η` at a prime `p` not dividing `q`. -/
theorem modifiedCharacter_prime_of_not_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ)
    {p : ℕ} (hp : p.Prime) (hpq : ¬ p ∣ q) :
    modifiedCharacter χ η p = χ p := by
  rw [modifiedCharacter_def, ofPrimeSign_prime _ hp, ite_eq_right hpq]

/-- Evaluation of `modifiedCharacter χ η` at a prime `p` dividing `q`. -/
theorem modifiedCharacter_prime_of_dvd {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ)
    {p : ℕ} (hp : p.Prime) (hpq : p ∣ q) :
    modifiedCharacter χ η p = η p := by
  rw [modifiedCharacter_def, ofPrimeSign_prime _ hp, ite_eq_left hpq]

/-- When `χ` is quadratic (`MulChar.IsQuadratic χ`, i.e., a real character modulo `q ≥ 1`) and
`η p ∈ {+1, -1}` for every prime `p ∣ q`, the modified character `modifiedCharacter χ η` belongs to
$\mathcal{M}'$. -/
theorem isPmOneCompletelyMultiplicative_modifiedCharacter {q : ℕ}
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    IsPmOneCompletelyMultiplicative (modifiedCharacter χ η) := by
  refine isPmOneCompletelyMultiplicative_ofPrimeSign fun p hp ↦ ?_
  by_cases hpq : p ∣ q
  · rw [ite_eq_left hpq]; exact hη p hp hpq
  · rw [ite_eq_right hpq]
    have hunit : IsUnit (p : ZMod q) :=
      (ZMod.isUnit_iff_coprime p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
    have hne0 : χ (p : ZMod q) ≠ 0 := by
      have hmul1 : χ (p : ZMod q) * χ ((hunit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
        rw [← map_mul]; simp
      exact left_ne_zero_of_mul_eq_one hmul1
    rcases hχ (p : ZMod q) with h0 | h1 | hneg1
    · exact absurd h0 hne0
    · exact Or.inl h1
    · exact Or.inr hneg1

/-- On any nonzero `n` coprime to `q`, `modifiedCharacter χ η n = χ n`. -/
theorem modifiedCharacter_eq_of_coprime {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ)
    {n : ℕ} (hn : n ≠ 0) (hcop : n.Coprime q) :
    modifiedCharacter χ η n = χ n := by
  have hχ_eq : χ (n : ZMod q) = _ := χ.apply_eq_toArithmeticFunction_apply hn
  rw [modifiedCharacter_def,
    eq_prod_primeFactors_pow_of_isCompletelyMultiplicative
      (isCompletelyMultiplicative_ofPrimeSign _) hn,
    hχ_eq,
    eq_prod_primeFactors_pow_of_isCompletelyMultiplicative
      χ.isCompletelyMultiplicative_toArithmeticFunction hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpq : ¬ p ∣ q := hprime.coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [ofPrimeSign_prime _ hprime, ite_eq_right hpq,
    ← χ.apply_eq_toArithmeticFunction_apply hprime.ne_zero]

private lemma prod_primeFactors_subset_dvd {S : Finset ℕ} {m : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ S, p ^ m.factorization p) ∣ m := by
  have h1 : (∏ p ∈ S, p ^ m.factorization p) ∣ (∏ p ∈ m.primeFactors, p ^ m.factorization p) := by
    have hsub : (∏ p ∈ S ∩ m.primeFactors, p ^ m.factorization p) ∣
        (∏ p ∈ m.primeFactors, p ^ m.factorization p) :=
      Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
    have heq : (∏ p ∈ S, p ^ m.factorization p) =
        ∏ p ∈ S ∩ m.primeFactors, p ^ m.factorization p := by
      rw [← Finset.prod_subset Finset.inter_subset_left]
      intro p _ hnot
      have hp_not_pf : p ∉ m.primeFactors := fun hpf ↦ hnot (Finset.mem_inter.mpr ⟨‹_›, hpf⟩)
      have hfac0 : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not_pf)
      simp [hfac0]
    rwa [heq]
  exact h1.trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hm).symm)

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ} {g : ℕ → ℕ}
    (hdvd : p ∣ ∏ r ∈ S, g r) : ∃ r ∈ S, p ∣ g r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨r, hr, hpr⟩ := ih hpS
      exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩

/-- **Local $q$-adic periodicity of modified characters**: if `q ≥ 1` and `n' ≡ n [MOD Q₀]` where
`q ∣ Q₀` and every prime `p ∣ q` satisfies `p ^ (n.factorization p + q.factorization p) ∣ Q₀`,
then `modifiedCharacter χ η n' = modifiedCharacter χ η n` for `n, n' ≥ 1`. -/
theorem modifiedCharacter_eq_of_modEq {q Q₀ n n' : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (_hqQ₀ : q ∣ Q₀)
    (hQ₀ : ∀ p : ℕ, p.Prime → p ∣ q → p ^ (n.factorization p + q.factorization p) ∣ Q₀)
    (hmod : n' ≡ n [MOD Q₀]) :
    modifiedCharacter χ η n' = modifiedCharacter χ η n := by
  by_cases hQ₀_ne : Q₀ = 0
  · subst hQ₀_ne
    rw [Nat.modEq_zero_iff.mp hmod]
  let S_q := q.primeFactors
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hn'0 : n' ≠ 0 := Nat.ne_of_gt hn'
  have hQ₀_succ : ∀ p : ℕ, p.Prime → p ∣ q → p ^ (n.factorization p + 1) ∣ Q₀ := by
    intro p hp hpq
    have hfq : 1 ≤ q.factorization p := hp.factorization_pos_of_dvd (NeZero.ne q) hpq
    exact (Nat.pow_dvd_pow p (by omega)).trans (hQ₀ p hp hpq)
  have hsplit : ∀ m : ℕ, 1 ≤ m →
      modifiedCharacter χ η m =
        (∏ p ∈ S_q, η p ^ m.factorization p) * χ (m / ∏ p ∈ S_q, p ^ m.factorization p) := by
    intro m hm
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    let d := ∏ p ∈ S_q, p ^ m.factorization p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hd_dvd : d ∣ m := prod_primeFactors_subset_dvd hm0
    have hcop : (m / d).Coprime q := by
      refine Nat.coprime_of_dvd fun p hp hp_div hpq ↦ ?_
      have hp_mem : p ∈ S_q := Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩
      have hpow_dvd : p ^ (m.factorization p + 1) ∣ m := by
        rw [pow_succ]
        have h1 : p ^ m.factorization p ∣ d :=
          Finset.dvd_prod_of_mem (fun r : ℕ ↦ r ^ m.factorization r) hp_mem
        have h2 : p ^ m.factorization p * p ∣ d * (m / d) := mul_dvd_mul h1 hp_div
        rwa [Nat.mul_div_cancel' hd_dvd] at h2
      exact Nat.pow_succ_factorization_not_dvd hm0 hp hpow_dvd
    have hm_eq : m = d * (m / d) := (Nat.mul_div_cancel' hd_dvd).symm
    have hcm := isCompletelyMultiplicative_ofPrimeSign (fun p ↦ if p ∣ q then η p else χ p)
    conv_lhs => rw [modifiedCharacter_def, hm_eq]
    rw [hcm.map_mul, ← modifiedCharacter_def,
      modifiedCharacter_eq_of_coprime χ η
        (Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos).ne' hcop]
    congr 1
    rw [modifiedCharacter_def,
      eq_prod_primeFactors_pow_of_isCompletelyMultiplicative hcm hd_pos.ne']
    have hpf_d : d.primeFactors ⊆ S_q := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod hprime (Nat.dvd_of_mem_primeFactors hp)
      have hpr : p = r := Nat.prime_eq_prime_of_dvd_pow hprime
        (Nat.prime_of_mem_primeFactors hr) hr_dvd
      rwa [hpr]
    rw [Finset.prod_subset hpf_d]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
      rw [ofPrimeSign_prime _ hprime, ite_eq_left hpq]
      have hfac_d : d.factorization p = m.factorization p := by
        have hfac_m : (d * (m / d)).factorization p = m.factorization p := by rw [← hm_eq]
        rw [Nat.factorization_mul hd_pos.ne'
          (Nat.div_pos (Nat.le_of_dvd hm hd_dvd) hd_pos).ne', Finsupp.add_apply] at hfac_m
        have h0 : (m / d).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hp_div ↦
            Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hp_div, hpq⟩ hcop
        omega
      rw [hfac_d]
    · intro p _ hnot
      have h0 : d.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
      rw [h0, pow_zero]
  have hfac_eq : ∀ p ∈ S_q, n'.factorization p = n.factorization p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
    have hp_pow_dvd : p ^ (n.factorization p + 1) ∣ n' - n ∨
        p ^ (n.factorization p + 1) ∣ n - n' := by
      rcases le_total n n' with hle | hle
      · left; exact (hQ₀_succ p hprime hpq).trans ((Nat.modEq_iff_dvd' hle).mp hmod.symm)
      · right; exact (hQ₀_succ p hprime hpq).trans ((Nat.modEq_iff_dvd' hle).mp hmod)
    have hdiv_iff : ∀ e : ℕ, e ≤ n.factorization p + 1 → (p ^ e ∣ n' ↔ p ^ e ∣ n) := by
      intro e he
      have he_dvd : p ^ e ∣ p ^ (n.factorization p + 1) := Nat.pow_dvd_pow p he
      rcases hp_pow_dvd with hdiff | hdiff
      · have hd1 : p ^ e ∣ n' - n := he_dvd.trans hdiff
        rcases le_total n n' with hle | hle
        · exact ⟨fun h ↦ by have := Nat.dvd_sub h hd1; rwa [Nat.sub_sub_self hle] at this,
            fun h ↦ by have := Nat.dvd_add h hd1; rwa [Nat.add_sub_of_le hle] at this⟩
        · have hmod_dvd : Q₀ ∣ n - n' := (Nat.modEq_iff_dvd' hle).mp hmod
          have hd2 : p ^ e ∣ n - n' := he_dvd.trans ((hQ₀_succ p hprime hpq).trans hmod_dvd)
          exact ⟨fun h ↦ by have := Nat.dvd_add h hd2; rwa [Nat.add_sub_of_le hle] at this,
            fun h ↦ by have := Nat.dvd_sub h hd2; rwa [Nat.sub_sub_self hle] at this⟩
      · have hd1 : p ^ e ∣ n - n' := he_dvd.trans hdiff
        rcases le_total n' n with hle | hle
        · exact ⟨fun h ↦ by have := Nat.dvd_add h hd1; rwa [Nat.add_sub_of_le hle] at this,
            fun h ↦ by have := Nat.dvd_sub h hd1; rwa [Nat.sub_sub_self hle] at this⟩
        · have hmod_dvd : Q₀ ∣ n' - n := (Nat.modEq_iff_dvd' hle).mp hmod.symm
          have hd2 : p ^ e ∣ n' - n := he_dvd.trans ((hQ₀_succ p hprime hpq).trans hmod_dvd)
          exact ⟨fun h ↦ by have := Nat.dvd_sub h hd2; rwa [Nat.sub_sub_self hle] at this,
            fun h ↦ by have := Nat.dvd_add h hd2; rwa [Nat.add_sub_of_le hle] at this⟩
    have hle_fac : p ^ n.factorization p ∣ n' :=
      (hdiv_iff (n.factorization p) (Nat.le_succ _)).mpr (Nat.ordProj_dvd n p)
    have hnot_succ : ¬ p ^ (n.factorization p + 1) ∣ n' := fun h ↦
      Nat.pow_succ_factorization_not_dvd hn0 hprime ((hdiv_iff _ le_rfl).mp h)
    have hlt_succ : n'.factorization p < n.factorization p + 1 := by
      by_contra hge; push Not at hge
      exact hnot_succ ((hprime.pow_dvd_iff_le_factorization hn'0).mpr hge)
    exact le_antisymm (Nat.lt_succ_iff.mp hlt_succ)
      ((hprime.pow_dvd_iff_le_factorization hn'0).mp hle_fac)
  rw [hsplit n' hn', hsplit n hn]
  have hprod_eq : ∏ p ∈ S_q, p ^ n'.factorization p = ∏ p ∈ S_q, p ^ n.factorization p :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hfac_eq p hp]
  have heta_eq : ∏ p ∈ S_q, η p ^ n'.factorization p = ∏ p ∈ S_q, η p ^ n.factorization p :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hfac_eq p hp]
  rw [heta_eq, hprod_eq]
  congr 1
  set d := ∏ p ∈ S_q, p ^ n.factorization p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd_dvd : d ∣ n := prod_primeFactors_subset_dvd hn0
  have hd_dvd' : d ∣ n' := by
    rw [← hprod_eq]
    exact prod_primeFactors_subset_dvd hn'0
  have hqd_dvd_Q₀ : q * d ∣ Q₀ := by
    rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (NeZero.ne q) hd_pos.ne') hQ₀_ne]
    intro p
    rw [Nat.factorization_mul (NeZero.ne q) hd_pos.ne', Finsupp.add_apply]
    by_cases hpq : p ∣ q
    · by_cases hprime : p.Prime
      · have hfac_d : d.factorization p = n.factorization p := by
          have hm_eq : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
          have hfac_m : (d * (n / d)).factorization p = n.factorization p := by rw [← hm_eq]
          rw [Nat.factorization_mul hd_pos.ne'
            (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) hd_pos).ne', Finsupp.add_apply] at hfac_m
          have hp_mem : p ∈ S_q := Nat.mem_primeFactors.mpr ⟨hprime, hpq, NeZero.ne q⟩
          have h0 : (n / d).factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hp_div ↦ by
              have hpow_dvd : p ^ (n.factorization p + 1) ∣ n := by
                rw [pow_succ]
                have h1 : p ^ n.factorization p ∣ d :=
                  Finset.dvd_prod_of_mem (fun r : ℕ ↦ r ^ n.factorization r) hp_mem
                have h2 : p ^ n.factorization p * p ∣ d * (n / d) := mul_dvd_mul h1 hp_div
                rwa [← hm_eq] at h2
              exact Nat.pow_succ_factorization_not_dvd hn0 hprime hpow_dvd
          omega
        rw [hfac_d, add_comm]
        exact (hprime.pow_dvd_iff_le_factorization hQ₀_ne).mp (hQ₀ p hprime hpq)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
    · have hq0 : q.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpq
      have hd0 : d.factorization p = 0 := by
        by_cases hprime : p.Prime
        · refine Nat.factorization_eq_zero_of_not_dvd fun hpd ↦ ?_
          obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod hprime hpd
          have hpr : p = r := Nat.prime_eq_prime_of_dvd_pow hprime
            (Nat.prime_of_mem_primeFactors hr) hr_dvd
          exact hpq (hpr ▸ (Nat.mem_primeFactors.mp hr).2.1)
        · exact Nat.factorization_eq_zero_of_not_prime _ hprime
      simp [hq0, hd0]
  have hdiv_mod : n' / d ≡ n / d [MOD q] := by
    rcases le_total n n' with hle | hle
    · have hsub_dvd : q * d ∣ n' - n := hqd_dvd_Q₀.trans ((Nat.modEq_iff_dvd' hle).mp hmod.symm)
      rcases hsub_dvd with ⟨c, hc⟩
      have hn'_eq : n' = n + (q * c) * d := by
        have : n' - n = (q * c) * d := by rw [hc]; ring
        omega
      rw [hn'_eq, Nat.add_mul_div_right _ _ hd_pos, Nat.ModEq, Nat.add_mul_mod_self_left]
    · have hsub_dvd : q * d ∣ n - n' := hqd_dvd_Q₀.trans ((Nat.modEq_iff_dvd' hle).mp hmod)
      rcases hsub_dvd with ⟨c, hc⟩
      have hn_eq : n = n' + (q * c) * d := by
        have : n - n' = (q * c) * d := by rw [hc]; ring
        omega
      rw [hn_eq, Nat.add_mul_div_right _ _ hd_pos, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hcast : ((n' / d : ℕ) : ZMod q) = ((n / d : ℕ) : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hdiv_mod
  rw [hcast]

end PrimeFlipsAndModifiedCharacters

/-! ### Section 4: Minimal modified primes $\delta_q(k)$, $\delta(k)$, and Elliott's conjecture -/

section MinModifiedPrimesAndElliott

/-- Predicate stating that a finite set `S : Finset ℕ` is a valid set of modified primes for
modulus `q` and run length `k`: every `p ∈ S` is prime, `k < p`, and `¬ p ∣ q`. -/
def IsValidModifiedPrimeSet (q k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ k < p ∧ ¬ p ∣ q

/-- Definitional unfolding of `IsValidModifiedPrimeSet`. -/
theorem isValidModifiedPrimeSet_def (q k : ℕ) (S : Finset ℕ) :
    IsValidModifiedPrimeSet q k S ↔ ∀ p ∈ S, p.Prime ∧ k < p ∧ ¬ p ∣ q :=
  Iff.rfl

/-- Characterization of `IsValidModifiedPrimeSet`. -/
@[simp, grind =]
theorem isValidModifiedPrimeSet_iff {q k : ℕ} {S : Finset ℕ} :
    IsValidModifiedPrimeSet q k S ↔ ∀ p ∈ S, p.Prime ∧ k < p ∧ ¬ p ∣ q :=
  Iff.rfl

/-- The minimal number $\delta_q(\tilde{\chi}_q, k)$ of modified primes $p > k$ with $p \nmid q$
needed so that $\tilde{\chi}_q \lambda_S$ attains a consecutive $+1$ run of length $k$. -/
noncomputable def minModifiedPrimes {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ)
    (k : ℕ) : ℕ :=
  sInf {r : ℕ | ∃ S : Finset ℕ, S.card = r ∧ IsValidModifiedPrimeSet q k S ∧
    HasPlusOneRun ((modifiedCharacter χ η).pmul (primeFlip (S : Set ℕ))) k}

/-- Definitional unfolding of `minModifiedPrimes`. -/
theorem minModifiedPrimes_def {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ) (k : ℕ) :
    minModifiedPrimes χ η k =
      sInf {r : ℕ | ∃ S : Finset ℕ, S.card = r ∧ IsValidModifiedPrimeSet q k S ∧
        HasPlusOneRun ((modifiedCharacter χ η).pmul (primeFlip (S : Set ℕ))) k} :=
  rfl

/-- The maximum interval character sum
$S_q(\tilde{\chi}_q, k) = \sup_{n \in \mathbb{N}_0} \sum_{m=1}^k \mathrm{Re}(\tilde{\chi}_q(n+m))$.
-/
noncomputable def maxIntervalCharacterSum {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ)
    (k : ℕ) : ℝ :=
  sSup (Set.range fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re)

/-- Definitional unfolding of `maxIntervalCharacterSum`. -/
theorem maxIntervalCharacterSum_def {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ) (k : ℕ) :
    maxIntervalCharacterSum χ η k =
      sSup (Set.range fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) :=
  rfl

/-- The maximum $\delta(k) = \max_{q \ge 1, \tilde{\chi}_q} \delta_q(\tilde{\chi}_q, k)$ over all
moduli $q \ge 1$ and all modified real Dirichlet characters $\tilde{\chi}_q$ modulo $q$. -/
noncomputable def maxModifiedPrimes (k : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ),
    χ.IsQuadratic ∧ (∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) ∧
      minModifiedPrimes χ η k = r}

/-- Definitional unfolding of `maxModifiedPrimes`. -/
theorem maxModifiedPrimes_def (k : ℕ) :
    maxModifiedPrimes k =
      sSup {r : ℕ | ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ),
        χ.IsQuadratic ∧ (∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) ∧
          minModifiedPrimes χ η k = r} :=
  rfl

/-- An arithmetic function `f` is *non-pretentious* if it is not pretentious to any twisted
Dirichlet character $\chi(n) n^{it}$ ($q \ge 1$, $\chi \pmod q$, $t \in \mathbb{R}$). -/
def IsNonPretentious (f : ℕ → ℂ) : Prop :=
  ¬ ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
    Pretentious.IsPretentious f (Pretentious.dirichletTwist χ t)

/-- Definitional unfolding of `IsNonPretentious`. -/
theorem isNonPretentious_def (f : ℕ → ℂ) :
    IsNonPretentious f ↔
      ¬ ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
        Pretentious.IsPretentious f (Pretentious.dirichletTwist χ t) :=
  Iff.rfl

/-- Characterization of `IsNonPretentious`. -/
@[simp, grind =]
theorem isNonPretentious_iff {f : ℕ → ℂ} :
    IsNonPretentious f ↔
      ¬ ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (t : ℝ),
        Pretentious.IsPretentious f (Pretentious.dirichletTwist χ t) :=
  Iff.rfl

/-- **Elliott's conjecture** for non-pretentious completely multiplicative $\pm 1$ functions
(Conjecture 1.3): for any $N \ge 1$ and linear forms $a_i n + b_i$ ($a_i, b_i \ge 1$) with
$a_i b_j \ne a_j b_i$ for $i \ne j$, if $f \in \mathcal{M}'$ is non-pretentious, then
$\frac{1}{x} \sum_{1 \le n \le x} \prod_{i=1}^N f(a_i n + b_i) \to 0$ as $x \to \infty$. -/
def ElliottConjecture : Prop :=
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (a b : Fin N → ℕ), (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
      (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
      ∀ (f : ArithmeticFunction ℂ), IsPmOneCompletelyMultiplicative f →
        IsNonPretentious f →
        Tendsto (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ i : Fin N, f (a i * n + b i)) / (x : ℂ))
          atTop (nhds 0)

/-- Definitional unfolding of `ElliottConjecture`. -/
theorem elliottConjecture_def :
    ElliottConjecture ↔
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (a b : Fin N → ℕ), (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
          (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
          ∀ (f : ArithmeticFunction ℂ), IsPmOneCompletelyMultiplicative f →
            IsNonPretentious f →
            Tendsto (fun x : ℝ ↦
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ i : Fin N, f (a i * n + b i)) / (x : ℂ))
              atTop (nhds 0) :=
  Iff.rfl

/-- Characterization of `ElliottConjecture`. -/
@[simp, grind =]
theorem elliottConjecture_iff :
    ElliottConjecture ↔
      ∀ (N : ℕ), 1 ≤ N →
        ∀ (a b : Fin N → ℕ), (∀ i, 1 ≤ a i) → (∀ i, 1 ≤ b i) →
          (∀ i j, i ≠ j → a i * b j ≠ a j * b i) →
          ∀ (f : ArithmeticFunction ℂ), IsPmOneCompletelyMultiplicative f →
            IsNonPretentious f →
            Tendsto (fun x : ℝ ↦
              (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∏ i : Fin N, f (a i * n + b i)) / (x : ℂ))
              atTop (nhds 0) :=
  Iff.rfl

end MinModifiedPrimesAndElliott

end Papers.arxiv_2404_04981
