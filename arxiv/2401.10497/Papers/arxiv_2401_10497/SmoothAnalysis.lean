module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2401_10497.FastModExpTable
public import Papers.arxiv_2401_10497.InversePairs
public import Papers.arxiv_2401_10497.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis for Smooth Moduli, Prime Powers, and Bit-Complexity Speedup

Asymptotic and explicit step-count analysis from Section 4 of Anay Aggarwal and Manu Isaacs,
*An Elementary Method For Fast Modular Exponentiation With Factored Modulus* (`arXiv:2401.10497`),
formalized under standard Lean axioms.

For a factored modulus $m = \prod_{i=0}^{k-1} p_i^{e_i}$ and exponent parameters
$t_i \in [1, e_i]$, the paper models step complexity via the idealized algebraic cost
$\ell + \sum_{i=0}^{k-1} t_i \log p_i$, where $\ell = 1 + \max_i \lfloor e_i / t_i \rfloor$ is the
truncated binomial expansion length (`algStepCost`). On the operational bounded-register machine
`Nat.ArithInstr`:

- In the prime-power case ($k = 1$, $m = p^\ell$), `tableFastModExpProg` realizes this cost within a
  constant factor (`tableFastModExpProg_length_le_algStepCost`), yielding operational
  $O(\sqrt{\log m})$ instruction counts (`smooth_prime_pow_tableFastModExpProg_spec`), operational
  $O(\log p)$ instruction counts when $\ell = O(\log p)$ (`prime_pow_tableFastModExpProg_spec`,
  `primePowFactoredModulus_tableFastModExpProg_length_isBigO`,
  `primePow_tableFastModExpProg_length_isBigO_nat`), and operational $c T^{5/6}$ bit complexity
  (`smooth_prime_pow_tableFastModExpProg_bitComplexity_le`).
- For general composite smooth moduli ($k \ge 1$, in particular $k \ge 2$), where Theorem 3.1's
  log-free table recurrence fails and Theorem 3.2's `24`-register `memOptFastModExpProg` incurs a
  $\log \ell$ factor (`memOptFastModExpProg_length_le_real`), rebalancing parameters via
  `smoothMemOptParam` achieves operational $O(\sqrt{\log m \cdot \max(1, \log \log m)})$ elementary
  register instructions (`smooth_modulus_memOptFastModExpProg_spec`,
  `smooth_modulus_memOptFastModExpProg_length_le_sqrt_log_mul_log_log`) and operational
  $O(T^{5/6} \sqrt{\max(1, \log \log m)})$ / $O(T^{5/6} \sqrt{\max(1, \log T)})$ bit complexity
  (`smooth_modulus_memOptFastModExpProg_bitComplexity_le`,
  `smooth_modulus_memOptFastModExpProg_bitComplexity_le_log_time`), while `smoothOptParam` achieves
  $O(\sqrt{\log m} \cdot \max(1, \log \log m))$ instructions
  (`smooth_modulus_memOptFastModExpProg_length_le_with_smoothOptParam`).

## Main declarations

- **Step-count objective, operational bridges, and logarithmic identities**:
  - `Papers.arxiv_2401_10497.algStepCost`, `Papers.arxiv_2401_10497.algStepCost_def`,
    `Papers.arxiv_2401_10497.algStepCost_nonneg`, `Papers.arxiv_2401_10497.one_le_algStepCost`.
  - `Papers.arxiv_2401_10497.tableFastModExpProg_length_le_algStepCost`,
    `Papers.arxiv_2401_10497.memOptFastModExpProg_length_le_real`,
    `Papers.arxiv_2401_10497.logLogFactor`, `Papers.arxiv_2401_10497.logLogFactor_eq_log_log`,
    `Papers.arxiv_2401_10497.log_truncLen_add_one_le_logLogFactor`.
  - `Papers.arxiv_2401_10497.log_subModulus`, `Papers.arxiv_2401_10497.log_modulus`,
    `Papers.arxiv_2401_10497.radical_modulus`, `Papers.arxiv_2401_10497.log_radical_modulus`.
  - `Papers.arxiv_2401_10497.truncLen_le_one_add_maxExpRatio`,
    `Papers.arxiv_2401_10497.maxExpRatio_le_truncLen`,
    `Papers.arxiv_2401_10497.algStepCost_le_one_add_maxExpRatio`,
    `Papers.arxiv_2401_10497.truncLen_one_eq_succ_maxPrimeFacExp`,
    `Papers.arxiv_2401_10497.algStepCost_one`.
- **Smooth modulus operational complexity and non-vacuity witness**:
  - `Papers.arxiv_2401_10497.smoothOptParam`, `Papers.arxiv_2401_10497.smoothMemOptParam`,
    `Papers.arxiv_2401_10497.smooth_prime_pow_tableFastModExpProg_spec`,
    `Papers.arxiv_2401_10497.smooth_modulus_memOptFastModExpProg_spec`,
    `Papers.arxiv_2401_10497.smooth_modulus_memOptFastModExpProg_length_le_sqrt_log_mul_log_log`,
    `Papers.arxiv_2401_10497.smooth_modulus_memOptFastModExpProg_length_le_with_smoothOptParam`,
    `Papers.arxiv_2401_10497.smooth_modulus_algStepCost_le_sqrt_log`,
    `Papers.arxiv_2401_10497.exists_smooth_factoredModulus`.
- **Prime-power operational $O(\log p)$ complexity**:
  - `Papers.arxiv_2401_10497.primePowFactoredModulus`,
    `Papers.arxiv_2401_10497.prime_pow_tableFastModExpProg_spec`,
    `Papers.arxiv_2401_10497.primePowFactoredModulus_tableFastModExpProg_eval`,
    `Papers.arxiv_2401_10497.primePowFactoredModulus_tableFastModExpProg_length_isBigO`,
    `Papers.arxiv_2401_10497.primePow_tableFastModExpProg_length_isBigO_nat`,
    `Papers.arxiv_2401_10497.prime_pow_algStepCost_le_log`,
    `Papers.arxiv_2401_10497.primePowFactoredModulus_algStepCost_isBigO`,
    `Papers.arxiv_2401_10497.primePow_algStepCost_isBigO_nat`.
- **Operational bit-complexity speedup**:
  - `Papers.arxiv_2401_10497.bitComplexity_le_rpow_five_sixths`,
    `Papers.arxiv_2401_10497.smooth_prime_pow_tableFastModExpProg_bitComplexity_le`,
    `Papers.arxiv_2401_10497.smooth_modulus_memOptFastModExpProg_bitComplexity_le`,
    `Papers.arxiv_2401_10497.smooth_modulus_memOptFastModExpProg_bitComplexity_le_log_time`,
    `Papers.arxiv_2401_10497.smooth_modulus_bitComplexity_le_rpow_five_sixths`.

## Source correspondence

- Section 3, Theorems 3.1–3.2 (`main.tex` lines 297–366): `algStepCost`,
  `tableFastModExpProg_length_le_algStepCost`, and `memOptFastModExpProg_length_le_real`.
- Section 4, Corollary 4.5 (`main.tex` lines 529–542): `smoothOptParam`,
  `smoothMemOptParam`, `smooth_prime_pow_tableFastModExpProg_spec`,
  `smooth_modulus_memOptFastModExpProg_spec`,
  `smooth_modulus_memOptFastModExpProg_length_le_sqrt_log_mul_log_log`,
  `smooth_modulus_memOptFastModExpProg_length_le_with_smoothOptParam`,
  `smooth_modulus_algStepCost_le_sqrt_log`, and `exists_smooth_factoredModulus`.
- Section 4, Corollary 4.6 (`main.tex` lines 547–552, `coror`): `primePowFactoredModulus`,
  `prime_pow_tableFastModExpProg_spec`,
  `primePowFactoredModulus_tableFastModExpProg_eval`,
  `primePowFactoredModulus_tableFastModExpProg_length_isBigO`, and
  `primePow_tableFastModExpProg_length_isBigO_nat`.
- Section 4, Corollary 4.7 (`main.tex` lines 554–566): `bitComplexity_le_rpow_five_sixths`,
  `smooth_prime_pow_tableFastModExpProg_bitComplexity_le`,
  `smooth_modulus_memOptFastModExpProg_bitComplexity_le`, and
  `smooth_modulus_memOptFastModExpProg_bitComplexity_le_log_time`.

## Formalization Notes

Corollaries 4.5 and 4.7 inherit Theorem 3.1's unproved log-free step bound for composite moduli
($k \ge 2$): while prime powers ($k = 1$, including Corollary 4.6) achieve the exact operational
$O(\sqrt{\log m})$, $O(\log p)$, and $c T^{5/6}$ bounds via `tableFastModExpProg`, general
composite smooth moduli ($k \ge 2$) use Theorem 3.2's `memOptFastModExpProg` and incur a
$\sqrt{\log \log m}$ (or $\sqrt{\log T}$) factor under optimal parameter rebalancing; see
`README.md#formalization-notes` (Item 6).
-/

@[expose] public section

open scoped BigOperators
open Asymptotics Filter Finset UniqueFactorizationMonoid

namespace Papers.arxiv_2401_10497

/-! ## 1. Step-Count Cost Objective and Logarithmic Factorization Identities -/

/-- Idealized algebraic step-cost proxy $\ell + \sum_{i=0}^{k-1} t_i \log p_i$ from Theorem 3.1,
where $\ell = 1 + \max_i \lfloor e_i / t_i \rfloor$ is the truncated binomial expansion length
(realized operationally within a constant factor for prime powers $k = 1$ via
`tableFastModExpProg_length_le_algStepCost`). -/
noncomputable def algStepCost {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) : ℝ :=
  (F.truncLen t : ℝ) + ∑ i, (t i : ℝ) * Real.log (F.primes i : ℝ)

/-- Definitional unfolding of `algStepCost`. -/
theorem algStepCost_def {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    algStepCost F t = (F.truncLen t : ℝ) + ∑ i, (t i : ℝ) * Real.log (F.primes i : ℝ) :=
  rfl

private lemma log_prime_nonneg {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    0 ≤ Real.log (F.primes i : ℝ) := by
  apply Real.log_nonneg
  have hp : 2 ≤ F.primes i := (F.prime_primes i).two_le
  exact_mod_cast (by omega : 1 ≤ F.primes i)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- The step-count cost `algStepCost F t` is at least `1`. -/
theorem one_le_algStepCost {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    1 ≤ algStepCost F t := by
  rw [algStepCost_def]
  have hlen : (1 : ℝ) ≤ F.truncLen t := by exact_mod_cast F.truncLen_pos t
  have hsum : 0 ≤ ∑ i, (t i : ℝ) * Real.log (F.primes i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_prime_nonneg F i)
  linarith

/-- The step-count cost `algStepCost F t` is nonnegative. -/
theorem algStepCost_nonneg {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    0 ≤ algStepCost F t :=
  zero_le_one.trans (one_le_algStepCost F t)

/-- Logarithm of the submodulus $T = \prod_{i=0}^{k-1} p_i^{t_i}$ as a linear combination of
$\log p_i$. -/
theorem log_subModulus {k : ℕ} (F : Nat.FactoredModulus k) (t : Fin k → ℕ) :
    Real.log (F.subModulus t : ℝ) = ∑ i, (t i : ℝ) * Real.log (F.primes i : ℝ) := by
  rw [Nat.FactoredModulus.subModulus_def, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro i _
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (F.prime_primes i).ne_zero)

/-- Logarithm of the modulus $m = \prod_{i=0}^{k-1} p_i^{e_i}$ as
$\sum_{i=0}^{k-1} e_i \log p_i$. -/
theorem log_modulus {k : ℕ} (F : Nat.FactoredModulus k) :
    Real.log (F.modulus : ℝ) = ∑ i, (F.exps i : ℝ) * Real.log (F.primes i : ℝ) := by
  simpa using log_subModulus F F.exps

/-- The radical of `F.modulus` is the product of all `F.primes i`. -/
theorem radical_modulus {k : ℕ} (F : Nat.FactoredModulus k) :
    radical F.modulus = ∏ i, F.primes i := by
  rw [Nat.radical_eq_prod_primeFactors, F.primeFactors_modulus,
    Finset.prod_image fun i _ j _ h ↦ F.injective_primes h]

/-- Logarithm of $\mathrm{rad}(m)$ as $\sum_{i=0}^{k-1} \log p_i$. -/
theorem log_radical_modulus {k : ℕ} (F : Nat.FactoredModulus k) :
    Real.log ((radical F.modulus : ℕ) : ℝ) = ∑ i, Real.log (F.primes i : ℝ) := by
  rw [radical_modulus, Nat.cast_prod, Real.log_prod]
  intro i _
  exact Nat.cast_ne_zero.mpr (F.prime_primes i).ne_zero

/-- The binomial truncation length satisfies $\ell \le 1 + H_{\mathcal{T}}(m)$ for any weight
function `x : ℕ → ℝ` agreeing with `t` on `F.primes`. -/
theorem truncLen_le_one_add_maxExpRatio {k : ℕ} (F : Nat.FactoredModulus k)
    (t : Fin k → ℕ) (x : ℕ → ℝ) (hx : ∀ i, x (F.primes i) = (t i : ℝ)) :
    (F.truncLen t : ℝ) ≤ 1 + maxExpRatio x F.modulus := by
  rw [Nat.FactoredModulus.truncLen_def, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ),
    add_comm (1 : ℝ) (maxExpRatio x F.modulus)]
  refine add_le_add ?_ le_rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.FactoredModulus.modulus_def, Nat.maxExpRatio_one]
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ F.exps i / t i)
    rw [hi]
    have hdiv : ((F.exps i / t i : ℕ) : ℝ) ≤ (F.exps i : ℝ) / (t i : ℝ) :=
      Nat.cast_div_le
    have hmem : F.primes i ∈ F.modulus.primeFactors := by
      rw [F.primeFactors_modulus]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hrat : (F.exps i : ℝ) / (t i : ℝ) ≤ maxExpRatio x F.modulus := by
      have h := Nat.le_maxExpRatio_of_mem_primeFactors x hmem
      rwa [F.factorization_modulus i, hx i] at h
    exact hdiv.trans hrat

/-- Conversely, $H_{\mathcal{T}}(m) \le \ell$ for any weight function `x : ℕ → ℝ` agreeing with `t`
on `F.primes`. -/
theorem maxExpRatio_le_truncLen {k : ℕ} (F : Nat.FactoredModulus k)
    (t : Fin k → ℕ) (x : ℕ → ℝ) (hx : ∀ i, x (F.primes i) = (t i : ℝ)) :
    maxExpRatio x F.modulus ≤ (F.truncLen t : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hm : F.modulus = 1 := by simp [Nat.FactoredModulus.modulus_def]
    rw [hm, Nat.maxExpRatio_one]
    exact Nat.cast_nonneg _
  · rw [Nat.maxExpRatio_le_iff (F.one_lt_modulus hk)]
    intro p hp
    rw [F.primeFactors_modulus, Finset.mem_image] at hp
    rcases hp with ⟨i, _, rfl⟩
    rw [F.factorization_modulus i, hx i]
    rcases Nat.eq_zero_or_pos (t i) with ht0 | hti
    · simp [ht0]
    · have hlt : (F.exps i : ℝ) / (t i : ℝ) < ((F.exps i / t i : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hti)]
        have hmod : F.exps i < (F.exps i / t i + 1) * t i := by
          have := Nat.lt_mul_div_succ (F.exps i) hti
          linarith [Nat.mul_comm (t i) (F.exps i / t i + 1)]
        exact_mod_cast hmod
      have hle : ((F.exps i / t i : ℕ) : ℝ) + 1 ≤ (F.truncLen t : ℝ) := by
        rw [Nat.FactoredModulus.truncLen_def, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
        refine add_le_add ?_ le_rfl
        exact_mod_cast Finset.le_sup (f := fun j ↦ F.exps j / t j) (Finset.mem_univ i)
      exact hlt.le.trans hle

/-- Upper bound on `algStepCost F t` in terms of `maxExpRatio` and `F.subModulus t`. -/
theorem algStepCost_le_one_add_maxExpRatio {k : ℕ} (F : Nat.FactoredModulus k)
    (t : Fin k → ℕ) (x : ℕ → ℝ) (hx : ∀ i, x (F.primes i) = (t i : ℝ)) :
    algStepCost F t ≤ 1 + maxExpRatio x F.modulus + Real.log (F.subModulus t : ℝ) := by
  rw [algStepCost_def, log_subModulus]
  exact add_le_add_left (truncLen_le_one_add_maxExpRatio F t x hx) _

/-- When $t_i = 1$ for all $i$, `F.truncLen (fun _ ↦ 1)` equals $1 + H(m)$. -/
theorem truncLen_one_eq_succ_maxPrimeFacExp {k : ℕ} (F : Nat.FactoredModulus k) :
    F.truncLen (fun _ ↦ 1) = 1 + maxPrimeFacExp F.modulus := by
  rw [Nat.FactoredModulus.truncLen_def, Nat.maxPrimeFacExp_def, F.primeFactors_modulus,
    Finset.sup_image]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  simp [F.factorization_modulus i]

/-- Evaluation of `algStepCost` at the unit parameter choice $t_i = 1$. -/
theorem algStepCost_one {k : ℕ} (F : Nat.FactoredModulus k) :
    algStepCost F (fun _ ↦ 1) =
      1 + (maxPrimeFacExp F.modulus : ℝ) + Real.log ((radical F.modulus : ℕ) : ℝ) := by
  rw [algStepCost_def, truncLen_one_eq_succ_maxPrimeFacExp, Nat.cast_add, Nat.cast_one,
    log_radical_modulus]
  simp

/-! ## 2. Smooth Modulus $O(\sqrt{\log m})$ Complexity -/

/-- Balanced exponent parameter $t_i = \max(1, \min(e_i, \lfloor e_i / \sqrt{\log m} \rfloor))$
for smooth factored moduli. -/
noncomputable def smoothOptParam {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) : ℕ :=
  max 1 (min (F.exps i) ⌊(F.exps i : ℝ) / Real.sqrt (Real.log (F.modulus : ℝ))⌋₊)

/-- Definitional unfolding of `smoothOptParam`. -/
theorem smoothOptParam_def {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    smoothOptParam F i =
      max 1 (min (F.exps i) ⌊(F.exps i : ℝ) / Real.sqrt (Real.log (F.modulus : ℝ))⌋₊) :=
  rfl

/-- Every balanced parameter `smoothOptParam F i` is at least `1`. -/
theorem one_le_smoothOptParam {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    1 ≤ smoothOptParam F i :=
  le_max_left 1 _

/-- Every balanced parameter `smoothOptParam F i` is at most `F.exps i`. -/
theorem smoothOptParam_le_exps {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    smoothOptParam F i ≤ F.exps i :=
  max_le (F.one_le_exps i) (min_le_left _ _)

private lemma smooth_k_mul_logP_le_sqrt_log {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ d₁ P : ℝ}
    (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hp_low : ∀ i : Fin k, c₁ * Real.log P ≤ Real.log (F.primes i : ℝ))
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ)) :
    (k : ℝ) * Real.log P ≤ Real.sqrt (Real.log (F.modulus : ℝ)) / Real.sqrt (c₁ * d₁) := by
  have hlogP_pos : 0 < Real.log P :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hP)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hprod_pos : 0 < c₁ * d₁ := mul_pos hc₁ hd₁
  have hsqrt_pos : 0 < Real.sqrt (c₁ * d₁) := Real.sqrt_pos.mpr hprod_pos
  have hterm : ∀ i : Fin k,
      (d₁ * (k : ℝ) * Real.log P) * (c₁ * Real.log P) ≤
        (F.exps i : ℝ) * Real.log (F.primes i : ℝ) := fun i ↦
    mul_le_mul (he_low i) (hp_low i) (mul_nonneg hc₁.le hlogP_pos.le) (Nat.cast_nonneg _)
  have hlogm :
      (Real.sqrt (c₁ * d₁) * ((k : ℝ) * Real.log P)) ^ 2 ≤ Real.log (F.modulus : ℝ) := by
    calc
      (Real.sqrt (c₁ * d₁) * ((k : ℝ) * Real.log P)) ^ 2
          = (c₁ * d₁) * ((k : ℝ) * Real.log P) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hprod_pos.le]
      _ = (k : ℝ) * ((d₁ * (k : ℝ) * Real.log P) * (c₁ * Real.log P)) := by ring
      _ = ∑ _i : Fin k, (d₁ * (k : ℝ) * Real.log P) * (c₁ * Real.log P) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, (F.exps i : ℝ) * Real.log (F.primes i : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = Real.log (F.modulus : ℝ) := (log_modulus F).symm
  have hsqrt_le : Real.sqrt (c₁ * d₁) * ((k : ℝ) * Real.log P) ≤
      Real.sqrt (Real.log (F.modulus : ℝ)) := by
    have hnonneg : 0 ≤ Real.sqrt (c₁ * d₁) * ((k : ℝ) * Real.log P) :=
      mul_nonneg hsqrt_pos.le (mul_nonneg hk_pos.le hlogP_pos.le)
    have h1 := Real.sqrt_le_sqrt hlogm
    rwa [Real.sqrt_sq hnonneg] at h1
  rwa [le_div_iff₀' hsqrt_pos]

/-- Under balanced smooth prime-power hypotheses,
$\log(\mathrm{rad}(m)) = \sum_{i=0}^{k-1} \log p_i$ is bounded by
$\frac{c_2}{\sqrt{c_1 d_1}} \sqrt{\log m}$. -/
theorem smooth_modulus_log_radical_le {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ)) :
    Real.log ((radical F.modulus : ℕ) : ℝ) ≤
      (c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (Real.log (F.modulus : ℝ)) := by
  have hkL := smooth_k_mul_logP_le_sqrt_log hk F hc₁ hd₁ hP
    (fun i ↦ (hp_bound i).1) he_low
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  calc
    Real.log ((radical F.modulus : ℕ) : ℝ)
        = ∑ i : Fin k, Real.log (F.primes i : ℝ) := log_radical_modulus F
    _ ≤ ∑ _i : Fin k, c₂ * Real.log P := Finset.sum_le_sum fun i _ ↦ (hp_bound i).2
    _ = c₂ * ((k : ℝ) * Real.log P) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]
    _ ≤ c₂ * (Real.sqrt (Real.log (F.modulus : ℝ)) / Real.sqrt (c₁ * d₁)) :=
          mul_le_mul_of_nonneg_left hkL hc₂_pos.le
    _ = (c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (Real.log (F.modulus : ℝ)) := by ring

/-- Under balanced smooth prime-power hypotheses, the truncated binomial length with
`smoothOptParam` satisfies
$\ell \le 1 + \max(2, d_2 / \sqrt{c_1 d_1}) \sqrt{\log m}$. -/
theorem smooth_modulus_truncLen_le {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ d₁ d₂ P : ℝ}
    (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hP : 2 ≤ P)
    (hp_low : ∀ i : Fin k, c₁ * Real.log P ≤ Real.log (F.primes i : ℝ))
    (he_bound : ∀ i : Fin k,
      d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
        (F.exps i : ℝ) ≤ d₂ * (k : ℝ) * Real.log P) :
    (F.truncLen (smoothOptParam F) : ℝ) ≤
      1 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (Real.log (F.modulus : ℝ)) := by
  have hkL := smooth_k_mul_logP_le_sqrt_log hk F hc₁ hd₁ hP hp_low (fun i ↦ (he_bound i).1)
  have hd₂_pos : 0 < d₂ := hd₁.trans_le hd₁₂
  set S : ℝ := Real.sqrt (Real.log (F.modulus : ℝ))
  have hS_pos : 0 < S := by
    apply Real.sqrt_pos.mpr
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (by exact_mod_cast F.one_lt_modulus hk))
  rw [Nat.FactoredModulus.truncLen_def, Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ),
    add_comm (1 : ℝ) (max 2 (d₂ / Real.sqrt (c₁ * d₁)) * S)]
  refine add_le_add ?_ le_rfl
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ F.exps j / smoothOptParam F j)
  rw [hi]
  have hdiv : ((F.exps i / smoothOptParam F i : ℕ) : ℝ) ≤
      (F.exps i : ℝ) / (smoothOptParam F i : ℝ) :=
    Nat.cast_div_le
  refine hdiv.trans ?_
  set q : ℕ := ⌊(F.exps i : ℝ) / S⌋₊
  have hei_bound : (F.exps i : ℝ) ≤ (d₂ / Real.sqrt (c₁ * d₁)) * S := by
    calc
      (F.exps i : ℝ) ≤ d₂ * ((k : ℝ) * Real.log P) := by linarith [(he_bound i).2]
      _ ≤ d₂ * (S / Real.sqrt (c₁ * d₁)) := mul_le_mul_of_nonneg_left hkL hd₂_pos.le
      _ = (d₂ / Real.sqrt (c₁ * d₁)) * S := by ring
  by_cases hq2 : 2 ≤ q ∧ q ≤ F.exps i
  · have ht_eq : smoothOptParam F i = q := by
      rw [smoothOptParam_def, Nat.min_eq_right hq2.2, Nat.max_eq_right (by omega : 1 ≤ q)]
    have hlt : (F.exps i : ℝ) / S < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hq_add : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq2.1
      linarith
    have hratio : (F.exps i : ℝ) / (smoothOptParam F i : ℝ) ≤ 2 * S := by
      rw [ht_eq, div_le_iff₀ hq_pos]
      have hmul : (F.exps i : ℝ) ≤ ((q : ℝ) + 1) * S := (div_le_iff₀ hS_pos).mp hlt.le
      calc
        (F.exps i : ℝ) ≤ ((q : ℝ) + 1) * S := hmul
        _ ≤ (2 * (q : ℝ)) * S := mul_le_mul_of_nonneg_right hq_add hS_pos.le
        _ = 2 * S * (q : ℝ) := by ring
    exact hratio.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_pos.le)
  · have ht_one : (1 : ℝ) ≤ smoothOptParam F i := by exact_mod_cast one_le_smoothOptParam F i
    have hratio : (F.exps i : ℝ) / (smoothOptParam F i : ℝ) ≤ (F.exps i : ℝ) :=
      div_le_self (Nat.cast_nonneg _) ht_one
    exact hratio.trans (hei_bound.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_pos.le))

/-- Under balanced smooth prime-power hypotheses, the submodulus logarithmic term satisfies
$\sum_{i=0}^{k-1} (\mathrm{smoothOptParam}\ F\ i) \log p_i \le
(1 + c_2 / \sqrt{c_1 d_1}) \sqrt{\log m}$. -/
theorem smooth_modulus_sum_param_log_le {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ)) :
    ∑ i : Fin k, (smoothOptParam F i : ℝ) * Real.log (F.primes i : ℝ) ≤
      (1 + c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (Real.log (F.modulus : ℝ)) := by
  set S : ℝ := Real.sqrt (Real.log (F.modulus : ℝ))
  have hlogm_nonneg : 0 ≤ Real.log (F.modulus : ℝ) :=
    Real.log_nonneg (by exact_mod_cast F.modulus_pos)
  have hS_pos : 0 < S := by
    apply Real.sqrt_pos.mpr
    exact (Real.log_pos one_lt_two).trans_le
      (Real.log_le_log zero_lt_two (by exact_mod_cast F.one_lt_modulus hk))
  have ht_le : ∀ i : Fin k, (smoothOptParam F i : ℝ) ≤ 1 + (F.exps i : ℝ) / S := by
    intro i
    have hnat : smoothOptParam F i ≤ 1 + ⌊(F.exps i : ℝ) / S⌋₊ := by
      rw [smoothOptParam_def]
      exact max_le (Nat.le_add_right 1 _) ((min_le_right _ _).trans (Nat.le_add_left _ 1))
    have hcast : (smoothOptParam F i : ℝ) ≤ 1 + (⌊(F.exps i : ℝ) / S⌋₊ : ℝ) := by
      exact_mod_cast hnat
    have hfl : (⌊(F.exps i : ℝ) / S⌋₊ : ℝ) ≤ (F.exps i : ℝ) / S :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
    linarith
  have hrad := smooth_modulus_log_radical_le hk F hc₁ hc₁₂ hd₁ hP hp_bound he_low
  calc
    ∑ i : Fin k, (smoothOptParam F i : ℝ) * Real.log (F.primes i : ℝ)
        ≤ ∑ i : Fin k, (1 + (F.exps i : ℝ) / S) * Real.log (F.primes i : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (ht_le i) (log_prime_nonneg F i)
    _ = ∑ i : Fin k, Real.log (F.primes i : ℝ) +
          (1 / S) * ∑ i : Fin k, (F.exps i : ℝ) * Real.log (F.primes i : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = Real.log ((radical F.modulus : ℕ) : ℝ) + (1 / S) * Real.log (F.modulus : ℝ) := by
          rw [log_radical_modulus, log_modulus]
    _ = Real.log ((radical F.modulus : ℕ) : ℝ) + S := by
          have hsq : Real.log (F.modulus : ℝ) = S ^ 2 := (Real.sq_sqrt hlogm_nonneg).symm
          rw [hsq]
          field_simp [hS_pos.ne']
    _ ≤ (c₂ / Real.sqrt (c₁ * d₁)) * S + S := add_le_add hrad le_rfl
    _ = (1 + c₂ / Real.sqrt (c₁ * d₁)) * S := by ring

/-- Balanced smooth modulus step-count bound: for any factored modulus
$m = \prod_{i=0}^{k-1} p_i^{e_i}$ ($k \ge 1$) whose prime factors satisfy
$c_1 \log P \le \log p_i \le c_2 \log P$ and exponents satisfy
$d_1 k \log P \le e_i \le d_2 k \log P$ for some $P \ge 2$, the balanced parameter choice
`smoothOptParam F` achieves `algStepCost F (smoothOptParam F) ≤ C * Real.sqrt (Real.log m)` with
an explicit positive constant `C` independent of $k, P, m$. -/
theorem smooth_modulus_algStepCost_le_sqrt_log {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ d₂ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_bound : ∀ i : Fin k,
      d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
        (F.exps i : ℝ) ≤ d₂ * (k : ℝ) * Real.log P) :
    algStepCost F (smoothOptParam F) ≤
      (3 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) + c₂ / Real.sqrt (c₁ * d₁)) *
        Real.sqrt (Real.log (F.modulus : ℝ)) := by
  set S : ℝ := Real.sqrt (Real.log (F.modulus : ℝ))
  have hlogm : (1 / 2 : ℝ) < Real.log (F.modulus : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast F.one_lt_modulus hk))
  have hone_le_twoS : 1 ≤ 2 * S := by
    have hquarter : (1 / 2 : ℝ) ≤ S := by
      have h1 : Real.sqrt (1 / 4 : ℝ) ≤ S := Real.sqrt_le_sqrt (by linarith)
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    linarith
  have hlen := smooth_modulus_truncLen_le hk F hc₁ hd₁ hd₁₂ hP
    (fun i ↦ (hp_bound i).1) he_bound
  have hsum := smooth_modulus_sum_param_log_le hk F hc₁ hc₁₂ hd₁ hP
    hp_bound (fun i ↦ (he_bound i).1)
  rw [algStepCost_def]
  linarith

/-- Explicit non-vacuity witness for the smooth modulus hypotheses: for every $k \ge 1$, every
$P \ge 2$, and any $k$ distinct primes $p_0, \dots, p_{k-1} \in [P, 2P]$, setting
$e_i = k (\lfloor \log P \rfloor + 1)$ constructs a genuine `Nat.FactoredModulus k` satisfying
all balanced smooth modulus bounds with constants $c_1 = 1, c_2 = 2, d_1 = 1, d_2 = 3$. -/
theorem exists_smooth_factoredModulus {k : ℕ} (hk : 1 ≤ k) {P : ℝ} (hP : 2 ≤ P)
    (p : Fin k → ℕ) (hp_inj : Function.Injective p) (hp_prime : ∀ i, (p i).Prime)
    (hp_range : ∀ i, P ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 2 * P) :
    ∃ F : Nat.FactoredModulus k,
      (∀ i : Fin k,
        1 * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
          Real.log (F.primes i : ℝ) ≤ 2 * Real.log P) ∧
      (∀ i : Fin k,
        1 * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
          (F.exps i : ℝ) ≤ 3 * (k : ℝ) * Real.log P) := by
  let e₀ : ℕ := k * (⌊Real.log P⌋₊ + 1)
  have he₀ : 1 ≤ e₀ := Nat.mul_pos hk (Nat.succ_pos _)
  refine ⟨{
    primes := p
    exps := fun _ ↦ e₀
    injective_primes := hp_inj
    prime_primes := hp_prime
    one_le_exps := fun _ ↦ he₀
  }, ?_, ?_⟩
  · intro i
    have hP_pos : 0 < P := by linarith
    have hpi_pos : (0 : ℝ) < p i := hP_pos.trans_le (hp_range i).1
    have hlog2_le : Real.log 2 ≤ Real.log P := Real.log_le_log zero_lt_two hP
    refine ⟨?_, ?_⟩
    · rw [one_mul]
      exact Real.log_le_log hP_pos (hp_range i).1
    · calc
        Real.log (p i : ℝ) ≤ Real.log (2 * P) := Real.log_le_log hpi_pos (hp_range i).2
        _ = Real.log 2 + Real.log P := Real.log_mul two_ne_zero hP_pos.ne'
        _ ≤ 2 * Real.log P := by linarith
  · intro _
    have hlog2_le : Real.log 2 ≤ Real.log P := Real.log_le_log zero_lt_two hP
    have hlogP_nonneg : 0 ≤ Real.log P := (Real.log_nonneg one_le_two).trans hlog2_le
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have he₀_cast : (e₀ : ℝ) = (k : ℝ) * ((⌊Real.log P⌋₊ : ℝ) + 1) := by
      simp [e₀]
    refine ⟨?_, ?_⟩
    · rw [one_mul, he₀_cast]
      exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (Real.log P)).le hk_nonneg
    · rw [he₀_cast]
      have hfl : (⌊Real.log P⌋₊ : ℝ) ≤ Real.log P := Nat.floor_le hlogP_nonneg
      have hone_le : 1 ≤ 2 * Real.log P := by linarith [log_two_gt_half]
      have hmid : (⌊Real.log P⌋₊ : ℝ) + 1 ≤ 3 * Real.log P := by linarith
      calc
        (k : ℝ) * ((⌊Real.log P⌋₊ : ℝ) + 1) ≤ (k : ℝ) * (3 * Real.log P) :=
          mul_le_mul_of_nonneg_left hmid hk_nonneg
        _ = 3 * (k : ℝ) * Real.log P := by ring

/-! ## 3. Prime-Power $O(\log p)$ Complexity -/

/-- Canonical single-prime factored modulus $m = p^\ell$ ($\ell \ge 1$). -/
def primePowFactoredModulus (p : Nat.Primes) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Nat.FactoredModulus 1 where
  primes := fun _ ↦ (p : ℕ)
  exps := fun _ ↦ ℓ
  injective_primes := fun _ _ _ ↦ Subsingleton.elim _ _
  prime_primes := fun _ ↦ p.2
  one_le_exps := fun _ ↦ hℓ

@[simp, grind =]
theorem modulus_primePowFactoredModulus (p : Nat.Primes) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (primePowFactoredModulus p ℓ hℓ).modulus = (p : ℕ) ^ ℓ := by
  simp [primePowFactoredModulus, Nat.FactoredModulus.modulus_def]

/-- For a prime-power modulus $m = p^\ell$ with $\ell \le C \log p$, setting $t_0 = 1$ yields
step cost at most $(C + 3) \log p$ for every prime $p \ge 2$. -/
theorem prime_pow_algStepCost_le_log (F : Nat.FactoredModulus 1) {C : ℝ}
    (hexp : (F.exps 0 : ℝ) ≤ C * Real.log (F.primes 0 : ℝ)) :
    algStepCost F (fun _ ↦ 1) ≤ (C + 3) * Real.log (F.primes 0 : ℝ) := by
  have hp2 : 2 ≤ F.primes 0 := (F.prime_primes 0).two_le
  have hlogp : Real.log 2 ≤ Real.log (F.primes 0 : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hp2)
  have hone_le : 1 ≤ 2 * Real.log (F.primes 0 : ℝ) := by linarith [log_two_gt_half]
  rw [algStepCost_def, Nat.FactoredModulus.truncLen_def]
  simp only [Finset.univ_unique, Finset.sup_singleton, Nat.div_one, Finset.sum_singleton,
    Nat.cast_one, one_mul, Nat.cast_add]
  change 1 + (F.exps 0 : ℝ) + Real.log (F.primes 0 : ℝ) ≤ (C + 3) * Real.log (F.primes 0 : ℝ)
  linarith

/-- For an odd prime $p \ge 3$ and $m = p^\ell$ with $\ell \le C \log p$, setting $t_0 = 1$ yields
step cost at most $(C + 2) \log p$. -/
theorem prime_pow_algStepCost_le_log_of_three_le (F : Nat.FactoredModulus 1) {C : ℝ}
    (hp3 : 3 ≤ F.primes 0)
    (hexp : (F.exps 0 : ℝ) ≤ C * Real.log (F.primes 0 : ℝ)) :
    algStepCost F (fun _ ↦ 1) ≤ (C + 2) * Real.log (F.primes 0 : ℝ) := by
  have hone_le : 1 ≤ Real.log (F.primes 0 : ℝ) := by
    have he_lt_three : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog3 : 1 ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) he_lt_three.le
    exact hlog3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
  rw [algStepCost_def, Nat.FactoredModulus.truncLen_def]
  simp only [Finset.univ_unique, Finset.sup_singleton, Nat.div_one, Finset.sum_singleton,
    Nat.cast_one, one_mul, Nat.cast_add]
  change 1 + (F.exps 0 : ℝ) + Real.log (F.primes 0 : ℝ) ≤ (C + 2) * Real.log (F.primes 0 : ℝ)
  linarith

/-- Asymptotic prime-power step bound along `Nat.Primes` as $p \to \infty$: for any family of
positive exponents $\ell(p) = O(\log p)$, modular exponentiation modulo $p^{\ell(p)}$ takes
$O(\log p)$ steps. -/
theorem primePowFactoredModulus_algStepCost_isBigO {ℓ : Nat.Primes → ℕ}
    (hℓ_pos : ∀ p : Nat.Primes, 1 ≤ ℓ p)
    (hℓ_bigO : (fun p : Nat.Primes ↦ (ℓ p : ℝ))
      =O[Filter.comap (Subtype.val : Nat.Primes → ℕ) Filter.atTop]
        (fun p : Nat.Primes ↦ Real.log ((p : ℕ) : ℝ))) :
    (fun p : Nat.Primes ↦
      algStepCost (primePowFactoredModulus p (ℓ p) (hℓ_pos p)) (fun _ ↦ 1))
      =O[Filter.comap (Subtype.val : Nat.Primes → ℕ) Filter.atTop]
        (fun p : Nat.Primes ↦ Real.log ((p : ℕ) : ℝ)) := by
  obtain ⟨C, hC⟩ := hℓ_bigO.bound
  refine IsBigO.of_bound (|C| + 3) ?_
  filter_upwards [hC] with p hp
  have hp2 : 2 ≤ (p : ℕ) := p.2.two_le
  have hlogp_pos : 0 < Real.log ((p : ℕ) : ℝ) :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hp2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogp_pos.le] at hp
  have hexp : ((primePowFactoredModulus p (ℓ p) (hℓ_pos p)).exps 0 : ℝ) ≤
      |C| * Real.log ((primePowFactoredModulus p (ℓ p) (hℓ_pos p)).primes 0 : ℝ) := by
    simp only [primePowFactoredModulus]
    exact hp.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hlogp_pos.le)
  have hcost := prime_pow_algStepCost_le_log (primePowFactoredModulus p (ℓ p) (hℓ_pos p)) hexp
  have hcost_nonneg := algStepCost_nonneg (primePowFactoredModulus p (ℓ p) (hℓ_pos p)) (fun _ ↦ 1)
  rw [Real.norm_of_nonneg hcost_nonneg, Real.norm_of_nonneg hlogp_pos.le]
  simpa [primePowFactoredModulus] using hcost

/-- Asymptotic prime-power step bound indexed over $p \in \mathbb{N}$ as $p \to \infty$. -/
theorem primePow_algStepCost_isBigO_nat {ℓ : ℕ → ℕ}
    (hℓ_pos : ∀ p : ℕ, p.Prime → 1 ≤ ℓ p)
    (hℓ_bigO : (fun p : ℕ ↦ (ℓ p : ℝ)) =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ))) :
    (fun p : ℕ ↦
      if hp : p.Prime then
        algStepCost (primePowFactoredModulus ⟨p, hp⟩ (ℓ p) (hℓ_pos p hp)) (fun _ ↦ 1)
      else 0)
      =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ)) := by
  obtain ⟨C, hC⟩ := hℓ_bigO.bound
  refine IsBigO.of_bound (|C| + 3) ?_
  filter_upwards [hC, Filter.eventually_ge_atTop (2 : ℕ)] with p hp hp2
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hp2))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogp_pos.le] at hp
  by_cases hprime : p.Prime
  · simp only [hprime, ↓reduceDIte]
    have hexp : ((primePowFactoredModulus ⟨p, hprime⟩ (ℓ p) (hℓ_pos p hprime)).exps 0 : ℝ) ≤
        |C| * Real.log
          ((primePowFactoredModulus ⟨p, hprime⟩ (ℓ p) (hℓ_pos p hprime)).primes 0 : ℝ) := by
      simp only [primePowFactoredModulus]
      exact hp.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hlogp_pos.le)
    have hcost := prime_pow_algStepCost_le_log
      (primePowFactoredModulus ⟨p, hprime⟩ (ℓ p) (hℓ_pos p hprime)) hexp
    have hcost_nonneg := algStepCost_nonneg
      (primePowFactoredModulus ⟨p, hprime⟩ (ℓ p) (hℓ_pos p hprime)) (fun _ ↦ 1)
    rw [Real.norm_of_nonneg hcost_nonneg, Real.norm_of_nonneg hlogp_pos.le]
    simpa [primePowFactoredModulus] using hcost
  · simp only [hprime, ↓reduceDIte, norm_zero, Real.norm_of_nonneg hlogp_pos.le]
    exact mul_nonneg (by positivity) hlogp_pos.le

/-! ## 4. Bit-Complexity $c \, T^{5/6}$ Speedup -/

/-- Bit-complexity comparison against repeated squaring: when each modular arithmetic operation
modulo $m \ge 2$ uses $0 \le M_{\mathrm{bit}}(m) \le C_{\mathrm{op}} (\log m)^2$ bit operations,
standard repeated squaring uses $S_{\mathrm{std}}(m) \ge c_{\mathrm{std}} \log m$ modular
operations ($T_2(m) = S_{\mathrm{std}}(m) M_{\mathrm{bit}}(m)$), and factored modular
exponentiation uses $S_{\mathrm{fast}}(m) \le C_{\mathrm{fast}} \sqrt{\log m}$ modular
operations ($T_1(m) = S_{\mathrm{fast}}(m) M_{\mathrm{bit}}(m)$), we have
$T_1(m) \le \frac{C_{\mathrm{fast}} C_{\mathrm{op}}}{(c_{\mathrm{std}} C_{\mathrm{op}})^{5/6}}
T_2(m)^{5/6}$. -/
theorem bitComplexity_le_rpow_five_sixths {M_bit S_std S_fast : ℕ → ℝ}
    {C_op c_std C_fast : ℝ} (hCop : 0 < C_op) (hcstd : 0 < c_std) (hCfast : 0 ≤ C_fast)
    {m : ℕ} (hm : 2 ≤ m)
    (hM_nonneg : 0 ≤ M_bit m)
    (hM_upper : M_bit m ≤ C_op * (Real.log (m : ℝ)) ^ 2)
    (hS_std : c_std * Real.log (m : ℝ) ≤ S_std m)
    (hS_fast : S_fast m ≤ C_fast * Real.sqrt (Real.log (m : ℝ))) :
    S_fast m * M_bit m ≤
      (C_fast * C_op / (c_std * C_op) ^ (5 / 6 : ℝ)) *
        (S_std m * M_bit m) ^ (5 / 6 : ℝ) := by
  set L : ℝ := Real.log (m : ℝ)
  have hL_pos : 0 < L :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hm))
  have hT1_le : S_fast m * M_bit m ≤ C_fast * L ^ (1 / 2 : ℝ) * M_bit m := by
    rw [← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right hS_fast hM_nonneg
  have hT2_ge : c_std * L * M_bit m ≤ S_std m * M_bit m :=
    mul_le_mul_of_nonneg_right hS_std hM_nonneg
  have hT2_rpow : (c_std * L * M_bit m) ^ (5 / 6 : ℝ) ≤ (S_std m * M_bit m) ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow (mul_nonneg (mul_nonneg hcstd.le hL_pos.le) hM_nonneg) hT2_ge (by norm_num)
  have hM_rpow_sixth : (M_bit m) ^ (1 / 6 : ℝ) ≤ C_op ^ (1 / 6 : ℝ) * L ^ (1 / 3 : ℝ) := by
    calc
      (M_bit m) ^ (1 / 6 : ℝ) ≤ (C_op * L ^ 2) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hM_nonneg hM_upper (by norm_num)
      _ = C_op ^ (1 / 6 : ℝ) * (L ^ 2) ^ (1 / 6 : ℝ) :=
        Real.mul_rpow hCop.le (sq_nonneg L)
      _ = C_op ^ (1 / 6 : ℝ) * L ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL_pos.le]
        norm_num
  have hM_split : M_bit m = (M_bit m) ^ (1 / 6 : ℝ) * (M_bit m) ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add' hM_nonneg (by norm_num)]
    norm_num
  have hL_split : L ^ (1 / 2 : ℝ) * L ^ (1 / 3 : ℝ) = L ^ (5 / 6 : ℝ) := by
    rw [← Real.rpow_add hL_pos]
    norm_num
  have hbase_rpow : (c_std * L * M_bit m) ^ (5 / 6 : ℝ) =
      c_std ^ (5 / 6 : ℝ) * L ^ (5 / 6 : ℝ) * (M_bit m) ^ (5 / 6 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hcstd.le hL_pos.le) hM_nonneg,
      Real.mul_rpow hcstd.le hL_pos.le]
  have hconst_eq : C_fast * C_op / (c_std * C_op) ^ (5 / 6 : ℝ) * c_std ^ (5 / 6 : ℝ) =
      C_fast * C_op ^ (1 / 6 : ℝ) := by
    have hcstd_ne : c_std ^ (5 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hcstd _).ne'
    have hCop_ne : C_op ^ (5 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hCop _).ne'
    rw [Real.mul_rpow hcstd.le hCop.le]
    conv_lhs =>
      lhs; lhs; rhs
      rw [show C_op = C_op ^ (1 / 6 : ℝ) * C_op ^ (5 / 6 : ℝ) by
        rw [← Real.rpow_add hCop]; norm_num]
    field_simp [hcstd_ne, hCop_ne]
  have hconst_nonneg : 0 ≤ C_fast * C_op / (c_std * C_op) ^ (5 / 6 : ℝ) :=
    div_nonneg (mul_nonneg hCfast hCop.le) (Real.rpow_nonneg (mul_nonneg hcstd.le hCop.le) _)
  calc
    S_fast m * M_bit m ≤ C_fast * L ^ (1 / 2 : ℝ) * M_bit m := hT1_le
    _ = C_fast * (L ^ (1 / 2 : ℝ) * (M_bit m) ^ (1 / 6 : ℝ)) * (M_bit m) ^ (5 / 6 : ℝ) := by
          conv_lhs => rw [hM_split]
          ring
    _ ≤ C_fast * (L ^ (1 / 2 : ℝ) * (C_op ^ (1 / 6 : ℝ) * L ^ (1 / 3 : ℝ))) *
          (M_bit m) ^ (5 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hM_rpow_sixth (Real.rpow_nonneg hL_pos.le _)) hCfast)
            (Real.rpow_nonneg hM_nonneg _)
    _ = C_fast * C_op ^ (1 / 6 : ℝ) * L ^ (5 / 6 : ℝ) * (M_bit m) ^ (5 / 6 : ℝ) := by
          rw [← hL_split]
          ring
    _ = (C_fast * C_op / (c_std * C_op) ^ (5 / 6 : ℝ)) * (c_std * L * M_bit m) ^ (5 / 6 : ℝ) := by
          rw [hbase_rpow, ← hconst_eq]
          ring
    _ ≤ (C_fast * C_op / (c_std * C_op) ^ (5 / 6 : ℝ)) * (S_std m * M_bit m) ^ (5 / 6 : ℝ) :=
          mul_le_mul_of_nonneg_left hT2_rpow hconst_nonneg

/-- Concrete specialization of the $c T^{5/6}$ bit-complexity speedup to a balanced smooth
factored modulus `F : Nat.FactoredModulus k` ($k \ge 1$) with balanced parameter choice
`smoothOptParam F`. -/
theorem smooth_modulus_bitComplexity_le_rpow_five_sixths {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ d₂ P C_op c_std M_bit S_std : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hP : 2 ≤ P)
    (hCop : 0 < C_op) (hcstd : 0 < c_std)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_bound : ∀ i : Fin k,
      d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
        (F.exps i : ℝ) ≤ d₂ * (k : ℝ) * Real.log P)
    (hM_nonneg : 0 ≤ M_bit)
    (hM_upper : M_bit ≤ C_op * (Real.log (F.modulus : ℝ)) ^ 2)
    (hS_std : c_std * Real.log (F.modulus : ℝ) ≤ S_std) :
    algStepCost F (smoothOptParam F) * M_bit ≤
      ((3 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) + c₂ / Real.sqrt (c₁ * d₁)) * C_op /
        (c_std * C_op) ^ (5 / 6 : ℝ)) *
        (S_std * M_bit) ^ (5 / 6 : ℝ) := by
  have hfast := smooth_modulus_algStepCost_le_sqrt_log hk F hc₁ hc₁₂ hd₁ hd₁₂ hP hp_bound he_bound
  have hCfast_nonneg : 0 ≤ 3 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) + c₂ / Real.sqrt (c₁ * d₁) := by
    have : 0 ≤ c₂ / Real.sqrt (c₁ * d₁) :=
      div_nonneg (hc₁.trans_le hc₁₂).le (Real.sqrt_nonneg _)
    have : 0 ≤ max 2 (d₂ / Real.sqrt (c₁ * d₁)) := le_max_of_le_left (by norm_num)
    linarith
  exact bitComplexity_le_rpow_five_sixths
    (M_bit := fun _ ↦ M_bit) (S_std := fun _ ↦ S_std)
    (S_fast := fun _ ↦ algStepCost F (smoothOptParam F))
    hCop hcstd hCfast_nonneg (F.one_lt_modulus hk)
    hM_nonneg hM_upper hS_std hfast

/-! ## 5. Operational `ArithMachine` Step and Bit-Complexity Bounds -/

private lemma nat_log2_cast_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log2 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℕ) ^ Nat.log2 n ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_real : ((2 : ℝ) ^ Nat.log2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow_real
  rw [Real.log_pow] at hlog
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hhalf : (1 / 2 : ℝ) * (Nat.log2 n : ℝ) ≤ Real.log 2 * (Nat.log2 n : ℝ) :=
    mul_le_mul_of_nonneg_right log_two_gt_half.le (Nat.cast_nonneg _)
  linarith

private lemma nat_log2_add_one_le_four_mul_log_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    ((Nat.log2 p : ℕ) : ℝ) + 1 ≤ 4 * Real.log (p : ℝ) := by
  have h1 : ((Nat.log2 p : ℕ) : ℝ) ≤ 2 * Real.log (p : ℝ) :=
    nat_log2_cast_le_two_mul_log (by omega)
  have hlog2_le : Real.log 2 ≤ Real.log (p : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hp)
  linarith [log_two_gt_half]

/-- Operational instruction-count bridge for prime powers ($k = 1$): for any single-prime factored
modulus `F : Nat.FactoredModulus 1`, parameters `1 ≤ t 0`, and inputs `a, n : ℕ`, the instruction
length of `tableFastModExpProg F t a n` is at most `232 * algStepCost F t`. -/
theorem tableFastModExpProg_length_le_algStepCost (F : Nat.FactoredModulus 1)
    {t : Fin 1 → ℕ} (ht : ∀ i, 1 ≤ t i) (a n : ℕ) :
    ((tableFastModExpProg F t a n).length : ℝ) ≤ 232 * algStepCost F t := by
  have hlen := tableFastModExpProg_length_le_prime_pow F ht a n
  have hcast : ((tableFastModExpProg F t a n).length : ℝ) ≤
      53 * (F.truncLen t : ℝ) +
        58 * ((t 0 : ℝ) * (((Nat.log2 (F.primes 0) : ℕ) : ℝ) + 1)) + 105 := by
    have h0 : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rw [h0] at hlen
    exact_mod_cast hlen
  have hell_ge_one : (1 : ℝ) ≤ F.truncLen t := by exact_mod_cast F.truncLen_pos t
  have hp_bound := nat_log2_add_one_le_four_mul_log_of_two_le (F.prime_primes 0).two_le
  have hmul : (t 0 : ℝ) * (((Nat.log2 (F.primes 0) : ℕ) : ℝ) + 1) ≤
      (t 0 : ℝ) * (4 * Real.log (F.primes 0 : ℝ)) :=
    mul_le_mul_of_nonneg_left hp_bound (Nat.cast_nonneg _)
  rw [algStepCost_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  linarith

/-- Operational instruction-count bridge for general composite moduli: for any
`F : Nat.FactoredModulus k`, parameters `∀ i, 1 ≤ t i`, and inputs `a, n : ℕ`, the `24`-register
program `memOptFastModExpProg F t a n` executes in at most
`358 * ℓ * (log ℓ + 1) + 310 * ∑ i, t_i * log p_i` instructions, where `ℓ = F.truncLen t`. -/
theorem memOptFastModExpProg_length_le_real {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) (a n : ℕ) :
    ((memOptFastModExpProg F t a n).length : ℝ) ≤
      358 * (F.truncLen t : ℝ) * (Real.log (F.truncLen t : ℝ) + 1) +
        310 * ∑ i : Fin k, (t i : ℝ) * Real.log (F.primes i : ℝ) := by
  have hlen := memOptFastModExpProg_length_le F ht a n
  have hcast : ((memOptFastModExpProg F t a n).length : ℝ) ≤
      98 * (F.truncLen t : ℝ) * (((Nat.log2 (F.truncLen t) : ℕ) : ℝ) + 1) +
        58 * (∑ i : Fin k, (t i : ℝ) * (((Nat.log2 (F.primes i) : ℕ) : ℝ) + 1)) +
        39 * (k : ℝ) + 81 := by
    exact_mod_cast hlen
  have hell_pos : 1 ≤ F.truncLen t := F.truncLen_pos t
  have hell_one : (1 : ℝ) ≤ F.truncLen t := by exact_mod_cast hell_pos
  have hlog2_ell : ((Nat.log2 (F.truncLen t) : ℕ) : ℝ) ≤ 2 * Real.log (F.truncLen t : ℝ) :=
    nat_log2_cast_le_two_mul_log hell_pos
  have hlog_ell_nonneg : 0 ≤ Real.log (F.truncLen t : ℝ) := Real.log_nonneg hell_one
  have hell_term :
      98 * (F.truncLen t : ℝ) * (((Nat.log2 (F.truncLen t) : ℕ) : ℝ) + 1) + 81 ≤
        358 * (F.truncLen t : ℝ) * (Real.log (F.truncLen t : ℝ) + 1) := by
    nlinarith
  have hsum_log2 :
      ∑ i : Fin k, (t i : ℝ) * (((Nat.log2 (F.primes i) : ℕ) : ℝ) + 1) ≤
        4 * ∑ i : Fin k, (t i : ℝ) * Real.log (F.primes i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp := nat_log2_add_one_le_four_mul_log_of_two_le (F.prime_primes i).two_le
    have hti : 0 ≤ (t i : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hk_le : (k : ℝ) ≤ 2 * ∑ i : Fin k, (t i : ℝ) * Real.log (F.primes i : ℝ) := by
    calc
      (k : ℝ) = ∑ _i : Fin k, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin k, 2 * ((t i : ℝ) * Real.log (F.primes i : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hti : (1 : ℝ) ≤ t i := by exact_mod_cast ht i
            have hlogp : (1 / 2 : ℝ) ≤ Real.log (F.primes i : ℝ) :=
              log_two_gt_half.le.trans
                (Real.log_le_log zero_lt_two (by exact_mod_cast (F.prime_primes i).two_le))
            nlinarith
      _ = 2 * ∑ i : Fin k, (t i : ℝ) * Real.log (F.primes i : ℝ) := (Finset.mul_sum _ _ _).symm
  linarith

/-- Positive iterated-logarithm factor $\max(1, \log \log m)$ governing the extended-Euclidean
binomial step factor on composite moduli. -/
noncomputable def logLogFactor (m : ℕ) : ℝ :=
  max 1 (Real.log (Real.log (m : ℝ)))

/-- `logLogFactor m` is always at least `1`. -/
theorem one_le_logLogFactor (m : ℕ) : 1 ≤ logLogFactor m :=
  le_max_left 1 _

/-- For every modulus $m \ge 16$ (so $\log m \ge 4 \log 2 > e$), `logLogFactor m` equals
`Real.log (Real.log m)`. -/
theorem logLogFactor_eq_log_log {m : ℕ} (hm : 16 ≤ m) :
    logLogFactor m = Real.log (Real.log (m : ℝ)) := by
  have h16 : Real.exp 1 < Real.log (m : ℝ) := by
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hle : Real.log (16 : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have h1 : 1 ≤ Real.log (Real.log (m : ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h16.le
  exact max_eq_right h1

/-- For any factored modulus `F : Nat.FactoredModulus k` ($k \ge 1$) and parameters `∀ i, 1 ≤ t i`,
the binomial truncation length satisfies `log (F.truncLen t) + 1 ≤ 4 * logLogFactor F.modulus`. -/
theorem log_truncLen_add_one_le_logLogFactor {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) :
    Real.log (F.truncLen t : ℝ) + 1 ≤ 4 * logLogFactor F.modulus := by
  have _ := ht
  have hm2 : 2 ≤ F.modulus := F.one_lt_modulus hk
  have hlogm : (1 / 2 : ℝ) < Real.log (F.modulus : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hm2))
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ F.exps j / t j)
  have htrunc_le : (F.truncLen t : ℝ) ≤ 4 * Real.log (F.modulus : ℝ) := by
    have hsup : ((F.exps i / t i : ℕ) : ℝ) ≤ (F.exps i : ℝ) := by
      exact_mod_cast Nat.div_le_self (F.exps i) (t i)
    have hlogp : (1 / 2 : ℝ) < Real.log (F.primes i : ℝ) :=
      log_two_gt_half.trans_le
        (Real.log_le_log zero_lt_two (by exact_mod_cast (F.prime_primes i).two_le))
    have hexp_le : (F.exps i : ℝ) ≤ 2 * ((F.exps i : ℝ) * Real.log (F.primes i : ℝ)) := by
      have : 0 ≤ (F.exps i : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hterm_le : (F.exps i : ℝ) * Real.log (F.primes i : ℝ) ≤ Real.log (F.modulus : ℝ) := by
      rw [log_modulus]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_prime_nonneg F j))
        (Finset.mem_univ i)
    have hdef : (F.truncLen t : ℝ) = 1 + ((F.exps i / t i : ℕ) : ℝ) := by
      rw [Nat.FactoredModulus.truncLen_def, hi, Nat.cast_add, Nat.cast_one]
    linarith
  have hell_pos : (0 : ℝ) < F.truncLen t := Nat.cast_pos.mpr (F.truncLen_pos t)
  have hlog_le :
      Real.log (F.truncLen t : ℝ) ≤ Real.log 4 + Real.log (Real.log (F.modulus : ℝ)) := by
    calc
      Real.log (F.truncLen t : ℝ) ≤ Real.log (4 * Real.log (F.modulus : ℝ)) :=
        Real.log_le_log hell_pos htrunc_le
      _ = Real.log 4 + Real.log (Real.log (F.modulus : ℝ)) :=
        Real.log_mul (by norm_num) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hL2_ge1 : 1 ≤ logLogFactor F.modulus := one_le_logLogFactor F.modulus
  have hL2_ge : Real.log (Real.log (F.modulus : ℝ)) ≤ logLogFactor F.modulus := le_max_right 1 _
  linarith

/-- Operational specialization of Corollary 4.5 to prime powers ($k = 1$, $m = p_0^{e_0}$):
`tableFastModExpProg F (smoothOptParam F) a n` computes `a ^ n % F.modulus` in register `0` and
executes in $O(\sqrt{\log m})$ elementary register instructions with no $\log \log m$ factor. -/
theorem smooth_prime_pow_tableFastModExpProg_spec (F : Nat.FactoredModulus 1)
    {c₁ c₂ d₁ d₂ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin 1,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_bound : ∀ i : Fin 1,
      d₁ * (1 : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
        (F.exps i : ℝ) ≤ d₂ * (1 : ℝ) * Real.log P)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F (smoothOptParam F) a n)
        (tableFastModExpProg F (smoothOptParam F) a n)
        (Fin.castAdd (2 * F.truncLen (smoothOptParam F)) reg0) = a ^ n % F.modulus ∧
      ((tableFastModExpProg F (smoothOptParam F) a n).length : ℝ) ≤
        232 * (3 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) + c₂ / Real.sqrt (c₁ * d₁)) *
          Real.sqrt (Real.log (F.modulus : ℝ)) := by
  have ht : ∀ i : Fin 1, 1 ≤ smoothOptParam F i ∧ smoothOptParam F i ≤ F.exps i :=
    fun i ↦ ⟨one_le_smoothOptParam F i, smoothOptParam_le_exps F i⟩
  refine ⟨tableFastModExpProg_eval F ht ha n, ?_⟩
  have hbridge := tableFastModExpProg_length_le_algStepCost F (fun i ↦ (ht i).1) a n
  have hcost := smooth_modulus_algStepCost_le_sqrt_log (Nat.le_refl 1) F hc₁ hc₁₂ hd₁ hd₁₂ hP
    hp_bound (by simpa using he_bound)
  linarith

/-- Operational smooth-modulus complexity of `memOptFastModExpProg` at the paper's parameter choice
`smoothOptParam F`: computes `a ^ n % F.modulus` on `24` registers in
$O(\sqrt{\log m} \cdot \max(1, \log \log m))$ instructions across arbitrary composite $k \ge 1$. -/
theorem smooth_modulus_memOptFastModExpProg_length_le_with_smoothOptParam {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ d₂ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_bound : ∀ i : Fin k,
      d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
        (F.exps i : ℝ) ≤ d₂ * (k : ℝ) * Real.log P)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F (smoothOptParam F) a n)
        (memOptFastModExpProg F (smoothOptParam F) a n) reg0 = a ^ n % F.modulus ∧
      ((memOptFastModExpProg F (smoothOptParam F) a n).length : ℝ) ≤
        (1432 * (2 + max 2 (d₂ / Real.sqrt (c₁ * d₁))) + 310 * (1 + c₂ / Real.sqrt (c₁ * d₁))) *
          Real.sqrt (Real.log (F.modulus : ℝ)) * logLogFactor F.modulus := by
  have ht : ∀ i : Fin k, 1 ≤ smoothOptParam F i ∧ smoothOptParam F i ≤ F.exps i :=
    fun i ↦ ⟨one_le_smoothOptParam F i, smoothOptParam_le_exps F i⟩
  refine ⟨memOptFastModExpProg_eval F ht ha n, ?_⟩
  set S : ℝ := Real.sqrt (Real.log (F.modulus : ℝ))
  set L₂ : ℝ := logLogFactor F.modulus
  have hlogm : (1 / 2 : ℝ) < Real.log (F.modulus : ℝ) :=
    log_two_gt_half.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast F.one_lt_modulus hk))
  have hone_le_twoS : 1 ≤ 2 * S := by
    have h1 : Real.sqrt (1 / 4 : ℝ) ≤ S := Real.sqrt_le_sqrt (by linarith)
    have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hL₂_ge1 : 1 ≤ L₂ := one_le_logLogFactor F.modulus
  have htrunc := smooth_modulus_truncLen_le hk F hc₁ hd₁ hd₁₂ hP (fun i ↦ (hp_bound i).1) he_bound
  have htrunc' : (F.truncLen (smoothOptParam F) : ℝ) ≤
      (2 + max 2 (d₂ / Real.sqrt (c₁ * d₁))) * S := by linarith
  have hlog_ell := log_truncLen_add_one_le_logLogFactor hk F (fun i ↦ (ht i).1)
  have hsum := smooth_modulus_sum_param_log_le hk F hc₁ hc₁₂ hd₁ hP hp_bound
    (fun i ↦ (he_bound i).1)
  have hreal := memOptFastModExpProg_length_le_real F (fun i ↦ (ht i).1) a n
  have hell_nonneg : (0 : ℝ) ≤ F.truncLen (smoothOptParam F) := Nat.cast_nonneg _
  have hlog_ell_pos : 0 ≤ Real.log (F.truncLen (smoothOptParam F) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ F.truncLen (smoothOptParam F) :=
      by exact_mod_cast F.truncLen_pos (smoothOptParam F)
    linarith [Real.log_nonneg h1]
  have hprod1 : (F.truncLen (smoothOptParam F) : ℝ) *
      (Real.log (F.truncLen (smoothOptParam F) : ℝ) + 1) ≤
        ((2 + max 2 (d₂ / Real.sqrt (c₁ * d₁))) * S) * (4 * L₂) :=
    mul_le_mul htrunc' hlog_ell hlog_ell_pos
      (mul_nonneg (by positivity) hS_nonneg)
  have hprod2 : (1 + c₂ / Real.sqrt (c₁ * d₁)) * S ≤
      (1 + c₂ / Real.sqrt (c₁ * d₁)) * S * L₂ := by
    have hnonneg : 0 ≤ (1 + c₂ / Real.sqrt (c₁ * d₁)) * S :=
      mul_nonneg (add_nonneg zero_le_one (div_nonneg (hc₁.trans_le hc₁₂).le (Real.sqrt_nonneg _)))
        hS_nonneg
    exact le_mul_of_one_le_right hnonneg hL₂_ge1
  linarith

/-- Rebalanced exponent parameter
$t_i = \max(1, \min(e_i, \lfloor e_i \sqrt{\mathrm{logLogFactor}(m)} / \sqrt{\log m} \rfloor))$
minimizing the operational $O(\ell \log \ell + \sum t_i \log p_i)$ bound of `memOptFastModExpProg`
on composite smooth moduli. -/
noncomputable def smoothMemOptParam {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) : ℕ :=
  max 1 (min (F.exps i)
    ⌊(F.exps i : ℝ) * Real.sqrt (logLogFactor F.modulus) /
      Real.sqrt (Real.log (F.modulus : ℝ))⌋₊)

/-- Definitional unfolding of `smoothMemOptParam`. -/
theorem smoothMemOptParam_def {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    smoothMemOptParam F i =
      max 1 (min (F.exps i)
        ⌊(F.exps i : ℝ) * Real.sqrt (logLogFactor F.modulus) /
          Real.sqrt (Real.log (F.modulus : ℝ))⌋₊) :=
  rfl

/-- Every rebalanced parameter `smoothMemOptParam F i` is at least `1`. -/
theorem one_le_smoothMemOptParam {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    1 ≤ smoothMemOptParam F i :=
  le_max_left 1 _

/-- Every rebalanced parameter `smoothMemOptParam F i` is at most `F.exps i`. -/
theorem smoothMemOptParam_le_exps {k : ℕ} (F : Nat.FactoredModulus k) (i : Fin k) :
    smoothMemOptParam F i ≤ F.exps i :=
  max_le (F.one_le_exps i) (min_le_left _ _)

private lemma truncLen_smoothMemOptParam_le {k : ℕ} (hk : 1 ≤ k) (F : Nat.FactoredModulus k) :
    (F.truncLen (smoothMemOptParam F) : ℝ) ≤
      6 * Real.sqrt (Real.log (F.modulus : ℝ)) / Real.sqrt (logLogFactor F.modulus) := by
  set L : ℝ := Real.log (F.modulus : ℝ)
  set L₂ : ℝ := logLogFactor F.modulus
  have hm2 : 2 ≤ F.modulus := F.one_lt_modulus hk
  have hL_gt_half : (1 / 2 : ℝ) < L :=
    log_two_gt_half.trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hm2))
  have hL_pos : 0 < L := by linarith
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hL₂_ge1 : 1 ≤ L₂ := one_le_logLogFactor F.modulus
  have hsqrtL₂_pos : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr (by linarith)
  set S' : ℝ := Real.sqrt L / Real.sqrt L₂
  have hS'_pos : 0 < S' := div_pos hsqrtL_pos hsqrtL₂_pos
  have hL₂_le : L₂ ≤ 2 * L := by
    refine max_le (by linarith) ?_
    have hsub := Real.log_le_sub_one_of_pos hL_pos
    linarith
  have hsqrtL₂_le : Real.sqrt L₂ ≤ 2 * Real.sqrt L := by
    calc
      Real.sqrt L₂ ≤ Real.sqrt (4 * L) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 4 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
      _ = 2 * Real.sqrt L := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hone_le_twoS' : 1 ≤ 2 * S' := by
    dsimp only [S']
    rw [ ← mul_div_assoc, one_le_div hsqrtL₂_pos]
    exact hsqrtL₂_le
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ F.exps j / smoothMemOptParam F j)
  have hratio_le : ((F.exps i / smoothMemOptParam F i : ℕ) : ℝ) ≤ 1 + 2 * S' := by
    set q : ℕ := ⌊(F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L⌋₊
    have hq_arg : (F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L = (F.exps i : ℝ) / S' := by
      dsimp only [S']
      rw [div_div_eq_mul_div]
    by_cases hq_gt : F.exps i < q
    · have ht_eq : smoothMemOptParam F i = F.exps i := by
        rw [smoothMemOptParam_def, Nat.min_eq_left hq_gt.le, Nat.max_eq_right (F.one_le_exps i)]
      rw [ht_eq, Nat.div_self (F.one_le_exps i), Nat.cast_one]
      linarith
    · push Not at hq_gt
      have hdiv : ((F.exps i / smoothMemOptParam F i : ℕ) : ℝ) ≤
          (F.exps i : ℝ) / (smoothMemOptParam F i : ℝ) := Nat.cast_div_le
      refine hdiv.trans ?_
      by_cases hq2 : 2 ≤ q
      · have ht_eq : smoothMemOptParam F i = q := by
          rw [smoothMemOptParam_def, Nat.min_eq_right hq_gt, Nat.max_eq_right (by omega : 1 ≤ q)]
        have hlt : (F.exps i : ℝ) / S' < (q : ℝ) + 1 := by
          rw [← hq_arg]
          exact Nat.lt_floor_add_one _
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        have hq_add : (q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
          have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
          linarith
        have hmul : (F.exps i : ℝ) ≤ ((q : ℝ) + 1) * S' := (div_le_iff₀ hS'_pos).mp hlt.le
        have hle2S' : (F.exps i : ℝ) / (smoothMemOptParam F i : ℝ) ≤ 2 * S' := by
          rw [ht_eq, div_le_iff₀ hq_pos]
          calc
            (F.exps i : ℝ) ≤ ((q : ℝ) + 1) * S' := hmul
            _ ≤ (2 * (q : ℝ)) * S' := mul_le_mul_of_nonneg_right hq_add hS'_pos.le
            _ = 2 * S' * (q : ℝ) := by ring
        linarith
      · have hq1 : (q : ℝ) + 1 ≤ 2 := by
          have : q ≤ 1 := by omega
          have : (q : ℝ) ≤ 1 := by exact_mod_cast this
          linarith
        have hlt : (F.exps i : ℝ) / S' < (q : ℝ) + 1 := by
          rw [← hq_arg]
          exact Nat.lt_floor_add_one _
        have hei_le : (F.exps i : ℝ) ≤ 2 * S' := by
          have := (div_le_iff₀ hS'_pos).mp hlt.le
          nlinarith
        have ht_one : (1 : ℝ) ≤ smoothMemOptParam F i :=
          by exact_mod_cast one_le_smoothMemOptParam F i
        have hle_ei : (F.exps i : ℝ) / (smoothMemOptParam F i : ℝ) ≤ (F.exps i : ℝ) :=
          div_le_self (Nat.cast_nonneg _) ht_one
        linarith
  have hdef : (F.truncLen (smoothMemOptParam F) : ℝ) =
      1 + ((F.exps i / smoothMemOptParam F i : ℕ) : ℝ) := by
    rw [Nat.FactoredModulus.truncLen_def, hi, Nat.cast_add, Nat.cast_one]
  have h6 : 6 * Real.sqrt L / Real.sqrt L₂ = 6 * S' := by dsimp only [S']; ring
  linarith

/-- Operational smooth-modulus theorem for general composite moduli ($k \ge 1$, Corollary 4.5):
executing the `24`-register program `memOptFastModExpProg F (smoothMemOptParam F) a n` computes
`a ^ n % F.modulus` in register `0` using at most
$(8902 + 310 c_2 / \sqrt{c_1 d_1}) \sqrt{\log m \cdot \max(1, \log \log m)}$ elementary
instructions. -/
theorem smooth_modulus_memOptFastModExpProg_spec {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ))
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F (smoothMemOptParam F) a n)
        (memOptFastModExpProg F (smoothMemOptParam F) a n) reg0 = a ^ n % F.modulus ∧
      ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) ≤
        (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) *
          Real.sqrt (Real.log (F.modulus : ℝ) * logLogFactor F.modulus) := by
  have ht : ∀ i : Fin k, 1 ≤ smoothMemOptParam F i ∧ smoothMemOptParam F i ≤ F.exps i :=
    fun i ↦ ⟨one_le_smoothMemOptParam F i, smoothMemOptParam_le_exps F i⟩
  refine ⟨memOptFastModExpProg_eval F ht ha n, ?_⟩
  set L : ℝ := Real.log (F.modulus : ℝ)
  set L₂ : ℝ := logLogFactor F.modulus
  have hm2 : 2 ≤ F.modulus := F.one_lt_modulus hk
  have hL_pos : 0 < L :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hm2))
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hL₂_ge1 : 1 ≤ L₂ := one_le_logLogFactor F.modulus
  have hsqrtL₂_ge1 : 1 ≤ Real.sqrt L₂ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hL₂_ge1
  have hsqrtL₂_pos : 0 < Real.sqrt L₂ := zero_lt_one.trans_le hsqrtL₂_ge1
  have htrunc := truncLen_smoothMemOptParam_le hk F
  have hlog_ell := log_truncLen_add_one_le_logLogFactor hk F (fun i ↦ (ht i).1)
  have hlog_ell_pos : 0 ≤ Real.log (F.truncLen (smoothMemOptParam F) : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ F.truncLen (smoothMemOptParam F) :=
      by exact_mod_cast F.truncLen_pos (smoothMemOptParam F)
    linarith [Real.log_nonneg h1]
  have hell_prod :
      (F.truncLen (smoothMemOptParam F) : ℝ) *
        (Real.log (F.truncLen (smoothMemOptParam F) : ℝ) + 1) ≤
          24 * Real.sqrt (L * L₂) := by
    calc
      (F.truncLen (smoothMemOptParam F) : ℝ) *
          (Real.log (F.truncLen (smoothMemOptParam F) : ℝ) + 1)
          ≤ (6 * Real.sqrt L / Real.sqrt L₂) * (4 * L₂) :=
            mul_le_mul htrunc hlog_ell hlog_ell_pos (by positivity)
      _ = 24 * Real.sqrt L * (L₂ / Real.sqrt L₂) := by ring
      _ = 24 * Real.sqrt L * Real.sqrt L₂ := by
            have hsq : L₂ = Real.sqrt L₂ ^ 2 := (Real.sq_sqrt (by positivity)).symm
            conv_lhs => rhs; lhs; rw [hsq]
            field_simp [hsqrtL₂_pos.ne']
      _ = 24 * Real.sqrt (L * L₂) := by rw [Real.sqrt_mul hL_pos.le, mul_assoc]
  have ht_le : ∀ i : Fin k,
      (smoothMemOptParam F i : ℝ) ≤ 1 + (F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L := fun i ↦ by
    have hnat : smoothMemOptParam F i ≤
        1 + ⌊(F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L⌋₊ := by
      rw [smoothMemOptParam_def]
      exact max_le (Nat.le_add_right 1 _) ((min_le_right _ _).trans (Nat.le_add_left _ 1))
    have hcast : (smoothMemOptParam F i : ℝ) ≤
        1 + (⌊(F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L⌋₊ : ℝ) := by exact_mod_cast hnat
    have hfl : (⌊(F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L⌋₊ : ℝ) ≤
        (F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L :=
      Nat.floor_le (by positivity)
    linarith
  have hrad := smooth_modulus_log_radical_le hk F hc₁ hc₁₂ hd₁ hP hp_bound he_low
  have hsum :
      ∑ i : Fin k, (smoothMemOptParam F i : ℝ) * Real.log (F.primes i : ℝ) ≤
        (1 + c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (L * L₂) := by
    calc
      ∑ i : Fin k, (smoothMemOptParam F i : ℝ) * Real.log (F.primes i : ℝ)
          ≤ ∑ i : Fin k,
              (1 + (F.exps i : ℝ) * Real.sqrt L₂ / Real.sqrt L) * Real.log (F.primes i : ℝ) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (ht_le i) (log_prime_nonneg F i)
      _ = ∑ i : Fin k, Real.log (F.primes i : ℝ) +
            (Real.sqrt L₂ / Real.sqrt L) *
              ∑ i : Fin k, (F.exps i : ℝ) * Real.log (F.primes i : ℝ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = Real.log ((radical F.modulus : ℕ) : ℝ) + (Real.sqrt L₂ / Real.sqrt L) * L := by
            rw [log_radical_modulus, ← log_modulus]
      _ = Real.log ((radical F.modulus : ℕ) : ℝ) + Real.sqrt L * Real.sqrt L₂ := by
            have hsq : L = Real.sqrt L ^ 2 := (Real.sq_sqrt hL_pos.le).symm
            conv_lhs => rhs; rhs; rw [hsq]
            field_simp [hsqrtL_pos.ne']
      _ ≤ (c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt L * Real.sqrt L₂ +
            Real.sqrt L * Real.sqrt L₂ := by
            refine add_le_add ?_ le_rfl
            calc
              Real.log ((radical F.modulus : ℕ) : ℝ) ≤
                  (c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt L := hrad
              _ ≤ (c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt L * Real.sqrt L₂ :=
                  le_mul_of_one_le_right
                    (mul_nonneg (div_nonneg (hc₁.trans_le hc₁₂).le (Real.sqrt_nonneg _))
                      hsqrtL_pos.le)
                    hsqrtL₂_ge1
      _ = (1 + c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (L * L₂) := by
            rw [Real.sqrt_mul hL_pos.le]
            ring
  have hreal := memOptFastModExpProg_length_le_real F (fun i ↦ (ht i).1) a n
  have hcomb :
      358 * ((F.truncLen (smoothMemOptParam F) : ℝ) *
          (Real.log (F.truncLen (smoothMemOptParam F) : ℝ) + 1)) +
        310 * ∑ i : Fin k, (smoothMemOptParam F i : ℝ) * Real.log (F.primes i : ℝ) ≤
      (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (L * L₂) := by
    calc
      358 * ((F.truncLen (smoothMemOptParam F) : ℝ) *
          (Real.log (F.truncLen (smoothMemOptParam F) : ℝ) + 1)) +
        310 * ∑ i : Fin k, (smoothMemOptParam F i : ℝ) * Real.log (F.primes i : ℝ)
          ≤ 358 * (24 * Real.sqrt (L * L₂)) +
              310 * ((1 + c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (L * L₂)) :=
            add_le_add (mul_le_mul_of_nonneg_left hell_prod (by norm_num))
              (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ = (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (L * L₂) := by ring
  linarith

/-- For every smooth modulus $m \ge 16$, `memOptFastModExpProg F (smoothMemOptParam F) a n`
executes in at most $(8902 + 310 c_2 / \sqrt{c_1 d_1}) \sqrt{\log m \cdot \log \log m}$
elementary `ArithMachine` instructions. -/
theorem smooth_modulus_memOptFastModExpProg_length_le_sqrt_log_mul_log_log {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) (hm16 : 16 ≤ F.modulus) {c₁ c₂ d₁ P : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ))
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) ≤
      (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) *
        Real.sqrt (Real.log (F.modulus : ℝ) * Real.log (Real.log (F.modulus : ℝ))) := by
  have hspec := (smooth_modulus_memOptFastModExpProg_spec hk F hc₁ hc₁₂ hd₁ hP hp_bound he_low
    ha n).2
  rwa [logLogFactor_eq_log_log hm16] at hspec

/-- Operational prime-power complexity (Corollary 4.6): for `F : Nat.FactoredModulus 1` with
`F.exps 0 ≤ C * log (F.primes 0)` and `Nat.Coprime a F.modulus`, `tableFastModExpProg` computes
`a ^ n % F.modulus` in at most `232 * (C + 3) * log (F.primes 0)` elementary instructions. -/
theorem prime_pow_tableFastModExpProg_spec (F : Nat.FactoredModulus 1) {C : ℝ}
    (hexp : (F.exps 0 : ℝ) ≤ C * Real.log (F.primes 0 : ℝ))
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F (fun _ ↦ 1) a n)
        (tableFastModExpProg F (fun _ ↦ 1) a n)
        (Fin.castAdd (2 * F.truncLen (fun _ ↦ 1)) reg0) = a ^ n % F.modulus ∧
      ((tableFastModExpProg F (fun _ ↦ 1) a n).length : ℝ) ≤
        232 * (C + 3) * Real.log (F.primes 0 : ℝ) := by
  have ht : ∀ i : Fin 1, 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ F.exps i :=
    fun i ↦ ⟨le_rfl, F.one_le_exps i⟩
  refine ⟨tableFastModExpProg_eval F ht ha n, ?_⟩
  have hbridge := tableFastModExpProg_length_le_algStepCost F (fun _ ↦ le_rfl) a n
  have hcost := prime_pow_algStepCost_le_log F hexp
  linarith

/-- Operational evaluation correctness for `primePowFactoredModulus`: for any prime `p`, positive
exponent `1 ≤ ℓ`, base `a` coprime to `p`, and exponent `n`, `tableFastModExpProg` evaluates to
`a ^ n % p ^ ℓ` in register `0`. -/
theorem primePowFactoredModulus_tableFastModExpProg_eval (p : Nat.Primes) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {a : ℕ} (ha : Nat.Coprime a (p : ℕ)) (n : ℕ) :
    Nat.evalArithProg (toArithEnv (primePowFactoredModulus p ℓ hℓ) (fun _ ↦ 1) a n)
        (tableFastModExpProg (primePowFactoredModulus p ℓ hℓ) (fun _ ↦ 1) a n)
        (Fin.castAdd (2 * (primePowFactoredModulus p ℓ hℓ).truncLen (fun _ ↦ 1)) reg0) =
      a ^ n % (p : ℕ) ^ ℓ := by
  have hcop : Nat.Coprime a (primePowFactoredModulus p ℓ hℓ).modulus := by
    rw [modulus_primePowFactoredModulus]
    exact ha.pow_right ℓ
  have ht : ∀ i : Fin 1, 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ (primePowFactoredModulus p ℓ hℓ).exps i :=
    fun _ ↦ ⟨le_rfl, hℓ⟩
  simpa [modulus_primePowFactoredModulus] using
    tableFastModExpProg_eval (primePowFactoredModulus p ℓ hℓ) ht hcop n

/-- Operational asymptotic prime-power step bound along `Nat.Primes` (Corollary 4.6): for any
family of positive exponents `ℓ(p) = O(log p)` and arbitrary inputs `a, n : Nat.Primes → ℕ`,
the instruction length of `tableFastModExpProg` modulo `p ^ ℓ(p)` is `O(log p)`. -/
theorem primePowFactoredModulus_tableFastModExpProg_length_isBigO {ℓ : Nat.Primes → ℕ}
    (hℓ_pos : ∀ p : Nat.Primes, 1 ≤ ℓ p)
    (hℓ_bigO : (fun p : Nat.Primes ↦ (ℓ p : ℝ))
      =O[Filter.comap (Subtype.val : Nat.Primes → ℕ) Filter.atTop]
        (fun p : Nat.Primes ↦ Real.log ((p : ℕ) : ℝ)))
    (a n : Nat.Primes → ℕ) :
    (fun p : Nat.Primes ↦
      ((tableFastModExpProg (primePowFactoredModulus p (ℓ p) (hℓ_pos p))
        (fun _ ↦ 1) (a p) (n p)).length : ℝ))
      =O[Filter.comap (Subtype.val : Nat.Primes → ℕ) Filter.atTop]
        (fun p : Nat.Primes ↦ Real.log ((p : ℕ) : ℝ)) := by
  have hcost := primePowFactoredModulus_algStepCost_isBigO hℓ_pos hℓ_bigO
  refine IsBigO.trans ?_ hcost
  refine IsBigO.of_bound 232 (Filter.Eventually.of_forall fun p ↦ ?_)
  have hbridge := tableFastModExpProg_length_le_algStepCost
    (primePowFactoredModulus p (ℓ p) (hℓ_pos p)) (fun _ ↦ le_rfl) (a p) (n p)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (algStepCost_nonneg _ _)]
  exact hbridge

/-- Operational asymptotic prime-power step bound indexed over `p ∈ ℕ` as `p → ∞`
(Corollary 4.6). -/
theorem primePow_tableFastModExpProg_length_isBigO_nat {ℓ : ℕ → ℕ}
    (hℓ_pos : ∀ p : ℕ, p.Prime → 1 ≤ ℓ p)
    (hℓ_bigO : (fun p : ℕ ↦ (ℓ p : ℝ)) =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ)))
    (a n : ℕ → ℕ) :
    (fun p : ℕ ↦
      if hp : p.Prime then
        ((tableFastModExpProg (primePowFactoredModulus ⟨p, hp⟩ (ℓ p) (hℓ_pos p hp))
          (fun _ ↦ 1) (a p) (n p)).length : ℝ)
      else 0)
      =O[Filter.atTop] (fun p : ℕ ↦ Real.log (p : ℝ)) := by
  have hcost := primePow_algStepCost_isBigO_nat hℓ_pos hℓ_bigO
  refine IsBigO.trans ?_ hcost
  refine IsBigO.of_bound 232 (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p.Prime
  · simp only [hp, ↓reduceDIte]
    have hbridge := tableFastModExpProg_length_le_algStepCost
      (primePowFactoredModulus ⟨p, hp⟩ (ℓ p) (hℓ_pos p hp)) (fun _ ↦ le_rfl) (a p) (n p)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (algStepCost_nonneg _ _)]
    exact hbridge
  · simp [hp]

/-- Operational bit-complexity $c T^{5/6}$ speedup for smooth prime powers ($k = 1$, Corollary 4.7):
`tableFastModExpProg F (smoothOptParam F) a n` computes `a ^ n % F.modulus` with operational bit
cost bounded by $c (S_{\mathrm{std}} M_{\mathrm{bit}})^{5/6}$ with no logarithmic loss. -/
theorem smooth_prime_pow_tableFastModExpProg_bitComplexity_le (F : Nat.FactoredModulus 1)
    {c₁ c₂ d₁ d₂ P C_op c_std M_bit S_std : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hP : 2 ≤ P)
    (hCop : 0 < C_op) (hcstd : 0 < c_std)
    (hp_bound : ∀ i : Fin 1,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_bound : ∀ i : Fin 1,
      d₁ * (1 : ℝ) * Real.log P ≤ (F.exps i : ℝ) ∧
        (F.exps i : ℝ) ≤ d₂ * (1 : ℝ) * Real.log P)
    (hM_nonneg : 0 ≤ M_bit)
    (hM_upper : M_bit ≤ C_op * (Real.log (F.modulus : ℝ)) ^ 2)
    (hS_std : c_std * Real.log (F.modulus : ℝ) ≤ S_std)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F (smoothOptParam F) a n)
        (tableFastModExpProg F (smoothOptParam F) a n)
        (Fin.castAdd (2 * F.truncLen (smoothOptParam F)) reg0) = a ^ n % F.modulus ∧
      ((tableFastModExpProg F (smoothOptParam F) a n).length : ℝ) * M_bit ≤
        ((232 * (3 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) + c₂ / Real.sqrt (c₁ * d₁))) * C_op /
          (c_std * C_op) ^ (5 / 6 : ℝ)) *
          (S_std * M_bit) ^ (5 / 6 : ℝ) := by
  rcases smooth_prime_pow_tableFastModExpProg_spec F hc₁ hc₁₂ hd₁ hd₁₂ hP hp_bound he_bound ha n
    with ⟨heval, hfast⟩
  have hCfast_nonneg :
      0 ≤ 232 * (3 + max 2 (d₂ / Real.sqrt (c₁ * d₁)) + c₂ / Real.sqrt (c₁ * d₁)) := by
    have : 0 ≤ c₂ / Real.sqrt (c₁ * d₁) :=
      div_nonneg (hc₁.trans_le hc₁₂).le (Real.sqrt_nonneg _)
    have : 0 ≤ max 2 (d₂ / Real.sqrt (c₁ * d₁)) := le_max_of_le_left (by norm_num)
    linarith
  refine ⟨heval, bitComplexity_le_rpow_five_sixths
    (M_bit := fun _ ↦ M_bit) (S_std := fun _ ↦ S_std)
    (S_fast := fun _ ↦ ((tableFastModExpProg F (smoothOptParam F) a n).length : ℝ))
    hCop hcstd hCfast_nonneg (F.one_lt_modulus (Nat.le_refl 1))
    hM_nonneg hM_upper hS_std hfast⟩

/-- Operational bit-complexity bound for general composite smooth moduli ($k \ge 1$, Corollary 4.7):
`memOptFastModExpProg F (smoothMemOptParam F) a n` computes `a ^ n % F.modulus` on `24` registers
with operational bit cost at most
$c \sqrt{\max(1, \log \log m)} (S_{\mathrm{std}} M_{\mathrm{bit}})^{5/6}$. -/
theorem smooth_modulus_memOptFastModExpProg_bitComplexity_le {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ P C_op c_std M_bit S_std : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hCop : 0 < C_op) (hcstd : 0 < c_std)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ))
    (hM_nonneg : 0 ≤ M_bit)
    (hM_upper : M_bit ≤ C_op * (Real.log (F.modulus : ℝ)) ^ 2)
    (hS_std : c_std * Real.log (F.modulus : ℝ) ≤ S_std)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    Nat.evalArithProg (toArithEnv F (smoothMemOptParam F) a n)
        (memOptFastModExpProg F (smoothMemOptParam F) a n) reg0 = a ^ n % F.modulus ∧
      ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) * M_bit ≤
        (((8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (logLogFactor F.modulus)) * C_op /
          (c_std * C_op) ^ (5 / 6 : ℝ)) *
          (S_std * M_bit) ^ (5 / 6 : ℝ) := by
  rcases smooth_modulus_memOptFastModExpProg_spec hk F hc₁ hc₁₂ hd₁ hP hp_bound he_low ha n
    with ⟨heval, hfast⟩
  have hlogm_nonneg : 0 ≤ Real.log (F.modulus : ℝ) :=
    Real.log_nonneg (by exact_mod_cast F.modulus_pos)
  have hfast' : ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) ≤
      ((8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (logLogFactor F.modulus)) *
        Real.sqrt (Real.log (F.modulus : ℝ)) := by
    calc
      ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) ≤
          (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) *
            Real.sqrt (Real.log (F.modulus : ℝ) * logLogFactor F.modulus) := hfast
      _ = ((8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (logLogFactor F.modulus)) *
            Real.sqrt (Real.log (F.modulus : ℝ)) := by
            rw [Real.sqrt_mul hlogm_nonneg]
            ring
  have hCfast_nonneg :
      0 ≤ (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (logLogFactor F.modulus) := by
    have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
    positivity
  refine ⟨heval, bitComplexity_le_rpow_five_sixths
    (M_bit := fun _ ↦ M_bit) (S_std := fun _ ↦ S_std)
    (S_fast := fun _ ↦ ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ))
    hCop hcstd hCfast_nonneg (F.one_lt_modulus hk)
    hM_nonneg hM_upper hS_std hfast'⟩

/-- Pure-$T$ operational bit-complexity bound for composite smooth moduli ($k \ge 1$,
Corollary 4.7):
when per-operation bit cost also satisfies $c_{\mathrm{op}} (\log m)^2 \le M_{\mathrm{bit}}$ (so
standard modular exponentiation time $T = S_{\mathrm{std}} M_{\mathrm{bit}} \ge
c_{\mathrm{std}} c_{\mathrm{op}} (\log m)^3$), `memOptFastModExpProg F (smoothMemOptParam F) a n`
takes at most $c \, T^{5/6} \sqrt{\max(1, \log(T / (c_{\mathrm{std}} c_{\mathrm{op}})))}$ time. -/
theorem smooth_modulus_memOptFastModExpProg_bitComplexity_le_log_time {k : ℕ} (hk : 1 ≤ k)
    (F : Nat.FactoredModulus k) {c₁ c₂ d₁ P c_op C_op c_std M_bit S_std : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hd₁ : 0 < d₁) (hP : 2 ≤ P)
    (hcop_low : 0 < c_op) (hCop : 0 < C_op) (hcstd : 0 < c_std)
    (hp_bound : ∀ i : Fin k,
      c₁ * Real.log P ≤ Real.log (F.primes i : ℝ) ∧
        Real.log (F.primes i : ℝ) ≤ c₂ * Real.log P)
    (he_low : ∀ i : Fin k, d₁ * (k : ℝ) * Real.log P ≤ (F.exps i : ℝ))
    (hM_lower : c_op * (Real.log (F.modulus : ℝ)) ^ 2 ≤ M_bit)
    (hM_upper : M_bit ≤ C_op * (Real.log (F.modulus : ℝ)) ^ 2)
    (hS_std : c_std * Real.log (F.modulus : ℝ) ≤ S_std)
    {a : ℕ} (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) * M_bit ≤
      ((8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * C_op / (c_std * C_op) ^ (5 / 6 : ℝ)) *
        Real.sqrt (max 1 (Real.log ((S_std * M_bit) / (c_std * c_op)))) *
        (S_std * M_bit) ^ (5 / 6 : ℝ) := by
  set L : ℝ := Real.log (F.modulus : ℝ)
  have hm2 : 2 ≤ F.modulus := F.one_lt_modulus hk
  have hL_pos : 0 < L :=
    (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hm2))
  have hM_nonneg : 0 ≤ M_bit := (mul_nonneg hcop_low.le (sq_nonneg L)).trans hM_lower
  have hS_nonneg : 0 ≤ S_std := (mul_pos hcstd hL_pos).le.trans hS_std
  have hbase := (smooth_modulus_memOptFastModExpProg_bitComplexity_le hk F hc₁ hc₁₂ hd₁ hP
    hCop hcstd hp_bound he_low hM_nonneg hM_upper hS_std ha n).2
  have hL₂_le : logLogFactor F.modulus ≤ max 1 (Real.log ((S_std * M_bit) / (c_std * c_op))) := by
    refine max_le (le_max_left 1 _) ?_
    by_cases hL1 : L ≤ 1
    · exact (Real.log_nonpos hL_pos.le hL1).trans (zero_le_one.trans (le_max_left 1 _))
    · push Not at hL1
      have hL3 : L ≤ L ^ 3 := by nlinarith [sq_nonneg (L - 1)]
      have hcube : (c_std * c_op) * L ≤ S_std * M_bit := by
        calc
          (c_std * c_op) * L ≤ (c_std * c_op) * L ^ 3 :=
            mul_le_mul_of_nonneg_left hL3 (mul_pos hcstd hcop_low).le
          _ = (c_std * L) * (c_op * L ^ 2) := by ring
          _ ≤ S_std * M_bit :=
            mul_le_mul hS_std hM_lower (mul_nonneg hcop_low.le (sq_nonneg L)) hS_nonneg
      have hL_le_div : L ≤ (S_std * M_bit) / (c_std * c_op) :=
        (le_div_iff₀' (mul_pos hcstd hcop_low)).mpr hcube
      exact (Real.log_le_log hL_pos hL_le_div).trans (le_max_right 1 _)
  have hsqrt_le : Real.sqrt (logLogFactor F.modulus) ≤
      Real.sqrt (max 1 (Real.log ((S_std * M_bit) / (c_std * c_op)))) :=
    Real.sqrt_le_sqrt hL₂_le
  set C₀ : ℝ := (8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * C_op / (c_std * C_op) ^ (5 / 6 : ℝ)
  set K : ℝ := C₀ * (S_std * M_bit) ^ (5 / 6 : ℝ)
  have hK_nonneg : 0 ≤ K := by have := hc₁.trans_le hc₁₂; positivity
  have hrew : (((8902 + 310 * c₂ / Real.sqrt (c₁ * d₁)) * Real.sqrt (logLogFactor F.modulus)) *
      C_op / (c_std * C_op) ^ (5 / 6 : ℝ)) * (S_std * M_bit) ^ (5 / 6 : ℝ) =
      Real.sqrt (logLogFactor F.modulus) * K := by dsimp only [K, C₀]; ring
  rw [hrew] at hbase
  calc ((memOptFastModExpProg F (smoothMemOptParam F) a n).length : ℝ) * M_bit
      ≤ Real.sqrt (logLogFactor F.modulus) * K := hbase
    _ ≤ Real.sqrt (max 1 (Real.log ((S_std * M_bit) / (c_std * c_op)))) * K :=
        mul_le_mul_of_nonneg_right hsqrt_le hK_nonneg
    _ = C₀ * Real.sqrt (max 1 (Real.log ((S_std * M_bit) / (c_std * c_op)))) *
          (S_std * M_bit) ^ (5 / 6 : ℝ) := by dsimp only [K]; ring

end Papers.arxiv_2401_10497

end
