module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Near-1-Line Completely Multiplicative Resonators and Prime-Sum Asymptotics

This module constructs the completely multiplicative resonator coefficients and complex Dirichlet
series resonators for logarithmic derivatives of $\zeta(s)$ and Dirichlet $L$-functions near the
$1$-line, proves their finite Euler product identity and sharp prime-number-theorem upper bound,
establishes the uniform prime-sum asymptotic at $\sigma = 1 - A / \log_2 u$ and
$X = \kappa \log u \log_2 u$, and analyzes the unadjusted step-weight prime sum from
`PNMLB.tex` (`arXiv:2404.17250v1`) under standard Lean axioms.

## Main declarations

- **Repaired completely multiplicative resonator (`nearOneResonatorCoeff`)**:
  - `nearOneResonatorCoeff`: completely multiplicative sequence supported on $X$-smooth positive
    integers with prime values $1 - p / X$ for $p \le X$.
  - `nearOneResonatorCoeff_mul`, `nearOneResonatorCoeff_pow`, `nearOneResonatorCoeff_nonneg`,
    `nearOneResonatorCoeff_lt_one_of_two_le`, `nearOneResonatorCoeff_eq_zero_of_exists_prime_gt`.
  - `summable_nearOneResonatorCoeff`, `summable_nearOneResonatorCoeff_sq`,
    `tsum_nearOneResonatorCoeff_eq_prod`, `log_tsum_nearOneResonatorCoeff_eq`,
    `exists_log_tsum_nearOneResonatorCoeff_le`.
- **Complex resonators (`nearOneResonatorZeta`, `nearOneResonatorDirichlet`)**:
  - `nearOneResonatorZeta`, `nearOneResonatorDirichlet`, `continuous_nearOneResonatorZeta`,
    `nearOneResonatorZeta_neg`, `norm_nearOneResonatorZeta_le`,
    `norm_nearOneResonatorDirichlet_le`.
- **Prime-sum asymptotics and step-weight analysis**:
  - `exists_abs_sum_prime_log_div_rpow_sub_le`,
    `exists_abs_sum_prime_nearOneResonatorCoeff_sub_le`.
  - `paperStepResonatorPrimeWeight`,
    `exists_abs_sum_prime_paperStepResonatorPrimeWeight_sub_le`,
    `not_eventually_sum_prime_paperStepResonatorPrimeWeight_ge`.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 3 and Section 5.

## Formalization Notes

- In `PNMLB.tex` (`arXiv:2404.17250v1`), Eq. (3.3) and
  lines 436--443 define $r(p) = 1 - X^{\sigma_A - 1}$ for $p \le X$ and write
  $\sum_{p \le X} (\log p) p^{-\sigma_A} = (1 - \sigma_A)^{-1} X^{1 - \sigma_A} + \cdots$, omitting
  the lower-endpoint contribution $-(1 - \sigma_A)^{-1}$ from $\int_2^X t^{-\sigma_A}\,dt$. Because
  $\sum_{p \le X} (\log p) p^{-\sigma_A} = \frac{e^A - 1}{A} \log_2 T + O(\log_3 T)$ already carries
  $-1$ in $e^A - 1$, multiplying by $1 - X^{\sigma_A - 1} = 1 - e^{-A} + o(1)$ yields the strictly
  smaller constant $\frac{(e^A - 1)(1 - e^{-A})}{A}$ rather than $\frac{e^A - 1}{A}$
  (`exists_abs_sum_prime_paperStepResonatorPrimeWeight_sub_le`,
  `not_eventually_sum_prime_paperStepResonatorPrimeWeight_ge`). Replacing the
  constant prime weight by the smooth prime weight $1 - p / X$ (`nearOneResonatorCoeff`) preserves
  both the sharp Euler product bound $\log \sum_{n \ge 1} r(n) \le X / \log X + O(X / (\log X)^2)$
  and the full main term $\frac{e^A - 1}{A} \log_2 T + O(\log_3 T)$.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_17250

/-! ### Repaired Completely Multiplicative Near-1-Line Resonator -/

/-- Prime factor weight `1 - p / X` for `(p : ℝ) ≤ X` and `0` otherwise, used to build
`nearOneResonatorCoeff`. -/
private noncomputable def resonatorPrimeFactor (X : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0

/-- Completely multiplicative near-$1$-line resonator coefficient sequence supported on $X$-smooth
positive integers: `nearOneResonatorCoeff X 0 = 0`, `nearOneResonatorCoeff X 1 = 1`, and
`nearOneResonatorCoeff X p = 1 - p / X` for primes `p ≤ X` (`0` for primes `p > X`). -/
@[expose] noncomputable def nearOneResonatorCoeff (X : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors,
    (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ (n.factorization p)

theorem nearOneResonatorCoeff_def (X : ℝ) (n : ℕ) :
    nearOneResonatorCoeff X n =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors,
        (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ (n.factorization p) :=
  rfl

@[simp, grind =]
theorem nearOneResonatorCoeff_zero (X : ℝ) : nearOneResonatorCoeff X 0 = 0 := by
  simp [nearOneResonatorCoeff]

@[simp, grind =]
theorem nearOneResonatorCoeff_one (X : ℝ) : nearOneResonatorCoeff X 1 = 1 := by
  simp [nearOneResonatorCoeff]

/-- Explicit prime-factor product formula for `nearOneResonatorCoeff X n` when `n ≠ 0`. -/
theorem nearOneResonatorCoeff_of_ne_zero {X : ℝ} {n : ℕ} (hn : n ≠ 0) :
    nearOneResonatorCoeff X n =
      ∏ p ∈ n.primeFactors,
        (if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0) ^ (n.factorization p) := by
  simp [nearOneResonatorCoeff, hn]

/-- Evaluation of `nearOneResonatorCoeff X` at a prime `p`. -/
theorem nearOneResonatorCoeff_prime (X : ℝ) {p : ℕ} (hp : p.Prime) :
    nearOneResonatorCoeff X p = if (p : ℝ) ≤ X then 1 - (p : ℝ) / X else 0 := by
  rw [nearOneResonatorCoeff_of_ne_zero hp.ne_zero, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]

private lemma prod_resonatorPrimeFactor_subset {X : ℝ} {k : ℕ} {S : Finset ℕ}
    (hsub : k.primeFactors ⊆ S) :
    ∏ p ∈ k.primeFactors, resonatorPrimeFactor X p ^ (k.factorization p) =
      ∏ p ∈ S, resonatorPrimeFactor X p ^ (k.factorization p) := by
  refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
  rw [← Nat.support_factorization] at hpnot
  rw [Finsupp.notMem_support_iff.mp hpnot, pow_zero]

/-- `nearOneResonatorCoeff X` is completely multiplicative on `ℕ`. -/
theorem nearOneResonatorCoeff_mul (X : ℝ) (m n : ℕ) :
    nearOneResonatorCoeff X (m * n) = nearOneResonatorCoeff X m * nearOneResonatorCoeff X n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  change (if m * n = 0 then 0 else ∏ p ∈ (m * n).primeFactors,
      resonatorPrimeFactor X p ^ ((m * n).factorization p)) =
    (if m = 0 then 0 else ∏ p ∈ m.primeFactors,
      resonatorPrimeFactor X p ^ (m.factorization p)) *
    (if n = 0 then 0 else ∏ p ∈ n.primeFactors,
      resonatorPrimeFactor X p ^ (n.factorization p))
  simp only [hmn, hm, hn, ↓reduceIte]
  rw [Nat.primeFactors_mul hm hn,
    prod_resonatorPrimeFactor_subset (X := X) Finset.subset_union_left,
    prod_resonatorPrimeFactor_subset (X := X) Finset.subset_union_right,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, pow_add]

/-- Power multiplicativity for `nearOneResonatorCoeff X`. -/
theorem nearOneResonatorCoeff_pow (X : ℝ) (n k : ℕ) :
    nearOneResonatorCoeff X (n ^ k) = (nearOneResonatorCoeff X n) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, nearOneResonatorCoeff_mul, ih, pow_succ]

private lemma resonatorPrimeFactor_nonneg (X : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ resonatorPrimeFactor X p := by
  dsimp only [resonatorPrimeFactor]
  split_ifs with hpX
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hX_pos : 0 < X := lt_of_lt_of_le hp_pos hpX
    exact sub_nonneg.mpr ((div_le_one hX_pos).mpr hpX)
  · exact le_rfl

private lemma resonatorPrimeFactor_lt_one (X : ℝ) {p : ℕ} (hp : p.Prime) :
    resonatorPrimeFactor X p < 1 := by
  dsimp only [resonatorPrimeFactor]
  split_ifs with hpX
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hX_pos : 0 < X := lt_of_lt_of_le hp_pos hpX
    linarith [div_pos hp_pos hX_pos]
  · exact zero_lt_one

/-- `nearOneResonatorCoeff X n` is nonnegative for every `X : ℝ` and `n : ℕ`. -/
theorem nearOneResonatorCoeff_nonneg (X : ℝ) (n : ℕ) : 0 ≤ nearOneResonatorCoeff X n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [nearOneResonatorCoeff_of_ne_zero hn]
    exact Finset.prod_nonneg fun p hp ↦
      pow_nonneg (resonatorPrimeFactor_nonneg X (Nat.prime_of_mem_primeFactors hp)) _

/-- `nearOneResonatorCoeff X n ≤ 1` for every `X : ℝ` and `n : ℕ`. -/
theorem nearOneResonatorCoeff_le_one (X : ℝ) (n : ℕ) : nearOneResonatorCoeff X n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [nearOneResonatorCoeff_of_ne_zero hn]
    refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · exact pow_nonneg (resonatorPrimeFactor_nonneg X (Nat.prime_of_mem_primeFactors hp)) _
    · have hp_pr := Nat.prime_of_mem_primeFactors hp
      exact pow_le_one₀ (resonatorPrimeFactor_nonneg X hp_pr)
        (resonatorPrimeFactor_lt_one X hp_pr).le

/-- Strict upper bound `nearOneResonatorCoeff X n < 1` for every integer `n ≥ 2`. -/
theorem nearOneResonatorCoeff_lt_one_of_two_le (X : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    nearOneResonatorCoeff X n < 1 := by
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : nearOneResonatorCoeff X n =
      nearOneResonatorCoeff X n.minFac * nearOneResonatorCoeff X (n / n.minFac) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
    exact nearOneResonatorCoeff_mul X n.minFac (n / n.minFac)
  have hp_lt : nearOneResonatorCoeff X n.minFac < 1 := by
    rw [nearOneResonatorCoeff_prime X hp]
    exact resonatorPrimeFactor_lt_one X hp
  calc nearOneResonatorCoeff X n
      = nearOneResonatorCoeff X n.minFac * nearOneResonatorCoeff X (n / n.minFac) := hmul
    _ ≤ nearOneResonatorCoeff X n.minFac * 1 :=
        mul_le_mul_of_nonneg_left (nearOneResonatorCoeff_le_one X _)
          (nearOneResonatorCoeff_nonneg X _)
    _ = nearOneResonatorCoeff X n.minFac := mul_one _
    _ < 1 := hp_lt

/-- `nearOneResonatorCoeff X n` vanishes whenever `n` has a prime factor strictly exceeding `X`. -/
theorem nearOneResonatorCoeff_eq_zero_of_exists_prime_gt (X : ℝ) {n : ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ X < (p : ℝ)) :
    nearOneResonatorCoeff X n = 0 := by
  rcases h with ⟨p, hp, hdvd, hgt⟩
  conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
  rw [nearOneResonatorCoeff_mul, nearOneResonatorCoeff_prime X hp,
    ite_eq_right (not_le.mpr hgt), zero_mul]

/-! ### Summability, Finite Euler Product, and Sharp PNT Bound -/

/-- Monoid-homomorphism bundling of `nearOneResonatorCoeff X` for Mathlib's Euler product API. -/
private noncomputable def nearOneResonatorMonoidHom (X : ℝ) : ℕ →* ℝ where
  toFun := nearOneResonatorCoeff X
  map_one' := nearOneResonatorCoeff_one X
  map_mul' := nearOneResonatorCoeff_mul X

/-- Unified `HasSum` evaluation of `nearOneResonatorCoeff X` as a finite Euler product over primes
`p ≤ ⌊X⌋₊`. -/
private lemma hasSum_nearOneResonatorCoeff (X : ℝ) :
    HasSum (nearOneResonatorCoeff X)
      (∏ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (1 - nearOneResonatorCoeff X p)⁻¹) := by
  have hnorm_lt : ∀ {p : ℕ}, p.Prime → ‖nearOneResonatorMonoidHom X p‖ < 1 := by
    intro p hp
    change ‖nearOneResonatorCoeff X p‖ < 1
    rw [Real.norm_of_nonneg (nearOneResonatorCoeff_nonneg X p)]
    exact nearOneResonatorCoeff_lt_one_of_two_le X hp.two_le
  have hep := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hnorm_lt (Finset.Iic ⌊X⌋₊)).2
  refine (Subtype.val_injective.hasSum_iff ?_).mp hep
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · exact nearOneResonatorCoeff_zero X
  · have hnot_sub : ¬ (n.primeFactors ⊆ Finset.Iic ⌊X⌋₊) := fun hsub ↦
      hn ⟨⟨n, Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨hn0, hsub⟩⟩, rfl⟩
    obtain ⟨p, hp_mem, hp_not_iic⟩ := Finset.not_subset.mp hnot_sub
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_gt : ⌊X⌋₊ < p := not_le.mp (hp_not_iic ∘ Finset.mem_Iic.mpr)
    have hX_lt : X < (p : ℝ) := (Nat.floor_lt' hp_pr.ne_zero).mp hp_gt
    exact nearOneResonatorCoeff_eq_zero_of_exists_prime_gt X ⟨p, hp_pr, hp_dvd, hX_lt⟩

/-- `nearOneResonatorCoeff X` is summable on `ℕ` for every `X : ℝ`. -/
theorem summable_nearOneResonatorCoeff (X : ℝ) : Summable (nearOneResonatorCoeff X) :=
  (hasSum_nearOneResonatorCoeff X).summable

/-- The squared resonator sequence `n ↦ (nearOneResonatorCoeff X n) ^ 2` is summable on `ℕ`. -/
theorem summable_nearOneResonatorCoeff_sq (X : ℝ) :
    Summable (fun n : ℕ ↦ (nearOneResonatorCoeff X n) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (summable_nearOneResonatorCoeff X)
  rw [sq]
  exact mul_le_of_le_one_right (nearOneResonatorCoeff_nonneg X n) (nearOneResonatorCoeff_le_one X n)

/-- Exact finite Euler product identity for `∑' n : ℕ, nearOneResonatorCoeff X n`. -/
theorem tsum_nearOneResonatorCoeff_eq_prod (X : ℝ) :
    ∑' n : ℕ, nearOneResonatorCoeff X n =
      ∏ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (1 - nearOneResonatorCoeff X p)⁻¹ :=
  (hasSum_nearOneResonatorCoeff X).tsum_eq

/-- Lower bound `1 ≤ ∑' n : ℕ, nearOneResonatorCoeff X n` from the `n = 1` term. -/
theorem one_le_tsum_nearOneResonatorCoeff (X : ℝ) :
    1 ≤ ∑' n : ℕ, nearOneResonatorCoeff X n := by
  simpa using (summable_nearOneResonatorCoeff X).le_tsum (1 : ℕ)
    (fun k _ ↦ nearOneResonatorCoeff_nonneg X k)

/-- Lower bound `1 ≤ ∑' n : ℕ, (nearOneResonatorCoeff X n) ^ 2` from the `n = 1` term. -/
theorem one_le_tsum_nearOneResonatorCoeff_sq (X : ℝ) :
    1 ≤ ∑' n : ℕ, (nearOneResonatorCoeff X n) ^ 2 := by
  have h := (summable_nearOneResonatorCoeff_sq X).le_tsum (1 : ℕ) (fun _ _ ↦ sq_nonneg _)
  simpa using h

private lemma filter_prime_Iic_eq_primesLE (N : ℕ) :
    (Finset.Iic N).filter Nat.Prime = Nat.primesLE N := by
  rw [Nat.primesLE_eq_filter_Icc_zero]
  rfl

/-- For `X ≥ 2`, `Real.log (∑' n : ℕ, nearOneResonatorCoeff X n)` equals
`π(⌊X⌋₊) * log X - ϑ(X)` identically, including when `X` is an integer prime. -/
theorem log_tsum_nearOneResonatorCoeff_eq {X : ℝ} (hX : 2 ≤ X) :
    Real.log (∑' n : ℕ, nearOneResonatorCoeff X n) =
      (⌊X⌋₊.primeCounting : ℝ) * Real.log X - Chebyshev.theta X := by
  have hX_pos : 0 < X := by linarith
  rw [tsum_nearOneResonatorCoeff_eq_prod, filter_prime_Iic_eq_primesLE]
  have hfac : ∀ p ∈ Nat.primesLE ⌊X⌋₊, (1 - nearOneResonatorCoeff X p)⁻¹ = X / (p : ℝ) := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le : (p : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hX_pos.le)
    rw [nearOneResonatorCoeff_prime X hp_pr, ite_eq_left hp_le, sub_sub_cancel, inv_div]
  rw [Finset.prod_congr rfl hfac]
  have hne : ∀ p ∈ Nat.primesLE ⌊X⌋₊, X / (p : ℝ) ≠ 0 := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
    exact (div_pos hX_pos hp_pos).ne'
  rw [Real.log_prod hne]
  have hlog : ∀ p ∈ Nat.primesLE ⌊X⌋₊, Real.log (X / (p : ℝ)) = Real.log X - Real.log p := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
    exact Real.log_div hX_pos.ne' hp_pos.ne'
  rw [Finset.sum_congr rfl hlog, Finset.sum_sub_distrib, Finset.sum_const,
    Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul, Chebyshev.theta_eq_sum_primesLE]

private lemma intervalIntegrable_inv_log_pow (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ k)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  exact (((Real.continuousAt_log ht0).pow k).inv₀ (pow_ne_zero k hlogt)).continuousWithinAt

/-- Two-step integration by parts for `∫ t in 2..X, (Real.log t)⁻¹` on `[2, X]`. -/
private lemma integral_inv_log_two_step_eq {X : ℝ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..X, (Real.log t)⁻¹ =
      X / Real.log X + X / (Real.log X) ^ 2 - (2 / Real.log 2 + 2 / (Real.log 2) ^ 2) +
        2 * ∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹ := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 X := by
    simpa only [pow_one] using intervalIntegrable_inv_log_pow 1 le_rfl hX
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 X :=
    intervalIntegrable_inv_log_pow 2 le_rfl hX
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 3)⁻¹) volume 2 X :=
    intervalIntegrable_inv_log_pow 3 le_rfl hX
  have hd1 : ∀ t ∈ Set.uIcc (2 : ℝ) X,
      HasDerivAt (fun u : ℝ ↦ u / Real.log u) ((Real.log t)⁻¹ - ((Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    refine ((hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlogt).congr_deriv ?_
    field_simp [ht0, hlogt]
  have hd2 : ∀ t ∈ Set.uIcc (2 : ℝ) X,
      HasDerivAt (fun u : ℝ ↦ u / (Real.log u) ^ 2)
        (((Real.log t) ^ 2)⁻¹ - 2 * ((Real.log t) ^ 3)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hX] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hlog_sq : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ 2) (2 * Real.log t * t⁻¹) t := by
      convert (Real.hasDerivAt_log ht0).pow 2 using 1
      ring
    refine ((hasDerivAt_id' t).div hlog_sq (pow_ne_zero 2 hlogt)).congr_deriv ?_
    field_simp [ht0, hlogt]
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 (hint2.sub (hint3.const_mul 2))
  rw [intervalIntegral.integral_sub hint2 (hint3.const_mul 2),
    intervalIntegral.integral_const_mul] at hftc2
  linarith

/-- Elementary explicit bound `∫ t in 2..X, ((Real.log t) ^ 3)⁻¹ ≤ C * X / (Real.log X) ^ 3`
for all `X ≥ 2`, obtained by splitting at `√X`. -/
private lemma integral_inv_log_cube_le {X : ℝ} (hX : 2 ≤ X) :
    ∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹ ≤
      (216 / (Real.log 2) ^ 3 + 8) * X / (Real.log X) ^ 3 := by
  have hX_pos : 0 < X := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hmono : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      ∫ t in a..b, ((Real.log t) ^ 3)⁻¹ ≤ (b - a) / (Real.log a) ^ 3 := by
    intro a b ha hab
    have hloga_pos : 0 < Real.log a := Real.log_pos (by linarith)
    calc ∫ t in a..b, ((Real.log t) ^ 3)⁻¹
        ≤ ∫ _t in a..b, ((Real.log a) ^ 3)⁻¹ := by
          refine intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_log_pow 3 ha hab)
            intervalIntegrable_const fun t ht ↦ ?_
          exact inv_anti₀ (pow_pos hloga_pos 3)
            (pow_le_pow_left₀ hloga_pos.le (Real.log_le_log (by linarith) ht.1) 3)
      _ = (b - a) / (Real.log a) ^ 3 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  rcases le_or_gt 4 X with hX4 | hX4
  · have h2_sq : 2 ≤ Real.sqrt X := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hX4
    have hsq_X : Real.sqrt X ≤ X := by
      calc Real.sqrt X ≤ Real.sqrt (X * X) := Real.sqrt_le_sqrt (by nlinarith)
        _ = X := Real.sqrt_mul_self hX_pos.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log_pow 3 le_rfl h2_sq)
      (intervalIntegrable_inv_log_pow 3 h2_sq hsq_X)]
    have hsqrt_bd : Real.sqrt X ≤ 216 * X / (Real.log X) ^ 3 := by
      have hy_pos : 0 < X ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have hlog_y : Real.log (X ^ (1 / 6 : ℝ)) ≤ X ^ (1 / 6 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hy_pos]
      rw [Real.log_rpow hX_pos] at hlog_y
      have hlog_le : Real.log X ≤ 6 * X ^ (1 / 6 : ℝ) := by linarith
      have hcube : (Real.log X) ^ 3 ≤ 216 * Real.sqrt X := by
        calc (Real.log X) ^ 3
            ≤ (6 * X ^ (1 / 6 : ℝ)) ^ 3 := pow_le_pow_left₀ hlogX_pos.le hlog_le 3
          _ = 216 * (X ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by ring
          _ = 216 * Real.sqrt X := by
              rw [← Real.rpow_natCast (X ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hX_pos.le,
                show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [le_div_iff₀ (pow_pos hlogX_pos 3)]
      calc Real.sqrt X * (Real.log X) ^ 3
          ≤ Real.sqrt X * (216 * Real.sqrt X) :=
            mul_le_mul_of_nonneg_left hcube (Real.sqrt_nonneg X)
        _ = 216 * (Real.sqrt X * Real.sqrt X) := by ring
        _ = 216 * X := by rw [Real.mul_self_sqrt hX_pos.le]
    have hpart1 : ∫ t in (2 : ℝ)..Real.sqrt X, ((Real.log t) ^ 3)⁻¹ ≤
        (216 / (Real.log 2) ^ 3) * X / (Real.log X) ^ 3 := by
      calc ∫ t in (2 : ℝ)..Real.sqrt X, ((Real.log t) ^ 3)⁻¹
          ≤ (Real.sqrt X - 2) / (Real.log 2) ^ 3 := hmono le_rfl h2_sq
        _ ≤ Real.sqrt X / (Real.log 2) ^ 3 := by gcongr; linarith
        _ ≤ (216 * X / (Real.log X) ^ 3) / (Real.log 2) ^ 3 := by gcongr
        _ = (216 / (Real.log 2) ^ 3) * X / (Real.log X) ^ 3 := by ring
    have hpart2 : ∫ t in Real.sqrt X..X, ((Real.log t) ^ 3)⁻¹ ≤ 8 * X / (Real.log X) ^ 3 := by
      have hlog_sq : Real.log (Real.sqrt X) = Real.log X / 2 := Real.log_sqrt hX_pos.le
      have hlog_sq_pos : 0 < Real.log (Real.sqrt X) := by linarith
      calc ∫ t in Real.sqrt X..X, ((Real.log t) ^ 3)⁻¹
          ≤ (X - Real.sqrt X) / (Real.log (Real.sqrt X)) ^ 3 := hmono h2_sq hsq_X
        _ ≤ X / (Real.log (Real.sqrt X)) ^ 3 :=
            div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg X]) (by positivity)
        _ = 8 * X / (Real.log X) ^ 3 := by
            rw [hlog_sq]; field_simp [hlogX_pos.ne']; ring
    calc (∫ t in (2 : ℝ)..Real.sqrt X, ((Real.log t) ^ 3)⁻¹) +
            ∫ t in Real.sqrt X..X, ((Real.log t) ^ 3)⁻¹
        ≤ (216 / (Real.log 2) ^ 3) * X / (Real.log X) ^ 3 + 8 * X / (Real.log X) ^ 3 :=
          add_le_add hpart1 hpart2
      _ = (216 / (Real.log 2) ^ 3 + 8) * X / (Real.log X) ^ 3 := by ring
  · have hlog4 : Real.log X ≤ 2 * Real.log 2 := by
      calc Real.log X ≤ Real.log 4 := Real.log_le_log hX_pos hX4.le
        _ = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
        _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hcube_le : (Real.log X) ^ 3 ≤ 8 * (Real.log 2) ^ 3 := by
      calc (Real.log X) ^ 3 ≤ (2 * Real.log 2) ^ 3 := pow_le_pow_left₀ hlogX_pos.le hlog4 3
        _ = 8 * (Real.log 2) ^ 3 := by ring
    calc ∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹
        ≤ (X - 2) / (Real.log 2) ^ 3 := hmono le_rfl hX
      _ ≤ X / (Real.log 2) ^ 3 := by gcongr; linarith
      _ = 8 * X / (8 * (Real.log 2) ^ 3) := by field_simp [hlog2_pos.ne']
      _ ≤ 8 * X / (Real.log X) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hlogX_pos 3) hcube_le
      _ ≤ (216 / (Real.log 2) ^ 3 + 8) * X / (Real.log X) ^ 3 := by
          have hadd : (8 : ℝ) ≤ 216 / (Real.log 2) ^ 3 + 8 := by
            linarith [div_pos (by norm_num : (0 : ℝ) < 216) (pow_pos hlog2_pos 3)]
          gcongr

/-- Sharp prime-number-theorem upper bound for `Real.log (∑' n : ℕ, nearOneResonatorCoeff X n)`
with leading coefficient `1`: there exists `C > 0` such that for all `X ≥ 3`,
`Real.log (∑' n : ℕ, nearOneResonatorCoeff X n) ≤ X / Real.log X + C * X / (Real.log X) ^ 2`. -/
theorem exists_log_tsum_nearOneResonatorCoeff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      Real.log (∑' n : ℕ, nearOneResonatorCoeff X n) ≤
        X / Real.log X + C * X / (Real.log X) ^ 2 := by
  obtain ⟨C₁, hC₁, hpi⟩ := Chebyshev.exists_abs_primeCounting_sub_integral_inv_log_le 3
  obtain ⟨C₂, hC₂, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₃ : ℝ := 216 / (Real.log 2) ^ 3 + 8
  set C : ℝ := C₁ + 2 * C₃ + C₂
  refine ⟨C, by positivity, fun X hX ↦ ?_⟩
  have hX2 : 2 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  rw [log_tsum_nearOneResonatorCoeff_eq hX2]
  have hpi_le : ((⌊X⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..X, (Real.log t)⁻¹) * Real.log X ≤
      C₁ * X / (Real.log X) ^ 2 := by
    have habs := (le_abs_self _).trans (hpi X hX2)
    have hmul := mul_le_mul_of_nonneg_right habs hlogX_pos.le
    calc ((⌊X⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..X, (Real.log t)⁻¹) * Real.log X
        ≤ (C₁ * X / (Real.log X) ^ 3) * Real.log X := hmul
      _ = C₁ * X / (Real.log X) ^ 2 := by
          rw [pow_succ]; field_simp [hlogX_pos.ne']
  have hli_le : (∫ t in (2 : ℝ)..X, (Real.log t)⁻¹) * Real.log X - X ≤
      X / Real.log X + 2 * C₃ * X / (Real.log X) ^ 2 := by
    rw [integral_inv_log_two_step_eq hX2]
    have hsub_id : (X / Real.log X + X / (Real.log X) ^ 2 -
        (2 / Real.log 2 + 2 / (Real.log 2) ^ 2) +
          2 * ∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹) * Real.log X - X =
        X / Real.log X - (2 / Real.log 2 + 2 / (Real.log 2) ^ 2) * Real.log X +
          2 * (∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹) * Real.log X := by
      field_simp [hlogX_pos.ne']
      ring
    rw [hsub_id]
    have hneg_const : 0 ≤ (2 / Real.log 2 + 2 / (Real.log 2) ^ 2) * Real.log X := by positivity
    have hint3_le : 2 * (∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹) * Real.log X ≤
        2 * C₃ * X / (Real.log X) ^ 2 := by
      calc 2 * (∫ t in (2 : ℝ)..X, ((Real.log t) ^ 3)⁻¹) * Real.log X
          ≤ 2 * (C₃ * X / (Real.log X) ^ 3) * Real.log X := by
            gcongr; exact integral_inv_log_cube_le hX2
        _ = 2 * C₃ * X / (Real.log X) ^ 2 := by
            rw [pow_succ]; field_simp [hlogX_pos.ne']
    linarith
  have hth_le : X - Chebyshev.theta X ≤ C₂ * X / (Real.log X) ^ 2 := by
    have habs : X - Chebyshev.theta X ≤ |Chebyshev.theta X - X| := by
      rw [abs_sub_comm]; exact le_abs_self _
    exact habs.trans (htheta X hX2)
  calc (⌊X⌋₊.primeCounting : ℝ) * Real.log X - Chebyshev.theta X
      = ((⌊X⌋₊.primeCounting : ℝ) - ∫ t in (2 : ℝ)..X, (Real.log t)⁻¹) * Real.log X +
          ((∫ t in (2 : ℝ)..X, (Real.log t)⁻¹) * Real.log X - X) +
          (X - Chebyshev.theta X) := by ring
    _ ≤ C₁ * X / (Real.log X) ^ 2 + (X / Real.log X + 2 * C₃ * X / (Real.log X) ^ 2) +
          C₂ * X / (Real.log X) ^ 2 := add_le_add (add_le_add hpi_le hli_le) hth_le
    _ = X / Real.log X + C * X / (Real.log X) ^ 2 := by dsimp only [C]; ring

/-! ### Complex Near-1-Line Resonators for Zeta and Dirichlet `L`-Functions -/

/-- Complex Dirichlet-series resonator $R(t) = \sum_{n \ge 1} r(n) n^{-it}$ for the Riemann zeta
function near the $1$-line. -/
@[expose] noncomputable def nearOneResonatorZeta (X t : ℝ) : ℂ :=
  ∑' n : ℕ, (nearOneResonatorCoeff X n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

theorem nearOneResonatorZeta_def (X t : ℝ) :
    nearOneResonatorZeta X t =
      ∑' n : ℕ, (nearOneResonatorCoeff X n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) :=
  rfl

/-- Complex resonator $R(\chi) = \sum_{n \ge 1} r(n) \chi(n)$ for Dirichlet $L$-functions modulo
`q` near the $1$-line. -/
@[expose]
noncomputable def nearOneResonatorDirichlet {q : ℕ} (X : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑' n : ℕ, (nearOneResonatorCoeff X n : ℂ) * χ n

theorem nearOneResonatorDirichlet_def {q : ℕ} (X : ℝ) (χ : DirichletCharacter ℂ q) :
    nearOneResonatorDirichlet X χ = ∑' n : ℕ, (nearOneResonatorCoeff X n : ℂ) * χ n :=
  rfl

private lemma norm_nearOneResonatorZeta_term (X t : ℝ) (n : ℕ) :
    ‖(nearOneResonatorCoeff X n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ =
      nearOneResonatorCoeff X n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nearOneResonatorCoeff_nonneg X n),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : (-(t : ℂ) * Complex.I).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]

/-- Summability of the complex Dirichlet-series terms of `nearOneResonatorZeta X t`. -/
theorem summable_nearOneResonatorZeta_term (X t : ℝ) :
    Summable (fun n : ℕ ↦ (nearOneResonatorCoeff X n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  refine Summable.of_norm ?_
  simpa only [norm_nearOneResonatorZeta_term] using summable_nearOneResonatorCoeff X

/-- Summability of the complex terms of `nearOneResonatorDirichlet X χ`. -/
theorem summable_nearOneResonatorDirichlet_term {q : ℕ} (X : ℝ) (χ : DirichletCharacter ℂ q) :
    Summable (fun n : ℕ ↦ (nearOneResonatorCoeff X n : ℂ) * χ n) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_nearOneResonatorCoeff X)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nearOneResonatorCoeff_nonneg X n)]
  exact mul_le_of_le_one_right (nearOneResonatorCoeff_nonneg X n) (χ.norm_le_one n)

/-- `t ↦ nearOneResonatorZeta X t` is continuous on `ℝ`. -/
theorem continuous_nearOneResonatorZeta (X : ℝ) : Continuous (nearOneResonatorZeta X) := by
  refine continuous_tsum (fun n ↦ ?_) (summable_nearOneResonatorCoeff X) (fun n t ↦ ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · simp only [nearOneResonatorCoeff_zero, Complex.ofReal_zero, zero_mul]
      exact continuous_const
    · have h_eq : (fun t : ℝ ↦ (nearOneResonatorCoeff X n : ℂ) *
          (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
          fun t : ℝ ↦ (nearOneResonatorCoeff X n : ℂ) *
            Complex.exp (Complex.log (n : ℂ) * (-(t : ℂ) * Complex.I)) := by
        ext t
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
      rw [h_eq]
      fun_prop
  · exact (norm_nearOneResonatorZeta_term X t n).le

/-- Conjugate-reflection symmetry `nearOneResonatorZeta X (-t) = conj (nearOneResonatorZeta X t)`.
-/
theorem nearOneResonatorZeta_neg (X t : ℝ) :
    nearOneResonatorZeta X (-t) = starRingEnd ℂ (nearOneResonatorZeta X t) := by
  rw [nearOneResonatorZeta_def, nearOneResonatorZeta_def, Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hconj_log : starRingEnd ℂ (Complex.log (n : ℂ)) = Complex.log (n : ℂ) := by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.conj_ofReal]
    rw [map_mul, Complex.conj_ofReal, Complex.cpow_def_of_ne_zero hn_c,
      Complex.cpow_def_of_ne_zero hn_c, ← Complex.exp_conj]
    congr 1
    congr 1
    rw [map_mul, hconj_log]
    simp [map_mul, Complex.conj_ofReal]

/-- Even norm symmetry `‖nearOneResonatorZeta X (-t)‖ = ‖nearOneResonatorZeta X t‖`. -/
theorem norm_nearOneResonatorZeta_neg (X t : ℝ) :
    ‖nearOneResonatorZeta X (-t)‖ = ‖nearOneResonatorZeta X t‖ := by
  rw [nearOneResonatorZeta_neg, RCLike.norm_conj]

/-- Pointwise triangle-inequality bound `‖nearOneResonatorZeta X t‖ ≤ ∑' n, r(n)`. -/
theorem norm_nearOneResonatorZeta_le (X t : ℝ) :
    ‖nearOneResonatorZeta X t‖ ≤ ∑' n : ℕ, nearOneResonatorCoeff X n := by
  calc ‖nearOneResonatorZeta X t‖
      ≤ ∑' n : ℕ, ‖(nearOneResonatorCoeff X n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ :=
        norm_tsum_le_tsum_norm (summable_nearOneResonatorZeta_term X t).norm
    _ = ∑' n : ℕ, nearOneResonatorCoeff X n := by
        simp only [norm_nearOneResonatorZeta_term]

/-- Pointwise triangle-inequality bound `‖nearOneResonatorDirichlet X χ‖ ≤ ∑' n, r(n)`. -/
theorem norm_nearOneResonatorDirichlet_le {q : ℕ} (X : ℝ) (χ : DirichletCharacter ℂ q) :
    ‖nearOneResonatorDirichlet X χ‖ ≤ ∑' n : ℕ, nearOneResonatorCoeff X n := by
  have hnorm_sum := (summable_nearOneResonatorDirichlet_term X χ).norm
  calc ‖nearOneResonatorDirichlet X χ‖
      ≤ ∑' n : ℕ, ‖(nearOneResonatorCoeff X n : ℂ) * χ n‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, nearOneResonatorCoeff X n := by
        refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_) (summable_nearOneResonatorCoeff X)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (nearOneResonatorCoeff_nonneg X n)]
        exact mul_le_of_le_one_right (nearOneResonatorCoeff_nonneg X n) (χ.norm_le_one n)

/-! ### Prime-Sum Asymptotics and Analysis of the Paper's Step Weight -/

/-- Exact Abel summation formula for `∑_{p ≤ X} (log p) / p ^ σ` in terms of `Chebyshev.theta`
for `X ≥ 2`. -/
private lemma sum_prime_log_div_rpow_eq {X : ℝ} (hX : 2 ≤ X) (σ : ℝ) :
    ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ =
      Chebyshev.theta X * X ^ (-σ) +
        σ * ∫ t in (2 : ℝ)..X, Chebyshev.theta t * t ^ (-σ - 1) := by
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n : ℕ ↦ Real.log n)
  have ha0 : a 0 = 0 := by simp [a, Nat.not_prime_zero]
  have ha1 : a 1 = 0 := by simp [a, Nat.not_prime_one]
  have hsum_theta : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [a, Set.indicator_apply]
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) X,
      HasDerivAt (fun u : ℝ ↦ u ^ (-σ)) (-σ * t ^ (-σ - 1)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact Real.hasDerivAt_rpow_const (Or.inl ht0)
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) X, DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (-σ)) t :=
    fun t ht ↦ (hderiv t ht).differentiableAt
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ u ^ (-σ))) (Set.Icc (2 : ℝ) X) := by
    refine (ContinuousOn.integrableOn_Icc ?_).congr_fun
      (fun t ht ↦ ((hderiv t ht).deriv).symm) measurableSet_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const t (-σ - 1)
      (Or.inl ht0))).continuousWithinAt
  have habel := sum_mul_eq_sub_integral_mul₁ a ha0 ha1 X hf_diff hf_int
  have hlhs : ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ =
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, (k : ℝ) ^ (-σ) * a k := by
    have hiic : Finset.Iic ⌊X⌋₊ = Finset.Icc 0 ⌊X⌋₊ := by ext k; simp
    rw [hiic, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.Prime
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.pos
      simp only [a, Set.indicator_of_mem (Set.mem_ofPred.mpr hk), hk, ↓reduceIte]
      rw [Real.rpow_neg hk_pos.le, div_eq_mul_inv, mul_comm]
    · simp [a, hk]
  rw [hlhs, habel, hsum_theta X, ← intervalIntegral.integral_of_le hX]
  have hint_eq : ∫ t in (2 : ℝ)..X,
      deriv (fun u : ℝ ↦ u ^ (-σ)) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k =
      (-σ) * ∫ t in (2 : ℝ)..X, Chebyshev.theta t * t ^ (-σ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    rw [(hderiv t ht).deriv, hsum_theta t]
    ring
  rw [hint_eq]
  ring

/-- Elementary Lipschitz bound `|Real.exp y - 1| ≤ Real.exp 1 * |y|` for `|y| ≤ 1`. -/
private lemma abs_exp_sub_one_le_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    |Real.exp y - 1| ≤ Real.exp 1 * |y| := by
  have hy_bounds := abs_le.mp hy
  rcases le_or_gt 0 y with hnn | hneg
  · have h1 : 0 ≤ Real.exp y - 1 := by linarith [Real.add_one_le_exp y]
    have h2 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h3 : (1 - y) * Real.exp y ≤ 1 := by
      calc (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos y).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h4 : Real.exp y - 1 ≤ y * Real.exp y := by linarith
    have hexp_le : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.mpr hy_bounds.2
    rw [abs_of_nonneg h1, abs_of_nonneg hnn]
    calc Real.exp y - 1 ≤ y * Real.exp y := h4
      _ ≤ y * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le hnn
      _ = Real.exp 1 * y := mul_comm _ _
  · have h1 : Real.exp y - 1 ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr hneg.le)
    have h2 : 1 - Real.exp y ≤ -y := by linarith [Real.add_one_le_exp y]
    have h1_le_e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [abs_of_nonpos h1, abs_of_neg hneg, neg_sub]
    calc 1 - Real.exp y ≤ 1 * (-y) := by linarith
      _ ≤ Real.exp 1 * (-y) := mul_le_mul_of_nonneg_right h1_le_e (by linarith)

private lemma intervalIntegrable_theta_mul_rpow {X : ℝ} (hX : 2 ≤ X) (σ : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t * t ^ (-σ - 1)) volume 2 X := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX]
  have h_eq : (fun t : ℝ ↦ Chebyshev.theta t * t ^ (-σ - 1)) =
      fun t : ℝ ↦ t ^ (-σ - 1) *
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
          Set.indicator (Set.ofPred Nat.Prime) (fun n : ℕ ↦ Real.log n) k := by
    ext t
    rw [mul_comm, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Set.indicator_apply]
  rw [h_eq]
  refine integrableOn_mul_sum_Icc _ (by norm_num) (ContinuousOn.integrableOn_Icc fun t ht ↦ ?_)
  exact (Real.continuousAt_rpow_const t (-σ - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt

private lemma abs_integral_theta_sub_self_mul_rpow_le {C_θ σ X : ℝ} (hC_θ : 0 < C_θ)
    (htheta : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ C_θ * x / (Real.log x) ^ 2)
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hX : 2 ≤ X) :
    |σ * ∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)| ≤
      (C_θ / Real.log 2) * X ^ (1 - σ) := by
  rcases hσ with ⟨hσ_nn, hσ_lt1⟩
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  have hX_pos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hint_theta := intervalIntegrable_theta_mul_rpow hX σ
  have hint_main : IntervalIntegrable (fun t : ℝ ↦ t * t ^ (-σ - 1)) volume 2 X := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    exact (continuousAt_id.mul (Real.continuousAt_rpow_const t (-σ - 1)
      (Or.inl (by linarith [ht.1])))).continuousWithinAt
  have hint_diff : IntervalIntegrable
      (fun t : ℝ ↦ (Chebyshev.theta t - t) * t ^ (-σ - 1)) volume 2 X :=
    (hint_theta.sub hint_main).congr fun _ _ ↦ by ring
  have hint_maj : IntervalIntegrable
      (fun t : ℝ ↦ C_θ * X ^ (1 - σ) * (1 / (t * (Real.log t) ^ 2))) volume 2 X := by
    refine (ContinuousOn.intervalIntegrable fun t ht ↦ ?_).const_mul _
    rw [Set.uIcc_of_le hX] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
      (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).continuousWithinAt
  have hpt : ∀ t ∈ Set.Icc (2 : ℝ) X,
      |(Chebyshev.theta t - t) * t ^ (-σ - 1)| ≤
        C_θ * X ^ (1 - σ) * (1 / (t * (Real.log t) ^ 2)) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have ht_rpow : t * t ^ (-σ - 1) = t ^ (1 - σ) * t⁻¹ := by
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
      ring_nf
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    calc |Chebyshev.theta t - t| * t ^ (-σ - 1)
        ≤ (C_θ * t / (Real.log t) ^ 2) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right (htheta t ht.1) (Real.rpow_nonneg ht_pos.le _)
      _ = C_θ * (t * t ^ (-σ - 1)) / (Real.log t) ^ 2 := by ring
      _ = C_θ * t ^ (1 - σ) * (1 / (t * (Real.log t) ^ 2)) := by
          rw [ht_rpow]; field_simp [ht_pos.ne', hlogt_pos.ne']
      _ ≤ C_θ * X ^ (1 - σ) * (1 / (t * (Real.log t) ^ 2)) := by
          gcongr; exact ht.2
  have hint_inv_t_log : ∫ t in (2 : ℝ)..X, 1 / (t * (Real.log t) ^ 2) =
      (Real.log 2)⁻¹ - (Real.log X)⁻¹ := by
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) X,
        HasDerivAt (fun u : ℝ ↦ -(Real.log u)⁻¹) (1 / (t * (Real.log t) ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hX] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      refine ((Real.hasDerivAt_log ht0).inv hlogt).neg.congr_deriv ?_
      field_simp [ht0, hlogt]
    have hint_base : IntervalIntegrable
        (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) volume 2 X := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hX] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact (continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).continuousWithinAt
    linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_base]
  rw [abs_mul, abs_of_nonneg hσ_nn]
  have hint_le : |∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)| ≤
      (C_θ / Real.log 2) * X ^ (1 - σ) := by
    calc |∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)|
        ≤ ∫ t in (2 : ℝ)..X, |(Chebyshev.theta t - t) * t ^ (-σ - 1)| :=
          intervalIntegral.abs_integral_le_integral_abs hX
      _ ≤ ∫ t in (2 : ℝ)..X, C_θ * X ^ (1 - σ) * (1 / (t * (Real.log t) ^ 2)) :=
          intervalIntegral.integral_mono_on hX hint_diff.abs hint_maj hpt
      _ = C_θ * X ^ (1 - σ) * ∫ t in (2 : ℝ)..X, 1 / (t * (Real.log t) ^ 2) :=
          intervalIntegral.integral_const_mul _ _
      _ = C_θ * X ^ (1 - σ) * ((Real.log 2)⁻¹ - (Real.log X)⁻¹) := by rw [hint_inv_t_log]
      _ ≤ C_θ * X ^ (1 - σ) * (Real.log 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [inv_pos.mpr hlogX_pos]
      _ = (C_θ / Real.log 2) * X ^ (1 - σ) := by ring
  calc σ * |∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)|
      ≤ 1 * ((C_θ / Real.log 2) * X ^ (1 - σ)) :=
        mul_le_mul hσ_lt1.le hint_le (abs_nonneg _) zero_le_one
    _ = (C_θ / Real.log 2) * X ^ (1 - σ) := one_mul _

/-- Uniform prime-sum asymptotic for `∑_{p ≤ X} (log p) / p ^ σ` across all `σ ∈ [0, 1)` and
`X ≥ 2`, with remainder `O(X ^ (1 - σ))` free of any `(1 - σ)⁻¹` loss. -/
theorem exists_abs_sum_prime_log_div_rpow_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, σ ∈ Set.Ico (0 : ℝ) 1 → ∀ X : ℝ, 2 ≤ X →
      |(∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ) -
        (X ^ (1 - σ) - 1) / (1 - σ)| ≤ C * X ^ (1 - σ) := by
  obtain ⟨C_θ, hC_θ, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := 5 + C_θ / (Real.log 2) ^ 2 + C_θ / Real.log 2
  refine ⟨C, by positivity, fun σ hσ X hX ↦ ?_⟩
  rcases hσ with ⟨hσ_nn, hσ_lt1⟩
  have h1σ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  have h1σ_le1 : 1 - σ ≤ 1 := by linarith
  have hX_pos : 0 < X := by linarith
  have h1_le_Xrpow : (1 : ℝ) ≤ X ^ (1 - σ) := Real.one_le_rpow (by linarith) h1σ_pos.le
  rw [sum_prime_log_div_rpow_eq hX σ]
  have hint_theta := intervalIntegrable_theta_mul_rpow hX σ
  have hint_main : IntervalIntegrable (fun t : ℝ ↦ t * t ^ (-σ - 1)) volume 2 X := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX] at ht
    exact (continuousAt_id.mul (Real.continuousAt_rpow_const t (-σ - 1)
      (Or.inl (by linarith [ht.1])))).continuousWithinAt
  have hint_main_eq : ∫ t in (2 : ℝ)..X, t * t ^ (-σ - 1) =
      (X ^ (1 - σ) - (2 : ℝ) ^ (1 - σ)) / (1 - σ) := by
    have hcongr : ∫ t in (2 : ℝ)..X, t * t ^ (-σ - 1) = ∫ t in (2 : ℝ)..X, t ^ (-σ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hX] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]
      ring_nf
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) X,
        HasDerivAt (fun u : ℝ ↦ u ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
      intro t ht
      rw [Set.uIcc_of_le hX] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl ht0)).div_const (1 - σ)).congr_deriv
        ?_
      have hsub : 1 - σ - 1 = -σ := by ring
      rw [hsub, mul_div_cancel_left₀ _ h1σ_pos.ne']
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ t ^ (-σ)) volume 2 X := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hX] at ht
      exact (Real.continuousAt_rpow_const t (-σ)
        (Or.inl (by linarith [ht.1]))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_rpow, sub_div]
  have hX_rpow : X * X ^ (-σ) = X ^ (1 - σ) := by
    nth_rw 1 [← Real.rpow_one X]
    rw [← Real.rpow_add hX_pos, sub_eq_add_neg]
  have hid : Chebyshev.theta X * X ^ (-σ) +
        σ * (∫ t in (2 : ℝ)..X, Chebyshev.theta t * t ^ (-σ - 1)) -
        (X ^ (1 - σ) - 1) / (1 - σ) =
      ((1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ) + (2 : ℝ) ^ (1 - σ)) +
        (Chebyshev.theta X - X) * X ^ (-σ) +
        σ * ∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1) := by
    have hsplit : ∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1) =
        (∫ t in (2 : ℝ)..X, Chebyshev.theta t * t ^ (-σ - 1)) -
          ∫ t in (2 : ℝ)..X, t * t ^ (-σ - 1) := by
      rw [← intervalIntegral.integral_sub hint_theta hint_main]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsplit, hint_main_eq]
    field_simp [h1σ_pos.ne']
    linear_combination (1 - σ) * hX_rpow
  rw [hid]
  have hbd1 : |(1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ) + (2 : ℝ) ^ (1 - σ)| ≤ 5 * X ^ (1 - σ) := by
    have h2_le : (2 : ℝ) ^ (1 - σ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - σ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two h1σ_le1
        _ = 2 := Real.rpow_one 2
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have hquot : |(1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ)| ≤ 3 := by
      set y : ℝ := (1 - σ) * Real.log 2
      have hy_pos : 0 < y := mul_pos h1σ_pos hlog2_pos
      have hexp_y : Real.exp y = (2 : ℝ) ^ (1 - σ) := by
        rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
      have h1 : 0 ≤ (2 : ℝ) ^ (1 - σ) - 1 := by
        rw [← hexp_y]; linarith [Real.add_one_le_exp y, hy_pos]
      have h2 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
      have h3 : (1 - y) * Real.exp y ≤ 1 := by
        calc (1 - y) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos y).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h4 : (2 : ℝ) ^ (1 - σ) - 1 ≤ y * (2 : ℝ) ^ (1 - σ) := by
        rw [← hexp_y]; linarith
      rw [abs_div, abs_sub_comm, abs_of_nonneg h1, abs_of_pos h1σ_pos, div_le_iff₀ h1σ_pos]
      have hy_le : y ≤ 1 - σ := by dsimp only [y]; nlinarith
      nlinarith [Real.rpow_pos_of_pos zero_lt_two (1 - σ)]
    have h2_abs : |(2 : ℝ) ^ (1 - σ)| ≤ 2 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
      exact h2_le
    calc |(1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ) + (2 : ℝ) ^ (1 - σ)|
        ≤ |(1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ)| + |(2 : ℝ) ^ (1 - σ)| := abs_add_le _ _
      _ ≤ 5 * 1 := by linarith
      _ ≤ 5 * X ^ (1 - σ) := mul_le_mul_of_nonneg_left h1_le_Xrpow (by norm_num)
  have hbd2 : |(Chebyshev.theta X - X) * X ^ (-σ)| ≤
      (C_θ / (Real.log 2) ^ 2) * X ^ (1 - σ) := by
    have hlog2_le_X : Real.log 2 ≤ Real.log X := Real.log_le_log zero_lt_two hX
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hX_pos _)]
    calc |Chebyshev.theta X - X| * X ^ (-σ)
        ≤ (C_θ * X / (Real.log X) ^ 2) * X ^ (-σ) :=
          mul_le_mul_of_nonneg_right (htheta X hX) (Real.rpow_nonneg hX_pos.le _)
      _ = C_θ * (X * X ^ (-σ)) / (Real.log X) ^ 2 := by ring
      _ = (C_θ / (Real.log X) ^ 2) * X ^ (1 - σ) := by rw [hX_rpow]; ring
      _ ≤ (C_θ / (Real.log 2) ^ 2) * X ^ (1 - σ) := by gcongr
  have hbd3 := abs_integral_theta_sub_self_mul_rpow_le hC_θ htheta ⟨hσ_nn, hσ_lt1⟩ hX
  have htri : |((1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ) + (2 : ℝ) ^ (1 - σ)) +
      (Chebyshev.theta X - X) * X ^ (-σ) +
      σ * ∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)| ≤
      |(1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ) + (2 : ℝ) ^ (1 - σ)| +
        |(Chebyshev.theta X - X) * X ^ (-σ)| +
        |σ * ∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |((1 - (2 : ℝ) ^ (1 - σ)) / (1 - σ) + (2 : ℝ) ^ (1 - σ)) +
          (Chebyshev.theta X - X) * X ^ (-σ) +
          σ * ∫ t in (2 : ℝ)..X, (Chebyshev.theta t - t) * t ^ (-σ - 1)|
      ≤ 5 * X ^ (1 - σ) + (C_θ / (Real.log 2) ^ 2) * X ^ (1 - σ) +
          (C_θ / Real.log 2) * X ^ (1 - σ) :=
        htri.trans (add_le_add (add_le_add hbd1 hbd2) hbd3)
    _ = C * X ^ (1 - σ) := by dsimp only [C]; ring

/-- Chebyshev upper bound for the smooth prime-cutoff correction
`X⁻¹ * ∑_{p ≤ X} p ^ (1 - σ) * log p ≤ log 4 * X ^ (1 - σ)` when `σ ≤ 1` and `X > 0`. -/
theorem sum_prime_rpow_one_sub_mul_log_div_le {X σ : ℝ} (hX : 0 < X) (hσ : σ ≤ 1) :
    (1 / X) * (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (p : ℝ) ^ (1 - σ) * Real.log p) ≤
      Real.log 4 * X ^ (1 - σ) := by
  have h1σ_nn : 0 ≤ 1 - σ := sub_nonneg.mpr hσ
  rw [filter_prime_Iic_eq_primesLE]
  have hsum_le : ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ (1 - σ) * Real.log p ≤
      X ^ (1 - σ) * Chebyshev.theta X := by
    rw [Chebyshev.theta_eq_sum_primesLE, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le : (p : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hp)).trans (Nat.floor_le hX.le)
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (Nat.one_le_cast.mpr hp_pr.one_le)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg p) hp_le h1σ_nn) hlog_nn
  calc (1 / X) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, (p : ℝ) ^ (1 - σ) * Real.log p
      ≤ (1 / X) * (X ^ (1 - σ) * Chebyshev.theta X) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (1 / X) * (X ^ (1 - σ) * (Real.log 4 * X)) := by
        gcongr
        exact Chebyshev.theta_le_log4_mul_x hX.le
    _ = Real.log 4 * X ^ (1 - σ) := by field_simp [hX.ne']

private lemma rpow_nearOne_estimates {A B_κ L₂ L₃ κ X : ℝ} (hA : 0 < A) (hB : 0 ≤ B_κ)
    (hL₂ : 2 ≤ L₂) (hL₃ : 1 ≤ L₃) (hX : 3 ≤ X) (hσ_lt1 : 1 - A / L₂ < 1)
    (hlogκ : |Real.log κ| ≤ B_κ) (hlogX : Real.log X = L₂ + L₃ + Real.log κ)
    (hL₃_eq : L₃ = Real.log L₂) (hsq : (2 * A * (1 + B_κ)) ^ 2 ≤ L₂) :
    let σ : ℝ := 1 - A / L₂
    X ^ (1 - σ) ≤ Real.exp (A + 1) ∧
      |(X ^ (1 - σ) - 1) / (1 - σ) - (Real.exp A - 1) / A * L₂| ≤
        Real.exp (A + 1) * (1 + B_κ) * L₃ ∧
      0 ≤ 1 - X ^ (σ - 1) ∧ 1 - X ^ (σ - 1) ≤ 1 ∧
      |X ^ (σ - 1) - Real.exp (-A)| ≤
        Real.exp (1 - A) * A * (1 + B_κ) * (L₃ / L₂) := by
  intro σ
  have hL₂_pos : 0 < L₂ := by linarith
  have hX_pos : 0 < X := by linarith
  set δ : ℝ := A * (L₃ + Real.log κ) / L₂
  have hδ_abs_num : |L₃ + Real.log κ| ≤ (1 + B_κ) * L₃ := by
    calc |L₃ + Real.log κ| ≤ |L₃| + |Real.log κ| := abs_add_le _ _
      _ = L₃ + |Real.log κ| := by rw [abs_of_pos (by linarith)]
      _ ≤ L₃ + B_κ * 1 := by linarith
      _ ≤ L₃ + B_κ * L₃ := by gcongr
      _ = (1 + B_κ) * L₃ := by ring
  have hδ_abs_le : |δ| ≤ A * (1 + B_κ) * (L₃ / L₂) := by
    dsimp only [δ]
    rw [abs_div, abs_mul, abs_of_pos hA, abs_of_pos hL₂_pos]
    calc A * |L₃ + Real.log κ| / L₂
        ≤ A * ((1 + B_κ) * L₃) / L₂ := by gcongr
      _ = A * (1 + B_κ) * (L₃ / L₂) := by ring
  have hδ_le1 : |δ| ≤ 1 := by
    have hsqrt_pos : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr hL₂_pos
    have hL₃_le_sqrt : L₃ ≤ 2 * Real.sqrt L₂ := by
      have h1 : Real.log (Real.sqrt L₂) ≤ Real.sqrt L₂ := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
      rw [Real.log_sqrt hL₂_pos.le, ← hL₃_eq] at h1
      linarith
    have hsqrt_ge : 2 * A * (1 + B_κ) ≤ Real.sqrt L₂ := by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hratio : L₃ / L₂ ≤ 2 / Real.sqrt L₂ := by
      rw [div_le_div_iff₀ hL₂_pos hsqrt_pos]
      calc L₃ * Real.sqrt L₂
          ≤ (2 * Real.sqrt L₂) * Real.sqrt L₂ :=
            mul_le_mul_of_nonneg_right hL₃_le_sqrt hsqrt_pos.le
        _ = 2 * (Real.sqrt L₂ * Real.sqrt L₂) := by ring
        _ = 2 * L₂ := by rw [Real.mul_self_sqrt hL₂_pos.le]
    calc |δ| ≤ A * (1 + B_κ) * (L₃ / L₂) := hδ_abs_le
      _ ≤ A * (1 + B_κ) * (2 / Real.sqrt L₂) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 * A * (1 + B_κ)) / Real.sqrt L₂ := by ring
      _ ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt_ge
  have h1σ_eq : 1 - σ = A / L₂ := by dsimp only [σ]; ring
  have hXrpow_eq : X ^ (1 - σ) = Real.exp (A + δ) := by
    rw [Real.rpow_def_of_pos hX_pos, hlogX, h1σ_eq]
    congr 1; dsimp only [δ]; field_simp [hL₂_pos.ne']; ring
  have hXrpow_le : X ^ (1 - σ) ≤ Real.exp (A + 1) := by
    rw [hXrpow_eq]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hδ_le1).2])
  have hmain_diff : |(X ^ (1 - σ) - 1) / (1 - σ) - (Real.exp A - 1) / A * L₂| ≤
      Real.exp (A + 1) * (1 + B_κ) * L₃ := by
    have hid_diff : (X ^ (1 - σ) - 1) / (1 - σ) - (Real.exp A - 1) / A * L₂ =
        (Real.exp A / A * L₂) * (Real.exp δ - 1) := by
      rw [hXrpow_eq, h1σ_eq, Real.exp_add]; field_simp [hA.ne', hL₂_pos.ne']; ring
    rw [hid_diff, abs_mul, abs_of_pos (by positivity)]
    calc (Real.exp A / A * L₂) * |Real.exp δ - 1|
        ≤ (Real.exp A / A * L₂) * (Real.exp 1 * |δ|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_of_abs_le_one hδ_le1) (by positivity)
      _ ≤ (Real.exp A / A * L₂) * (Real.exp 1 * (A * (1 + B_κ) * (L₃ / L₂))) := by gcongr
      _ = (Real.exp A * Real.exp 1) * (1 + B_κ) * L₃ := by field_simp [hA.ne', hL₂_pos.ne']
      _ = Real.exp (A + 1) * (1 + B_κ) * L₃ := by rw [← Real.exp_add]
  have hXinv_bounds : 0 ≤ 1 - X ^ (σ - 1) ∧ 1 - X ^ (σ - 1) ≤ 1 := by
    have hle1 : X ^ (σ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [hσ_lt1])
    have hpos : 0 < X ^ (σ - 1) := Real.rpow_pos_of_pos hX_pos _
    exact ⟨by linarith, by linarith⟩
  have hXinv_diff : |X ^ (σ - 1) - Real.exp (-A)| ≤
      Real.exp (1 - A) * A * (1 + B_κ) * (L₃ / L₂) := by
    have hXinv_eq : X ^ (σ - 1) - Real.exp (-A) = Real.exp (-A) * (Real.exp (-δ) - 1) := by
      have hσ1 : σ - 1 = -(A / L₂) := by dsimp only [σ]; ring
      rw [Real.rpow_def_of_pos hX_pos, hlogX, hσ1]
      have hexp_arg' : (L₂ + L₃ + Real.log κ) * -(A / L₂) = -A + -δ := by
        dsimp only [δ]; field_simp [hL₂_pos.ne']; ring
      rw [hexp_arg', Real.exp_add]; ring
    have hnegδ_le1 : |-δ| ≤ 1 := by rwa [abs_neg]
    rw [hXinv_eq, abs_mul, abs_of_pos (Real.exp_pos (-A))]
    calc Real.exp (-A) * |Real.exp (-δ) - 1|
        ≤ Real.exp (-A) * (Real.exp 1 * |-δ|) :=
          mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_of_abs_le_one hnegδ_le1)
            (Real.exp_pos (-A)).le
      _ = Real.exp (1 - A) * |δ| := by
          rw [abs_neg, ← mul_assoc, ← Real.exp_add, show -A + 1 = 1 - A by ring]
      _ ≤ Real.exp (1 - A) * (A * (1 + B_κ) * (L₃ / L₂)) :=
          mul_le_mul_of_nonneg_left hδ_abs_le (Real.exp_pos _).le
      _ = Real.exp (1 - A) * A * (1 + B_κ) * (L₃ / L₂) := by ring
  exact ⟨hXrpow_le, hmain_diff, hXinv_bounds.1, hXinv_bounds.2, hXinv_diff⟩

/-- Shared parameter estimates for `L₂ = log(log u)`, `L₃ = log(log(log u))`, `σ = 1 - A / L₂`,
and `X = κ * log u * L₂` uniformly on `κ ∈ [κ₁, κ₂]`. -/
private lemma nearOneParam_bounds {A κ₁ κ₂ : ℝ} (hA : 0 < A) (hκ₁ : 0 < κ₁) (hκ₂ : κ₁ ≤ κ₂) :
    let B_κ : ℝ := |Real.log κ₁| + Real.log (κ₂ / κ₁)
    ∃ U₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ U₀ ∧
      ∀ u : ℝ, U₀ ≤ u → ∀ κ ∈ Set.Icc κ₁ κ₂,
        let L₂ : ℝ := Real.log (Real.log u)
        let L₃ : ℝ := Real.log (Real.log (Real.log u))
        let σ : ℝ := 1 - A / L₂
        let X : ℝ := κ * Real.log u * L₂
        1 ≤ L₃ ∧ 2 ≤ L₂ ∧ 3 ≤ X ∧ σ ∈ Set.Ico (0 : ℝ) 1 ∧
          X ^ (1 - σ) ≤ Real.exp (A + 1) ∧
          |(X ^ (1 - σ) - 1) / (1 - σ) - (Real.exp A - 1) / A * L₂| ≤
            Real.exp (A + 1) * (1 + B_κ) * L₃ ∧
          0 ≤ 1 - X ^ (σ - 1) ∧ 1 - X ^ (σ - 1) ≤ 1 ∧
          |X ^ (σ - 1) - Real.exp (-A)| ≤
            Real.exp (1 - A) * A * (1 + B_κ) * (L₃ / L₂) := by
  intro B_κ
  have h1_le_ratio : 1 ≤ κ₂ / κ₁ := (one_le_div hκ₁).mpr hκ₂
  have hB_nn : 0 ≤ B_κ := add_nonneg (abs_nonneg _) (Real.log_nonneg h1_le_ratio)
  set M₀ : ℝ :=
    max (Real.exp 1) (max (2 * A) (max (3 / κ₁) ((2 * A * (1 + B_κ)) ^ 2)))
  have hexp1_le_M₀ : Real.exp 1 ≤ M₀ := le_max_left _ _
  have h2A_le_M₀ : 2 * A ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h3κ_le_M₀ : 3 / κ₁ ≤ M₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsq_le_M₀ : (2 * A * (1 + B_κ)) ^ 2 ≤ M₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set U₀ : ℝ := Real.exp (Real.exp M₀)
  have hU₀_ge : Real.exp (Real.exp (Real.exp 1)) ≤ U₀ :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hexp1_le_M₀)
  refine ⟨U₀, hU₀_ge, fun u hu κ hκ ↦ ?_⟩
  intro L₂ L₃ σ X
  have hlogu_ge : Real.exp M₀ ≤ Real.log u := by
    have h1 := Real.log_le_log (Real.exp_pos _) hu
    rwa [Real.log_exp] at h1
  have hL₂_ge_M₀ : M₀ ≤ L₂ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hlogu_ge
    rwa [Real.log_exp] at h1
  have hL₂_ge_e : Real.exp 1 ≤ L₂ := hexp1_le_M₀.trans hL₂_ge_M₀
  have hL₂_ge2 : 2 ≤ L₂ := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_ge1 : 1 ≤ L₃ := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hL₂_ge_e
    rwa [Real.log_exp] at h1
  have hlogu_ge1 : 1 ≤ Real.log u := by
    have he1 : (1 : ℝ) ≤ Real.exp M₀ := Real.one_le_exp (by linarith [Real.exp_pos 1])
    exact he1.trans hlogu_ge
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ₁ hκ.1
  have hX_ge3 : 3 ≤ X := by
    calc (3 : ℝ) = κ₁ * 1 * (3 / κ₁) := by field_simp [hκ₁.ne']
      _ ≤ κ * Real.log u * L₂ := by
          refine mul_le_mul (mul_le_mul hκ.1 hlogu_ge1 zero_le_one hκ_pos.le)
            (h3κ_le_M₀.trans hL₂_ge_M₀) (by positivity) (by positivity)
  have hσ_mem : σ ∈ Set.Ico (0 : ℝ) 1 := by
    have hAL₂_pos : 0 < A / L₂ := div_pos hA hL₂_pos
    have hAL₂_le : A / L₂ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hL₂_pos zero_lt_two]
      linarith [h2A_le_M₀.trans hL₂_ge_M₀]
    exact ⟨by linarith, by linarith⟩
  have hlogκ_abs : |Real.log κ| ≤ B_κ := by
    have hκ_eq : κ = κ₁ * (κ / κ₁) := by field_simp [hκ₁.ne']
    have hratio_ge1 : 1 ≤ κ / κ₁ := (one_le_div hκ₁).mpr hκ.1
    have hratio_le : κ / κ₁ ≤ κ₂ / κ₁ := div_le_div_of_nonneg_right hκ.2 hκ₁.le
    have hlog_nn : 0 ≤ Real.log (κ / κ₁) := Real.log_nonneg hratio_ge1
    have hlog_le : Real.log (κ / κ₁) ≤ Real.log (κ₂ / κ₁) :=
      Real.log_le_log (by positivity) hratio_le
    have hlog_add : Real.log κ = Real.log κ₁ + Real.log (κ / κ₁) := by
      conv_lhs => rw [hκ_eq]
      exact Real.log_mul hκ₁.ne' (by positivity)
    rw [hlog_add]
    calc |Real.log κ₁ + Real.log (κ / κ₁)|
        ≤ |Real.log κ₁| + |Real.log (κ / κ₁)| := abs_add_le _ _
      _ = |Real.log κ₁| + Real.log (κ / κ₁) := by rw [abs_of_nonneg hlog_nn]
      _ ≤ |Real.log κ₁| + Real.log (κ₂ / κ₁) := by linarith
  have hlogX : Real.log X = L₂ + L₃ + Real.log κ := by
    have h1 : κ * Real.log u ≠ 0 := mul_ne_zero hκ_pos.ne' (by linarith)
    dsimp only [X, L₂, L₃]
    rw [Real.log_mul h1 hL₂_pos.ne', Real.log_mul hκ_pos.ne' (by linarith)]
    ring
  have hest := rpow_nearOne_estimates hA hB_nn hL₂_ge2 hL₃_ge1 hX_ge3 hσ_mem.2 hlogκ_abs hlogX
    rfl (hsq_le_M₀.trans hL₂_ge_M₀)
  exact ⟨hL₃_ge1, hL₂_ge2, hX_ge3, hσ_mem, hest⟩

/-- Uniform prime-sum asymptotic for `nearOneResonatorCoeff`: for fixed `A > 0` and
`0 < κ₁ ≤ κ₂`, at `σ = 1 - A / log_2 u` and `X = κ * log u * log_2 u` with `κ ∈ [κ₁, κ₂]`,
`∑_{p ≤ X} (log p / p ^ σ) * nearOneResonatorCoeff X p = (e ^ A - 1) / A * log_2 u + O(log_3 u)`.
-/
theorem exists_abs_sum_prime_nearOneResonatorCoeff_sub_le
    {A κ₁ κ₂ : ℝ} (hA : 0 < A) (hκ₁ : 0 < κ₁) (hκ₂ : κ₁ ≤ κ₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ U₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ U₀ ∧
      ∀ u : ℝ, U₀ ≤ u → ∀ κ ∈ Set.Icc κ₁ κ₂,
        let L₂ : ℝ := Real.log (Real.log u)
        let L₃ : ℝ := Real.log (Real.log (Real.log u))
        let σ : ℝ := 1 - A / L₂
        let X : ℝ := κ * Real.log u * L₂
        |(∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
            (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) -
          (Real.exp A - 1) / A * L₂| ≤ C * L₃ := by
  obtain ⟨C₀, hC₀, hpsum⟩ := exists_abs_sum_prime_log_div_rpow_sub_le
  set B_κ : ℝ := |Real.log κ₁| + Real.log (κ₂ / κ₁)
  have hB_nn : 0 ≤ B_κ := add_nonneg (abs_nonneg _) (Real.log_nonneg ((one_le_div hκ₁).mpr hκ₂))
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨U₀, hU₀, hparam⟩ := nearOneParam_bounds hA hκ₁ hκ₂
  set C : ℝ := (C₀ + Real.log 4) * Real.exp (A + 1) + Real.exp (A + 1) * (1 + B_κ)
  refine ⟨C, by positivity, U₀, hU₀, fun u hu κ hκ ↦ ?_⟩
  intro L₂ L₃ σ X
  obtain ⟨hL₃_ge1, _, hX_ge3, hσ_mem, hXrpow_le, hmain_diff, _, _, _⟩ := hparam u hu κ hκ
  have hX_pos : 0 < X := by linarith
  have hX_ge2 : 2 ≤ X := by linarith
  have hsum_split : ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
      (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p =
      (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ) -
        (1 / X) * ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (p : ℝ) ^ (1 - σ) * Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pr.pos
    have hp_le : (p : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
        (Nat.floor_le hX_pos.le)
    rw [nearOneResonatorCoeff_prime X hp_pr, ite_eq_left hp_le]
    have hp_rpow : (p : ℝ) / (p : ℝ) ^ σ = (p : ℝ) ^ (1 - σ) := by
      nth_rw 1 [← Real.rpow_one (p : ℝ)]
      rw [← Real.rpow_sub hp_pos]
    calc (Real.log p / (p : ℝ) ^ σ) * (1 - (p : ℝ) / X)
        = Real.log p / (p : ℝ) ^ σ - (1 / X) * (((p : ℝ) / (p : ℝ) ^ σ) * Real.log p) := by ring
      _ = Real.log p / (p : ℝ) ^ σ - (1 / X) * ((p : ℝ) ^ (1 - σ) * Real.log p) := by
          rw [hp_rpow]
  rw [hsum_split]
  have hcorr_nn : 0 ≤ (1 / X) * ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
      (p : ℝ) ^ (1 - σ) * Real.log p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
        (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_filter.mp hp).2.one_le)))
  have hcorr_le : |(1 / X) * ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
      (p : ℝ) ^ (1 - σ) * Real.log p| ≤ Real.log 4 * X ^ (1 - σ) := by
    rw [abs_of_nonneg hcorr_nn]
    exact sum_prime_rpow_one_sub_mul_log_div_le hX_pos hσ_mem.2.le
  have herr1 : |(∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ) -
      (X ^ (1 - σ) - 1) / (1 - σ)| ≤ C₀ * X ^ (1 - σ) :=
    hpsum σ hσ_mem X hX_ge2
  have hXrpow_L₃ : X ^ (1 - σ) ≤ Real.exp (A + 1) * L₃ := by
    calc X ^ (1 - σ) ≤ Real.exp (A + 1) * 1 := by linarith
      _ ≤ Real.exp (A + 1) * L₃ := mul_le_mul_of_nonneg_left hL₃_ge1 (Real.exp_pos _).le
  set S₁ := ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ
  set S₂ := (1 / X) * ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (p : ℝ) ^ (1 - σ) * Real.log p
  set M₁ := (X ^ (1 - σ) - 1) / (1 - σ)
  set M₀_val := (Real.exp A - 1) / A * L₂
  have htri : |(S₁ - S₂) - M₀_val| ≤ |S₁ - M₁| + |S₂| + |M₁ - M₀_val| := by
    calc |(S₁ - S₂) - M₀_val| = |(S₁ - M₁) - S₂ + (M₁ - M₀_val)| := by ring_nf
      _ ≤ |(S₁ - M₁) - S₂| + |M₁ - M₀_val| := abs_add_le _ _
      _ ≤ |S₁ - M₁| + |S₂| + |M₁ - M₀_val| := add_le_add (abs_sub _ _) le_rfl
  calc |(S₁ - S₂) - M₀_val|
      ≤ C₀ * X ^ (1 - σ) + Real.log 4 * X ^ (1 - σ) + Real.exp (A + 1) * (1 + B_κ) * L₃ :=
        htri.trans (add_le_add (add_le_add herr1 hcorr_le) hmain_diff)
    _ = (C₀ + Real.log 4) * X ^ (1 - σ) + Real.exp (A + 1) * (1 + B_κ) * L₃ := by ring
    _ ≤ (C₀ + Real.log 4) * (Real.exp (A + 1) * L₃) + Real.exp (A + 1) * (1 + B_κ) * L₃ := by
        gcongr
    _ = C * L₃ := by dsimp only [C]; ring

/-- Unadjusted step prime weight equal to `1 - X ^ (σ - 1)` for `(p : ℝ) ≤ X` and `0` otherwise. -/
@[expose] noncomputable def paperStepResonatorPrimeWeight (X σ : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) ≤ X then 1 - X ^ (σ - 1) else 0

theorem paperStepResonatorPrimeWeight_def (X σ : ℝ) (p : ℕ) :
    paperStepResonatorPrimeWeight X σ p = if (p : ℝ) ≤ X then 1 - X ^ (σ - 1) else 0 :=
  rfl

@[simp, grind =]
theorem paperStepResonatorPrimeWeight_of_le {X σ : ℝ} {p : ℕ} (h : (p : ℝ) ≤ X) :
    paperStepResonatorPrimeWeight X σ p = 1 - X ^ (σ - 1) :=
  ite_eq_left h

@[simp, grind =]
theorem paperStepResonatorPrimeWeight_of_gt {X σ : ℝ} {p : ℕ} (h : X < (p : ℝ)) :
    paperStepResonatorPrimeWeight X σ p = 0 :=
  ite_eq_right (not_le.mpr h)

/-- True asymptotic for the prime sum weighted by `paperStepResonatorPrimeWeight`: at
`σ = 1 - A / log_2 T` and `X = κ * log T * log_2 T`, the sum equals
`((e ^ A - 1) * (1 - e ^ (-A)) / A) * log_2 T + O(log_3 T)`. -/
theorem exists_abs_sum_prime_paperStepResonatorPrimeWeight_sub_le
    {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        let L₂ : ℝ := Real.log (Real.log T)
        let L₃ : ℝ := Real.log (Real.log (Real.log T))
        let σ : ℝ := 1 - A / L₂
        let X : ℝ := κ * Real.log T * L₂
        |(∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
            (Real.log p / (p : ℝ) ^ σ) * paperStepResonatorPrimeWeight X σ p) -
          (Real.exp A - 1) * (1 - Real.exp (-A)) / A * L₂| ≤ C * L₃ := by
  obtain ⟨C₀, hC₀, hpsum⟩ := exists_abs_sum_prime_log_div_rpow_sub_le
  set B_κ : ℝ := |Real.log κ| + Real.log (κ / κ)
  have hB_nn : 0 ≤ B_κ := add_nonneg (abs_nonneg _) (Real.log_nonneg ((one_le_div hκ).mpr le_rfl))
  obtain ⟨T₀, hT₀, hparam⟩ := nearOneParam_bounds hA hκ le_rfl
  have hexpA_gt1 : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA
  set C₁ : ℝ := C₀ * Real.exp (A + 1) + Real.exp (A + 1) * (1 + B_κ)
  set C₂ : ℝ := (Real.exp A - 1) * Real.exp (1 - A) * (1 + B_κ)
  set C : ℝ := C₁ + C₂
  refine ⟨C, by positivity, T₀, hT₀, fun T hT ↦ ?_⟩
  intro L₂ L₃ σ X
  obtain ⟨hL₃_ge1, hL₂_ge2, hX_ge3, hσ_mem, hXrpow_le, hmain_diff, h1X_nn, h1X_le1, hXinv_diff⟩ :=
    hparam T hT κ ⟨le_rfl, le_rfl⟩
  have hL₂_pos : 0 < L₂ := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_ge2 : 2 ≤ X := by linarith
  have hsum_fac : ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
      (Real.log p / (p : ℝ) ^ σ) * paperStepResonatorPrimeWeight X σ p =
      (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ) *
        (1 - X ^ (σ - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_le : (p : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans
        (Nat.floor_le hX_pos.le)
    rw [paperStepResonatorPrimeWeight_of_le hp_le]
  rw [hsum_fac]
  set S_p := ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) ^ σ
  set M := (Real.exp A - 1) / A * L₂
  have hS_p_M : |S_p - M| ≤ C₁ * L₃ := by
    have h1 := hpsum σ hσ_mem X hX_ge2
    have hX_L₃ : X ^ (1 - σ) ≤ Real.exp (A + 1) * L₃ := by
      calc X ^ (1 - σ) ≤ Real.exp (A + 1) * 1 := by linarith
        _ ≤ Real.exp (A + 1) * L₃ := mul_le_mul_of_nonneg_left hL₃_ge1 (Real.exp_pos _).le
    calc |S_p - M|
        = |(S_p - (X ^ (1 - σ) - 1) / (1 - σ)) +
            ((X ^ (1 - σ) - 1) / (1 - σ) - M)| := by ring_nf
      _ ≤ |S_p - (X ^ (1 - σ) - 1) / (1 - σ)| +
            |(X ^ (1 - σ) - 1) / (1 - σ) - M| := abs_add_le _ _
      _ ≤ C₀ * X ^ (1 - σ) + Real.exp (A + 1) * (1 + B_κ) * L₃ := add_le_add h1 hmain_diff
      _ ≤ C₀ * (Real.exp (A + 1) * L₃) + Real.exp (A + 1) * (1 + B_κ) * L₃ := by gcongr
      _ = C₁ * L₃ := by dsimp only [C₁]; ring
  have hid : S_p * (1 - X ^ (σ - 1)) - (Real.exp A - 1) * (1 - Real.exp (-A)) / A * L₂ =
      (S_p - M) * (1 - X ^ (σ - 1)) + M * (Real.exp (-A) - X ^ (σ - 1)) := by
    dsimp only [M]; ring
  rw [hid]
  have hpart1 : |(S_p - M) * (1 - X ^ (σ - 1))| ≤ C₁ * L₃ := by
    rw [abs_mul, abs_of_nonneg h1X_nn]
    calc |S_p - M| * (1 - X ^ (σ - 1)) ≤ (C₁ * L₃) * 1 :=
          mul_le_mul hS_p_M h1X_le1 h1X_nn (by positivity)
      _ = C₁ * L₃ := mul_one _
  have hpart2 : |M * (Real.exp (-A) - X ^ (σ - 1))| ≤ C₂ * L₃ := by
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    rw [abs_mul, abs_of_pos hM_pos, abs_sub_comm]
    calc M * |X ^ (σ - 1) - Real.exp (-A)|
        ≤ ((Real.exp A - 1) / A * L₂) *
            (Real.exp (1 - A) * A * (1 + B_κ) * (L₃ / L₂)) :=
          mul_le_mul_of_nonneg_left hXinv_diff hM_pos.le
      _ = C₂ * L₃ := by
          dsimp only [C₂]
          field_simp [hA.ne', hL₂_pos.ne']
  calc |(S_p - M) * (1 - X ^ (σ - 1)) + M * (Real.exp (-A) - X ^ (σ - 1))|
      ≤ |(S_p - M) * (1 - X ^ (σ - 1))| + |M * (Real.exp (-A) - X ^ (σ - 1))| := abs_add_le _ _
    _ ≤ C₁ * L₃ + C₂ * L₃ := add_le_add hpart1 hpart2
    _ = C * L₃ := by dsimp only [C]; ring

/-- For every `A > 0`, `κ > 0`, and `C : ℝ`, the prime sum weighted by
`paperStepResonatorPrimeWeight` at `σ = 1 - A / log_2 T` and `X = κ * log T * log_2 T` is not
eventually bounded below by `(e ^ A - 1) / A * log_2 T - C * (log_2 T / log_3 T)`. -/
theorem not_eventually_sum_prime_paperStepResonatorPrimeWeight_ge
    {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) (C : ℝ) :
    ¬ ∀ᶠ T : ℝ in Filter.atTop,
      let L₂ : ℝ := Real.log (Real.log T)
      let L₃ : ℝ := Real.log (Real.log (Real.log T))
      let σ : ℝ := 1 - A / L₂
      let X : ℝ := κ * Real.log T * L₂
      (Real.exp A - 1) / A * L₂ - C * (L₂ / L₃) ≤
        ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Real.log p / (p : ℝ) ^ σ) * paperStepResonatorPrimeWeight X σ p := by
  intro hev
  obtain ⟨C₁, hC₁, T₀, hT₀, hupper⟩ :=
    exists_abs_sum_prime_paperStepResonatorPrimeWeight_sub_le hA hκ
  set c_gap : ℝ := (Real.exp A - 1) * Real.exp (-A) / A
  have hexpA_gt1 : 1 < Real.exp A := Real.one_lt_exp_iff.mpr hA
  have hc_gap_pos : 0 < c_gap := by
    dsimp only [c_gap]
    have hnum : 0 < Real.exp A - 1 := sub_pos.mpr hexpA_gt1
    positivity
  have hL₂_top : Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hL₃_top : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL₂_top
  have hratio_zero : Tendsto
      (fun T : ℝ ↦ C / Real.log (Real.log (Real.log T)) +
        C₁ * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun T : ℝ ↦ C / Real.log (Real.log (Real.log T))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL₃_top
    have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have ht2 : Tendsto
        (fun T : ℝ ↦ C₁ * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using (hlog_div.comp hL₂_top).const_mul C₁
    simpa only [add_zero] using ht1.add ht2
  have hev_small : ∀ᶠ T : ℝ in atTop,
      C / Real.log (Real.log (Real.log T)) +
        C₁ * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) < c_gap :=
    hratio_zero.eventually (gt_mem_nhds hc_gap_pos)
  obtain ⟨T, ⟨⟨hT_ge, hlow⟩, hsmall⟩⟩ :=
    ((eventually_ge_atTop T₀).and hev |>.and hev_small).exists
  set L₂ : ℝ := Real.log (Real.log T)
  set L₃ : ℝ := Real.log L₂
  have hT_eee : Real.exp (Real.exp (Real.exp 1)) ≤ T := hT₀.trans hT_ge
  have hL₂_ge_e : Real.exp 1 ≤ L₂ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hT_eee
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (Real.exp_pos 1) hL₂_ge_e
  have hL₃_pos : 0 < L₃ := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hL₂_ge_e
    rw [Real.log_exp] at h1
    linarith
  have hup := (le_abs_self _).trans (hupper T hT_ge)
  have hsum_le : ∑ p ∈ (Finset.Iic ⌊κ * Real.log T * L₂⌋₊).filter Nat.Prime,
      (Real.log p / (p : ℝ) ^ (1 - A / L₂)) *
        paperStepResonatorPrimeWeight (κ * Real.log T * L₂) (1 - A / L₂) p ≤
      (Real.exp A - 1) * (1 - Real.exp (-A)) / A * L₂ + C₁ * L₃ := by
    linarith
  have hcomb : c_gap * L₂ ≤ C * (L₂ / L₃) + C₁ * L₃ := by
    have hgap_id : (Real.exp A - 1) / A * L₂ -
        (Real.exp A - 1) * (1 - Real.exp (-A)) / A * L₂ = c_gap * L₂ := by
      dsimp only [c_gap]; ring
    linarith [hlow, hsum_le]
  have hlt : C * (L₂ / L₃) + C₁ * L₃ < c_gap * L₂ := by
    have hm := mul_lt_mul_of_pos_right hsmall hL₂_pos
    have hlhs_eq : (C / L₃ + C₁ * (L₃ / L₂)) * L₂ = C * (L₂ / L₃) + C₁ * L₃ := by
      field_simp [hL₂_pos.ne', hL₃_pos.ne']
    linarith
  linarith

end Papers.arxiv_2404_17250
