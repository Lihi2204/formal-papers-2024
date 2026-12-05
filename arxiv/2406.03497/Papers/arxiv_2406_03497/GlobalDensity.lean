module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03497.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Density and Rupture Dichotomy for Normalized Divisor Ratios

Global density and rupture results for the normalized generalized divisor function
$f_s(n) = \sigma_s(n) / n^s$:

* `eulerFactor`: the prime Euler factor $1 + (p^s - 1)^{-1}$, with positivity, strict
  bound $> 1$, antitonicity in $s > 0$, strict antitonicity in primes $p$, and convergence to $1$
  as $p \to \infty$ along primes.
* Divergence and convergence of prime Euler products: for $0 < s \le 1$, both the full Euler
  product $\prod_{i=1}^m (1 + (p_i^s - 1)^{-1})$ and every prime tail
  $\prod_{P \le p \le m} (1 + (p^s - 1)^{-1})$ diverge to $+\infty$; for $s > 1$, the Euler
  product is multipliable and converges to $\mathrm{Re} \zeta(s)$.
* Greedy finite prime product approximation: for $0 < s \le 1$, any $a > 1$ is approximated
  arbitrarily closely from below by finite prime Euler products
  $\prod_{i=1}^m (1 + (q_i^s - 1)^{-1})$.
* Uniform prime-power exponent approximation: for $0 < s$ and any nonempty finite set of primes
  $q_1 < \dots < q_m$, sufficiently large integer exponents $k_i > N$ make
  $f_s(\prod_{i=1}^m q_i^{k_i})$ arbitrarily close to $\prod_{i=1}^m (1 + (q_i^s - 1)^{-1})$
  from below.
* Global density for $0 < s \le 1$: for every $a \ge 1$ and $\varepsilon > 0$, infinitely many
  $n \ge 1$ satisfy $|f_s(n) - a| < \varepsilon$, so $\overline{R(f_s)} = [1, \infty)$.
* Strict upper bound and rupture dichotomy for $s > 0$: for $s > 1$ and $n \ge 1$,
  $f_s(n) < \mathrm{Re} \zeta(s)$ (in particular $f_2(n) < \pi^2 / 6$, with an explicit
  interior gap $(11/10, 10/9)$ omitted by $R(f_2)$), and for $s > 0$ loss of density in
  $[1, \infty)$ holds if and only if $s > 1$.

## Main declarations

- `Papers.arxiv_2406_03497.eulerFactor`,
  `Papers.arxiv_2406_03497.eulerFactor_def`,
  `Papers.arxiv_2406_03497.one_lt_eulerFactor`,
  `Papers.arxiv_2406_03497.eulerFactor_pos`,
  `Papers.arxiv_2406_03497.eulerFactor_eq_div`,
  `Papers.arxiv_2406_03497.eulerFactor_eq_one_sub_inv`,
  `Papers.arxiv_2406_03497.eulerFactor_antitone_s`,
  `Papers.arxiv_2406_03497.eulerFactor_strictAnti_p`,
  `Papers.arxiv_2406_03497.tendsto_eulerFactor_one`.
- `Papers.arxiv_2406_03497.tendsto_prod_eulerFactor_tail_atTop`,
  `Papers.arxiv_2406_03497.tendsto_prod_eulerFactor_atTop`,
  `Papers.arxiv_2406_03497.hasProd_eulerFactor`,
  `Papers.arxiv_2406_03497.multipliable_eulerFactor`,
  `Papers.arxiv_2406_03497.tendsto_prod_eulerFactor_zeta`.
- `Papers.arxiv_2406_03497.exists_primes_prod_eulerFactor_btwn`,
  `Papers.arxiv_2406_03497.exists_finset_primes_prod_eulerFactor_btwn`.
- `Papers.arxiv_2406_03497.exists_exp_finset_prime_pow_btwn`,
  `Papers.arxiv_2406_03497.exists_exp_prod_prime_pow_btwn`.
- `Papers.arxiv_2406_03497.global_density_infinite`,
  `Papers.arxiv_2406_03497.global_density`,
  `Papers.arxiv_2406_03497.closure_posDivisorRange_eq_Ici`.
- `Papers.arxiv_2406_03497.divisorRatio_lt_riemannZeta`,
  `Papers.arxiv_2406_03497.divisorRatio_two_lt_pi_sq_div_six`,
  `Papers.arxiv_2406_03497.divisorRatio_two_three`,
  `Papers.arxiv_2406_03497.divisorRatio_two_interior_rupture`,
  `Papers.arxiv_2406_03497.not_dense_posDivisorRange_iff`,
  `Papers.arxiv_2406_03497.closure_posDivisorRange_eq_Ici_iff`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`), Section 3,
  Lemma 2:
  `tendsto_prod_eulerFactor_atTop`, `tendsto_prod_eulerFactor_tail_atTop`,
  `multipliable_eulerFactor`, and `tendsto_prod_eulerFactor_zeta`.
- `main.tex`, Section 3, Lemma 3:
  `exists_primes_prod_eulerFactor_btwn` and `exists_finset_primes_prod_eulerFactor_btwn`.
- `main.tex`, Section 3, Lemma 4:
  `exists_exp_prod_prime_pow_btwn` and `exists_exp_finset_prime_pow_btwn`.
- `main.tex`, Section 3, Theorem 3: `global_density_infinite`, `global_density`, and
  `closure_posDivisorRange_eq_Ici`.
- `main.tex`, Section 3, Theorem 4: `divisorRatio_lt_riemannZeta`,
  `divisorRatio_two_lt_pi_sq_div_six`,
  `divisorRatio_two_interior_rupture`, `not_dense_posDivisorRange_iff`, and
  `closure_posDivisorRange_eq_Ici_iff`.

## Formalization Notes

- In `main.tex` (arXiv:2406.03497), Lemma 4 (`\label{lm4}`,
  lines 365–392) writes $f_s(q_1^{s k_1} q_2^{s k_2} \cdots q_m^{s k_m})$ with $s k_i$ in the
  prime exponents; since $s > 0$ is an arbitrary real parameter and $f_s$ takes positive integer
  arguments, $q_i^{s k_i}$ need not be an integer (for example $s = 1/2$, $q_1 = 2$, $k_1 = 1$).
  Following equations (3-1) and (3) of `main.tex`, `exists_exp_prod_prime_pow_btwn` and
  `exists_exp_finset_prime_pow_btwn` use integer exponents $q_i^{k_i}$.
- In `main.tex` (arXiv:2406.03497), Theorem 4 (`\label{thm3A}`,
  lines 419–421) omits the standing domain restriction $s > 0$ when stating that loss of density
  and ruptures are equivalent to $s > 1$; at $s = 0$, $f_0(n)$ equals the integer divisor count
  $d(n)$ and therefore fails to be dense in $[1, \infty)$ despite $s \le 1$. Both
  `not_dense_posDivisorRange_iff` and `closure_posDivisorRange_eq_Ici_iff` include the hypothesis
  `0 < s`. See `Papers/arxiv_2406_03497/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

open Filter
open scoped Topology

section EulerFactor

/-- The prime Euler factor $1 + \frac{1}{p^s - 1}$ for real exponent $s$ and natural number $p$. -/
noncomputable def eulerFactor (s : ℝ) (p : ℕ) : ℝ :=
  1 + 1 / ((p : ℝ) ^ s - 1)

/-- Definitional unfolding of `eulerFactor`. -/
theorem eulerFactor_def (s : ℝ) (p : ℕ) :
    eulerFactor s p = 1 + 1 / ((p : ℝ) ^ s - 1) :=
  rfl

/-- For $s > 0$ and prime $p$, the Euler factor satisfies $1 < 1 + (p^s - 1)^{-1}$. -/
theorem one_lt_eulerFactor {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    1 < eulerFactor s p := by
  rw [eulerFactor_def]
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hps_gt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp_gt hs
  have hsub_pos : (0 : ℝ) < (p : ℝ) ^ s - 1 := sub_pos.mpr hps_gt
  linarith [one_div_pos.mpr hsub_pos]

/-- For $s > 0$ and prime $p$, the Euler factor is positive. -/
theorem eulerFactor_pos {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    0 < eulerFactor s p :=
  zero_lt_one.trans (one_lt_eulerFactor hs hp)

/-- Ratio representation $1 + \frac{1}{p^s - 1} = \frac{p^s}{p^s - 1}$ for $s > 0$ and prime
$p$. -/
theorem eulerFactor_eq_div {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    eulerFactor s p = (p : ℝ) ^ s / ((p : ℝ) ^ s - 1) := by
  rw [eulerFactor_def]
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hsub_ne : (p : ℝ) ^ s - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_rpow hp_gt hs).ne'
  field_simp
  ring

/-- Inverse-difference representation $1 + \frac{1}{p^s - 1} = (1 - p^{-s})^{-1}$ for $s > 0$ and
prime $p$. -/
theorem eulerFactor_eq_one_sub_inv {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    eulerFactor s p = (1 - (p : ℝ) ^ (-s))⁻¹ := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hps_gt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp_gt hs
  have hps_ne : (p : ℝ) ^ s ≠ 0 := (zero_lt_one.trans hps_gt).ne'
  have hsub_ne : (p : ℝ) ^ s - 1 ≠ 0 := sub_ne_zero.mpr hps_gt.ne'
  rw [eulerFactor_def, Real.rpow_neg hp_pos.le s]
  field_simp
  ring

/-- Antitonicity of `eulerFactor` in the exponent $s > 0$: if $0 < s_1 \le s_2$ and $p$ is prime,
then `eulerFactor s₂ p ≤ eulerFactor s₁ p`. -/
theorem eulerFactor_antitone_s {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) {p : ℕ}
    (hp : p.Prime) : eulerFactor s₂ p ≤ eulerFactor s₁ p := by
  rw [eulerFactor_def, eulerFactor_def]
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have h1_pos : (0 : ℝ) < (p : ℝ) ^ s₁ - 1 := sub_pos.mpr (Real.one_lt_rpow hp_gt hs₁)
  have hpow_le : (p : ℝ) ^ s₁ ≤ (p : ℝ) ^ s₂ :=
    Real.rpow_le_rpow_of_exponent_le hp_gt.le hle
  gcongr

/-- Strict antitonicity of `eulerFactor s` across primes for $s > 0$: if $p_1 < p_2$ are primes,
then `eulerFactor s p₂ < eulerFactor s p₁`. -/
theorem eulerFactor_strictAnti_p {s : ℝ} (hs : 0 < s) {p₁ p₂ : ℕ} (hp₁ : p₁.Prime)
    (_hp₂ : p₂.Prime) (hlt : p₁ < p₂) : eulerFactor s p₂ < eulerFactor s p₁ := by
  rw [eulerFactor_def, eulerFactor_def]
  have hp₁_gt : (1 : ℝ) < (p₁ : ℝ) := Nat.one_lt_cast.mpr hp₁.one_lt
  have h1_pos : (0 : ℝ) < (p₁ : ℝ) ^ s - 1 := sub_pos.mpr (Real.one_lt_rpow hp₁_gt hs)
  have hpow_lt : (p₁ : ℝ) ^ s < (p₂ : ℝ) ^ s :=
    Real.rpow_lt_rpow (Nat.cast_nonneg p₁) (Nat.cast_lt.mpr hlt) hs
  gcongr

private lemma tendsto_eulerFactor_one_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (eulerFactor s) atTop (𝓝 1) := by
  have hpow : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun p : ℕ ↦ (p : ℝ) ^ s - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) hpow
  have hdiv : Tendsto (fun p : ℕ ↦ 1 / ((p : ℝ) ^ s - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub
  have heq : (fun p : ℕ ↦ (1 : ℝ) + 1 / ((p : ℝ) ^ s - 1)) = eulerFactor s := rfl
  rw [← heq]
  simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv

/-- For $s > 0$, `eulerFactor s p` tends to $1$ as $p \to \infty$ along primes. -/
theorem tendsto_eulerFactor_one {s : ℝ} (hs : 0 < s) :
    Tendsto (eulerFactor s) (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 1) :=
  (tendsto_eulerFactor_one_atTop hs).mono_left inf_le_left

private lemma exists_prime_ge_eulerFactor_lt {s c : ℝ} (hs : 0 < s) (hc : 1 < c) (B : ℕ) :
    ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ eulerFactor s p < c := by
  have hev : ∀ᶠ p in atTop ⊓ Filter.principal {p : ℕ | p.Prime}, eulerFactor s p < c :=
    (tendsto_eulerFactor_one hs).eventually (Iio_mem_nhds hc)
  rw [eventually_inf_principal, eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max B N)
  exact ⟨p, (le_max_left B N).trans hle, hp, hN p ((le_max_right B N).trans hle) hp⟩

end EulerFactor

section ConvergenceAndDivergence

private lemma one_add_sum_le_prod_one_add {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    1 + ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 + f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T haT ih =>
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a T)
    have hT : ∀ i ∈ T, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ T, f i := Finset.sum_nonneg hT
    rw [Finset.sum_insert haT, Finset.prod_insert haT]
    have hmul : (1 + f a) * (1 + ∑ i ∈ T, f i) ≤ (1 + f a) * ∏ i ∈ T, (1 + f i) :=
      mul_le_mul_of_nonneg_left (ih hT) (by linarith)
    nlinarith [mul_nonneg ha hsum_nonneg]

private lemma one_add_inv_le_eulerFactor {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) {p : ℕ}
    (hp : p.Prime) : 1 + 1 / (p : ℝ) ≤ eulerFactor s p := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt
  have h1 : 1 + 1 / (p : ℝ) ≤ eulerFactor 1 p := by
    rw [eulerFactor_def, Real.rpow_one]
    gcongr
    linarith
  exact h1.trans (eulerFactor_antitone_s hs hs_le hp)

private lemma tendsto_sum_inv_nth_prime_atTop :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ))
      atTop atTop := by
  let e : ℕ ≃ Nat.Primes :=
    { toFun := fun i ↦ ⟨Nat.nth Nat.Prime i, Nat.prime_nth_prime i⟩
      invFun := fun p ↦ Nat.count Nat.Prime p
      left_inv := fun i ↦ Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
      right_inv := fun p ↦ Subtype.ext (Nat.nth_count p.prop) }
  have hnsum_primes : ¬ Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-1 : ℝ)) := by
    rw [Nat.Primes.summable_rpow]
    norm_num
  have hnsum_nth : ¬ Summable (fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) := by
    have heq : (fun i : ℕ ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) =
        (fun p : Nat.Primes ↦ (p : ℝ) ^ (-1 : ℝ)) ∘ e := by
      ext i
      change (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) = ((Nat.nth Nat.Prime i : ℕ) : ℝ) ^ (-1 : ℝ)
      rw [Real.rpow_neg_one, one_div]
    rw [heq, e.summable_iff]
    exact hnsum_primes
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ by positivity).mp hnsum_nth

/-- For $0 < s \le 1$ and any $P \in \mathbb{N}$, the prime tail Euler product
$\prod_{P \le p \le m} (1 + (p^s - 1)^{-1})$ diverges to $+\infty$ as $m \to \infty$. -/
theorem tendsto_prod_eulerFactor_tail_atTop {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) (P : ℕ) :
    Tendsto (fun m : ℕ ↦ ∏ p ∈ (Finset.Icc P m).filter Nat.Prime, eulerFactor s p)
      atTop atTop := by
  let invP : ℕ → ℝ := fun i ↦ (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)
  let C : ℝ := ∑ i ∈ Finset.range P, invP i
  have htail_sum : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.Ico P (Nat.count Nat.Prime (m + 1)), invP i)
      atTop atTop := by
    have hcount : Tendsto (fun m : ℕ ↦ Nat.count Nat.Prime (m + 1)) atTop atTop :=
      Nat.tendsto_primeCounting'.comp (tendsto_add_atTop_nat 1)
    have hfull : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range (Nat.count Nat.Prime (m + 1)), invP i)
        atTop atTop :=
      tendsto_sum_inv_nth_prime_atTop.comp hcount
    have hle : ∀ m : ℕ,
        (∑ i ∈ Finset.range (Nat.count Nat.Prime (m + 1)), invP i) - C ≤
          ∑ i ∈ Finset.Ico P (Nat.count Nat.Prime (m + 1)), invP i := by
      intro m
      set N := Nat.count Nat.Prime (m + 1)
      have hsub : Finset.range N ⊆ Finset.range P ∪ Finset.Ico P N := by
        intro i hi
        rw [Finset.mem_range] at hi
        rcases lt_or_ge i P with hiP | hiP
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hiP)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hiP, hi⟩)
      have hdisj : Disjoint (Finset.range P) (Finset.Ico P N) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rw [Finset.mem_range] at hi1
        rw [Finset.mem_Ico] at hi2
        omega
      have h1 : ∑ i ∈ Finset.range N, invP i ≤
          ∑ i ∈ Finset.range P ∪ Finset.Ico P N, invP i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      have h2 : ∑ i ∈ Finset.range P ∪ Finset.Ico P N, invP i =
          C + ∑ i ∈ Finset.Ico P N, invP i :=
        Finset.sum_union hdisj
      linarith
    exact tendsto_atTop_mono hle (tendsto_atTop_add_const_right atTop (-C) hfull)
  have hprod_ge : ∀ m : ℕ,
      1 + ∑ i ∈ Finset.Ico P (Nat.count Nat.Prime (m + 1)), invP i ≤
        ∏ p ∈ (Finset.Icc P m).filter Nat.Prime, eulerFactor s p := by
    intro m
    set N := Nat.count Nat.Prime (m + 1)
    have h1 : 1 + ∑ i ∈ Finset.Ico P N, invP i ≤
        ∏ i ∈ Finset.Ico P N, (1 + invP i) :=
      one_add_sum_le_prod_one_add _ _ fun _ _ ↦ by positivity
    have h2 : ∏ i ∈ Finset.Ico P N, (1 + invP i) ≤
        ∏ i ∈ Finset.Ico P N, eulerFactor s (Nat.nth Nat.Prime i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
        fun i _ ↦ one_add_inv_le_eulerFactor hs hs_le (Nat.prime_nth_prime i)
    have himg : (Finset.Ico P N).image (Nat.nth Nat.Prime) ⊆
        (Finset.Icc P m).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      rw [Finset.mem_Ico] at hi
      have hp_prime : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
      have hp_ge : P ≤ Nat.nth Nat.Prime i := by
        have hP_le : P + 2 ≤ Nat.nth Nat.Prime P := Nat.add_two_le_nth_prime P
        have hmono : Nat.nth Nat.Prime P ≤ Nat.nth Nat.Prime i :=
          (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi.1
        omega
      have hp_le : Nat.nth Nat.Prime i ≤ m :=
        Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hi.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge, hp_le⟩, hp_prime⟩
    have h3 : ∏ i ∈ Finset.Ico P N, eulerFactor s (Nat.nth Nat.Prime i) ≤
        ∏ p ∈ (Finset.Icc P m).filter Nat.Prime, eulerFactor s p := by
      rw [← Finset.prod_image
        (fun i _ j _ h ↦ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)]
      refine Finset.prod_le_prod_of_subset_of_one_le₀ himg ?_ fun p hp _ ↦ ?_
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact (eulerFactor_pos hs (Nat.prime_nth_prime i)).le
      · exact (one_lt_eulerFactor hs (Finset.mem_filter.mp hp).2).le
    exact h1.trans (h2.trans h3)
  exact tendsto_atTop_mono hprod_ge (tendsto_const_nhds.add_atTop htail_sum)

/-- For $0 < s \le 1$, the prime Euler product $\prod_{i < m} (1 + (p_i^s - 1)^{-1})$ diverges to
$+\infty$ as $m \to \infty$. -/
theorem tendsto_prod_eulerFactor_atTop {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range m, eulerFactor s (Nat.nth Nat.Prime i))
      atTop atTop := by
  have h1 : ∀ m : ℕ, 1 + ∑ i ∈ Finset.range m, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ) ≤
      ∏ i ∈ Finset.range m, eulerFactor s (Nat.nth Nat.Prime i) := by
    intro m
    calc
      1 + ∑ i ∈ Finset.range m, (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)
        ≤ ∏ i ∈ Finset.range m, (1 + (1 : ℝ) / (Nat.nth Nat.Prime i : ℝ)) :=
          one_add_sum_le_prod_one_add _ _ fun _ _ ↦ by positivity
      _ ≤ ∏ i ∈ Finset.range m, eulerFactor s (Nat.nth Nat.Prime i) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun i _ ↦ one_add_inv_le_eulerFactor hs hs_le (Nat.prime_nth_prime i)
  exact tendsto_atTop_mono h1 (tendsto_const_nhds.add_atTop tendsto_sum_inv_nth_prime_atTop)

private lemma image_range_nth_prime (m : ℕ) :
    (Finset.range m).image (Nat.nth Nat.Prime) = (Nat.nth Nat.Prime m).primesBelow := by
  ext p
  simp only [Finset.mem_image, Finset.mem_range, Nat.mem_primesBelow]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(Nat.nth_strictMono Nat.infinite_setOfPred_prime) hi, Nat.prime_nth_prime i⟩
  · rintro ⟨hlt, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp ((Nat.nth_count hp).symm ▸ hlt)

private lemma prod_primesBelow_nth_prime {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∏ p ∈ (Nat.nth Nat.Prime m).primesBelow, f p =
      ∏ i ∈ Finset.range m, f (Nat.nth Nat.Prime i) := by
  rw [← image_range_nth_prime]
  exact Finset.prod_image
    fun i _ j _ h ↦ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h

private lemma ofReal_eulerFactor {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    ((eulerFactor s p : ℝ) : ℂ) = (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹ := by
  rw [eulerFactor_eq_one_sub_inv hs hp]
  push_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    Complex.ofReal_cpow (Nat.cast_nonneg p) (-s)]

/-- For $s > 1$, the partial prime Euler products $\prod_{i < m} (1 + (p_i^s - 1)^{-1})$ converge
to $\mathrm{Re} \zeta(s)$ as $m \to \infty$. -/
theorem tendsto_prod_eulerFactor_zeta {s : ℝ} (hs : 1 < s) :
    Tendsto (fun m : ℕ ↦ ∏ i ∈ Finset.range m, eulerFactor s (Nat.nth Nat.Prime i))
      atTop (𝓝 (riemannZeta (s : ℂ)).re) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs_re : 1 < (s : ℂ).re := by simpa using hs
  have hzeta : Tendsto (fun n : ℕ ↦ ∏ p ∈ n.primesBelow, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹)
      atTop (𝓝 (riemannZeta (s : ℂ))) :=
    riemannZeta_eulerProduct hs_re
  have hnth : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by
      have := Nat.add_two_le_nth_prime m
      omega⟩
  have hcomp : Tendsto
      (fun m : ℕ ↦ ((∏ i ∈ Finset.range m, eulerFactor s (Nat.nth Nat.Prime i) : ℝ) : ℂ))
      atTop (𝓝 (riemannZeta (s : ℂ))) := by
    refine (hzeta.comp hnth).congr fun m ↦ ?_
    dsimp only [Function.comp_def]
    rw [Complex.ofReal_prod, prod_primesBelow_nth_prime]
    exact Finset.prod_congr rfl fun i _ ↦ (ofReal_eulerFactor hs_pos (Nat.prime_nth_prime i)).symm
  refine (Complex.continuous_re.continuousAt.tendsto.comp hcomp).congr fun m ↦ ?_
  exact Complex.ofReal_re _

/-- For $s > 1$, the indexed prime Euler factor sequence has product
$\mathrm{Re} \zeta(s)$. -/
theorem hasProd_eulerFactor {s : ℝ} (hs : 1 < s) :
    HasProd (fun i : ℕ ↦ eulerFactor s (Nat.nth Nat.Prime i)) (riemannZeta (s : ℂ)).re := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  set f : ℕ → ℝ := fun i ↦ eulerFactor s (Nat.nth Nat.Prime i)
  set L : ℝ := (riemannZeta (s : ℂ)).re
  have hf_ge : ∀ i, 1 ≤ f i := fun i ↦ (one_lt_eulerFactor hs_pos (Nat.prime_nth_prime i)).le
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ zero_le_one.trans (hf_ge i)
  have hP_mono : Monotone fun m ↦ ∏ i ∈ Finset.range m, f i :=
    fun m n hmn ↦ Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hmn)
      (fun i _ ↦ hf_nonneg i) fun i _ _ ↦ hf_ge i
  have hP_tendsto : Tendsto (fun m ↦ ∏ i ∈ Finset.range m, f i) atTop (𝓝 L) :=
    tendsto_prod_eulerFactor_zeta hs
  have hP_le : ∀ m, ∏ i ∈ Finset.range m, f i ≤ L := fun m ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds hP_tendsto
      ((eventually_ge_atTop m).mono fun k hk ↦ hP_mono hk)
  have hT_le : ∀ T : Finset ℕ, ∏ i ∈ T, f i ≤ L := by
    intro T
    have hsub : T ⊆ Finset.range (T.sup id + 1) :=
      fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    exact (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
      (fun i _ ↦ hf_nonneg i) fun i _ _ ↦ hf_ge i).trans (hP_le _)
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hP_tendsto ε hε
  refine ⟨Finset.range m, fun T hT ↦ ?_⟩
  have h1 : ∏ i ∈ Finset.range m, f i ≤ ∏ i ∈ T, f i :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hT (fun i _ ↦ hf_nonneg i) fun i _ _ ↦ hf_ge i
  have h2 : ∏ i ∈ T, f i ≤ L := hT_le T
  have hdist : |∏ i ∈ Finset.range m, f i - L| < ε := by
    simpa [Real.dist_eq] using hm m le_rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hdist).1, (abs_lt.mp hdist).2]

/-- For $s > 1$, the indexed prime Euler factor sequence is multipliable. -/
theorem multipliable_eulerFactor {s : ℝ} (hs : 1 < s) :
    Multipliable (fun i : ℕ ↦ eulerFactor s (Nat.nth Nat.Prime i)) :=
  (hasProd_eulerFactor hs).multipliable

end ConvergenceAndDivergence

section GreedyApproximation

private noncomputable def greedyStep (s a : ℝ) (st : ℕ × ℝ) : ℕ × ℝ := by
  classical
  exact if h : ∃ p : ℕ, st.1 < p ∧ p.Prime ∧ st.2 * eulerFactor s p < a then
    (Nat.find h, st.2 * eulerFactor s (Nat.find h))
  else
    (st.1 + 1, st.2)

private noncomputable def greedySeq (s a : ℝ) : ℕ → ℕ × ℝ
  | 0 => (0, 1)
  | k + 1 => greedyStep s a (greedySeq s a k)

private lemma greedySeq_exists_next {s a : ℝ} (hs : 0 < s) (ha : 1 < a) :
    ∀ k : ℕ, 1 ≤ (greedySeq s a k).2 ∧ (greedySeq s a k).2 < a := by
  intro k
  induction k with
  | zero => exact ⟨le_rfl, ha⟩
  | succ k ih =>
    rcases ih with ⟨hk_ge, hk_lt⟩
    have hk_pos : 0 < (greedySeq s a k).2 := zero_lt_one.trans_le hk_ge
    have hc : 1 < a / (greedySeq s a k).2 := (one_lt_div hk_pos).mpr hk_lt
    obtain ⟨p, hp_ge, hp_prime, hp_lt⟩ :=
      exists_prime_ge_eulerFactor_lt hs hc ((greedySeq s a k).1 + 1)
    have hmul_lt : (greedySeq s a k).2 * eulerFactor s p < a :=
      (lt_div_iff₀' hk_pos).mp hp_lt
    have hex : ∃ r : ℕ,
        (greedySeq s a k).1 < r ∧ r.Prime ∧ (greedySeq s a k).2 * eulerFactor s r < a :=
      ⟨p, Nat.succ_le_iff.mp hp_ge, hp_prime, hmul_lt⟩
    classical
    have hstep : greedySeq s a (k + 1) =
        (Nat.find hex, (greedySeq s a k).2 * eulerFactor s (Nat.find hex)) := by
      simp [greedySeq, greedyStep, dite_eq_left hex]
    rw [hstep]
    have hspec := Nat.find_spec hex
    exact ⟨one_le_mul_of_one_le_of_one_le hk_ge (one_lt_eulerFactor hs hspec.2.1).le, hspec.2.2⟩

private lemma greedySeq_step_spec {s a : ℝ} (hs : 0 < s) (ha : 1 < a) (k : ℕ) :
    (greedySeq s a k).1 < (greedySeq s a (k + 1)).1 ∧
      (greedySeq s a (k + 1)).1.Prime ∧
      (greedySeq s a (k + 1)).2 =
        (greedySeq s a k).2 * eulerFactor s (greedySeq s a (k + 1)).1 ∧
      (∀ p : ℕ, (greedySeq s a k).1 < p → p.Prime →
        (greedySeq s a k).2 * eulerFactor s p < a → (greedySeq s a (k + 1)).1 ≤ p) := by
  rcases greedySeq_exists_next hs ha k with ⟨hk_ge, hk_lt⟩
  have hk_pos : 0 < (greedySeq s a k).2 := zero_lt_one.trans_le hk_ge
  obtain ⟨p, hp_ge, hp_prime, hp_lt⟩ :=
    exists_prime_ge_eulerFactor_lt hs ((one_lt_div hk_pos).mpr hk_lt) ((greedySeq s a k).1 + 1)
  have hex : ∃ r : ℕ,
      (greedySeq s a k).1 < r ∧ r.Prime ∧ (greedySeq s a k).2 * eulerFactor s r < a :=
    ⟨p, Nat.succ_le_iff.mp hp_ge, hp_prime, (lt_div_iff₀' hk_pos).mp hp_lt⟩
  classical
  have hstep : greedySeq s a (k + 1) =
      (Nat.find hex, (greedySeq s a k).2 * eulerFactor s (Nat.find hex)) := by
    simp [greedySeq, greedyStep, dite_eq_left hex]
  rw [hstep]
  have hspec := Nat.find_spec hex
  exact ⟨hspec.1, hspec.2.1, rfl, fun r hr1 hr2 hr3 ↦ Nat.find_le
    (⟨hr1, hr2, hr3⟩ : (greedySeq s a k).1 < r ∧ r.Prime ∧
      (greedySeq s a k).2 * eulerFactor s r < a)⟩

private lemma greedySeq_snd_eq {s a : ℝ} (hs : 0 < s) (ha : 1 < a) (k : ℕ) :
    (greedySeq s a k).2 =
      ∏ i ∈ Finset.range k, eulerFactor s (greedySeq s a (i + 1)).1 := by
  induction k with
  | zero => simp [greedySeq]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih, (greedySeq_step_spec hs ha k).2.2.1]

/-- For $0 < s \le 1$, any real number $a > 1$ and $\varepsilon > 0$, there exist strictly
increasing primes $q_0 < q_1 < \dots < q_{m-1}$ ($m > 0$) such that
$a - \varepsilon < \prod_{i=0}^{m-1} (1 + (q_i^s - 1)^{-1}) < a$. -/
theorem exists_primes_prod_eulerFactor_btwn {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q : Fin m → ℕ), 0 < m ∧ StrictMono q ∧ (∀ i, (q i).Prime) ∧
      a - ε < (∏ i, eulerFactor s (q i)) ∧ (∏ i, eulerFactor s (q i)) < a := by
  by_contra! hno
  let q : ℕ → ℕ := fun k ↦ (greedySeq s a (k + 1)).1
  have hq_mono : StrictMono q :=
    strictMono_nat_of_lt_succ fun k ↦ (greedySeq_step_spec hs ha (k + 1)).1
  have hq_prime : ∀ k, (q k).Prime := fun k ↦ (greedySeq_step_spec hs ha k).2.1
  have hle_sub_pos : ∀ m : ℕ, 0 < m → (greedySeq s a m).2 ≤ a - ε := by
    intro m hm
    let q' : Fin m → ℕ := fun i ↦ q i.1
    have hq'_mono : StrictMono q' := fun i j hij ↦ hq_mono hij
    have hq'_prime : ∀ i, (q' i).Prime := fun i ↦ hq_prime i.1
    have hprod_eq : ∏ i : Fin m, eulerFactor s (q' i) = (greedySeq s a m).2 := by
      rw [Fin.prod_univ_eq_prod_range (fun i ↦ eulerFactor s (q i)), greedySeq_snd_eq hs ha m]
    have hnot_lt := hno m q' hm hq'_mono hq'_prime
    rw [hprod_eq] at hnot_lt
    exact not_lt.mp fun hlt_sub ↦ (greedySeq_exists_next hs ha m).2.not_ge (hnot_lt hlt_sub)
  have h1_lt_sub : 1 < a - ε := by
    have hq0_gt : 1 < (greedySeq s a 1).2 := by
      rw [(greedySeq_step_spec hs ha 0).2.2.1]
      have h0 : (greedySeq s a 0).2 = 1 := rfl
      rw [h0, one_mul]
      exact one_lt_eulerFactor hs (hq_prime 0)
    exact hq0_gt.trans_le (hle_sub_pos 1 Nat.one_pos)
  have hsub_pos : 0 < a - ε := zero_lt_one.trans h1_lt_sub
  have hle_sub : ∀ k : ℕ, (greedySeq s a k).2 ≤ a - ε := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h1_lt_sub.le
    · exact hle_sub_pos k hk
  have hc : 1 < a / (a - ε) := (one_lt_div hsub_pos).mpr (by linarith)
  have hev : ∀ᶠ p in atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      eulerFactor s p < a / (a - ε) :=
    (tendsto_eulerFactor_one hs).eventually (Iio_mem_nhds hc)
  rw [eventually_inf_principal, eventually_atTop] at hev
  obtain ⟨P₀, hP₀⟩ := hev
  have hmem_q : ∀ p : ℕ, P₀ ≤ p → p.Prime → ∃ k : ℕ, q k = p := by
    intro p hpP hp_prime
    have hex_gt : ∃ k : ℕ, p < q k :=
      ⟨p + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (hq_mono.id_le (p + 1))⟩
    classical
    let k₀ := Nat.find hex_gt
    have hk₀_gt : p < q k₀ := Nat.find_spec hex_gt
    rcases Nat.eq_zero_or_pos k₀ with hk₀ | hk₀
    · exfalso
      have h0_lt_p : (greedySeq s a 0).1 < p := hp_prime.pos
      have hmul_lt : (greedySeq s a 0).2 * eulerFactor s p < a := by
        have h0 : (greedySeq s a 0).2 = 1 := rfl
        rw [h0, one_mul]
        exact (hP₀ p hpP hp_prime).trans (div_lt_self (zero_lt_one.trans ha) h1_lt_sub)
      have hmin := (greedySeq_step_spec hs ha 0).2.2.2 p h0_lt_p hp_prime hmul_lt
      change q 0 ≤ p at hmin
      rw [hk₀] at hk₀_gt
      omega
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
      rw [Nat.succ_eq_add_one] at hk_eq
      rw [hk_eq] at hk₀_gt
      have hk_lt_k₀ : k < k₀ := hk_eq.symm ▸ Nat.lt_succ_self k
      have hle_qk : q k ≤ p := not_lt.mp (Nat.find_min hex_gt hk_lt_k₀)
      rcases eq_or_lt_of_le hle_qk with hEq | hLt
      · exact ⟨k, hEq⟩
      · exfalso
        have hfst : (greedySeq s a (k + 1)).1 < p := hLt
        have hmul_lt : (greedySeq s a (k + 1)).2 * eulerFactor s p < a := by
          calc
            (greedySeq s a (k + 1)).2 * eulerFactor s p
              ≤ (a - ε) * eulerFactor s p :=
                mul_le_mul_of_nonneg_right (hle_sub (k + 1)) (eulerFactor_pos hs hp_prime).le
            _ < (a - ε) * (a / (a - ε)) :=
                mul_lt_mul_of_pos_left (hP₀ p hpP hp_prime) hsub_pos
            _ = a := mul_div_cancel₀ a hsub_pos.ne'
        have hmin := (greedySeq_step_spec hs ha (k + 1)).2.2.2 p hfst hp_prime hmul_lt
        change q (k + 1) ≤ p at hmin
        omega
  obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp (tendsto_prod_eulerFactor_tail_atTop hs hs_le P₀)
    (a - ε + 1)
  have hM_le : ∏ p ∈ (Finset.Icc P₀ M).filter Nat.Prime, eulerFactor s p ≤ a - ε := by
    classical
    let S := (Finset.Icc P₀ M).filter Nat.Prime
    let K : ℕ :=
      (S.image (fun p ↦ if h : ∃ k : ℕ, q k = p then Nat.find h + 1 else 0)).sup id
    have hsub_img : S ⊆ (Finset.range K).image q := by
      intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      obtain ⟨k, hk⟩ := hmem_q p (Finset.mem_Icc.mp hp_mem.1).1 hp_mem.2
      have hex : ∃ j : ℕ, q j = p := ⟨k, hk⟩
      have hk_lt : Nat.find hex < K := by
        have hle_sup :
            (if h : ∃ j : ℕ, q j = p then Nat.find h + 1 else 0) ≤ K :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)
        rw [dite_eq_left hex] at hle_sup
        omega
      exact Finset.mem_image.mpr ⟨Nat.find hex, Finset.mem_range.mpr hk_lt, Nat.find_spec hex⟩
    have hprod_le :
        ∏ p ∈ S, eulerFactor s p ≤ ∏ p ∈ (Finset.range K).image q, eulerFactor s p := by
      refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub_img ?_ fun p hp _ ↦ ?_
      · intro p hp
        exact (eulerFactor_pos hs (Finset.mem_filter.mp hp).2).le
      · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
        exact (one_lt_eulerFactor hs (hq_prime j)).le
    have himg_eq :
        ∏ p ∈ (Finset.range K).image q, eulerFactor s p = (greedySeq s a K).2 := by
      rw [Finset.prod_image (fun i _ j _ h ↦ hq_mono.injective h), greedySeq_snd_eq hs ha K]
    exact hprod_le.trans (himg_eq ▸ hle_sub K)
  linarith [hM M le_rfl]

/-- `Finset ℕ` formulation of finite prime Euler product approximation from below for $0 < s \le 1$:
for any $a > 1$ and $\varepsilon > 0$, there exists a nonempty finite set $S$ of primes such that
$a - \varepsilon < \prod_{p \in S} (1 + (p^s - 1)^{-1}) < a$. -/
theorem exists_finset_primes_prod_eulerFactor_btwn {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, S.Nonempty ∧ (∀ p ∈ S, p.Prime) ∧
      a - ε < (∏ p ∈ S, eulerFactor s p) ∧ (∏ p ∈ S, eulerFactor s p) < a := by
  classical
  obtain ⟨m, q, hm, hq_mono, hq_prime, hlo, hhi⟩ :=
    exists_primes_prod_eulerFactor_btwn hs hs_le ha hε
  refine ⟨Finset.univ.image q, ⟨q ⟨0, hm⟩, Finset.mem_image_of_mem q (Finset.mem_univ _)⟩,
    Finset.forall_mem_image.mpr fun i _ ↦ hq_prime i, ?_⟩
  rw [Finset.prod_image (fun i _ j _ h ↦ hq_mono.injective h)]
  exact ⟨hlo, hhi⟩

end GreedyApproximation

section PrimePowerApproximation

private lemma tendsto_divisorRatio_prime_pow {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun k : ℕ ↦ divisorRatio s (p ^ k)) atTop (𝓝 (eulerFactor s p)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hps_gt : (1 : ℝ) < (p : ℝ) ^ s := Real.one_lt_rpow hp_gt hs
  have hr_nonneg : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg hp_pos.le (-s)
  have hr_lt : (p : ℝ) ^ (-s) < 1 := by
    rw [Real.rpow_neg hp_pos.le s]
    exact inv_lt_one_of_one_lt₀ hps_gt
  have hpow_zero : Tendsto (fun k : ℕ ↦ ((p : ℝ) ^ (-s)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have hdiv_zero : Tendsto (fun k : ℕ ↦ ((p : ℝ) ^ (-s)) ^ k / ((p : ℝ) ^ s - 1)) atTop (𝓝 0) :=
    by simpa using hpow_zero.div_const ((p : ℝ) ^ s - 1)
  have hsub : Tendsto
      (fun k : ℕ ↦ (p : ℝ) ^ s / ((p : ℝ) ^ s - 1) -
        ((p : ℝ) ^ (-s)) ^ k / ((p : ℝ) ^ s - 1))
      atTop (𝓝 ((p : ℝ) ^ s / ((p : ℝ) ^ s - 1))) := by
    simpa using tendsto_const_nhds.sub hdiv_zero
  rw [eulerFactor_eq_div hs hp]
  refine hsub.congr fun k ↦ ?_
  rw [divisorRatio_prime_pow_eq_sub hs hp k]
  congr 2
  rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) k, ← Real.rpow_mul hp_pos.le, neg_mul, mul_comm s]

private lemma exists_forall_gt_abs_prod_sub_lt (S : Finset ℕ) (g : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hg : ∀ p ∈ S, Tendsto (g p) atTop (𝓝 (L p))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ → ℕ, (∀ p ∈ S, N < k p) →
      |(∏ p ∈ S, g p (k p)) - ∏ p ∈ S, L p| < ε := by
  classical
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    refine ⟨0, fun _ _ ↦ ?_⟩
    simpa using hε
  | @insert p T hpT ih =>
    have hp_tendsto : Tendsto (g p) atTop (𝓝 (L p)) := hg p (Finset.mem_insert_self p T)
    have hT_tendsto : ∀ q ∈ T, Tendsto (g q) atTop (𝓝 (L q)) :=
      fun q hq ↦ hg q (Finset.mem_insert_of_mem hq)
    set A : ℝ := ∏ q ∈ T, L q
    have hA_pos : 0 < |A| + 1 := by positivity
    have hL_pos : 0 < |L p| + 1 := by positivity
    set δ₁ : ℝ := ε / (2 * (|A| + 1))
    set δ₂ : ℝ := min 1 (ε / (2 * (|L p| + 1)))
    have hδ₁ : 0 < δ₁ := by positivity
    have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hp_tendsto δ₁ hδ₁
    obtain ⟨N₂, hN₂⟩ := ih hT_tendsto hδ₂
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hkp : N₁ < k p := lt_of_le_of_lt (le_max_left N₁ N₂) (hk p (Finset.mem_insert_self p T))
    have hkT : ∀ q ∈ T, N₂ < k q :=
      fun q hq ↦ lt_of_le_of_lt (le_max_right N₁ N₂) (hk q (Finset.mem_insert_of_mem hq))
    have h1 : |g p (k p) - L p| < δ₁ := by
      simpa [Real.dist_eq] using hN₁ (k p) hkp.le
    have h2 : |(∏ q ∈ T, g q (k q)) - A| < δ₂ := hN₂ k hkT
    have h2_le_one : |(∏ q ∈ T, g q (k q)) - A| ≤ 1 := (h2.le).trans (min_le_left _ _)
    have h2_le_div : |(∏ q ∈ T, g q (k q)) - A| ≤ ε / (2 * (|L p| + 1)) :=
      (h2.le).trans (min_le_right _ _)
    have hy_bound : |∏ q ∈ T, g q (k q)| ≤ |A| + 1 := by
      have htri : |∏ q ∈ T, g q (k q)| - |A| ≤ |(∏ q ∈ T, g q (k q)) - A| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
    have hdecomp :
        g p (k p) * (∏ q ∈ T, g q (k q)) - L p * A =
          (g p (k p) - L p) * (∏ q ∈ T, g q (k q)) + L p * ((∏ q ∈ T, g q (k q)) - A) := by
      ring
    rw [hdecomp]
    have hterm1 : |(g p (k p) - L p) * (∏ q ∈ T, g q (k q))| < ε / 2 := by
      rw [abs_mul]
      calc
        |g p (k p) - L p| * |∏ q ∈ T, g q (k q)|
          ≤ |g p (k p) - L p| * (|A| + 1) :=
            mul_le_mul_of_nonneg_left hy_bound (abs_nonneg _)
        _ < δ₁ * (|A| + 1) := mul_lt_mul_of_pos_right h1 hA_pos
        _ = ε / 2 := by
            dsimp only [δ₁]
            field_simp
    have hterm2 : |L p * ((∏ q ∈ T, g q (k q)) - A)| < ε / 2 := by
      rw [abs_mul]
      calc
        |L p| * |(∏ q ∈ T, g q (k q)) - A|
          ≤ |L p| * (ε / (2 * (|L p| + 1))) :=
            mul_le_mul_of_nonneg_left h2_le_div (abs_nonneg _)
        _ < (|L p| + 1) * (ε / (2 * (|L p| + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε / 2 := by field_simp
    have hadd : |(g p (k p) - L p) * (∏ q ∈ T, g q (k q))| +
        |L p * ((∏ q ∈ T, g q (k q)) - A)| < ε := by
      linarith
    exact (abs_add_le _ _).trans_lt hadd

/-- `Finset ℕ` formulation of uniform prime-power exponent approximation: for $s > 0$, any
nonempty finite set $S$ of primes, and $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that
for all exponent assignments $k : \mathbb{N} \to \mathbb{N}$ with $k(p) > N$ for every $p \in S$,
$\left(\prod_{p \in S} (1 + (p^s - 1)^{-1})\right) - \varepsilon <
  f_s\left(\prod_{p \in S} p^{k(p)}\right) < \prod_{p \in S} (1 + (p^s - 1)^{-1})$. -/
theorem exists_exp_finset_prime_pow_btwn {s : ℝ} (hs : 0 < s) {S : Finset ℕ}
    (hS_ne : S.Nonempty) (hS_prime : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ → ℕ, (∀ p ∈ S, N < k p) →
      (∏ p ∈ S, eulerFactor s p) - ε < divisorRatio s (∏ p ∈ S, p ^ k p) ∧
        divisorRatio s (∏ p ∈ S, p ^ k p) < ∏ p ∈ S, eulerFactor s p := by
  obtain ⟨N, hN⟩ := exists_forall_gt_abs_prod_sub_lt S
    (fun p n ↦ divisorRatio s (p ^ n)) (eulerFactor s)
    (fun p hp ↦ tendsto_divisorRatio_prime_pow hs (hS_prime p hp)) hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [divisorRatio_prod_prime_pow hS_prime k]
  refine ⟨?_, ?_⟩
  · have hlt := (abs_lt.mp (hN k hk)).1
    linarith
  · exact Finset.prod_lt_prod_of_nonempty₀
      (fun p hp ↦ divisorRatio_pos (pow_pos (hS_prime p hp).pos (k p)))
      (fun p hp ↦ divisorRatio_prime_pow_lt hs (hS_prime p hp) (k p))
      hS_ne

/-- Uniform prime-power exponent approximation: for $s > 0$, any $m > 0$, strictly increasing primes
$q_0 < q_1 < \dots < q_{m-1}$, and $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for
all $k : \mathrm{Fin}\, m \to \mathbb{N}$ with $k_i > N$ for all $i$,
$\left(\prod_{i=0}^{m-1} (1 + (q_i^s - 1)^{-1})\right) - \varepsilon <
  f_s\left(\prod_{i=0}^{m-1} q_i^{k_i}\right) <
  \prod_{i=0}^{m-1} (1 + (q_i^s - 1)^{-1})$. -/
theorem exists_exp_prod_prime_pow_btwn {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m)
    {q : Fin m → ℕ} (hq_mono : StrictMono q) (hq_prime : ∀ i, (q i).Prime)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : Fin m → ℕ, (∀ i, N < k i) →
      (∏ i, eulerFactor s (q i)) - ε < divisorRatio s (∏ i, q i ^ k i) ∧
        divisorRatio s (∏ i, q i ^ k i) < ∏ i, eulerFactor s (q i) := by
  classical
  let S : Finset ℕ := Finset.univ.image q
  have hS_ne : S.Nonempty := ⟨q ⟨0, hm⟩, Finset.mem_image_of_mem q (Finset.mem_univ _)⟩
  have hS_prime : ∀ p ∈ S, p.Prime := Finset.forall_mem_image.mpr fun i _ ↦ hq_prime i
  obtain ⟨N, hN⟩ := exists_exp_finset_prime_pow_btwn hs hS_ne hS_prime hε
  refine ⟨N, fun k hk ↦ ?_⟩
  let k' : ℕ → ℕ := Function.extend q k (fun _ ↦ 0)
  have hk'_apply : ∀ i : Fin m, k' (q i) = k i :=
    fun i ↦ Function.Injective.extend_apply hq_mono.injective k (fun _ ↦ 0) i
  have hk'_gt : ∀ p ∈ S, N < k' p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rw [hk'_apply i]
    exact hk i
  have hprod_euler : ∏ p ∈ S, eulerFactor s p = ∏ i, eulerFactor s (q i) :=
    Finset.prod_image (fun i _ j _ h ↦ hq_mono.injective h)
  have hprod_pow : ∏ p ∈ S, p ^ k' p = ∏ i, q i ^ k i := by
    rw [Finset.prod_image (fun i _ j _ h ↦ hq_mono.injective h)]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hk'_apply i]
  simpa only [hprod_euler, hprod_pow] using hN k' hk'_gt

end PrimePowerApproximation

section GlobalDensity

/-- For $0 < s \le 1$, any real number $a \ge 1$ and $\varepsilon > 0$, there exist infinitely many
positive integers $n$ satisfying $|f_s(n) - a| < \varepsilon$. -/
theorem global_density_infinite {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | 0 < n ∧ |divisorRatio s n - a| < ε} := by
  have ha' : 1 < a + ε / 2 := by linarith
  obtain ⟨m, q, hm, hq_mono, hq_prime, hlo, hhi⟩ :=
    exists_primes_prod_eulerFactor_btwn hs hs_le ha' (half_pos hε)
  set Q : ℝ := ∏ i, eulerFactor s (q i)
  have hQ_gt : a < Q := by linarith
  set δ : ℝ := min (ε / 2) (Q - a)
  have hδ : 0 < δ := lt_min (half_pos hε) (sub_pos.mpr hQ_gt)
  obtain ⟨N, hN⟩ := exists_exp_prod_prime_pow_btwn hs hm hq_mono hq_prime hδ
  let seq : ℕ → ℕ := fun t ↦ ∏ i : Fin m, q i ^ (N + 1 + t)
  have hseq_mono : StrictMono seq := by
    intro t₁ t₂ ht
    refine Finset.prod_lt_prod_of_nonempty₀
      (fun i _ ↦ pow_pos (hq_prime i).pos _)
      (fun i _ ↦ Nat.pow_lt_pow_right (hq_prime i).one_lt (by omega))
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine (Set.infinite_range_of_injective hseq_mono.injective).mono ?_
  rintro _ ⟨t, rfl⟩
  have hpos : 0 < seq t := Finset.prod_pos fun i _ ↦ pow_pos (hq_prime i).pos _
  obtain ⟨hlo_t, hhi_t⟩ := hN (fun _ ↦ N + 1 + t) fun _ ↦ by omega
  have h1 : a < divisorRatio s (seq t) := by
    have hδ_le : δ ≤ Q - a := min_le_right _ _
    linarith
  have h2 : divisorRatio s (seq t) < a + ε := by linarith
  exact ⟨hpos, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Global density of $f_s$ in $[1, \infty)$ for $0 < s \le 1$: for every $a \ge 1$ and
$\varepsilon > 0$, there exists $n \ge 1$ with $|f_s(n) - a| < \varepsilon$. -/
theorem global_density {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1)
    {a : ℝ} (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ |divisorRatio s n - a| < ε :=
  (global_density_infinite hs hs_le ha hε).nonempty

/-- For $0 < s \le 1$, the topological closure of `posDivisorRange s` equals $[1, \infty)$. -/
theorem closure_posDivisorRange_eq_Ici {s : ℝ} (hs : 0 < s) (hs_le : s ≤ 1) :
    closure (posDivisorRange s) = Set.Ici 1 := by
  refine subset_antisymm
    (isClosed_Ici.closure_subset_iff.mpr fun _ hx ↦ one_le_of_mem_posDivisorRange hx) ?_
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn, hdist⟩ := global_density hs hs_le ha hε
  exact ⟨divisorRatio s n, mem_posDivisorRange.mpr ⟨n, hn, rfl⟩,
    by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩

end GlobalDensity

section RupturesAndUpperBound

private lemma prod_primes_le_riemannZeta {s : ℝ} (hs : 1 < s) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, eulerFactor s p ≤ (riemannZeta (s : ℂ)).re := by
  classical
  have hs_pos : 0 < s := zero_lt_one.trans hs
  set f : ℕ → ℝ := fun i ↦ eulerFactor s (Nat.nth Nat.Prime i)
  set L : ℝ := (riemannZeta (s : ℂ)).re
  have hf_ge : ∀ i, 1 ≤ f i := fun i ↦ (one_lt_eulerFactor hs_pos (Nat.prime_nth_prime i)).le
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ zero_le_one.trans (hf_ge i)
  have hP_mono : Monotone fun m ↦ ∏ i ∈ Finset.range m, f i :=
    fun m n hmn ↦ Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hmn)
      (fun i _ ↦ hf_nonneg i) fun i _ _ ↦ hf_ge i
  have hP_le : ∀ m, ∏ i ∈ Finset.range m, f i ≤ L := fun m ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_prod_eulerFactor_zeta hs)
      ((eventually_ge_atTop m).mono fun k hk ↦ hP_mono hk)
  let T : Finset ℕ := S.image (Nat.count Nat.Prime)
  have hinj : Set.InjOn (Nat.count Nat.Prime) (S : Set ℕ) := by
    intro p hp q hq hpq
    rw [← Nat.nth_count (hS p hp), ← Nat.nth_count (hS q hq), hpq]
  have hprod_eq : ∏ p ∈ S, eulerFactor s p = ∏ i ∈ T, f i := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [f, Nat.nth_count (hS p hp)]
  have hsub : T ⊆ Finset.range (T.sup id + 1) :=
    fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [hprod_eq]
  exact (Finset.prod_le_prod_of_subset_of_one_le₀ hsub
    (fun i _ ↦ hf_nonneg i) fun i _ _ ↦ hf_ge i).trans (hP_le _)

/-- Strict Riemann zeta upper bound for $s > 1$: for every positive integer $n$,
$f_s(n) < \mathrm{Re} \zeta(s)$. -/
theorem divisorRatio_lt_riemannZeta {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 0 < n) :
    divisorRatio s n < (riemannZeta (s : ℂ)).re := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn_gt
  · rw [← h1, divisorRatio_one]
    have h2_le : eulerFactor s (Nat.nth Nat.Prime 0) ≤ (riemannZeta (s : ℂ)).re := by
      have hsub := prod_primes_le_riemannZeta hs {Nat.nth Nat.Prime 0}
        fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ Nat.prime_nth_prime 0
      simpa using hsub
    exact (one_lt_eulerFactor hs_pos (Nat.prime_nth_prime 0)).trans_le h2_le
  · have hlt_prod : divisorRatio s n < ∏ p ∈ n.primeFactors, eulerFactor s p := by
      simpa [eulerFactor_def] using divisorRatio_lt_prod_primeFactors hs_pos hn_gt
    exact hlt_prod.trans_le
      (prod_primes_le_riemannZeta hs n.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)

private lemma riemannZeta_two_re : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
  have hz : riemannZeta (2 : ℂ) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    rw [riemannZeta_two]
    push_cast
    rfl
  rw [hz, Complex.ofReal_re]

/-- Strict Basel upper bound at $s = 2$: for every positive integer $n$,
$f_2(n) < \frac{\pi^2}{6}$. -/
theorem divisorRatio_two_lt_pi_sq_div_six {n : ℕ} (hn : 0 < n) :
    divisorRatio 2 n < Real.pi ^ 2 / 6 := by
  have hz : (riemannZeta ((2 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    simpa using riemannZeta_two_re
  exact hz ▸ divisorRatio_lt_riemannZeta one_lt_two hn

/-- Explicit value $f_2(3) = \frac{10}{9}$ at the right endpoint of the interior rupture
$(11/10, 10/9)$. -/
theorem divisorRatio_two_three : divisorRatio 2 3 = 10 / 9 := by
  rw [divisorRatio_prime Nat.prime_three]
  norm_num

/-- Explicit interior rupture in the range of $f_2$: for every positive integer $n$,
$f_2(n) \notin \left(\frac{11}{10}, \frac{10}{9}\right)$, whereas $f_2(1) = 1 < \frac{11}{10}$
and $f_2(3) = \frac{10}{9} < \frac{\pi^2}{6}$. -/
theorem divisorRatio_two_interior_rupture {n : ℕ} (hn : 0 < n) :
    divisorRatio 2 n ∉ Set.Ioo (11 / 10 : ℝ) (10 / 9) := by
  rintro ⟨hlo, hhi⟩
  by_cases h2 : 2 ∣ n
  · have hsub : ({1, 2} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd2
      · exact Nat.one_mem_divisors.mpr hn.ne'
      · rw [Finset.mem_singleton.mp hd2]
        exact Nat.mem_divisors.mpr ⟨h2, hn.ne'⟩
    have hsum_le :
        (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 : ℝ) + (1 : ℝ) / ((2 : ℕ) : ℝ) ^ (2 : ℝ) ≤
          divisorRatio 2 n := by
      rw [divisorRatio_eq_sum_one_div_rpow hn.ne',
        ← Finset.sum_pair (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ (2 : ℝ)) (by decide)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    norm_num at hsum_le
    linarith
  · by_cases h3 : 3 ∣ n
    · have hsub : ({1, 3} : Finset ℕ) ⊆ n.divisors := by
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd3
        · exact Nat.one_mem_divisors.mpr hn.ne'
        · rw [Finset.mem_singleton.mp hd3]
          exact Nat.mem_divisors.mpr ⟨h3, hn.ne'⟩
      have hsum_le :
          (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 : ℝ) + (1 : ℝ) / ((3 : ℕ) : ℝ) ^ (2 : ℝ) ≤
            divisorRatio 2 n := by
        rw [divisorRatio_eq_sum_one_div_rpow hn.ne',
          ← Finset.sum_pair (f := fun d : ℕ ↦ (1 : ℝ) / (d : ℝ) ^ (2 : ℝ)) (by decide)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      norm_num at hsum_le
      linarith
    · have h2_not : 2 ∉ n.primeFactors := fun h ↦ h2 (Nat.dvd_of_mem_primeFactors h)
      have h3_not : 3 ∉ n.primeFactors := fun h ↦ h3 (Nat.dvd_of_mem_primeFactors h)
      let S : Finset ℕ := insert 2 (insert 3 n.primeFactors)
      have hS_prime : ∀ p ∈ S, p.Prime := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Nat.prime_two
        · rcases Finset.mem_insert.mp hp' with rfl | hp''
          · exact Nat.prime_three
          · exact Nat.prime_of_mem_primeFactors hp''
      have hS_le : ∏ p ∈ S, eulerFactor 2 p ≤ Real.pi ^ 2 / 6 := by
        have hz : (riemannZeta ((2 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
          simpa using riemannZeta_two_re
        exact hz ▸ prod_primes_le_riemannZeta one_lt_two S hS_prime
      have h2_not' : (2 : ℕ) ∉ insert 3 n.primeFactors := by
        simp [h2_not]
      have hS_eq :
          ∏ p ∈ S, eulerFactor 2 p =
            eulerFactor 2 2 * eulerFactor 2 3 * ∏ p ∈ n.primeFactors, eulerFactor 2 p := by
        rw [Finset.prod_insert h2_not', Finset.prod_insert h3_not, mul_assoc]
      have he2 : eulerFactor 2 2 = 4 / 3 := by
        rw [eulerFactor_def]
        norm_num
      have he3 : eulerFactor 2 3 = 9 / 8 := by
        rw [eulerFactor_def]
        norm_num
      have hratio_le : divisorRatio 2 n ≤ ∏ p ∈ n.primeFactors, eulerFactor 2 p := by
        simpa [eulerFactor_def] using divisorRatio_le_prod_primeFactors zero_lt_two hn.ne'
      have hmul_le : (3 / 2 : ℝ) * divisorRatio 2 n ≤ Real.pi ^ 2 / 6 := by
        calc
          (3 / 2 : ℝ) * divisorRatio 2 n
            = eulerFactor 2 2 * eulerFactor 2 3 * divisorRatio 2 n := by
              rw [he2, he3]
              norm_num
          _ ≤ eulerFactor 2 2 * eulerFactor 2 3 * ∏ p ∈ n.primeFactors, eulerFactor 2 p :=
              mul_le_mul_of_nonneg_left hratio_le (by rw [he2, he3]; norm_num)
          _ = ∏ p ∈ S, eulerFactor 2 p := hS_eq.symm
          _ ≤ Real.pi ^ 2 / 6 := hS_le
      have hpi_sq : Real.pi ^ 2 / 9 < 11 / 10 := by
        have h1 : Real.pi ^ 2 < 3.1416 ^ 2 :=
          sq_lt_sq' (by linarith [Real.pi_pos]) Real.pi_lt_d4
        linarith
      linarith

/-- For $s > 0$, the topological closure of `posDivisorRange s` equals $[1, \infty)$ if and only
if $s \le 1$. -/
theorem closure_posDivisorRange_eq_Ici_iff {s : ℝ} (hs : 0 < s) :
    closure (posDivisorRange s) = Set.Ici 1 ↔ s ≤ 1 := by
  refine ⟨fun hclosure ↦ ?_, fun hs_le ↦ closure_posDivisorRange_eq_Ici hs hs_le⟩
  by_contra! hs1
  set Z : ℝ := (riemannZeta (s : ℂ)).re
  have h1_lt_Z : 1 < Z := by
    simpa [Z, divisorRatio_one] using divisorRatio_lt_riemannZeta hs1 Nat.one_pos
  have ha_mem : Z + 1 ∈ closure (posDivisorRange s) := by
    rw [hclosure]
    exact Set.mem_Ici.mpr (by linarith)
  obtain ⟨x, hx_mem, hx_dist⟩ := Metric.mem_closure_iff.mp ha_mem 1 zero_lt_one
  rcases mem_posDivisorRange.mp hx_mem with ⟨n, hn, rfl⟩
  have hlt_Z : divisorRatio s n < Z := divisorRatio_lt_riemannZeta hs1 hn
  rw [Real.dist_eq, abs_lt] at hx_dist
  linarith

/-- For $s > 0$, `posDivisorRange s` fails to be dense in $[1, \infty)$ if and only if $s > 1$. -/
theorem not_dense_posDivisorRange_iff {s : ℝ} (hs : 0 < s) :
    ¬ (∀ a : ℝ, 1 ≤ a → ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ |divisorRatio s n - a| < ε) ↔ 1 < s := by
  have hiff :
      (∀ a : ℝ, 1 ≤ a → ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ |divisorRatio s n - a| < ε) ↔
        closure (posDivisorRange s) = Set.Ici 1 := by
    refine ⟨fun hdense ↦ ?_, fun hclosure a ha ε hε ↦ ?_⟩
    · refine subset_antisymm
        (isClosed_Ici.closure_subset_iff.mpr fun _ hx ↦ one_le_of_mem_posDivisorRange hx)
        fun a ha ↦ ?_
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn, hdist⟩ := hdense a ha ε hε
      exact ⟨divisorRatio s n, mem_posDivisorRange.mpr ⟨n, hn, rfl⟩,
        by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩
    · have ha_mem : a ∈ closure (posDivisorRange s) := hclosure ▸ ha
      obtain ⟨x, hx_mem, hx_dist⟩ := Metric.mem_closure_iff.mp ha_mem ε hε
      rcases mem_posDivisorRange.mp hx_mem with ⟨n, hn, rfl⟩
      exact ⟨n, hn, by simpa [Real.dist_eq, abs_sub_comm] using hx_dist⟩
  rw [hiff, closure_posDivisorRange_eq_Ici_iff hs, not_le]

end RupturesAndUpperBound

end Papers.arxiv_2406_03497
