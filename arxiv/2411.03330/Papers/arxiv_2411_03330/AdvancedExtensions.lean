module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, Steven J. Miller, Joshua M.
   Siktar, "Composite Numbers in an Arithmetic Progression", arXiv:2411.03330 (v1),
   https://arxiv.org/abs/2411.03330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Papers.arxiv_2411_03330.RefinedProgression
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.Int.Basic

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Advanced Extensions: $k$-Composites, Polynomials, Twin Primes, and Fractional Fermat

This module formalizes all mathematical results in Section 4 ("Relating our problem to advanced
results") of Hung Viet Chu, Steven J. Miller, and Joshua M. Siktar, *Composite Numbers in an
Arithmetic Progression* (`arXiv:2411.03330v1`):

1. **Infinitude of $k$-composites in arithmetic progressions** (`main.tex:359-370`): for any
   coprime integers $a \neq 0$ and $b$, and any $k \ge 1$, there are infinitely many terms $a n + b$
   that are products of $k$ distinct primes (hence satisfying both $\omega(an+b) = k$ and
   $\Omega(an+b) = k$).
2. **Infinitely many composite values of non-constant integer polynomials** (`main.tex:375-376`):
   for every $f \in \mathbb{Z}[X]$ with $\deg f \ge 1$, $|f(n)|$ is composite for infinitely many
   $n \in \mathbb{N}$ (and $f(n)$ itself is a positive composite integer infinitely often whenever
   $f$ has positive leading coefficient).
3. **$3$-composites in $4n+3$ assuming the Twin Prime Conjecture** (`main.tex:380-382`): assuming
   `TwinPrimeConjecture`, the identity $4(5k^2 - 2) + 3 = 5(2k - 1)(2k + 1)$ produces
   infinitely many $n \in \mathbb{N}$ such that $4n + 3$ is a product of $3$ distinct primes.
4. **Fractional Fermat solution via Intermediate Value Theorem** (`main.tex:384-385`): there exists
   $s \in (2, 3)$ such that $4^s + 5^s = 6^s$.

## Main declarations

- `Papers.«arxiv-2411.03330».IsKComposite`, `Papers.«arxiv-2411.03330».isKComposite_iff`,
  `Papers.«arxiv-2411.03330».IsKComposite.cardDistinctFactors_eq`,
  `Papers.«arxiv-2411.03330».IsKComposite.cardFactors_eq`,
  `Papers.«arxiv-2411.03330».IsKComposite.isComposite`: squarefree $k$-prime products and links
  to $\omega(n) = k$ and $\Omega(n) = k$.
- `Papers.«arxiv-2411.03330».linear_twisted_step`: algebraic factorization
  $a(s a(am+b) + m) + b = (s a^2 + 1)(am + b)$.
- `Papers.«arxiv-2411.03330».infinite_isKComposite_linear`,
  `Papers.«arxiv-2411.03330».infinite_cardDistinctFactors_linear`, and
  `Papers.«arxiv-2411.03330».infinite_cardFactors_linear`: infinitude of $k$-composites in
  $an + b$ for coprime $a \neq 0, b$ and $k \ge 1$.
- `Papers.«arxiv-2411.03330».infinite_isComposite_polynomial_eval_pos` and
  `Papers.«arxiv-2411.03330».infinite_isComposite_polynomial_eval`: infinitude of composite values
  of non-constant polynomials $f \in \mathbb{Z}[X]$.
- `Papers.«arxiv-2411.03330».four_mul_five_sq_sub_two_add_three` and
  `Papers.«arxiv-2411.03330».infinite_isThreeComposite_four_mul_add_three_of_twinPrimeConjecture`:
  conditional infinitude of $3$-composites in $4n+3$ under `TwinPrimeConjecture`.
- `Papers.«arxiv-2411.03330».exists_real_four_pow_add_five_pow_eq_six_pow`: existence of
  $s \in (2, 3)$ solving $4^s + 5^s = 6^s$.

## Source correspondence

- `main.tex` (Section 4, `eq: e1`, lines 348–386).
-/

public section

open Filter Polynomial Set
open scoped Topology ArithmeticFunction.omega ArithmeticFunction.Omega

namespace Papers.arxiv_2411_03330

/-! ### 1. $k$-Composites in Arithmetic Progressions -/

/-- A natural number $m$ is a *$k$-composite* (in the squarefree distinct-prime sense of
Section 4) if it is squarefree and has exactly $k$ prime factors. -/
@[expose] def IsKComposite (k m : ℕ) : Prop :=
  Squarefree m ∧ m.primeFactors.card = k

/-- Definitional equality for `IsKComposite`. -/
lemma isKComposite_def (k m : ℕ) :
    IsKComposite k m = (Squarefree m ∧ m.primeFactors.card = k) :=
  rfl

/-- Unfolding characterization of `IsKComposite`. -/
@[simp, grind =]
theorem isKComposite_iff {k m : ℕ} :
    IsKComposite k m ↔ Squarefree m ∧ m.primeFactors.card = k :=
  Iff.rfl

/-- Any $k$-composite has $\omega(m) = k$ distinct prime factors. -/
theorem IsKComposite.cardDistinctFactors_eq {k m : ℕ} (h : IsKComposite k m) :
    ω m = k := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact h.2

/-- Any $k$-composite has $\Omega(m) = k$ prime factors counted with multiplicity. -/
theorem IsKComposite.cardFactors_eq {k m : ℕ} (h : IsKComposite k m) :
    Ω m = k := by
  have hm0 : m ≠ 0 := h.1.ne_zero
  rw [← ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hm0 |>.mpr h.1]
  exact h.cardDistinctFactors_eq

/-- For $k \ge 2$, every $k$-composite is composite ($1 < m \land \neg m.\mathrm{Prime}$). -/
theorem IsKComposite.isComposite {k m : ℕ} (hk : 2 ≤ k) (h : IsKComposite k m) :
    1 < m ∧ ¬ m.Prime := by
  have hm0 : m ≠ 0 := h.1.ne_zero
  have hm1 : 1 < m := by
    by_contra hle
    have : m = 1 := by omega
    subst this
    simp [isKComposite_iff] at h
    omega
  refine ⟨hm1, fun hp ↦ ?_⟩
  have hcard : m.primeFactors.card = 1 := by
    rw [hp.primeFactors, Finset.card_singleton]
  have := h.2
  omega

/-- A prime number $p$ is a $1$-composite. -/
theorem isKComposite_one_of_prime {p : ℕ} (hp : p.Prime) : IsKComposite 1 p :=
  ⟨hp.squarefree, by rw [hp.primeFactors, Finset.card_singleton]⟩

/-- Multiplying a $k$-composite $m$ by a prime $p > m$ yields a $(k + 1)$-composite. -/
theorem IsKComposite.mul_prime_of_gt {k m p : ℕ} (hm : IsKComposite k m) (hp : p.Prime)
    (hmp : m < p) : IsKComposite (k + 1) (p * m) := by
  have hm0 : m ≠ 0 := hm.1.ne_zero
  have hp0 : p ≠ 0 := hp.ne_zero
  have hndvd : ¬ p ∣ m := fun hdvd ↦ by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
    omega
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hm.1⟩, ?_⟩
  rw [Nat.primeFactors_mul hp0 hm0, hp.primeFactors, Finset.singleton_union,
    Finset.card_insert_of_notMem, hm.2, add_comm]
  rw [Nat.mem_primeFactors]
  tauto

/-- Key algebraic identity (`eq: e1`) used in the induction for $k$-composites:
$a(s a(am+b) + m) + b = (s a^2 + 1)(am + b)$. -/
theorem linear_twisted_step (a b m s : ℤ) :
    a * (s * a * (a * m + b) + m) + b = (s * a ^ 2 + 1) * (a * m + b) := by
  ring

private lemma exists_kComposite_linear_gt {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b)
    (k : ℕ) (hk : 1 ≤ k) (B : ℕ) :
    ∃ n : ℤ, ∃ m : ℕ, B < m ∧ a * n + b = (m : ℤ) ∧ IsKComposite k m := by
  induction k, hk using Nat.le_induction generalizing B with
  | base =>
    have ha_nat_ne : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
    have hcop_nat : IsCoprime b (a.natAbs : ℤ) := by
      rcases hab with ⟨u, v, huv⟩
      rcases Int.natAbs_eq a with ha_pos | ha_neg
      · refine ⟨v, u, ?_⟩
        rw [← ha_pos]
        linarith
      · refine ⟨v, -u, ?_⟩
        have ha_eq : (a.natAbs : ℤ) = -a := by linarith
        rw [ha_eq]
        linarith
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_zmodEq B ha_nat_ne hcop_nat
    have hdvd_abs : (a.natAbs : ℤ) ∣ (p : ℤ) - b :=
      Int.modEq_iff_dvd.mp hp_mod.symm
    have hdvd : a ∣ (p : ℤ) - b :=
      Int.natAbs_dvd.mp hdvd_abs
    obtain ⟨n, hn⟩ := hdvd
    refine ⟨n, p, hp_gt, ?_, isKComposite_one_of_prime hp_prime⟩
    linarith
  | succ k hk ih =>
    obtain ⟨m₀, u, hu_gt, hmu, hu_comp⟩ := ih B
    have ha2_ne : (a ^ 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (pow_ne_zero 2 ha)
    have hcop1 : IsCoprime (1 : ℤ) ((a ^ 2).natAbs : ℤ) := isCoprime_one_left
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_zmodEq u ha2_ne hcop1
    have hdvd_abs : ((a ^ 2).natAbs : ℤ) ∣ (p : ℤ) - 1 :=
      Int.modEq_iff_dvd.mp hp_mod.symm
    have hdvd : a ^ 2 ∣ (p : ℤ) - 1 :=
      Int.natAbs_dvd.mp hdvd_abs
    obtain ⟨s, hs⟩ := hdvd
    have hpa2 : s * a ^ 2 + 1 = (p : ℤ) := by linarith
    refine ⟨s * a * (a * m₀ + b) + m₀, p * u, ?_, ?_,
      hu_comp.mul_prime_of_gt hp_prime hp_gt⟩
    · have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu_comp.1.ne_zero
      nlinarith
    · rw [linear_twisted_step, hpa2, hmu, Nat.cast_mul]

/-- **Section 4 (`main.tex:359-370`)**: For any coprime integers $a \neq 0$ and $b$ and any
$k \ge 1$, there are infinitely many $n \in \mathbb{Z}$ for which $a n + b$ is a positive
$k$-composite (a product of $k$ distinct primes). -/
theorem infinite_isKComposite_linear {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b)
    {k : ℕ} (hk : 1 ≤ k) :
    {n : ℤ | ∃ m : ℕ, a * n + b = (m : ℤ) ∧ IsKComposite k m}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let Bn : ℕ := hfin.toFinset.sup Int.natAbs
  let B : ℕ := a.natAbs * Bn + b.natAbs
  obtain ⟨n, m, hm_gt, hmn, hm_comp⟩ := exists_kComposite_linear_gt ha hab k hk B
  have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨m, hmn, hm_comp⟩
  have hn_abs : n.natAbs ≤ Bn := Finset.le_sup (f := Int.natAbs) hn_mem
  have hm_le : m ≤ B := by
    have h1 : (m : ℤ) ≤ ((B : ℕ) : ℤ) := by
      calc (m : ℤ) = a * n + b := hmn.symm
        _ ≤ |a * n + b| := le_abs_self _
        _ ≤ |a * n| + |b| := abs_add_le _ _
        _ = |a| * |n| + |b| := by rw [abs_mul]
        _ = ((a.natAbs * n.natAbs + b.natAbs : ℕ) : ℤ) := by
            push_cast
            simp
        _ ≤ ((B : ℕ) : ℤ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left _ hn_abs) _
    exact Nat.cast_le.mp h1
  omega

/-- Corollary for $\omega(an + b) = k$ (number of distinct prime factors). -/
theorem infinite_cardDistinctFactors_linear {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b)
    {k : ℕ} (hk : 1 ≤ k) :
    {n : ℤ | ∃ m : ℕ, a * n + b = (m : ℤ) ∧ ω m = k}.Infinite :=
  (infinite_isKComposite_linear ha hab hk).mono fun _ h ↦ by
    rcases h with ⟨m, hmn, hm⟩
    exact ⟨m, hmn, hm.cardDistinctFactors_eq⟩

/-- Corollary for $\Omega(an + b) = k$ (number of prime factors with multiplicity). -/
theorem infinite_cardFactors_linear {a b : ℤ} (ha : a ≠ 0) (hab : IsCoprime a b)
    {k : ℕ} (hk : 1 ≤ k) :
    {n : ℤ | ∃ m : ℕ, a * n + b = (m : ℤ) ∧ Ω m = k}.Infinite :=
  (infinite_isKComposite_linear ha hab hk).mono fun _ h ↦ by
    rcases h with ⟨m, hmn, hm⟩
    exact ⟨m, hmn, hm.cardFactors_eq⟩

/-! ### 2. Composite Values of Non-Constant Polynomials -/

/-- **Section 4 (`main.tex:375-376`)**: If $f \in \mathbb{Z}[X]$ is a non-constant polynomial with
positive leading coefficient, then $f(n)$ is a positive composite integer for infinitely many
$n \in \mathbb{N}$. -/
theorem infinite_isComposite_polynomial_eval_pos {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree)
    (hlead : 0 < f.leadingCoeff) :
    {n : ℕ | Int.IsComposite (f.eval (n : ℤ))}.Infinite := by
  let fR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hdegR : 0 < fR.degree := by
    have hnatR : fR.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective
      Int.cast_injective f
    rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hnatR; omega)]
    exact Nat.cast_pos.mpr (by omega)
  have hleadR : 0 ≤ fR.leadingCoeff := by
    change 0 ≤ (f.map (Int.castRingHom ℝ)).leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    simp only [Int.coe_castRingHom]
    exact_mod_cast hlead.le
  have htend : Tendsto (fun x : ℝ ↦ fR.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdegR hleadR
  have htend_nat : Tendsto (fun n : ℕ ↦ f.eval (n : ℤ)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htend (B : ℝ))
    refine Filter.eventually_atTop.mpr ⟨⌈max M 0⌉₊, fun n hn ↦ ?_⟩
    have hnM : M ≤ (n : ℝ) := le_trans (le_max_left M 0) (Nat.le_of_ceil_le hn)
    have hevalR : (B : ℝ) ≤ ((Polynomial.eval (n : ℤ) f : ℤ) : ℝ) := by
      have h1 : (B : ℝ) ≤ (f.map (Int.castRingHom ℝ)).eval ((n : ℤ) : ℝ) := by
        simpa [fR] using hM (n : ℝ) hnM
      rw [Polynomial.eval_map] at h1
      have hhom : ((Polynomial.eval (n : ℤ) f : ℤ) : ℝ) =
          Polynomial.eval₂ (Int.castRingHom ℝ) ((n : ℤ) : ℝ) f := by
        simp
      linarith
    exact_mod_cast hevalR
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htend_nat 2)
  let c : ℤ := f.eval (k : ℤ)
  have hc_gt : 1 < c := by
    have := hk k le_rfl
    omega
  have hc_pos : 0 < c := by omega
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp htend_nat (c + 1))
  rw [Set.infinite_iff_exists_gt]
  intro N
  let j : ℕ := max (J + N + 1) 1
  let n : ℕ := k + j * c.toNat
  have hcnat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
  have hn_eq : (n : ℤ) = (k : ℤ) + (j : ℤ) * c := by
    simp only [n, Nat.cast_add, Nat.cast_mul, hcnat]
  have hdvd : c ∣ f.eval (n : ℤ) := by
    have hsub := Polynomial.sub_dvd_eval_sub (n : ℤ) (k : ℤ) f
    have hdiff : (n : ℤ) - (k : ℤ) = (j : ℤ) * c := by linarith
    rw [hdiff] at hsub
    obtain ⟨q, hq⟩ := hsub
    refine ⟨(j : ℤ) * q + 1, ?_⟩
    dsimp [c] at hq ⊢
    linarith
  have hn_ge_J : J ≤ n := by
    have h1 : 1 ≤ c.toNat := by omega
    have h2 : J + N + 1 ≤ j := le_max_left _ _
    have h3 : j ≤ j * c.toNat := Nat.le_mul_of_pos_right j h1
    omega
  have hgt_c : c < f.eval (n : ℤ) := by
    have := hJ n hn_ge_J
    omega
  refine ⟨n, Int.isComposite_of_dvd_of_lt hc_gt hgt_c hdvd, ?_⟩
  have h1 : 1 ≤ c.toNat := by omega
  have h2 : J + N + 1 ≤ j := le_max_left _ _
  have h3 : j ≤ j * c.toNat := Nat.le_mul_of_pos_right j h1
  omega

/-- **Section 4 (`main.tex:375-376`)**: For every non-constant polynomial $f \in \mathbb{Z}[X]$
($\deg f \ge 1$), $|f(n)|$ is a composite natural number for infinitely many $n \in \mathbb{N}$. -/
theorem infinite_isComposite_polynomial_eval {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) :
    {n : ℕ | 1 < (f.eval (n : ℤ)).natAbs ∧ ¬ (f.eval (n : ℤ)).natAbs.Prime}.Infinite := by
  have hlc_ne : f.leadingCoeff ≠ 0 := by
    intro h0
    have hf0 : f = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    simp [hf0] at hdeg
  rcases lt_trichotomy f.leadingCoeff 0 with hneg | hzero | hpos
  · have hdeg' : 1 ≤ (-f).natDegree := by simpa using hdeg
    have hlead' : 0 < (-f).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      linarith
    refine (infinite_isComposite_polynomial_eval_pos hdeg' hlead').mono fun n hn ↦ ?_
    change Int.IsComposite ((-f).eval (n : ℤ)) at hn
    rw [Polynomial.eval_neg] at hn
    have hpos_val : 0 < -f.eval (n : ℤ) := hn.pos
    have habs_eq : ((f.eval (n : ℤ)).natAbs : ℤ) = -f.eval (n : ℤ) :=
      Int.ofNat_natAbs_of_nonpos (by linarith)
    change 1 < (f.eval (n : ℤ)).natAbs ∧ ¬ (f.eval (n : ℤ)).natAbs.Prime
    rw [← Int.isComposite_natCast_iff, habs_eq]
    exact hn
  · exact absurd hzero hlc_ne
  · refine (infinite_isComposite_polynomial_eval_pos hdeg hpos).mono fun n hn ↦ ?_
    change Int.IsComposite (f.eval (n : ℤ)) at hn
    change 1 < (f.eval (n : ℤ)).natAbs ∧ ¬ (f.eval (n : ℤ)).natAbs.Prime
    rw [← Int.isComposite_natCast_iff, Int.natAbs_of_nonneg hn.pos.le]
    exact hn

/-! ### 3. $3$-Composites in $4n + 3$ Assuming the Twin Prime Conjecture -/

/-- Algebraic identity (`main.tex:381`): $4(5k^2 - 2) + 3 = 5(2k - 1)(2k + 1)$ for all $k \ge 1$. -/
theorem four_mul_five_sq_sub_two_add_three {k : ℕ} (hk : 1 ≤ k) :
    4 * (5 * k ^ 2 - 2) + 3 = 5 * (2 * k - 1) * (2 * k + 1) := by
  zify [show 2 ≤ 5 * k ^ 2 by nlinarith, show 1 ≤ 2 * k by omega]
  ring

/-- **Section 4 (`main.tex:380-382`)**: Assuming the Twin Prime Conjecture
(`{p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite`), there are infinitely many $n \in \mathbb{N}$
such that $4n + 3$ is a $3$-composite (a product of $3$ distinct primes, hence also satisfying
$\omega(4n+3) = \Omega(4n+3) = 3$). -/
theorem infinite_isThreeComposite_four_mul_add_three_of_twinPrimeConjecture
    (htwin : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite) :
    {n : ℕ | IsKComposite 3 (4 * n + 3)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, ⟨hp_prime, hp2_prime⟩, hp_gt⟩ := htwin.exists_gt (2 * N + 7)
  have hp_ge : 2 * N + 7 ≤ p := hp_gt.le
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    obtain ⟨m, rfl⟩ := hp_prime.odd_of_ne_two hne2
    omega
  let k : ℕ := (p + 1) / 2
  have hk_ge : N + 4 ≤ k := by dsimp [k]; omega
  have hp_eq : 2 * k - 1 = p := by dsimp [k]; omega
  have hp2_eq : 2 * k + 1 = p + 2 := by dsimp [k]; omega
  let n : ℕ := 5 * k ^ 2 - 2
  have hn_gt : N < n := by
    have hk4 : 4 ≤ k := by omega
    have hsq : 16 ≤ k ^ 2 := by nlinarith
    have hk_le_sq : k ≤ k ^ 2 := by nlinarith
    dsimp [n]
    omega
  have hval : 4 * n + 3 = 5 * (p * (p + 2)) := by
    dsimp [n]
    rw [four_mul_five_sq_sub_two_add_three (by omega), hp_eq, hp2_eq, mul_assoc]
  have h2 : IsKComposite 2 (p * (p + 2)) := by
    have hcop : Nat.Coprime p (p + 2) := hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have : p ∣ 2 := (Nat.dvd_add_right dvd_rfl).mp hdvd
      have := Nat.le_of_dvd (by norm_num) this
      omega
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hp2_prime.squarefree⟩, ?_⟩
    rw [Nat.primeFactors_mul hp_prime.ne_zero hp2_prime.ne_zero, hp_prime.primeFactors,
      hp2_prime.primeFactors, Finset.singleton_union,
      Finset.card_insert_of_notMem (by simp)]
    simp
  have h3 : IsKComposite 3 (5 * (p * (p + 2))) := by
    have h5prime : Nat.Prime 5 := by decide
    have hcop5 : Nat.Coprime 5 (p * (p + 2)) := by
      refine h5prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      rcases h5prime.dvd_mul.mp hdvd with h5p | h5p2
      · rcases hp_prime.eq_one_or_self_of_dvd 5 h5p with h | h <;> omega
      · rcases hp2_prime.eq_one_or_self_of_dvd 5 h5p2 with h | h <;> omega
    refine ⟨(Nat.squarefree_mul hcop5).mpr ⟨h5prime.squarefree, h2.1⟩, ?_⟩
    rw [Nat.primeFactors_mul h5prime.ne_zero (mul_ne_zero hp_prime.ne_zero hp2_prime.ne_zero),
      h5prime.primeFactors, Finset.singleton_union, Finset.card_insert_of_notMem, h2.2]
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hdvd, -⟩
    rcases h5prime.dvd_mul.mp hdvd with h5p | h5p2
    · rcases hp_prime.eq_one_or_self_of_dvd 5 h5p with h | h <;> omega
    · rcases hp2_prime.eq_one_or_self_of_dvd 5 h5p2 with h | h <;> omega
  refine ⟨n, ?_, hn_gt⟩
  change IsKComposite 3 (4 * n + 3)
  rw [hval]
  exact h3

/-! ### 4. Real Solution to $4^x + 5^x = 6^x$ via Intermediate Value Theorem -/

/-- **Section 4 (`main.tex:384-385`)**: Applying the Intermediate Value Theorem to
$f(x) = 4^x + 5^x - 6^x$ on $[2, 3]$ yields a real exponent $s \in (2, 3)$ such that
$4^s + 5^s = 6^s$. -/
theorem exists_real_four_pow_add_five_pow_eq_six_pow :
    ∃ s : ℝ, s ∈ Set.Ioo (2 : ℝ) 3 ∧ Real.rpow 4 s + Real.rpow 5 s = Real.rpow 6 s := by
  let f : ℝ → ℝ := fun x ↦ Real.rpow 4 x + Real.rpow 5 x - Real.rpow 6 x
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hf2 : 0 < f 2 := by
    dsimp [f]
    norm_num
  have hf3 : f 3 < 0 := by
    dsimp [f]
    norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (f 3) (f 2) := ⟨hf3, hf2⟩
  obtain ⟨s, hs_mem, hs_eq⟩ :=
    intermediate_value_Ioo' (by norm_num : (2 : ℝ) ≤ 3) hcont.continuousOn h0_mem
  exact ⟨s, hs_mem, sub_eq_zero.mp hs_eq⟩

end Papers.arxiv_2411_03330
