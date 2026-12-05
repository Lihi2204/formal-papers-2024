module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "A note on the
   Independent domination polynomial of zero divisor graph of rings", arXiv:2401.02559 (v1),
   https://arxiv.org/abs/2401.02559. Original paper copyright (c) 2024 Bilal Ahmad Rather,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02559.PolynomialProps
public import Papers.arxiv_2401_02559.ZeroDivisorStrata

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems on Unimodality, Log-Concavity, and Complex Zeros of $D_i(\Gamma(\mathbb{Z}_n), x)$

This module formalizes under standard Lean axioms the main classification theorems, complex-root
obstructions, refutations of earlier literature claims, concrete examples, and sharp errata repairs
for the independent domination polynomial $D_i(\Gamma(\mathbb{Z}_n), x)$ of the zero-divisor graph
of $\mathbb{Z}_n$ (`ZMod n`) from Section 2 of Bilal Ahmad Rather, *"A note on the Independent
domination polynomial of zero divisor graph of rings"* (`arXiv:2401.02559v1`).

## Main declarations

- **Prime, prime-square, and twice-prime moduli** ($n \in \{p, p^2, 2p\}$):
  - `isUnimodalPoly_zmod_prime`, `isLogConcavePoly_zmod_prime`, `satisfiesNewtonIneq_zmod_prime`.
  - `isUnimodalPoly_zmod_prime_sq`, `isLogConcavePoly_zmod_prime_sq`,
    `unimodal_and_logConcave_zmod_prime_sq`.
  - `isLogConcavePoly_zmod_two_mul_prime`, `isUnimodalPoly_zmod_two_mul_prime_iff`,
    `logConcave_and_unimodal_iff_zmod_two_mul_prime`,
    `two_le_polyOscillations_zmod_two_mul_prime`.
- **Semiprime moduli** ($n = p q$ for primes $p < q$, sharp repair + counterexample):
  - `isUnimodalPoly_zmod_mul_primes_iff`: unimodal if and only if $p = 2 \wedge q = 3$.
  - `isLogConcavePoly_zmod_mul_primes_iff` / `isLogConcavePoly_zmod_mul_primes_iff_totient`:
    log-concave if and only if $q - p \neq 2$ (equivalently $\varphi(q) - \varphi(p) \neq 2$).
  - `not_isLogConcavePoly_zmod_twin_primes`, `not_isLogConcavePoly_zmod_15`,
    `exists_primes_lt_not_isLogConcavePoly_zmod_mul_primes`.
- **Square-times-prime moduli** ($n = p^2 q$ for primes $q < p$):
  - `isLogConcavePoly_zmod_prime_sq_mul_prime_of_gt`,
    `not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt`,
    `logConcave_and_not_unimodal_zmod_prime_sq_mul_prime`,
    `two_le_polyOscillations_zmod_prime_sq_mul_prime_of_gt`,
    `polyOscillations_zmod_18`, `polyOscillations_zmod_75`.
- **Product of three distinct primes** ($n = p q r$ for primes $p < q < r$):
  - `not_isUnimodalPoly_zmod_mul_three_primes`,
    `isLogConcavePoly_zmod_mul_three_primes_iff` ($|\varphi(pq) - \varphi(r)| \neq 2$),
    `two_le_polyOscillations_zmod_mul_three_primes`,
    and concrete classifications for $n \in \{30, 42, 70, 105\}$.
- **Prime-power moduli** ($n = p^\alpha$, sharp repair + complete classification + counterexamples):
  - `indepDominationPolynomial_zmod_81`, `coeff_18_indepDominationPolynomial_zmod_81`.
  - `isLogConcavePoly_zmod_prime_pow`: unconditional log-concavity for all primes $p$ and all
    $\alpha \in \mathbb{N}$.
  - `isUnimodalPoly_zmod_prime_pow_iff`: unimodal if and only if
    $\alpha \le 2 \vee (p = 2 \wedge \alpha = 3)$.
  - `not_isUnimodalPoly_zmod_prime_pow`, `not_isUnimodalPoly_zmod_prime_pow_of_odd_prime`,
    `two_le_polyOscillations_zmod_prime_pow`, and boundary counterexamples
    `isUnimodalPoly_zmod_9` and `isUnimodalPoly_zmod_8`.
- **Complex roots, Newton's inequalities, and refutations of Gürsoy–Ülker–Gürsoy**:
  - `exists_complex_root_zmod_mul_primes`, `exists_complex_root_zmod_mul_odd_primes`,
    `exists_complex_root_zmod_prime_sq_mul_prime`, `exists_complex_root_zmod_mul_three_primes`,
    `exists_complex_root_zmod_prime_pow`, `exists_complex_root_zmod_odd_prime_pow`.
  - Exact complex roots for $n = 15$ (`aeval_indepDominationPolynomial_zmod_15_eq_zero_iff`) and
    $n = 105$ (`aeval_I_indepDominationPolynomial_zmod_105`), plus complex-root and Newton
    verifications on $n \in \{15, 30, 70, 75, 105, 243, 729\}$.
  - `gursoy_theorem_10_false_for_all_odd_primes`, `refutation_of_gursoy_theorem_10`.

## Source correspondence

- `arXiv:2401.02559v1`, Section 2, Theorem 2.1, Note 1, Examples 1–5, and Figures 1–2
  (lines 146–209): refutations of Theorem 10 of Gürsoy, Ülker, and Gürsoy, failure of
  real-rootedness and Newton-inequality applicability, and explicit/existential complex zeros for
  $\mathbb{Z}_{15}$, $\mathbb{Z}_{75}$, $\mathbb{Z}_{105}$, $\mathbb{Z}_{243}$, and
  $\mathbb{Z}_{729}$.
- `arXiv:2401.02559v1`, Section 2, Proposition 2.2 (lines 214–222) and Section 3 (line 317):
  unimodality and log-concavity for $\mathbb{Z}_p$, $\mathbb{Z}_{p^2}$, and $\mathbb{Z}_{2p}$.
- `arXiv:2401.02559v1`, Section 2, Proposition 2.3 (lines 225–227): unimodality and log-concavity
  for $\mathbb{Z}_{pq}$ ($p < q$).
- `arXiv:2401.02559v1`, Section 2, Proposition 2.4 and oscillation remark (lines 230–241):
  log-concavity, non-unimodality, and oscillations for $\mathbb{Z}_{p^2 q}$ ($p > q$).
- `arXiv:2401.02559v1`, Section 2, Proposition 2.5 and items 1–4 (lines 245–275): non-unimodality,
  log-concavity criterion $|\varphi(pq) - \varphi(r)| \neq 2$, and concrete evaluations for
  $\mathbb{Z}_{30}$, $\mathbb{Z}_{70}$, $\mathbb{Z}_{42}$, and $\mathbb{Z}_{105}$.
- `arXiv:2401.02559v1`, Section 2, Theorems 2.6 and 2.7 (lines 278–312): prime-power closed forms,
  log-concavity, and non-unimodality for $\mathbb{Z}_{p^\alpha}$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02559

open Polynomial

/-! ### 1. Prime, Prime-Square, and Twice-Prime Moduli ($n \in \{p, p^2, 2p\}$) -/

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_p), x) = 1$ is unimodal. -/
theorem isUnimodalPoly_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod p)).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_prime hp, ← map_one C]
  exact isUnimodalPoly_C 1

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_p), x) = 1$ is log-concave. -/
theorem isLogConcavePoly_zmod_prime {p : ℕ} (hp : p.Prime) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod p)).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_prime hp, ← map_one C]
  exact isLogConcavePoly_C 1

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_p), x) = 1$ satisfies Newton's inequalities. -/
theorem satisfiesNewtonIneq_zmod_prime {p : ℕ} (hp : p.Prime) :
    SatisfiesNewtonIneq (SimpleGraph.zeroDivisorGraph (ZMod p)).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_prime hp, ← map_one C]
  exact satisfiesNewtonIneq_C 1

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_p), x) = 1$ has zero coefficient oscillations. -/
theorem polyOscillations_zmod_prime {p : ℕ} (hp : p.Prime) :
    polyOscillations (SimpleGraph.zeroDivisorGraph (ZMod p)).indepDominationPolynomial = 0 := by
  rw [indepDominationPolynomial_zmod_prime hp, ← map_one C]
  exact polyOscillations_C 1

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1) x$ is unimodal. -/
theorem isUnimodalPoly_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_prime_sq hp, ← pow_one X]
  exact isUnimodalPoly_C_mul_X_pow (Nat.cast_nonneg _) 1

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1) x$ is log-concave. -/
theorem isLogConcavePoly_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_prime_sq hp, ← pow_one X]
  exact isLogConcavePoly_C_mul_X_pow _ 1

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_{p^2}), x)$ is both unimodal and log-concave. -/
theorem unimodal_and_logConcave_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial ∧
      IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial :=
  ⟨isUnimodalPoly_zmod_prime_sq hp, isLogConcavePoly_zmod_prime_sq hp⟩

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1) x$ satisfies Newton's
inequalities. -/
theorem satisfiesNewtonIneq_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    SatisfiesNewtonIneq
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_prime_sq hp]
  refine satisfiesNewtonIneq_of_natDegree_le_one ?_
  exact (natDegree_C_mul_le _ X).trans (by simp)

/-- For every prime $p$, $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1) x$ has zero coefficient
oscillations. -/
theorem polyOscillations_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    polyOscillations
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial = 0 := by
  rw [indepDominationPolynomial_zmod_prime_sq hp]
  refine polyOscillations_of_natDegree_le_one ?_
  exact (natDegree_C_mul_le _ X).trans (by simp)

/-- For every odd prime $p > 2$, $D_i(\Gamma(\mathbb{Z}_{2p}), x) = x + x^{p - 1}$ is log-concave.
-/
theorem isLogConcavePoly_zmod_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_two_mul_prime hp hp2]
  have h1 : (X : Polynomial ℤ) + X ^ (p - 1) = X ^ 1 + X ^ (p - 1) := by rw [pow_one]
  rw [h1, isLogConcavePoly_X_pow_add_X_pow_iff (by omega)]
  intro heq
  have hp4 : p = 4 := by omega
  subst hp4
  exact absurd hp (by decide)

/-- For every odd prime $p > 2$, $D_i(\Gamma(\mathbb{Z}_{2p}), x) = x + x^{p - 1}$ is unimodal if
and only if $p = 3$. -/
theorem isUnimodalPoly_zmod_two_mul_prime_iff {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).indepDominationPolynomial ↔
      p = 3 := by
  rw [indepDominationPolynomial_zmod_two_mul_prime hp hp2]
  have h1 : (X : Polynomial ℤ) + X ^ (p - 1) = X ^ 1 + X ^ (p - 1) := by rw [pow_one]
  rw [h1, isUnimodalPoly_X_pow_add_X_pow_iff (by omega)]
  omega

/-- Combined log-concavity and unimodality characterization for $\Gamma(\mathbb{Z}_{2p})$ when
$p > 2$ is prime. -/
theorem logConcave_and_unimodal_iff_zmod_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).indepDominationPolynomial ∧
      (IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).indepDominationPolynomial ↔
        p = 3) :=
  ⟨isLogConcavePoly_zmod_two_mul_prime hp hp2, isUnimodalPoly_zmod_two_mul_prime_iff hp hp2⟩

/-- Whenever $p > 3$ is prime, $D_i(\Gamma(\mathbb{Z}_{2p}), x) = x + x^{p - 1}$ has at least two
direction changes ($\eta \ge 2$). -/
theorem two_le_polyOscillations_zmod_two_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    2 ≤ polyOscillations
      (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).indepDominationPolynomial := by
  rw [indepDominationPolynomial_zmod_two_mul_prime hp (by omega)]
  set P : Polynomial ℤ := X + X ^ (p - 1)
  have hc : ∀ k, P.coeff k = (if k = 1 then 1 else 0) + (if k = p - 1 then 1 else 0) := fun k ↦ by
    rw [show P = X ^ 1 + X ^ (p - 1) by simp [P], coeff_add, coeff_X_pow, coeff_X_pow]
  have hc0 : P.coeff 0 = 0 := by
    rw [hc, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; rfl
  have hc1 : P.coeff 1 = 1 := by rw [hc]; split_ifs <;> omega
  have hc2 : P.coeff 2 = 0 := by rw [hc]; split_ifs <;> omega
  have hcp : P.coeff (p - 1) = 1 := by rw [hc]; split_ifs <;> omega
  have hdeg : p - 1 ≤ P.natDegree := P.le_natDegree_of_ne_zero (by rw [hcp]; exact one_ne_zero)
  exact two_le_polyOscillations_of_up_down_up (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := p - 1)
    (by omega) (by omega) (by omega) hdeg (by omega) (by omega) (by omega)

/-! ### 2. Semiprime Moduli $n = p q$ ($p < q$) and Twin-Prime Counterexamples -/

/-- For primes $p < q$, $D_i(\Gamma(\mathbb{Z}_{pq}), x) = x^{p - 1} + x^{q - 1}$ is unimodal if
and only if $p = 2$ and $q = 3$. -/
theorem isUnimodalPoly_zmod_mul_primes_iff {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial ↔
      p = 2 ∧ q = 3 := by
  have hp2 := hp.two_le
  rw [indepDominationPolynomial_zmod_mul_primes hp hq hpq.ne,
    isUnimodalPoly_X_pow_add_X_pow_iff (by omega)]
  refine ⟨fun h ↦ ?_, fun ⟨hp_eq, hq_eq⟩ ↦ by omega⟩
  have hqp1 : q = p + 1 := by omega
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · exact ⟨rfl, hqp1⟩
  · exfalso
    have hq_even : 2 ∣ q := ⟨(p + 1) / 2, by omega⟩
    have hq2 : 2 = q := (hq.eq_one_or_self_of_dvd 2 hq_even).resolve_left (by decide)
    omega

/-- Sharp log-concavity characterization for semiprime moduli: for primes $p < q$,
$D_i(\Gamma(\mathbb{Z}_{pq}), x) = x^{p - 1} + x^{q - 1}$ is log-concave if and only if
$q - p \neq 2$ (that is, $(p, q)$ is not a twin prime pair). -/
theorem isLogConcavePoly_zmod_mul_primes_iff {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial ↔
      q - p ≠ 2 := by
  have hp2 := hp.two_le
  rw [indepDominationPolynomial_zmod_mul_primes hp hq hpq.ne,
    isLogConcavePoly_X_pow_add_X_pow_iff (by omega)]
  omega

/-- Totient formulation of `isLogConcavePoly_zmod_mul_primes_iff`: for primes $p < q$,
$D_i(\Gamma(\mathbb{Z}_{pq}), x)$ is log-concave if and only if
$\varphi(q) - \varphi(p) \neq 2$. -/
theorem isLogConcavePoly_zmod_mul_primes_iff_totient {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial ↔
      q.totient - p.totient ≠ 2 := by
  rw [isLogConcavePoly_zmod_mul_primes_iff hp hq hpq, Nat.totient_prime hp, Nat.totient_prime hq]
  have := hp.two_le
  omega

/-- Every twin prime pair $q = p + 2$ yields a non-log-concave zero-divisor independent domination
polynomial $D_i(\Gamma(\mathbb{Z}_{pq}), x)$. -/
theorem not_isLogConcavePoly_zmod_twin_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (htwin : q = p + 2) :
    ¬ IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial := by
  rw [isLogConcavePoly_zmod_mul_primes_iff hp hq (by omega)]
  omega

/-- Concrete counterexample on $\mathbb{Z}_{3 \cdot 5} = \mathbb{Z}_{15}$ ($3 < 5$ primes):
$D_i(\Gamma(\mathbb{Z}_{15}), x) = x^2 + x^4$ is not log-concave because $a_3^2 = 0 < 1 = a_2 a_4$.
-/
theorem not_isLogConcavePoly_zmod_15 :
    ¬ IsLogConcavePoly
      (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5))).indepDominationPolynomial :=
  not_isLogConcavePoly_zmod_twin_primes (by decide) (by decide) rfl

/-- Equivalent `ZMod 15` form of `not_isLogConcavePoly_zmod_15`. -/
theorem not_isLogConcavePoly_zmod_15' :
    ¬ IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 15)).indepDominationPolynomial :=
  not_isLogConcavePoly_zmod_15

/-- Concrete twin-prime counterexample on $\mathbb{Z}_{5 \cdot 7} = \mathbb{Z}_{35}$:
$D_i(\Gamma(\mathbb{Z}_{35}), x) = x^4 + x^6$ is not log-concave. -/
theorem not_isLogConcavePoly_zmod_35 :
    ¬ IsLogConcavePoly
      (SimpleGraph.zeroDivisorGraph (ZMod (5 * 7))).indepDominationPolynomial :=
  not_isLogConcavePoly_zmod_twin_primes (by decide) (by decide) rfl

/-- Existential witness refuting unconditional log-concavity for semiprime moduli $\mathbb{Z}_{pq}$
with primes $p < q$. -/
theorem exists_primes_lt_not_isLogConcavePoly_zmod_mul_primes :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      ¬ IsLogConcavePoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial :=
  ⟨3, 5, by decide, by decide, by decide, not_isLogConcavePoly_zmod_15⟩

/-! ### 3. Square-Times-Prime Moduli $n = p^2 q$ ($q < p$) -/

private lemma prime_sq_mul_prime_exponents {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    let e₁ := q.totient + (p * q).totient
    let e₂ := (p ^ 2).totient + 1
    let e₃ := (p ^ 2).totient + (p * q).totient
    3 ≤ e₁ ∧ e₁ + 4 ≤ e₂ ∧ e₂ + 1 ≤ e₃ ∧ e₃ ≠ e₂ + 2 := by
  have hq2 := hq.two_le
  have hp3 : 3 ≤ p := by omega
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have htp : p.totient = p - 1 := Nat.totient_prime hp
  have htq : q.totient = q - 1 := Nat.totient_prime hq
  have htpq : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, htp, htq]
  have htp2 : (p ^ 2).totient = p * (p - 1) := by
    simpa using Nat.totient_prime_pow_succ hp 1
  intro e₁ e₂ e₃
  have he1 : e₁ = p * (q - 1) := by
    dsimp [e₁]; rw [htq, htpq]
    calc (q - 1) + (p - 1) * (q - 1) = (1 + (p - 1)) * (q - 1) := by ring
      _ = p * (q - 1) := by rw [show 1 + (p - 1) = p by omega]
  have he2 : e₂ = p * (p - 1) + 1 := by dsimp [e₂]; rw [htp2]
  have he3 : e₃ = p * (p - 1) + (p - 1) * (q - 1) := by dsimp [e₃]; rw [htp2, htpq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he1]
    have h1 : 1 ≤ q - 1 := by omega
    nlinarith
  · rw [he1, he2]
    have hsub : q - 1 + (p - q) = p - 1 := by omega
    have hmul : p * (q - 1) + p * (p - q) = p * (p - 1) := by
      calc p * (q - 1) + p * (p - q) = p * (q - 1 + (p - q)) := by ring
        _ = p * (p - 1) := by rw [hsub]
    have hge : 3 ≤ p * (p - q) := by
      have h1 : 1 ≤ p - q := by omega
      nlinarith
    omega
  · rw [he2, he3]
    have h1 : 2 ≤ p - 1 := by omega
    have h2 : 1 ≤ q - 1 := by omega
    have hprod : 2 ≤ (p - 1) * (q - 1) := by nlinarith
    omega
  · rw [he2, he3]
    intro heq
    have hprod3 : (p - 1) * (q - 1) = 3 := by omega
    by_cases hq_eq : q = 2
    · subst hq_eq
      have hp4 : p = 4 := by omega
      subst hp4
      exact absurd hp (by decide)
    · have hq3 : 3 ≤ q := by omega
      have h1 : 3 ≤ p - 1 := by omega
      have h2 : 2 ≤ q - 1 := by omega
      nlinarith

/-- For primes $q < p$, $D_i(\Gamma(\mathbb{Z}_{p^2 q}), x)$ is log-concave. -/
theorem isLogConcavePoly_zmod_prime_sq_mul_prime_of_gt {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    IsLogConcavePoly
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial := by
  obtain ⟨_, he12, he23, hne2⟩ := prime_sq_mul_prime_exponents hp hq hqp
  rw [indepDominationPolynomial_zmod_prime_sq_mul_prime hp hq hqp.ne']
  set e₁ := q.totient + (p * q).totient
  set e₂ := (p ^ 2).totient + 1
  set e₃ := (p ^ 2).totient + (p * q).totient
  refine isLogConcavePoly_of_support_subset (S := {e₁, e₂, e₃}) ?_ ?_
  · intro k hk
    rw [coeff_add, coeff_add, coeff_X_pow, Polynomial.coeff_C_mul_X_pow, coeff_X_pow] at hk
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    obtain ⟨h1, h2, h3⟩ := hnot
    simp [h1, h2, h3] at hk
  · intro a ha hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hmem
    rcases ha with rfl | rfl | rfl <;> rcases hmem with h | h | h <;> omega

/-- For primes $q < p$, $D_i(\Gamma(\mathbb{Z}_{p^2 q}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ¬ IsUnimodalPoly
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial := by
  obtain ⟨_, he12, he23, _⟩ := prime_sq_mul_prime_exponents hp hq hqp
  rw [indepDominationPolynomial_zmod_prime_sq_mul_prime hp hq hqp.ne']
  set e₁ := q.totient + (p * q).totient
  set e₂ := (p ^ 2).totient + 1
  set e₃ := (p ^ 2).totient + (p * q).totient
  set P : Polynomial ℤ := X ^ e₁ + C (p.totient : ℤ) * X ^ e₂ + X ^ e₃
  have hpt : (0 : ℤ) < (p.totient : ℤ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hc : ∀ k, P.coeff k =
      (if k = e₁ then 1 else 0) + (if k = e₂ then (p.totient : ℤ) else 0) +
        (if k = e₃ then 1 else 0) := fun k ↦ by
    rw [show P = X ^ e₁ + C (p.totient : ℤ) * X ^ e₂ + X ^ e₃ from rfl,
      coeff_add, coeff_add, coeff_X_pow, Polynomial.coeff_C_mul_X_pow, coeff_X_pow]
  have hc1 : 0 < P.coeff e₁ := by rw [hc]; split_ifs <;> omega
  have hcm : P.coeff (e₁ + 1) = 0 := by rw [hc]; split_ifs <;> omega
  have hc2 : 0 < P.coeff e₂ := by rw [hc]; split_ifs <;> omega
  exact not_isUnimodalPoly_of_internal_zero (Nat.lt_succ_self e₁) (by omega) hc1 hcm hc2

/-- Combined statement for $\Gamma(\mathbb{Z}_{p^2 q})$ when $q < p$ are primes: the independent
domination polynomial is log-concave and not unimodal. -/
theorem logConcave_and_not_unimodal_zmod_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    IsLogConcavePoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial :=
  ⟨isLogConcavePoly_zmod_prime_sq_mul_prime_of_gt hp hq hqp,
    not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt hp hq hqp⟩

/-- For primes $q < p$, $D_i(\Gamma(\mathbb{Z}_{p^2 q}), x)$ has at least two coefficient direction
changes ($\eta \ge 2$). -/
theorem two_le_polyOscillations_zmod_prime_sq_mul_prime_of_gt {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    2 ≤ polyOscillations
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial := by
  obtain ⟨he1_ge, he12, he23, _⟩ := prime_sq_mul_prime_exponents hp hq hqp
  rw [indepDominationPolynomial_zmod_prime_sq_mul_prime hp hq hqp.ne']
  set e₁ := q.totient + (p * q).totient
  set e₂ := (p ^ 2).totient + 1
  set e₃ := (p ^ 2).totient + (p * q).totient
  set P : Polynomial ℤ := X ^ e₁ + C (p.totient : ℤ) * X ^ e₂ + X ^ e₃
  have hpt : (0 : ℤ) < (p.totient : ℤ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hc : ∀ k, P.coeff k =
      (if k = e₁ then 1 else 0) + (if k = e₂ then (p.totient : ℤ) else 0) +
        (if k = e₃ then 1 else 0) := fun k ↦ by
    rw [show P = X ^ e₁ + C (p.totient : ℤ) * X ^ e₂ + X ^ e₃ from rfl,
      coeff_add, coeff_add, coeff_X_pow, Polynomial.coeff_C_mul_X_pow, coeff_X_pow]
  have hc0 : P.coeff 0 = 0 := by
    have h10 : 0 ≠ e₁ := by dsimp [e₁]; omega
    have h20 : 0 ≠ e₂ := by dsimp [e₁, e₂] at *; omega
    have h30 : 0 ≠ e₃ := by dsimp [e₁, e₂, e₃] at *; omega
    rw [hc, ite_eq_right_iff.mpr (fun h ↦ absurd h h10),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h20),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h30)]
    rfl
  have hc1 : P.coeff e₁ = 1 := by rw [hc]; split_ifs <;> omega
  have hcm : P.coeff (e₁ + 1) = 0 := by rw [hc]; split_ifs <;> omega
  have hc2 : P.coeff e₂ = (p.totient : ℤ) := by rw [hc]; split_ifs <;> omega
  have hdeg : e₂ ≤ P.natDegree := P.le_natDegree_of_ne_zero (by rw [hc2]; exact hpt.ne')
  exact two_le_polyOscillations_of_up_down_up (i₀ := 0) (i₁ := e₁) (i₂ := e₁ + 1) (i₃ := e₂)
    (by omega) (Nat.lt_succ_self e₁) (by omega) hdeg
    (by rw [hc0, hc1]; exact zero_lt_one)
    (by rw [hcm, hc1]; exact zero_lt_one)
    (by rw [hcm, hc2]; exact hpt)

/-- Exact oscillation count for $n = 18 = 3^2 \cdot 2$:
$\eta(D_i(\Gamma(\mathbb{Z}_{18}), x)) = \eta(x^3 + 2x^7 + x^8) = 3$. -/
theorem polyOscillations_zmod_18 :
    polyOscillations (SimpleGraph.zeroDivisorGraph (ZMod 18)).indepDominationPolynomial = 3 := by
  rw [indepDominationPolynomial_zmod_18]
  set P : Polynomial ℤ := X ^ 3 + 2 * X ^ 7 + X ^ 8
  have hdeg : P.natDegree = 8 := by dsimp [P]; compute_degree!
  have hc : ∀ i, P.coeff i =
      (if i = 3 then 1 else 0) + 2 * (if i = 7 then 1 else 0) + (if i = 8 then 1 else 0) :=
    fun i ↦ by simp [P, coeff_X_pow]
  rw [polyOscillations_def, hdeg]
  simp only [hc]
  rfl

/-- Exact oscillation count for $n = 75 = 5^2 \cdot 3$:
$\eta(D_i(\Gamma(\mathbb{Z}_{75}), x)) = \eta(x^{10} + 4x^{21} + x^{28}) = 4$. -/
theorem polyOscillations_zmod_75 :
    polyOscillations (SimpleGraph.zeroDivisorGraph (ZMod 75)).indepDominationPolynomial = 4 := by
  rw [indepDominationPolynomial_zmod_75]
  set P : Polynomial ℤ := X ^ 10 + 4 * X ^ 21 + X ^ 28
  have hdeg : P.natDegree = 28 := by dsimp [P]; compute_degree!
  have hc : ∀ i, P.coeff i =
      (if i = 10 then 1 else 0) + 4 * (if i = 21 then 1 else 0) + (if i = 28 then 1 else 0) :=
    fun i ↦ by simp [P, coeff_X_pow]
  rw [polyOscillations_def, hdeg]
  simp only [hc]
  rfl

/-! ### 4. Product of Three Primes $n = p q r$ ($p < q < r$) and Concrete Moduli -/

private lemma mul_three_primes_exponents {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    let e₁ := (p * r).totient + (p * q).totient + p.totient
    let e₂ := (q * r).totient + (p * q).totient + q.totient
    let e₃ := (q * r).totient + (p * r).totient + r.totient
    let e₄ := (q * r).totient + (p * r).totient + (p * q).totient
    1 ≤ e₁ ∧ e₁ + 5 ≤ e₂ ∧ e₂ + 4 ≤ e₃ ∧ e₂ + 2 ≤ e₄ ∧
      (e₄ = e₂ + 2 → ((p * q).totient : ℤ) - (r.totient : ℤ) = -2) ∧
      ((e₄ : ℤ) - (e₃ : ℤ) = ((p * q).totient : ℤ) - (r.totient : ℤ)) := by
  have hp2 := hp.two_le
  have hpr : p < r := hpq.trans hqr
  have hq_odd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
  have hr_odd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
  have hqr2 : q + 2 ≤ r := by omega
  let a := p - 1
  let b := q - 1
  let c := r - 1
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hab : a + 1 ≤ b := by dsimp [a, b]; omega
  have hbc : b + 2 ≤ c := by dsimp [b, c]; omega
  have hmul1 : a * c + c ≤ b * c := by
    calc a * c + c = (a + 1) * c := by ring
      _ ≤ b * c := Nat.mul_le_mul_right c hab
  have hmul2 : a * b + b + 2 * a + 2 ≤ a * c + c := by
    calc a * b + b + 2 * a + 2 = (a + 1) * (b + 2) := by ring
      _ ≤ (a + 1) * c := Nat.mul_le_mul_left (a + 1) hbc
      _ = a * c + c := by ring
  have hmul3 : c ≤ a * c := by
    simpa only [one_mul] using Nat.mul_le_mul_right c ha1
  have htp : p.totient = a := Nat.totient_prime hp
  have htq : q.totient = b := Nat.totient_prime hq
  have htr : r.totient = c := Nat.totient_prime hr
  have htpq : (p * q).totient = a * b := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne), htp, htq]
  have htpr : (p * r).totient = a * c := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hr).mpr hpr.ne), htp, htr]
  have htqr : (q * r).totient = b * c := by
    rw [Nat.totient_mul ((Nat.coprime_primes hq hr).mpr hqr.ne), htq, htr]
  intro e₁ e₂ e₃ e₄
  have he1 : e₁ = a * c + a * b + a := by dsimp [e₁]; rw [htpr, htpq, htp]
  have he2 : e₂ = b * c + a * b + b := by dsimp [e₂]; rw [htqr, htpq, htq]
  have he3 : e₃ = b * c + a * c + c := by dsimp [e₃]; rw [htqr, htpr, htr]
  have he4 : e₄ = b * c + a * c + a * b := by dsimp [e₄]; rw [htqr, htpr, htpq]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro heq
    have hac : a * c = b + 2 := by omega
    have ha_eq : a = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      have h2c : 2 * c ≤ a * c := Nat.mul_le_mul_right c ha2
      omega
    have hcb : c = b + 2 := by
      rw [ha_eq, one_mul] at hac
      exact hac
    rw [htpq, htr, ha_eq, one_mul, hcb, Nat.cast_add, Nat.cast_ofNat]
    omega
  · have h3z : (e₃ : ℤ) = ((q * r).totient : ℤ) + ((p * r).totient : ℤ) + (r.totient : ℤ) := by
      dsimp [e₃]
    have h4z : (e₄ : ℤ) =
        ((q * r).totient : ℤ) + ((p * r).totient : ℤ) + ((p * q).totient : ℤ) := by
      dsimp [e₄]
    linarith

private lemma coeff_zmod_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) (k : ℕ) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial.coeff k =
      (if k = (p * r).totient + (p * q).totient + p.totient then 1 else 0) +
        (if k = (q * r).totient + (p * q).totient + q.totient then 1 else 0) +
        (if k = (q * r).totient + (p * r).totient + r.totient then 1 else 0) +
        (if k = (q * r).totient + (p * r).totient + (p * q).totient then 1 else 0) := by
  rw [indepDominationPolynomial_zmod_mul_three_primes hp hq hr hpq.ne (hpq.trans hqr).ne hqr.ne]
  simp [coeff_X_pow]

/-- For primes $p < q < r$, $D_i(\Gamma(\mathbb{Z}_{pqr}), x)$ is never unimodal. -/
theorem not_isUnimodalPoly_zmod_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    ¬ IsUnimodalPoly
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial := by
  obtain ⟨_, he12, he23, he24, _, _⟩ := mul_three_primes_exponents hp hq hr hpq hqr
  have hc := coeff_zmod_mul_three_primes hp hq hr hpq hqr
  let e₁ := (p * r).totient + (p * q).totient + p.totient
  let e₂ := (q * r).totient + (p * q).totient + q.totient
  set P := (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial
  have hc1 : 0 < P.coeff e₁ := by rw [hc]; split_ifs <;> omega
  have hcm : P.coeff (e₁ + 1) = 0 := by rw [hc]; split_ifs <;> omega
  have hc2 : 0 < P.coeff e₂ := by rw [hc]; split_ifs <;> omega
  exact not_isUnimodalPoly_of_internal_zero (Nat.lt_succ_self e₁) (by omega) hc1 hcm hc2

/-- For primes $p < q < r$, $D_i(\Gamma(\mathbb{Z}_{pqr}), x)$ is log-concave if and only if
$|\varphi(pq) - \varphi(r)| \neq 2$. -/
theorem isLogConcavePoly_zmod_mul_three_primes_iff {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    IsLogConcavePoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial ↔
      |((p * q).totient : ℤ) - (r.totient : ℤ)| ≠ 2 := by
  obtain ⟨_, he12, he23, he24, he42_imp, hdiff34⟩ := mul_three_primes_exponents hp hq hr hpq hqr
  have hcoeff := coeff_zmod_mul_three_primes hp hq hr hpq hqr
  let e₁ := (p * r).totient + (p * q).totient + p.totient
  let e₂ := (q * r).totient + (p * q).totient + q.totient
  let e₃ := (q * r).totient + (p * r).totient + r.totient
  let e₄ := (q * r).totient + (p * r).totient + (p * q).totient
  set P := (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial
  refine ⟨fun hlc habs ↦ ?_, fun hne ↦ ?_⟩
  · have hcases : ((p * q).totient : ℤ) - (r.totient : ℤ) = 2 ∨
        ((p * q).totient : ℤ) - (r.totient : ℤ) = -2 := eq_or_eq_neg_of_abs_eq habs
    rcases hcases with hpos2 | hneg2
    · have he43 : e₄ = e₃ + 2 := by omega
      have ha0 : 0 < P.coeff e₃ := by rw [hcoeff]; split_ifs <;> omega
      have ha1 : P.coeff (e₃ + 1) = 0 := by rw [hcoeff]; split_ifs <;> omega
      have ha2 : 0 < P.coeff (e₃ + 2) := by rw [hcoeff]; split_ifs <;> omega
      exact not_isLogConcavePoly_of_gap_two ha0 ha1 ha2 hlc
    · have he34 : e₃ = e₄ + 2 := by omega
      have ha0 : 0 < P.coeff e₄ := by rw [hcoeff]; split_ifs <;> omega
      have ha1 : P.coeff (e₄ + 1) = 0 := by rw [hcoeff]; split_ifs <;> omega
      have ha2 : 0 < P.coeff (e₄ + 2) := by rw [hcoeff]; split_ifs <;> omega
      exact not_isLogConcavePoly_of_gap_two ha0 ha1 ha2 hlc
  · refine isLogConcavePoly_of_support_subset (S := {e₁, e₂, e₃, e₄}) ?_ ?_
    · intro k hk
      rw [hcoeff] at hk
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      obtain ⟨h1, h2, h3, h4⟩ := hnot
      dsimp [e₁, e₂, e₃, e₄] at h1 h2 h3 h4
      simp [h1, h2, h3, h4] at hk
    · intro a ha hmem
      have hne_pos : ((p * q).totient : ℤ) - (r.totient : ℤ) ≠ 2 := fun h ↦
        hne (by rw [h]; norm_num)
      have hne_neg : ((p * q).totient : ℤ) - (r.totient : ℤ) ≠ -2 := fun h ↦
        hne (by rw [h]; norm_num)
      have he4_ne_e2 : e₄ ≠ e₂ + 2 := fun h ↦ hne_neg (he42_imp h)
      have he4_ne_e3 : e₄ ≠ e₃ + 2 := by omega
      have he3_ne_e4 : e₃ ≠ e₄ + 2 := by omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hmem
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hmem with h | h | h | h <;> omega

/-- For primes $p < q < r$, $D_i(\Gamma(\mathbb{Z}_{pqr}), x)$ has at least two coefficient
direction changes ($\eta \ge 2$). -/
theorem two_le_polyOscillations_zmod_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    2 ≤ polyOscillations
      (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial := by
  obtain ⟨he1_pos, he12, he23, he24, _, _⟩ := mul_three_primes_exponents hp hq hr hpq hqr
  have hc := coeff_zmod_mul_three_primes hp hq hr hpq hqr
  let e₁ := (p * r).totient + (p * q).totient + p.totient
  let e₂ := (q * r).totient + (p * q).totient + q.totient
  let e₃ := (q * r).totient + (p * r).totient + r.totient
  let e₄ := (q * r).totient + (p * r).totient + (p * q).totient
  set P := (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial
  have hc0 : P.coeff 0 = 0 := by
    rw [hc, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    rfl
  have hc1 : P.coeff e₁ = 1 := by rw [hc]; split_ifs <;> omega
  have hcm : P.coeff (e₁ + 1) = 0 := by rw [hc]; split_ifs <;> omega
  have hc2 : P.coeff e₂ = 1 := by rw [hc]; split_ifs <;> omega
  have hdeg : e₂ ≤ P.natDegree := P.le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero)
  exact two_le_polyOscillations_of_up_down_up (i₀ := 0) (i₁ := e₁) (i₂ := e₁ + 1) (i₃ := e₂)
    (by omega) (Nat.lt_succ_self e₁) (by omega) hdeg (by omega) (by omega) (by omega)

/-- For $n = 30 = 2 \cdot 3 \cdot 5$, $D_i(\Gamma(\mathbb{Z}_{30}), x) = x^7 + x^{12} + x^{14} +
x^{16}$ is neither log-concave nor unimodal. -/
theorem not_isLogConcavePoly_zmod_30 :
    ¬ IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 30)).indepDominationPolynomial := by
  change ¬ IsLogConcavePoly
    (SimpleGraph.zeroDivisorGraph (ZMod (2 * 3 * 5))).indepDominationPolynomial
  rw [isLogConcavePoly_zmod_mul_three_primes_iff (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

/-- For $n = 30 = 2 \cdot 3 \cdot 5$, $D_i(\Gamma(\mathbb{Z}_{30}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_30 :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 30)).indepDominationPolynomial :=
  not_isUnimodalPoly_zmod_mul_three_primes (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For $n = 70 = 2 \cdot 5 \cdot 7$, $D_i(\Gamma(\mathbb{Z}_{70}), x) = x^{11} + x^{32} + x^{34} +
x^{36}$ is not log-concave. -/
theorem not_isLogConcavePoly_zmod_70 :
    ¬ IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 70)).indepDominationPolynomial := by
  change ¬ IsLogConcavePoly
    (SimpleGraph.zeroDivisorGraph (ZMod (2 * 5 * 7))).indepDominationPolynomial
  rw [isLogConcavePoly_zmod_mul_three_primes_iff (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

/-- For $n = 70 = 2 \cdot 5 \cdot 7$, $D_i(\Gamma(\mathbb{Z}_{70}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_70 :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 70)).indepDominationPolynomial :=
  not_isUnimodalPoly_zmod_mul_three_primes (p := 2) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Repaired evaluation consequence for $n = 42 = 2 \cdot 3 \cdot 7$: because
$D_i(\Gamma(\mathbb{Z}_{42}), x) = x^9 + x^{16} + x^{20} + x^{24}$ satisfies
$|\varphi(6) - \varphi(7)| = |2 - 6| = 4 \neq 2$, it is log-concave. -/
theorem isLogConcavePoly_zmod_42 :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 42)).indepDominationPolynomial := by
  change IsLogConcavePoly
    (SimpleGraph.zeroDivisorGraph (ZMod (2 * 3 * 7))).indepDominationPolynomial
  rw [isLogConcavePoly_zmod_mul_three_primes_iff (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

/-- For $n = 42 = 2 \cdot 3 \cdot 7$, $D_i(\Gamma(\mathbb{Z}_{42}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_42 :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 42)).indepDominationPolynomial :=
  not_isUnimodalPoly_zmod_mul_three_primes (p := 2) (q := 3) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For $n = 105 = 3 \cdot 5 \cdot 7$, $D_i(\Gamma(\mathbb{Z}_{105}), x) = x^{22} + x^{36} +
x^{42} + x^{44}$ is not log-concave ($|\varphi(15) - \varphi(7)| = |8 - 6| = 2$). -/
theorem not_isLogConcavePoly_zmod_105 :
    ¬ IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial := by
  change ¬ IsLogConcavePoly
    (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5 * 7))).indepDominationPolynomial
  rw [isLogConcavePoly_zmod_mul_three_primes_iff (by decide) (by decide) (by decide)
    (by decide) (by decide)]
  decide

/-- For $n = 105 = 3 \cdot 5 \cdot 7$, $D_i(\Gamma(\mathbb{Z}_{105}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_105 :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial :=
  not_isUnimodalPoly_zmod_mul_three_primes (p := 3) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### 5. Prime-Power Moduli $n = p^\alpha$: Log-Concavity and Unimodality Classification -/

/-- Concrete even prime-power benchmark for $n = 81 = 3^4$ ($p = 3 > 2$, $\alpha = 4 > 2$):
$D_i(\Gamma(\mathbb{Z}_{81}), x) = 2x + 6x^{19}$. -/
theorem indepDominationPolynomial_zmod_81 :
    (SimpleGraph.zeroDivisorGraph (ZMod 81)).indepDominationPolynomial =
      2 * X + 6 * X ^ 19 := by
  have h := indepDominationPolynomial_zmod_prime_pow_even (p := 3) (m := 2)
    (by decide) (by decide)
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [show (3 : ℕ).totient = 2 by decide, show (9 : ℕ).totient = 6 by decide,
    show (3 ^ 1 : ℕ).totient = 2 by decide, show (3 ^ 2 : ℕ).totient = 6 by decide] at h
  exact h

/-- For $n = 81 = 3^4$, the degree-$18$ coefficient ($p^3 - p^2 = 18$) of
$D_i(\Gamma(\mathbb{Z}_{81}), x)$ vanishes. -/
theorem coeff_18_indepDominationPolynomial_zmod_81 :
    (SimpleGraph.zeroDivisorGraph (ZMod 81)).indepDominationPolynomial.coeff 18 = 0 := by
  rw [indepDominationPolynomial_zmod_81]
  simp [coeff_X, coeff_X_pow]

/-- Concrete prime-cube benchmark for $n = 8 = 2^3$:
$D_i(\Gamma(\mathbb{Z}_8), x) = x + x^2$. -/
theorem indepDominationPolynomial_zmod_8 :
    (SimpleGraph.zeroDivisorGraph (ZMod 8)).indepDominationPolynomial = X + X ^ 2 := by
  have h := indepDominationPolynomial_zmod_prime_pow_odd (p := 2) (m := 1)
    (by decide) (by decide)
  rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton] at h
  norm_num [show (2 : ℕ).totient = 1 by decide, show (2 ^ 1 : ℕ).totient = 1 by decide] at h
  exact h

private lemma even_prime_pow_exp_gap {p m i j : ℕ} (hp : p.Prime)
    (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) (hij : i < j) :
    (1 + p ^ (2 * m - 1) - p ^ (2 * m - i)) + 4 ≤
      1 + p ^ (2 * m - 1) - p ^ (2 * m - j) := by
  obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
  obtain ⟨_, hj2⟩ := Finset.mem_Icc.mp hj
  set t := 2 * m - i - 1
  have ht2 : 2 ≤ t := by omega
  have hpow_j : p ^ (2 * m - j) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
  have hpow_t4 : 4 ≤ p ^ t := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
      _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht2
  have hpow_i_eq : p ^ (2 * m - i) = p ^ t * p := by
    rw [show 2 * m - i = t + 1 by omega, pow_succ]
  have hpow_i_ge : p ^ t + 4 ≤ p ^ (2 * m - i) := by
    have hmul : p ^ t * 2 ≤ p ^ t * p := Nat.mul_le_mul_left (p ^ t) hp.two_le
    omega
  have hpow_ub : p ^ (2 * m - i) ≤ p ^ (2 * m - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  omega

private lemma odd_prime_pow_exp_gap {p m i j : ℕ} (hp : p.Prime)
    (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) (hij : i < j) :
    (1 + p ^ (2 * m) - p ^ (2 * m + 1 - i)) + 4 ≤
      1 + p ^ (2 * m) - p ^ (2 * m + 1 - j) := by
  obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
  obtain ⟨_, hj2⟩ := Finset.mem_Icc.mp hj
  set t := 2 * m - i
  have ht3 : 3 ≤ t := by omega
  have hpow_j : p ^ (2 * m + 1 - j) ≤ p ^ t := Nat.pow_le_pow_right hp.pos (by omega)
  have hpow_t4 : 4 ≤ p ^ t := by
    calc 4 ≤ 2 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
      _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht3
  have hpow_i_eq : p ^ (2 * m + 1 - i) = p ^ t * p := by
    rw [show 2 * m + 1 - i = t + 1 by omega, pow_succ]
  have hpow_i_ge : p ^ t + 4 ≤ p ^ (2 * m + 1 - i) := by
    have hmul : p ^ t * 2 ≤ p ^ t * p := Nat.mul_le_mul_left (p ^ t) hp.two_le
    omega
  have hpow_ub : p ^ (2 * m + 1 - i) ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp.pos (by omega)
  omega

private lemma odd_prime_pow_last_gap {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    (1 + p ^ (2 * m) - p ^ (m + 1)) + 1 ≤ p ^ (2 * m) - p ^ m ∧
      p ^ (2 * m) - p ^ m ≠ (1 + p ^ (2 * m) - p ^ (m + 1)) + 2 := by
  have hp_ge2 := hp.two_le
  have hpm_ge : 2 ≤ p ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp_ge2 1
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hpm1_eq : p ^ (m + 1) = p ^ m * p := pow_succ p m
  have hpm1_ge : p ^ m + 2 ≤ p ^ (m + 1) := by
    have hmul : p ^ m * 2 ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp_ge2
    omega
  have hpm1_ub : p ^ (m + 1) ≤ p ^ (2 * m) := Nat.pow_le_pow_right hp.pos (by omega)
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hdiff3 : p ^ (m + 1) - p ^ m = 3 := by omega
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hm1 : m = 1
    · subst hm1; norm_num at hdiff3
    · have hm2 : 2 ≤ m := by omega
      have h4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
      have hsucc : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
      omega
  · have hp3 : 3 ≤ p := by omega
    have hpm3 : 3 ≤ p ^ m := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp3 1
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    have hmul : p ^ m * 3 ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp3
    omega

/-- **Prime-Power Log-Concavity Theorem**: for every prime $p$ and every exponent
$\alpha \in \mathbb{N}$, $D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ is log-concave. -/
theorem isLogConcavePoly_zmod_prime_pow {p α : ℕ} (hp : p.Prime) :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial := by
  rcases α with _ | α'
  · rw [pow_zero, indepDominationPolynomial_zmod_one, ← map_one C]
    exact isLogConcavePoly_C 1
  · rcases α' with _ | α''
    · rw [pow_one, indepDominationPolynomial_zmod_prime hp, ← map_one C]
      exact isLogConcavePoly_C 1
    · set α := α'' + 2
      have hα2 : 2 ≤ α := by omega
      rcases Nat.even_or_odd' α with ⟨m, hα_eq | hα_eq⟩
      · have hm : 1 ≤ m := by omega
        rw [hα_eq, indepDominationPolynomial_zmod_prime_pow_even hp hm]
        let E : ℕ → ℕ := fun i ↦ 1 + p ^ (2 * m - 1) - p ^ (2 * m - i)
        refine isLogConcavePoly_of_support_subset
          (S := {k | ∃ i ∈ Finset.Icc 1 m, k = E i}) ?_ ?_
        · intro k hk
          rw [Polynomial.finsetSum_coeff] at hk
          obtain ⟨i, hi, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
          rw [Polynomial.coeff_C_mul_X_pow] at hki
          split_ifs at hki with heq
          · exact ⟨i, hi, heq⟩
          · exact absurd rfl hki
        · rintro a ⟨i, hi, rfl⟩ ⟨j, hj, hj_eq⟩
          rcases lt_trichotomy i j with hij | rfl | hji
          · have hgap := even_prime_pow_exp_gap hp hi hj hij
            change E i + 4 ≤ E j at hgap; omega
          · omega
          · have hgap := even_prime_pow_exp_gap hp hj hi hji
            change E j + 4 ≤ E i at hgap; omega
      · have hm : 1 ≤ m := by omega
        rw [hα_eq, indepDominationPolynomial_zmod_prime_pow_odd_simplified hp hm]
        let F : ℕ → ℕ := fun i ↦ 1 + p ^ (2 * m) - p ^ (2 * m + 1 - i)
        let Fstar : ℕ := p ^ (2 * m) - p ^ m
        have hFm_eq : F m = 1 + p ^ (2 * m) - p ^ (m + 1) := by
          dsimp [F]; rw [show 2 * m + 1 - m = m + 1 by omega]
        obtain ⟨hlast_le, hlast_ne⟩ := odd_prime_pow_last_gap hp hm
        rw [← hFm_eq] at hlast_le hlast_ne
        have hFstar_ge : F m + 1 ≤ Fstar := hlast_le
        have hFstar_ne : Fstar ≠ F m + 2 := hlast_ne
        have hF_le_Fm : ∀ i ∈ Finset.Icc 1 m, F i = F m ∨ F i + 4 ≤ F m := fun i hi ↦ by
          obtain ⟨_, him⟩ := Finset.mem_Icc.mp hi
          rcases eq_or_lt_of_le him with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (odd_prime_pow_exp_gap hp hi (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hlt)
        refine isLogConcavePoly_of_support_subset
          (S := {k | (∃ i ∈ Finset.Icc 1 m, k = F i) ∨ k = Fstar}) ?_ ?_
        · intro k hk
          rw [coeff_add, Polynomial.finsetSum_coeff, coeff_X_pow] at hk
          split_ifs at hk with hks
          · exact Or.inr hks
          · rw [add_zero] at hk
            obtain ⟨i, hi, hki⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
            rw [Polynomial.coeff_C_mul_X_pow] at hki
            split_ifs at hki with heq
            · exact Or.inl ⟨i, hi, heq⟩
            · exact absurd rfl hki
        · intro a ha hmem
          rcases ha with (⟨i, hi, rfl⟩ | rfl) <;> rcases hmem with (⟨j, hj, hj_eq⟩ | hstar_eq)
          · rcases lt_trichotomy i j with hij | rfl | hji
            · have hgap := odd_prime_pow_exp_gap hp hi hj hij
              change F i + 4 ≤ F j at hgap; omega
            · omega
            · have hgap := odd_prime_pow_exp_gap hp hj hi hji
              change F j + 4 ≤ F i at hgap; omega
          · rcases hF_le_Fm i hi with hEq | hLe <;> omega
          · rcases hF_le_Fm j hj with hEq | hLe <;> omega
          · omega

private lemma internal_zero_zmod_prime_pow {p α : ℕ} (hp : p.Prime)
    (hα : 3 ≤ α) (hne : ¬ (p = 2 ∧ α = 3)) :
    let P := (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial
    ∃ k : ℕ, 2 < k ∧ P.coeff 0 = 0 ∧ 0 < P.coeff 1 ∧ P.coeff 2 = 0 ∧ 0 < P.coeff k := by
  intro P
  rcases Nat.even_or_odd' α with ⟨m, hα_eq | hα_eq⟩
  · have hm : 2 ≤ m := by omega
    let E : ℕ → ℕ := fun i ↦ 1 + p ^ (2 * m - 1) - p ^ (2 * m - i)
    have hP : P = ∑ i ∈ Finset.Icc 1 m, C ((p ^ i).totient : ℤ) * X ^ (E i) := by
      dsimp [P, E]; rw [hα_eq]; exact indepDominationPolynomial_zmod_prime_pow_even hp (by omega)
    have hE1 : E 1 = 1 := by dsimp [E]; omega
    have hE_gt : ∀ i ∈ Finset.Icc 1 m, 2 ≤ i → 5 ≤ E i := fun i hi hi2 ↦ by
      have hgap := even_prime_pow_exp_gap hp (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hi (by omega)
      change E 1 + 4 ≤ E i at hgap; omega
    have hE_inj : ∀ i ∈ Finset.Icc 1 m, E i = E 2 → i = 2 := fun i hi heq ↦ by
      have h2mem : 2 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      rcases lt_trichotomy i 2 with hlt | rfl | hgt
      · have hgap := even_prime_pow_exp_gap hp hi h2mem hlt
        change E i + 4 ≤ E 2 at hgap; omega
      · rfl
      · have hgap := even_prime_pow_exp_gap hp h2mem hi hgt
        change E 2 + 4 ≤ E i at hgap; omega
    have h2mem : 2 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
    have hE2_ge : 5 ≤ E 2 := hE_gt 2 h2mem le_rfl
    refine ⟨E 2, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hP, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      have hEi_ne : E i ≠ 0 := by
        rcases eq_or_lt_of_le hi1 with rfl | hlt
        · omega
        · have := hE_gt i hi hlt; omega
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> omega
    · rw [hP, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single 1 (fun i hi hi1 ↦ ?_) (fun h1 ↦ absurd
          (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1)]
      · rw [Polynomial.coeff_C_mul_X_pow, hE1]
        simp only [↓reduceIte]
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 1)
      · obtain ⟨hi_ge, _⟩ := Finset.mem_Icc.mp hi
        have h5 := hE_gt i hi (by omega)
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs <;> omega
    · rw [hP, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
      have hEi_ne : E i ≠ 2 := by
        rcases eq_or_lt_of_le hi1 with rfl | hlt
        · omega
        · have := hE_gt i hi hlt; omega
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> omega
    · rw [hP, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single 2 (fun i hi hi2 ↦ ?_) (fun h2 ↦ absurd h2mem h2)]
      · rw [Polynomial.coeff_C_mul_X_pow]
        simp only [↓reduceIte]
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
      · have hne_E : E i ≠ E 2 := fun h ↦ hi2 (hE_inj i hi h)
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with heq
        · exact absurd heq.symm hne_E
        · rfl
  · have hm1 : 1 ≤ m := by omega
    let F : ℕ → ℕ := fun i ↦ 1 + p ^ (2 * m) - p ^ (2 * m + 1 - i)
    let Fstar : ℕ := p ^ (2 * m) - p ^ m
    have hP : P = (∑ i ∈ Finset.Icc 1 m, C ((p ^ i).totient : ℤ) * X ^ (F i)) + X ^ Fstar := by
      dsimp [P, F, Fstar]; rw [hα_eq]
      exact indepDominationPolynomial_zmod_prime_pow_odd_simplified hp hm1
    by_cases hm_eq : m = 1
    · subst hm_eq
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le; omega
      have hF1_val : F 1 = 1 := by dsimp [F]; omega
      have hFstar_eq : Fstar = p ^ 2 - p := by dsimp [Fstar]; rw [pow_one]
      have hP1 : P = C ((p ^ 1).totient : ℤ) * X ^ 1 + X ^ (p ^ 2 - p) := by
        rw [hP, show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide, Finset.sum_singleton,
          hF1_val, hFstar_eq]
      have hk_ge : 6 ≤ p ^ 2 - p := by
        have hsq : 3 * p ≤ p ^ 2 := by nlinarith
        omega
      have hpos : (0 : ℤ) < ((p ^ 1).totient : ℤ) := by
        exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 1)
      refine ⟨p ^ 2 - p, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hP1, coeff_add, Polynomial.coeff_C_mul_X_pow, coeff_X_pow,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero]
      · rw [hP1, coeff_add, Polynomial.coeff_C_mul_X_pow, coeff_X_pow]; split_ifs <;> omega
      · rw [hP1, coeff_add, Polynomial.coeff_C_mul_X_pow, coeff_X_pow]; split_ifs <;> omega
      · rw [hP1, coeff_add, Polynomial.coeff_C_mul_X_pow, coeff_X_pow]; split_ifs <;> omega
    · have hm : 2 ≤ m := by omega
      have hF1 : F 1 = 1 := by dsimp [F]; omega
      have hF_gt : ∀ i ∈ Finset.Icc 1 m, 2 ≤ i → 5 ≤ F i := fun i hi hi2 ↦ by
        have hgap := odd_prime_pow_exp_gap hp (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hi (by omega)
        change F 1 + 4 ≤ F i at hgap; omega
      have h2mem : 2 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, hm⟩
      have hF2_ge : 5 ≤ F 2 := hF_gt 2 h2mem le_rfl
      have hFm_ge : F 2 ≤ F m := by
        rcases eq_or_lt_of_le hm with hEq | hlt
        · rw [← hEq]
        · have hgap := odd_prime_pow_exp_gap hp h2mem
            (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hlt
          change F 2 + 4 ≤ F m at hgap; omega
      have hFstar_gt : F m < Fstar := by
        obtain ⟨hlast, _⟩ := odd_prime_pow_last_gap hp hm1
        have hFm_eq : F m = 1 + p ^ (2 * m) - p ^ (m + 1) := by
          dsimp [F]; rw [show 2 * m + 1 - m = m + 1 by omega]
        dsimp [Fstar]
        omega
      have hF_inj : ∀ i ∈ Finset.Icc 1 m, F i = F 2 → i = 2 := fun i hi heq ↦ by
        rcases lt_trichotomy i 2 with hlt | rfl | hgt
        · have hgap := odd_prime_pow_exp_gap hp hi h2mem hlt
          change F i + 4 ≤ F 2 at hgap; omega
        · rfl
        · have hgap := odd_prime_pow_exp_gap hp h2mem hi hgt
          change F 2 + 4 ≤ F i at hgap; omega
      refine ⟨F 2, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hP, coeff_add, Polynomial.finsetSum_coeff, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
        have hFi_ne : F i ≠ 0 := by
          rcases eq_or_lt_of_le hi1 with rfl | hlt
          · omega
          · have := hF_gt i hi hlt; omega
        rw [Polynomial.coeff_C_mul_X_pow]; split_ifs <;> omega
      · rw [hP, coeff_add, Polynomial.finsetSum_coeff, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero,
          Finset.sum_eq_single 1 (fun i hi hi1 ↦ ?_) (fun h1 ↦ absurd
            (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1)]
        · rw [Polynomial.coeff_C_mul_X_pow, hF1]
          simp only [↓reduceIte]
          exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 1)
        · obtain ⟨hi_ge, _⟩ := Finset.mem_Icc.mp hi
          have h5 := hF_gt i hi (by omega)
          rw [Polynomial.coeff_C_mul_X_pow]; split_ifs <;> omega
      · rw [hP, coeff_add, Polynomial.finsetSum_coeff, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hi1, _⟩ := Finset.mem_Icc.mp hi
        have hFi_ne : F i ≠ 2 := by
          rcases eq_or_lt_of_le hi1 with rfl | hlt
          · omega
          · have := hF_gt i hi hlt; omega
        rw [Polynomial.coeff_C_mul_X_pow]; split_ifs <;> omega
      · rw [hP, coeff_add, Polynomial.finsetSum_coeff, coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero,
          Finset.sum_eq_single 2 (fun i hi hi2 ↦ ?_) (fun h2 ↦ absurd h2mem h2)]
        · rw [Polynomial.coeff_C_mul_X_pow]
          simp only [↓reduceIte]
          exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
        · have hne_F : F i ≠ F 2 := fun h ↦ hi2 (hF_inj i hi h)
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with heq
          · exact absurd heq.symm hne_F
          · rfl

/-- Repaired non-unimodality theorem for prime powers: for every prime $p$ and $\alpha \ge 3$ with
$(p, \alpha) \neq (2, 3)$, $D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_prime_pow {p α : ℕ} (hp : p.Prime)
    (hα : 3 ≤ α) (hne : ¬ (p = 2 ∧ α = 3)) :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial := by
  obtain ⟨k, hk, _, hc1, hc2, hck⟩ := internal_zero_zmod_prime_pow hp hα hne
  exact not_isUnimodalPoly_of_internal_zero (by omega) hk hc1 hc2 hck

/-- Odd-prime specialization: for every odd prime $p > 2$ and $\alpha \ge 3$,
$D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ is not unimodal. -/
theorem not_isUnimodalPoly_zmod_prime_pow_of_odd_prime {p α : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hα : 3 ≤ α) :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial :=
  not_isUnimodalPoly_zmod_prime_pow hp hα (by omega)

/-- Boundary counterexample at $p = 2, \alpha = 3$ ($n = 8$):
$D_i(\Gamma(\mathbb{Z}_{2^3}), x) = x + x^2$ is unimodal. -/
theorem isUnimodalPoly_zmod_8 :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (2 ^ 3))).indepDominationPolynomial := by
  change IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 8)).indepDominationPolynomial
  rw [indepDominationPolynomial_zmod_8]
  have h1 : (X : Polynomial ℤ) + X ^ 2 = X ^ 1 + X ^ 2 := by rw [pow_one]
  rw [h1, isUnimodalPoly_X_pow_add_X_pow_iff (by omega)]

/-- Boundary counterexample at $p = 3 > 2, \alpha = 2$ ($n = 9$):
$D_i(\Gamma(\mathbb{Z}_{3^2}), x) = 2x$ is unimodal, showing that $\alpha \ge 3$ is required even
for odd primes $p > 2$. -/
theorem isUnimodalPoly_zmod_9 :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (3 ^ 2))).indepDominationPolynomial :=
  isUnimodalPoly_zmod_prime_sq (by decide)

/-- **Prime-Power Unimodality Classification Theorem**: for every prime $p$ and exponent
$\alpha \in \mathbb{N}$, $D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ is unimodal if and only if
$\alpha \le 2$ or $(p = 2 \wedge \alpha = 3)$. -/
theorem isUnimodalPoly_zmod_prime_pow_iff {p α : ℕ} (hp : p.Prime) :
    IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial ↔
      α ≤ 2 ∨ (p = 2 ∧ α = 3) := by
  refine ⟨fun huni ↦ ?_, fun hcases ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    exact not_isUnimodalPoly_zmod_prime_pow hp (by omega)
      (fun ⟨hp2, hα3⟩ ↦ hnot.2 hp2 hα3) huni
  · rcases hcases with hle2 | ⟨rfl, rfl⟩
    · rcases (show α = 0 ∨ α = 1 ∨ α = 2 by omega) with rfl | rfl | rfl
      · rw [pow_zero, indepDominationPolynomial_zmod_one, ← map_one C]
        exact isUnimodalPoly_C 1
      · rw [pow_one]
        exact isUnimodalPoly_zmod_prime hp
      · exact isUnimodalPoly_zmod_prime_sq hp
    · exact isUnimodalPoly_zmod_8

/-- For every prime $p$ and $\alpha \ge 3$ with $(p, \alpha) \neq (2, 3)$,
$D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ has at least two coefficient direction changes
($\eta \ge 2$). -/
theorem two_le_polyOscillations_zmod_prime_pow {p α : ℕ} (hp : p.Prime)
    (hα : 3 ≤ α) (hne : ¬ (p = 2 ∧ α = 3)) :
    2 ≤ polyOscillations
      (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial := by
  obtain ⟨k, hk, hc0, hc1, hc2, hck⟩ := internal_zero_zmod_prime_pow hp hα hne
  set P := (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial
  have hdeg : k ≤ P.natDegree := P.le_natDegree_of_ne_zero hck.ne'
  exact two_le_polyOscillations_of_up_down_up (i₀ := 0) (i₁ := 1) (i₂ := 2) (i₃ := k)
    (by omega) (by omega) hk hdeg (hc0 ▸ hc1) (hc2 ▸ hc1) (hc2 ▸ hck)

/-! ### 6. Complex Roots, Newton's Inequalities, Concrete Examples, and Gürsoy Refutations -/

/-- For primes $p < q$ with $(p, q) \neq (2, 3)$, $D_i(\Gamma(\mathbb{Z}_{pq}), x)$ possesses a
non-real complex root. -/
theorem exists_complex_root_zmod_mul_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hne : ¬ (p = 2 ∧ q = 3)) :
    ∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0 :=
  exists_complex_root_of_not_isUnimodalPoly
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).coeff_indepDominationPolynomial_nonneg
    (fun huni ↦ hne ((isUnimodalPoly_zmod_mul_primes_iff hp hq hpq).mp huni))

/-- For all odd primes $2 < p < q$, $D_i(\Gamma(\mathbb{Z}_{pq}), x)$ possesses a non-real complex
root. -/
theorem exists_complex_root_zmod_mul_odd_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hpq : p < q) :
    ∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0 :=
  exists_complex_root_zmod_mul_primes hp hq hpq (by omega)

/-- For all primes $q < p$, $D_i(\Gamma(\mathbb{Z}_{p^2 q}), x)$ possesses a non-real complex root.
-/
theorem exists_complex_root_zmod_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    ∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0 :=
  exists_complex_root_of_not_isUnimodalPoly
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).coeff_indepDominationPolynomial_nonneg
    (not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt hp hq hqp)

/-- For all primes $p < q < r$, $D_i(\Gamma(\mathbb{Z}_{pqr}), x)$ possesses a non-real complex
root. -/
theorem exists_complex_root_zmod_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r) :
    ∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0 :=
  exists_complex_root_of_not_isUnimodalPoly
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).coeff_indepDominationPolynomial_nonneg
    (not_isUnimodalPoly_zmod_mul_three_primes hp hq hr hpq hqr)

/-- For every prime $p$ and $\alpha \ge 3$ with $(p, \alpha) \neq (2, 3)$,
$D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$ possesses a non-real complex root. -/
theorem exists_complex_root_zmod_prime_pow {p α : ℕ}
    (hp : p.Prime) (hα : 3 ≤ α) (hne : ¬ (p = 2 ∧ α = 3)) :
    ∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0 :=
  exists_complex_root_of_not_isUnimodalPoly
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).coeff_indepDominationPolynomial_nonneg
    (not_isUnimodalPoly_zmod_prime_pow hp hα hne)

/-- For every odd prime $p > 2$ and $\alpha \ge 3$, $D_i(\Gamma(\mathbb{Z}_{p^\alpha}), x)$
possesses a non-real complex root. -/
theorem exists_complex_root_zmod_odd_prime_pow {p α : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hα : 3 ≤ α) :
    ∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0 :=
  exists_complex_root_zmod_prime_pow hp hα (by omega)

/-- Exact complex-root characterization for $\mathbb{Z}_{15}$: the complex zeros of
$D_i(\Gamma(\mathbb{Z}_{15}), x) = x^2 + x^4$ are precisely $0$, $i$, and $-i$. -/
theorem aeval_indepDominationPolynomial_zmod_15_eq_zero_iff (z : ℂ) :
    Polynomial.aeval z (SimpleGraph.zeroDivisorGraph (ZMod 15)).indepDominationPolynomial = 0 ↔
      z = 0 ∨ z = Complex.I ∨ z = -Complex.I := by
  rw [indepDominationPolynomial_zmod_15]
  simp only [map_add, map_pow, aeval_X]
  have hfac : z ^ 2 + z ^ 4 = z ^ 2 * ((z - Complex.I) * (z + Complex.I)) := by
    calc z ^ 2 + z ^ 4 = z ^ 2 * (z ^ 2 - (-1 : ℂ)) := by ring
      _ = z ^ 2 * (z ^ 2 - Complex.I ^ 2) := by rw [Complex.I_sq]
      _ = z ^ 2 * ((z - Complex.I) * (z + Complex.I)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- $D_i(\Gamma(\mathbb{Z}_{15}), x)$ fails Newton's inequalities. -/
theorem not_satisfiesNewtonIneq_zmod_15 :
    ¬ SatisfiesNewtonIneq (SimpleGraph.zeroDivisorGraph (ZMod 15)).indepDominationPolynomial :=
  fun h ↦ not_isLogConcavePoly_zmod_15' h.isLogConcavePoly

/-- For $n = 75 = 5^2 \cdot 3$, $D_i(\Gamma(\mathbb{Z}_{75}), x) = x^{10} + 4x^{21} + x^{28}$ is
log-concave, is not unimodal, and possesses a non-real complex root. -/
theorem props_zmod_75 :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 75)).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 75)).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod 75)).indepDominationPolynomial = 0 ∧ z.im ≠ 0) :=
  ⟨isLogConcavePoly_zmod_prime_sq_mul_prime_of_gt (p := 5) (q := 3)
      (by decide) (by decide) (by decide),
    not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt (p := 5) (q := 3)
      (by decide) (by decide) (by decide),
    exists_complex_root_zmod_prime_sq_mul_prime (p := 5) (q := 3)
      (by decide) (by decide) (by decide)⟩

/-- Both $i$ and $-i$ are exact complex zeros of
$D_i(\Gamma(\mathbb{Z}_{105}), x) = x^{22} + x^{36} + x^{42} + x^{44}$. -/
theorem aeval_I_indepDominationPolynomial_zmod_105 :
    Polynomial.aeval Complex.I
        (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial = 0 ∧
      Polynomial.aeval (-Complex.I)
        (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial = 0 := by
  rw [indepDominationPolynomial_zmod_105]
  simp only [map_add, map_pow, aeval_X]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; ring
  refine ⟨?_, ?_⟩
  · calc Complex.I ^ 22 + Complex.I ^ 36 + Complex.I ^ 42 + Complex.I ^ 44
        = (Complex.I ^ 4) ^ 5 * Complex.I ^ 2 + (Complex.I ^ 4) ^ 9 +
            (Complex.I ^ 4) ^ 10 * Complex.I ^ 2 + (Complex.I ^ 4) ^ 11 := by ring
      _ = 0 := by rw [hI4, hI2]; ring
  · calc (-Complex.I) ^ 22 + (-Complex.I) ^ 36 + (-Complex.I) ^ 42 + (-Complex.I) ^ 44
        = (Complex.I ^ 4) ^ 5 * Complex.I ^ 2 + (Complex.I ^ 4) ^ 9 +
            (Complex.I ^ 4) ^ 10 * Complex.I ^ 2 + (Complex.I ^ 4) ^ 11 := by ring
      _ = 0 := by rw [hI4, hI2]; ring

/-- $D_i(\Gamma(\mathbb{Z}_{105}), x)$ fails Newton's inequalities and possesses a non-real complex
root. -/
theorem not_satisfiesNewtonIneq_and_complex_root_zmod_105 :
    ¬ SatisfiesNewtonIneq (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial = 0 ∧ z.im ≠ 0) :=
  ⟨fun h ↦ not_isLogConcavePoly_zmod_105 h.isLogConcavePoly,
    ⟨Complex.I, aeval_I_indepDominationPolynomial_zmod_105.1, by simp⟩⟩

/-- For $n = 243 = 3^5$, $D_i(\Gamma(\mathbb{Z}_{243}), x) = 2x + 6x^{55} + x^{72}$ is log-concave,
is not unimodal, and possesses a non-real complex root. -/
theorem props_zmod_243 :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 243)).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 243)).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod 243)).indepDominationPolynomial = 0 ∧ z.im ≠ 0) :=
  ⟨isLogConcavePoly_zmod_prime_pow (p := 3) (α := 5) (by decide),
    not_isUnimodalPoly_zmod_prime_pow_of_odd_prime (p := 3) (α := 5)
      (by decide) (by decide) (by decide),
    exists_complex_root_zmod_odd_prime_pow (p := 3) (α := 5)
      (by decide) (by decide) (by decide)⟩

/-- For $n = 729 = 3^6$, $D_i(\Gamma(\mathbb{Z}_{729}), x) = 2x + 6x^{163} + 18x^{217}$ is
log-concave, is not unimodal, and possesses a non-real complex root. -/
theorem props_zmod_729 :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 729)).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 729)).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod 729)).indepDominationPolynomial = 0 ∧ z.im ≠ 0) :=
  ⟨isLogConcavePoly_zmod_prime_pow (p := 3) (α := 6) (by decide),
    not_isUnimodalPoly_zmod_prime_pow_of_odd_prime (p := 3) (α := 6)
      (by decide) (by decide) (by decide),
    exists_complex_root_zmod_odd_prime_pow (p := 3) (α := 6)
      (by decide) (by decide) (by decide)⟩

/-- Universal refutation of the unimodality and real-rootedness claims of Gürsoy, Ülker, and Gürsoy
across all four families $\mathbb{Z}_{pq}$, $\mathbb{Z}_{p^2 q}$, $\mathbb{Z}_{pqr}$, and
$\mathbb{Z}_{p^\alpha}$ for every triple of odd primes $2 < r < q < p$ and every exponent
$\alpha \ge 3$. -/
theorem gursoy_theorem_10_false_for_all_odd_primes {p q r α : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr2 : 2 < r) (hrq : r < q) (hqp : q < p) (hα : 3 ≤ α) :
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial = 0 ∧
        z.im ≠ 0) ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial = 0 ∧
        z.im ≠ 0) ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial = 0 ∧
        z.im ≠ 0) ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial = 0 ∧
        z.im ≠ 0) := by
  have hpq_comm : p * q = q * p := mul_comm p q
  have hpqr_comm : p * q * r = r * q * p := by ring
  refine ⟨?_, not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt hp hq hqp, ?_,
    not_isUnimodalPoly_zmod_prime_pow_of_odd_prime hp (by omega) hα, ?_,
    exists_complex_root_zmod_prime_sq_mul_prime hp hq hqp, ?_,
    exists_complex_root_zmod_odd_prime_pow hp (by omega) hα⟩
  · rw [hpq_comm, isUnimodalPoly_zmod_mul_primes_iff hq hp hqp]
    omega
  · rw [hpqr_comm]
    exact not_isUnimodalPoly_zmod_mul_three_primes hr hq hp hrq hqp
  · rw [hpq_comm]
    exact exists_complex_root_zmod_mul_odd_primes hq hp (by omega) hqp
  · rw [hpqr_comm]
    exact exists_complex_root_zmod_mul_three_primes hr hq hp hrq hqp

/-- Existential refutation of Gürsoy, Ülker, and Gürsoy's theorem on genuine primes
$p > q > r$ ($p = 7, q = 5, r = 3$) and $\alpha = 3$: unimodality fails across all four families
$\mathbb{Z}_{pq}$, $\mathbb{Z}_{p^2 q}$, $\mathbb{Z}_{pqr}$, and $\mathbb{Z}_{p^\alpha}$, and
log-concavity and Newton's inequalities also fail on $\mathbb{Z}_{pq}$ and $\mathbb{Z}_{pqr}$. -/
theorem refutation_of_gursoy_theorem_10 :
    ∃ p q r α : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧ 2 < p ∧ 1 ≤ α ∧
      ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial ∧
      ¬ IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial ∧
      ¬ IsLogConcavePoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly
        (SimpleGraph.zeroDivisorGraph (ZMod (p ^ α))).indepDominationPolynomial := by
  refine ⟨7, 5, 3, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (gursoy_theorem_10_false_for_all_odd_primes (p := 7) (q := 5) (r := 3) (α := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1
    exact h
  · rw [show 7 * 5 = 5 * 7 from rfl]
    exact not_isLogConcavePoly_zmod_35
  · exact not_isUnimodalPoly_zmod_prime_sq_mul_prime_of_gt (by decide) (by decide) (by decide)
  · rw [show 7 * 5 * 3 = 105 from rfl]
    exact not_isUnimodalPoly_zmod_105
  · rw [show 7 * 5 * 3 = 105 from rfl]
    exact not_isLogConcavePoly_zmod_105
  · exact not_isUnimodalPoly_zmod_prime_pow_of_odd_prime (by decide) (by decide) (by decide)

/-! ### 7. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-degenerate odd semiprime witness $n = 21 = 3 \cdot 7$ ($q - p = 4 \neq 2$):
$D_i(\Gamma(\mathbb{Z}_{21}), x)$ is log-concave, is not unimodal, and has a non-real complex root.
-/
theorem nonvacuity_semiprime_zmod_21 :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 21)).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 21)).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod 21)).indepDominationPolynomial = 0 ∧ z.im ≠ 0) := by
  change IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod (3 * 7))).indepDominationPolynomial ∧
    ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod (3 * 7))).indepDominationPolynomial ∧
    (∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (3 * 7))).indepDominationPolynomial = 0 ∧ z.im ≠ 0)
  refine ⟨(isLogConcavePoly_zmod_mul_primes_iff (by decide) (by decide) (by decide)).mpr
      (by decide),
    fun h ↦ by
      have := (isUnimodalPoly_zmod_mul_primes_iff (p := 3) (q := 7)
        (by decide) (by decide) (by decide)).mp h
      omega,
    exists_complex_root_zmod_mul_odd_primes (by decide) (by decide) (by decide) (by decide)⟩

/-- Non-degenerate odd three-prime witness $n = 195 = 3 \cdot 5 \cdot 13$
($|\varphi(15) - \varphi(13)| = |8 - 12| = 4 \neq 2$): $D_i(\Gamma(\mathbb{Z}_{195}), x)$ is
log-concave, is not unimodal, and has a non-real complex root. -/
theorem nonvacuity_three_odd_primes_zmod_195 :
    IsLogConcavePoly (SimpleGraph.zeroDivisorGraph (ZMod 195)).indepDominationPolynomial ∧
      ¬ IsUnimodalPoly (SimpleGraph.zeroDivisorGraph (ZMod 195)).indepDominationPolynomial ∧
      (∃ z : ℂ, Polynomial.aeval z
          (SimpleGraph.zeroDivisorGraph (ZMod 195)).indepDominationPolynomial = 0 ∧ z.im ≠ 0) := by
  change IsLogConcavePoly
      (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5 * 13))).indepDominationPolynomial ∧
    ¬ IsUnimodalPoly
      (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5 * 13))).indepDominationPolynomial ∧
    (∃ z : ℂ, Polynomial.aeval z
        (SimpleGraph.zeroDivisorGraph (ZMod (3 * 5 * 13))).indepDominationPolynomial = 0 ∧
      z.im ≠ 0)
  exact ⟨(isLogConcavePoly_zmod_mul_three_primes_iff (by decide) (by decide) (by decide)
      (by decide) (by decide)).mpr (by decide),
    not_isUnimodalPoly_zmod_mul_three_primes (by decide) (by decide) (by decide)
      (by decide) (by decide),
    exists_complex_root_zmod_mul_three_primes (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩

end NonVacuity

end Papers.arxiv_2401_02559
