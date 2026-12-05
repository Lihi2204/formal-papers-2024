module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "High order congruences for
   $M$-ary partitions", arXiv:2403.04495, https://arxiv.org/abs/2403.04495. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04495.MainCongruence

/-!
# Section 1 Corollaries, Low-Order Primorial Identities, and Literal-Statement Refutations

This module formalizes the two corollaries of Section 1 of Błażej Żmija,
*High order congruences for $M$-ary partitions* (`arXiv:2403.04495`), together with the low-order
primorial identities connecting $\mathcal{M}(m, r)$ and $\mu_j$ (`r ≤ 3`) and counterexamples
refuting the typographical / index discrepancies in the literal printed corollary statements.

## Main declarations

- `prod_dvd_maryPartitionCount_of_forall_prime_dvd`,
  `maryPartitionCount_modEq_zero_of_forall_prime_dvd`,
  `prod_dvd_finiteMaryPartitionCount_of_forall_prime_dvd`: repaired infinite and finite forms of
  the large-prime-factor corollary (`main.tex:254-259`), proving
  $p_M(m_1 \cdots m_r n - 1) \equiv 0 \pmod{\prod_{t=2}^r m_t}$ whenever
  $p \mid m_t \implies p \ge t$ for all $2 \le t \le r$ and $n, r \ge 1$.
- `not_cor1_printed`, `not_cor1_single_r_hyp`: counterexamples refuting the literal printed modulus
  $\prod_{t=2}^r m_r$ and showing that constraining only $m_r$ is insufficient even for the
  repaired modulus $\prod_{t=2}^r m_t$.
- `folsomMu_eq_lcmGcdQuot_of_le_three`, `folsomMu_dvd_lcmGcdQuot_pred`: exact primorial-LCM
  identities and divisibilities for $t \le 3$ and $2 \le t \le 4$.
- `prod_folsomMu_Icc_two_dvd_maryPartitionCount`,
  `maryPartitionCount_sub_first_modEq_zero_of_le_four`: repaired specialization of Conjecture 1.1
  for $r \in \{1, 2, 3, 4\}$ (in particular $r \in \{1, 2, 3\}$) at $\sigma = 0, c = 0$ with
  modulus $\prod_{t=2}^r \mu_t$ (omitting $\mu_1 = m_1$).
- `factorial_div_two_mul_denom_dvd`, `factorial_modEq_zero_r_one`: valid specializations of
  Conjecture 1.2 for $r = 1$ and $r \in \{2, 3, 4\}$ at $\sigma = 0, c = 2$ modulo $r! / (2 D_r)$.
- `not_folsom_mary_conjecture_sigma_zero_c_zero`, `not_folsom_mary_conjecture_sigma_zero_of_mem`,
  `not_folsom_factorial_conjecture_two`, `not_folsom_factorial_conjecture_three`: standard
  Lean-axiom refutations of the literal printed claim that Conjectures 1.1 and 1.2 hold for
  $r \in \{1, 2, 3\}$ and $\sigma = 0$.

## Source correspondence

- Corollary 1 (`main.tex:254-259`): `prod_dvd_maryPartitionCount_of_forall_prime_dvd`,
  `maryPartitionCount_modEq_zero_of_forall_prime_dvd`,
  `prod_dvd_finiteMaryPartitionCount_of_forall_prime_dvd`, `not_cor1_printed`,
  `not_cor1_single_r_hyp`.
- Primorial-LCM identities (`main.tex:264-272`): `folsomMu_eq_lcmGcdQuot_of_le_three`,
  `folsomMu_dvd_lcmGcdQuot_pred`.
- Corollary 2 (`main.tex:274-276`): `prod_folsomMu_Icc_two_dvd_maryPartitionCount`,
  `maryPartitionCount_sub_first_modEq_zero_of_le_four`, `factorial_div_two_mul_denom_dvd`,
  `factorial_modEq_zero_r_one`, `not_folsom_mary_conjecture_sigma_zero_c_zero`,
  `not_folsom_mary_conjecture_sigma_zero_of_mem`, `not_folsom_factorial_conjecture_two`,
  `not_folsom_factorial_conjecture_three`.

## Formalization Notes

- In Corollary 1 (`main.tex:254-259`), the modulus is printed as $\prod_{t=2}^r m_r$ instead of
  $\prod_{t=2}^r m_t$, the prime-factor hypothesis is stated for $m_r$ alone rather than for
  every $m_t$ ($2 \le t \le r$), and $n, r \ge 1$ are left implicit from Theorem 1.3. Both literal
  readings are refuted by `not_cor1_printed` and `not_cor1_single_r_hyp`.
- In Corollary 2 (`main.tex:274-276`), Conjecture 1.1 fails for every $r \in \{1, 2, 3\}$ at
  $\sigma = 0$ (even restricted to $c = 0$) because Theorem 1.3 has no $\mu_1 = m_1$ factor
  (`not_folsom_mary_conjecture_sigma_zero_c_zero`), and Conjecture 1.2 fails for $r \in \{2, 3\}$
  at $\sigma = 0$ for both $c = 1$ and $c = 2$ (`not_folsom_factorial_conjecture_two`,
  `not_folsom_factorial_conjecture_three`). Removing $\mu_1$ and fixing $c = 0$ (resp. $c = 2$)
  yields the true Theorem-1.3 consequences proved here.
-/

public section

namespace Papers.arxiv_2403_04495

open Finset

/-! ### 1. Large-prime-factor corollary (`main.tex:254-259`) and literal refutations -/

/-- Repaired large-prime-factor corollary for infinite admissible $M$-sequences:
if $r \ge 1$, $n \ge 1$, and every prime $p \mid m_t$ ($2 \le t \le r$) satisfies $p \ge t$, then
$\prod_{t=2}^r m_t \mid p_M(m_1 m_2 \cdots m_r n - 1)$. -/
theorem prod_dvd_maryPartitionCount_of_forall_prime_dvd {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hp : ∀ t ∈ Icc 2 r, ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p) :
    (∏ t ∈ Icc 2 r, M t) ∣ maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - 1) := by
  have hmod : ∏ t ∈ Icc 2 r, lcmGcdQuot (M t) (t - 1) = ∏ t ∈ Icc 2 r, M t := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    exact lcmGcdQuot_eq_self_of_forall_prime_dvd fun p hp_prime hpdvd ↦
      by have := hp t ht p hp_prime hpdvd; omega
  rw [← hmod]
  exact prod_lcmGcdQuot_dvd_maryPartitionCount hM hr hn

/-- Congruence form of the repaired large-prime-factor corollary for infinite admissible
$M$-sequences:
$p_M(m_1 m_2 \cdots m_r n - 1) \equiv 0 \pmod{\prod_{t=2}^r m_t}$. -/
theorem maryPartitionCount_modEq_zero_of_forall_prime_dvd {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hp : ∀ t ∈ Icc 2 r, ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p) :
    maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - 1) ≡ 0 [MOD ∏ t ∈ Icc 2 r, M t] :=
  Nat.modEq_zero_iff_dvd.mpr (prod_dvd_maryPartitionCount_of_forall_prime_dvd hM hr hn hp)

/-- Global-sequence form of the repaired large-prime-factor corollary (`main.tex:252`):
if $p \mid m_t \implies p \ge t$ for all $t \ge 1$ and primes $p$, then for all $r, n \ge 1$,
$p_M(m_1 \cdots m_r n - 1) \equiv 0 \pmod{\prod_{t=2}^r m_t}$. -/
theorem maryPartitionCount_modEq_zero_of_all_prime_dvd {M : ℕ → ℕ} (hM : IsMarySeq M)
    (hp : ∀ t : ℕ, 1 ≤ t → ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p)
    {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - 1) ≡ 0 [MOD ∏ t ∈ Icc 2 r, M t] :=
  maryPartitionCount_modEq_zero_of_forall_prime_dvd hM hr hn fun t ht ↦
    hp t (by have := (Finset.mem_Icc.mp ht).1; omega)

/-- Repaired large-prime-factor corollary for finite ($L$-truncated) admissible $M$-sequences:
for $1 \le r \le L$, $n \ge 1$, and $p \mid m_t \implies p \ge t$ ($2 \le t \le r$),
$\prod_{t=2}^r m_t \mid p_{M, L}(m_1 \cdots m_r n - 1)$. -/
theorem prod_dvd_finiteMaryPartitionCount_of_forall_prime_dvd {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) {r n : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (hn : 1 ≤ n)
    (hp : ∀ t ∈ Icc 2 r, ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p) :
    (∏ t ∈ Icc 2 r, M t) ∣ finiteMaryPartitionCount M L ((∏ t ∈ Icc 1 r, M t) * n - 1) := by
  have hmod : ∏ t ∈ Icc 2 r, lcmGcdQuot (M t) (t - 1) = ∏ t ∈ Icc 2 r, M t := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    exact lcmGcdQuot_eq_self_of_forall_prime_dvd fun p hp_prime hpdvd ↦
      by have := hp t ht p hp_prime hpdvd; omega
  rw [← hmod]
  exact prod_lcmGcdQuot_dvd_finiteMaryPartitionCount hM hr hrL hn

/-- Congruence form of the repaired finite-sequence large-prime-factor corollary. -/
theorem finiteMaryPartitionCount_modEq_zero_of_forall_prime_dvd {L : ℕ} {M : ℕ → ℕ}
    (hM : IsFiniteMarySeq L M) {r n : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L) (hn : 1 ≤ n)
    (hp : ∀ t ∈ Icc 2 r, ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p) :
    finiteMaryPartitionCount M L ((∏ t ∈ Icc 1 r, M t) * n - 1) ≡ 0
      [MOD ∏ t ∈ Icc 2 r, M t] :=
  Nat.modEq_zero_iff_dvd.mpr
    (prod_dvd_finiteMaryPartitionCount_of_forall_prime_dvd hM hr hrL hn hp)

private noncomputable def largePrimeMarySeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | k => Nat.find (Nat.exists_infinite_primes k)

private def cor1ExSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | _ => 5

private lemma isMarySeq_largePrimeMarySeq : IsMarySeq largePrimeMarySeq := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  match i with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have hspec := Nat.find_spec (Nat.exists_infinite_primes (k + 4))
    change 2 ≤ Nat.find (Nat.exists_infinite_primes (k + 4))
    omega

private lemma largePrimeMarySeq_prime_ge :
    ∀ t : ℕ, 1 ≤ t → ∀ p : ℕ, p.Prime → p ∣ largePrimeMarySeq t → t ≤ p := by
  intro t ht p hp hpd
  match t with
  | 0 => omega
  | 1 => exact hp.two_le.trans' (by decide)
  | 2 =>
    rcases Nat.prime_three.eq_one_or_self_of_dvd p hpd with rfl | rfl
    · exact absurd hp Nat.not_prime_one
    · decide
  | 3 =>
    rcases Nat.prime_five.eq_one_or_self_of_dvd p hpd with rfl | rfl
    · exact absurd hp Nat.not_prime_one
    · decide
  | k + 4 =>
    have hspec : k + 4 ≤ largePrimeMarySeq (k + 4) ∧ (largePrimeMarySeq (k + 4)).Prime :=
      Nat.find_spec (Nat.exists_infinite_primes (k + 4))
    rcases hspec.2.eq_one_or_self_of_dvd p hpd with rfl | rfl
    · exact absurd hp Nat.not_prime_one
    · exact hspec.1

private lemma maryPart_eq_of_eqOn {M₁ M₂ : ℕ → ℕ} {L r : ℕ}
    (h : ∀ j ≤ L, M₁ j = M₂ j) (hr : r ≤ L) :
    maryPart M₁ r = maryPart M₂ r := by
  rw [maryPart_def, maryPart_def]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact h j (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hr)

private lemma finiteMaryPartitionCount_eq_of_eqOn {M₁ M₂ : ℕ → ℕ} {L : ℕ}
    (h : ∀ j ≤ L, M₁ j = M₂ j) (n : ℕ) :
    finiteMaryPartitionCount M₁ L n = finiteMaryPartitionCount M₂ L n := by
  have hpart : ∀ x : ℕ, IsFiniteMaryPart M₁ L x ↔ IsFiniteMaryPart M₂ L x := fun x ↦ by
    simp only [isFiniteMaryPart_iff]
    refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
    rw [maryPart_eq_of_eqOn h hr]
  simp only [finiteMaryPartitionCount_def, finiteMaryPartitions_def]
  congr 1
  ext p
  simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
  exact forall₂_congr fun x _ ↦ hpart x

/-- Refutation of the literal printed statement of Corollary 1 (`main.tex:254-259`), even under the
full prime-factor condition `∀ t ≥ 1, ∀ p, p.Prime → p ∣ M t → t ≤ p` and `1 ≤ r, 1 ≤ n`:
at $r = 3, n = 1$ with $(m_1, m_2, m_3) = (2, 3, 5)$, $p_M(29) = 45$ is not divisible by
$\prod_{t=2}^3 m_3 = 5^2 = 25$. -/
theorem not_cor1_printed :
    ¬ ∀ (M : ℕ → ℕ), IsMarySeq M →
      (∀ t : ℕ, 1 ≤ t → ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p) →
      ∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
      (∏ _t ∈ Icc 2 r, M r) ∣ maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - 1) := by
  intro h
  have hdvd := h largePrimeMarySeq isMarySeq_largePrimeMarySeq largePrimeMarySeq_prime_ge
    3 1 (by decide) (by decide)
  have heq : ∀ j ≤ 3, largePrimeMarySeq j = cor1ExSeq j := fun j hj ↦ by
    interval_cases j <;> rfl
  have hprod1 : (∏ t ∈ Icc 1 3, largePrimeMarySeq t) * 1 - 1 = 29 := by
    have hIcc : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    change largePrimeMarySeq 1 * (largePrimeMarySeq 2 * largePrimeMarySeq 3) * 1 - 1 = 29
    simp [largePrimeMarySeq]
  have hmod : ∏ _t ∈ Icc 2 3, largePrimeMarySeq 3 = 25 := by
    have hIcc : (Icc 2 3 : Finset ℕ) = {2, 3} := by decide
    rw [hIcc, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    rfl
  have hM3 : maryPart largePrimeMarySeq 3 = 30 := by
    rw [maryPart_eq_of_eqOn heq le_rfl]
    decide
  have hfin_cor1 : IsFiniteMarySeq 2 cor1ExSeq := by
    refine ⟨rfl, fun i hi1 hi2 ↦ ?_⟩
    interval_cases i <;> decide
  have hcnt : maryPartitionCount largePrimeMarySeq 29 = 45 := by
    rw [← finiteMaryPartitionCount_eq_maryPartitionCount_of_lt isMarySeq_largePrimeMarySeq
        (L := 2) (by rw [hM3]; decide),
      finiteMaryPartitionCount_eq_of_eqOn (fun j hj ↦ heq j (by omega)),
      ← finiteMaryPartitionCountCompute_eq hfin_cor1]
    rfl
  rw [hprod1, hmod, hcnt] at hdvd
  exact absurd hdvd (by decide)

private def cor1SingleRExSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 2
  | _ => 5

private lemma isMarySeq_cor1SingleRExSeq : IsMarySeq cor1SingleRExSeq := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  match i with
  | 0 => omega
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => change 2 ≤ 5; decide

/-- Counterexample showing that restricting the prime-factor hypothesis solely to $m_r$ (as printed
at `main.tex:255`) is false even with the repaired modulus $\prod_{t=2}^r m_t$: for
$M = (1, 2, 3, 2, 5, \dots)$ and $r = 4, n = 1$, every prime $p \mid m_4 = 5$ satisfies $p \ge 4$,
yet $p_M(59) = 375$ is not divisible by $\prod_{t=2}^4 m_t = 3 \cdot 2 \cdot 5 = 30$. -/
theorem not_cor1_single_r_hyp :
    ¬ ∀ (M : ℕ → ℕ), IsMarySeq M → ∀ r n : ℕ, 1 ≤ r → 1 ≤ n →
      (∀ p : ℕ, p.Prime → p ∣ M r → r ≤ p) →
      (∏ t ∈ Icc 2 r, M t) ∣ maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - 1) := by
  intro h
  have hp4 : ∀ p : ℕ, p.Prime → p ∣ cor1SingleRExSeq 4 → 4 ≤ p := fun p hp hpd ↦ by
    change p ∣ 5 at hpd
    rcases Nat.prime_five.eq_one_or_self_of_dvd p hpd with rfl | rfl
    · exact absurd hp Nat.not_prime_one
    · decide
  have hdvd := h cor1SingleRExSeq isMarySeq_cor1SingleRExSeq 4 1 (by decide) (by decide) hp4
  have hprod1 : (∏ t ∈ Icc 1 4, cor1SingleRExSeq t) * 1 - 1 = 59 := by decide
  have hmod : ∏ t ∈ Icc 2 4, cor1SingleRExSeq t = 30 := by decide
  have hlt : 59 < maryPart cor1SingleRExSeq (3 + 1) := by decide
  rw [hprod1, hmod, maryPartitionCount_eq_compute_of_lt isMarySeq_cor1SingleRExSeq hlt] at hdvd
  exact absurd hdvd (by decide)

/-! ### 2. Primorial–LCM identities (`main.tex:264-272`) and repaired Corollary 2 -/

private lemma primorial_three : primorial 3 = 6 := by decide

private lemma primorial_four : primorial 4 = 6 := by decide

private lemma primorial_five : primorial 5 = 30 := by decide

/-- For $1 \le t \le 3$, $\mu_t = m_t / \gcd(m_t, P_t) = \mathcal{M}(m_t, t)$ because
$P_t = \mathrm{lcm}(1, \dots, t)$. -/
theorem folsomMu_eq_lcmGcdQuot_of_le_three (M : ℕ → ℕ) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    folsomMu M t = lcmGcdQuot (M t) t := by
  interval_cases t
  · rw [folsomMu_def, primorial_one, Nat.gcd_one_right, Nat.div_one, lcmGcdQuot_one_right]
  · rw [folsomMu_def, lcmGcdQuot_two_right, primorial_two]
  · rw [folsomMu_def, lcmGcdQuot_three_right, primorial_three]

/-- For $2 \le t \le 4$, $\mathrm{lcm}(1, \dots, t - 1) \mid P_t$ and hence
$\mu_t \mid \mathcal{M}(m_t, t - 1)$. -/
theorem folsomMu_dvd_lcmGcdQuot_pred (M : ℕ → ℕ) {t : ℕ} (ht2 : 2 ≤ t) (ht4 : t ≤ 4) :
    folsomMu M t ∣ lcmGcdQuot (M t) (t - 1) := by
  interval_cases t
  · rw [folsomMu_eq_lcmGcdQuot_of_le_three M (by decide) (by decide)]
    exact lcmGcdQuot_anti_dvd (by decide)
  · rw [folsomMu_eq_lcmGcdQuot_of_le_three M (by decide) (by decide)]
    exact lcmGcdQuot_anti_dvd (by decide)
  · rw [folsomMu_def, primorial_four, show 4 - 1 = 3 by rfl, lcmGcdQuot_three_right]

/-- Failure of $\mu_t \mid \mathcal{M}(m_t, t - 1)$ at $t = 5$ for $m_5 = 4$:
$\mu_5 = 2$ does not divide $\mathcal{M}(4, 4) = 1$. -/
theorem not_folsomMu_five_dvd_lcmGcdQuot_four :
    ¬ (folsomMu (constMarySeq 4) 5 ∣ lcmGcdQuot (constMarySeq 4 5) 4) := by
  rw [folsomMu_def, primorial_five, lcmGcdQuot_four_right]
  decide

/-- Repaired Conjecture 1.1 specialization (`main.tex:274-276`): for every admissible $M$-sequence
$M$, $1 \le r \le 4$ (in particular $r \in \{1, 2, 3\}$), and $n \ge 1$ (with $\sigma = 0, c = 0$
and omitting $\mu_1 = m_1$),
$\prod_{t=2}^r \mu_t \mid p_M(m_1 \cdots m_r n - m_1)$. -/
theorem prod_folsomMu_Icc_two_dvd_maryPartitionCount {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hn : 1 ≤ n) :
    (∏ t ∈ Icc 2 r, folsomMu M t) ∣
      maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - M 1) := by
  have hk_eq : (∏ t ∈ Icc 1 r, M t) * n - M 1 =
      M 1 * ((∏ t ∈ Icc 2 r, M t) * n - 1) := by
    have hsplit : Icc 1 r = insert 1 (Icc 2 r) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_pos : 1 ≤ (∏ t ∈ Icc 2 r, M t) * n := by
      refine Nat.mul_pos (Finset.prod_pos fun t ht ↦ ?_) hn
      have := hM.two_le (i := t) (by have := (Finset.mem_Icc.mp ht).1; omega)
      omega
    rw [hsplit, Finset.prod_insert (by simp), mul_assoc, Nat.mul_sub_left_distrib, mul_one]
  have hk_pos : 1 ≤ (∏ t ∈ Icc 2 r, M t) * n := by
    refine Nat.mul_pos (Finset.prod_pos fun t ht ↦ ?_) hn
    have := hM.two_le (i := t) (by have := (Finset.mem_Icc.mp ht).1; omega)
    omega
  have hshift :
      maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - M 1) =
        maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - 1) := by
    rw [hk_eq, ← maryPartitionCount_mul_sub_one hM hk_pos]
    congr 1
    have hsplit : Icc 1 r = insert 1 (Icc 2 r) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), mul_assoc]
  rw [hshift]
  refine dvd_trans ?_ (prod_lcmGcdQuot_dvd_maryPartitionCount hM hr1 hn)
  refine Finset.prod_dvd_prod_of_dvd _ _ fun t ht ↦ ?_
  have ht' := Finset.mem_Icc.mp ht
  exact folsomMu_dvd_lcmGcdQuot_pred M ht'.1 (ht'.2.trans hr4)

/-- Congruence form of the repaired Conjecture 1.1 specialization for $r \in \{1, 2, 3, 4\}$
at $\sigma = 0, c = 0$. -/
theorem maryPartitionCount_sub_first_modEq_zero_of_le_four {M : ℕ → ℕ} (hM : IsMarySeq M)
    {r n : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (hn : 1 ≤ n) :
    maryPartitionCount M ((∏ t ∈ Icc 1 r, M t) * n - M 1) ≡ 0
      [MOD ∏ t ∈ Icc 2 r, folsomMu M t] :=
  Nat.modEq_zero_iff_dvd.mpr (prod_folsomMu_Icc_two_dvd_maryPartitionCount hM hr1 hr4 hn)

/-- Evaluation of $D_r$ for $r \in \{1, 2, 3, 4\}$: $D_1 = D_2 = D_3 = 1$ and $D_4 = 2$. -/
theorem folsomFactorialDenom_eq_of_le_four :
    folsomFactorialDenom 1 = 1 ∧ folsomFactorialDenom 2 = 1 ∧
      folsomFactorialDenom 3 = 1 ∧ folsomFactorialDenom 4 = 2 := by
  decide

/-- Valid $r = 1$ case of Conjecture 1.2 at $\sigma = 0$: the modulus $1!/D_1 = 1$ divides
$p_M(1! n - c)$ trivially. -/
theorem factorial_modEq_zero_r_one (n c : ℕ) :
    maryPartitionCount factorialMarySeq (Nat.factorial 1 * n - c) ≡ 0
      [MOD Nat.factorial 1 / folsomFactorialDenom 1] := by
  have h1 : Nat.factorial 1 / folsomFactorialDenom 1 = 1 := by decide
  rw [h1]
  exact Nat.modEq_zero_iff_dvd.mpr (one_dvd _)

/-- Repaired Conjecture 1.2 specialization (`main.tex:274-276`): for $r \in \{2, 3, 4\}$ and
$n \ge 1$ (with $\sigma = 0, c = 2$ and removing the factor $2 = \mu_1$ from $r!/D_r$),
$(r! / (2 D_r)) \mid p_M(r! n - 2)$ for $M = (1, 2, 3, \dots)$. -/
theorem factorial_div_two_mul_denom_dvd {r n : ℕ} (hr : r ∈ ({2, 3, 4} : Finset ℕ)) (hn : 1 ≤ n) :
    ((r.factorial / folsomFactorialDenom r) / 2) ∣
      maryPartitionCount factorialMarySeq (r.factorial * n - 2) := by
  have hr1 : 1 ≤ r - 1 := by fin_cases hr <;> decide
  have hr4 : r - 1 ≤ 4 := by fin_cases hr <;> decide
  have hprod : ∏ t ∈ Icc 1 (r - 1), factorialMarySeq t = r.factorial := by
    fin_cases hr <;> decide
  have hmod :
      ∏ t ∈ Icc 2 (r - 1), folsomMu factorialMarySeq t =
        (r.factorial / folsomFactorialDenom r) / 2 := by
    fin_cases hr <;> decide
  have hdiv := prod_folsomMu_Icc_two_dvd_maryPartitionCount isMarySeq_factorialMarySeq hr1 hr4 hn
  rwa [hprod, hmod, show factorialMarySeq 1 = 2 from rfl] at hdiv

/-- Congruence form of `factorial_div_two_mul_denom_dvd` for $r \in \{2, 3, 4\}$ at $\sigma = 0,
c = 2$. -/
theorem factorial_modEq_zero_div_two {r n : ℕ} (hr : r ∈ ({2, 3, 4} : Finset ℕ)) (hn : 1 ≤ n) :
    maryPartitionCount factorialMarySeq (r.factorial * n - 2) ≡ 0
      [MOD (r.factorial / folsomFactorialDenom r) / 2] :=
  Nat.modEq_zero_iff_dvd.mpr (factorial_div_two_mul_denom_dvd hr hn)

/-! ### 3. Refutations of literal Corollary 2 (`main.tex:274-276`) -/

/-- Refutation of the Conjecture 1.1 half of Corollary 2 (`main.tex:274-276`): for EVERY
$r \in \{1, 2, 3\}$, Conjecture 1.1 at $\sigma = 0$ fails even when restricted to $c = 0$ and
positive partition arguments, because of the missing $\mu_1 = m_1$ factor (`constMarySeq 5` gives
$5 \nmid 2$, $25 \nmid 5$, and $125 \nmid 75$). -/
theorem not_folsom_mary_conjecture_sigma_zero_c_zero :
    ∀ r ∈ ({1, 2, 3} : Finset ℕ), ¬ ∀ (M : ℕ → ℕ), IsMarySeq M →
      ∀ n : ℕ, 1 ≤ n → M 1 < (∏ j ∈ Icc 1 r, M j) * n →
      (∏ j ∈ Icc 1 r, folsomMu M j) ∣
        maryPartitionCount M ((∏ j ∈ Icc 1 r, M j) * n - M 1) := by
  intro r hr h
  have h5 := isMarySeq_constMarySeq (m := 5) (by decide)
  fin_cases hr
  · have hdvd := h (constMarySeq 5) h5 2 (by decide) (by decide)
    have hprod : ∏ j ∈ Icc 1 1, constMarySeq 5 j = 5 := by decide
    have hmu : ∏ j ∈ Icc 1 1, folsomMu (constMarySeq 5) j = 5 := by decide
    have hlt : 5 < maryPart (constMarySeq 5) (1 + 1) := by decide
    rw [hprod, hmu, show 5 * 2 - constMarySeq 5 1 = 5 by rfl,
      maryPartitionCount_eq_compute_of_lt h5 hlt] at hdvd
    exact absurd hdvd (by decide)
  · have hdvd := h (constMarySeq 5) h5 1 (by decide) (by decide)
    have hprod : ∏ j ∈ Icc 1 2, constMarySeq 5 j = 25 := by decide
    have hmu : ∏ j ∈ Icc 1 2, folsomMu (constMarySeq 5) j = 25 := by decide
    have hlt : 20 < maryPart (constMarySeq 5) (1 + 1) := by decide
    rw [hprod, hmu, show 25 * 1 - constMarySeq 5 1 = 20 by rfl,
      maryPartitionCount_eq_compute_of_lt h5 hlt] at hdvd
    exact absurd hdvd (by decide)
  · have hdvd := h (constMarySeq 5) h5 1 (by decide) (by decide)
    have hprod : ∏ j ∈ Icc 1 3, constMarySeq 5 j = 125 := by decide
    have hmu : ∏ j ∈ Icc 1 3, folsomMu (constMarySeq 5) j = 125 := by decide
    have hlt : 120 < maryPart (constMarySeq 5) (2 + 1) := by decide
    rw [hprod, hmu, show 125 * 1 - constMarySeq 5 1 = 120 by rfl,
      maryPartitionCount_eq_compute_of_lt h5 hlt] at hdvd
    exact absurd hdvd (by decide)

/-- Refutation of Conjecture 1.1 at $\sigma = 0$ (quantifying over $0 \le c \le m_1 - 1$ as stated
at `main.tex:210-213`) for every $r \in \{1, 2, 3\}$. -/
theorem not_folsom_mary_conjecture_sigma_zero_of_mem :
    ∀ r ∈ ({1, 2, 3} : Finset ℕ), ¬ ∀ (M : ℕ → ℕ), IsMarySeq M →
      ∀ n : ℕ, 1 ≤ n → ∀ c : ℕ, c ≤ M 1 - 1 →
      M 1 + c < (∏ j ∈ Icc 1 r, M j) * n →
      (∏ j ∈ Icc 1 r, folsomMu M j) ∣
        maryPartitionCount M ((∏ j ∈ Icc 1 r, M j) * n - M 1 - c) := by
  intro r hr h
  refine not_folsom_mary_conjecture_sigma_zero_c_zero r hr fun M hM n hn harg ↦ ?_
  simpa using h M hM n hn 0 (Nat.zero_le _) (by simpa using harg)

/-- Refutation of the Conjecture 1.2 half of Corollary 2 (`main.tex:274-276`) at $r = 2, \sigma = 0$
for both $c = 1$ ($p_M(5) = 3$) and $c = 2$ ($p_M(6) = 5$) modulo $2! / D_2 = 2$. -/
theorem not_folsom_factorial_conjecture_two :
    (¬ ∀ n : ℕ, 1 ≤ n → ∀ c ∈ ({1, 2} : Finset ℕ), c < Nat.factorial 2 * n →
      (Nat.factorial 2 / folsomFactorialDenom 2) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 2 * n - c)) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → 1 < Nat.factorial 2 * n →
      (Nat.factorial 2 / folsomFactorialDenom 2) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 2 * n - 1)) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → 2 < Nat.factorial 2 * n →
      (Nat.factorial 2 / folsomFactorialDenom 2) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 2 * n - 2)) := by
  have hc1 : ¬ ∀ n : ℕ, 1 ≤ n → 1 < Nat.factorial 2 * n →
      (Nat.factorial 2 / folsomFactorialDenom 2) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 2 * n - 1) := by
    intro h
    have hdvd := h 3 (by decide) (by decide)
    have hlt : 5 < maryPart factorialMarySeq (1 + 1) := by decide
    rw [show Nat.factorial 2 / folsomFactorialDenom 2 = 2 by decide,
      show Nat.factorial 2 * 3 - 1 = 5 by decide,
      maryPartitionCount_eq_compute_of_lt isMarySeq_factorialMarySeq hlt] at hdvd
    exact absurd hdvd (by decide)
  have hc2 : ¬ ∀ n : ℕ, 1 ≤ n → 2 < Nat.factorial 2 * n →
      (Nat.factorial 2 / folsomFactorialDenom 2) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 2 * n - 2) := by
    intro h
    have hdvd := h 4 (by decide) (by decide)
    have hlt : 6 < maryPart factorialMarySeq (2 + 1) := by decide
    rw [show Nat.factorial 2 / folsomFactorialDenom 2 = 2 by decide,
      show Nat.factorial 2 * 4 - 2 = 6 by decide,
      maryPartitionCount_eq_compute_of_lt isMarySeq_factorialMarySeq hlt] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨fun h ↦ hc1 fun n hn harg ↦ h n hn 1 (by simp) harg, hc1, hc2⟩

/-- Refutation of the Conjecture 1.2 half of Corollary 2 (`main.tex:274-276`) at $r = 3, \sigma = 0$
for both $c = 1$ ($p_M(5) = 3$) and $c = 2$ ($p_M(4) = 3$) modulo $3! / D_3 = 6$. -/
theorem not_folsom_factorial_conjecture_three :
    (¬ ∀ n : ℕ, 1 ≤ n → ∀ c ∈ ({1, 2} : Finset ℕ), c < Nat.factorial 3 * n →
      (Nat.factorial 3 / folsomFactorialDenom 3) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 3 * n - c)) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → 1 < Nat.factorial 3 * n →
      (Nat.factorial 3 / folsomFactorialDenom 3) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 3 * n - 1)) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → 2 < Nat.factorial 3 * n →
      (Nat.factorial 3 / folsomFactorialDenom 3) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 3 * n - 2)) := by
  have hc1 : ¬ ∀ n : ℕ, 1 ≤ n → 1 < Nat.factorial 3 * n →
      (Nat.factorial 3 / folsomFactorialDenom 3) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 3 * n - 1) := by
    intro h
    have hdvd := h 1 (by decide) (by decide)
    have hlt : 5 < maryPart factorialMarySeq (1 + 1) := by decide
    rw [show Nat.factorial 3 / folsomFactorialDenom 3 = 6 by decide,
      show Nat.factorial 3 * 1 - 1 = 5 by decide,
      maryPartitionCount_eq_compute_of_lt isMarySeq_factorialMarySeq hlt] at hdvd
    exact absurd hdvd (by decide)
  have hc2 : ¬ ∀ n : ℕ, 1 ≤ n → 2 < Nat.factorial 3 * n →
      (Nat.factorial 3 / folsomFactorialDenom 3) ∣
        maryPartitionCount factorialMarySeq (Nat.factorial 3 * n - 2) := by
    intro h
    have hdvd := h 1 (by decide) (by decide)
    have hlt : 4 < maryPart factorialMarySeq (1 + 1) := by decide
    rw [show Nat.factorial 3 / folsomFactorialDenom 3 = 6 by decide,
      show Nat.factorial 3 * 1 - 2 = 4 by decide,
      maryPartitionCount_eq_compute_of_lt isMarySeq_factorialMarySeq hlt] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨fun h ↦ hc1 fun n hn harg ↦ h n hn 1 (by simp) harg, hc1, hc2⟩

/-! ### 4. Joint non-vacuity and concrete verification -/

/-- Joint non-vacuity witness for the Section 1 corollaries: `(1, 2, 3, 5, 7, ...)` satisfies the
large-prime-factor condition up to `r = 4` giving `3 * 5 * 7 = 105 ∣ p_M(209)`, while
`factorialMarySeq` witnesses the `r = 3` and `r = 4` repaired Conjecture 1.2 congruences
(`3 ∣ p_M(4)` and `6 ∣ p_M(22)`). -/
theorem corollaries_nonvacuity_witness :
    IsMarySeq (fun k ↦ match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 5 | _ => 7) ∧
      (3 * 5 * 7) ∣ maryPartitionCount
        (fun k ↦ match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 5 | _ => 7) (2 * 3 * 5 * 7 - 1) ∧
      3 ∣ maryPartitionCount factorialMarySeq (Nat.factorial 3 * 1 - 2) ∧
      6 ∣ maryPartitionCount factorialMarySeq (Nat.factorial 4 * 1 - 2) := by
  let M : ℕ → ℕ := fun k ↦ match k with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 5 | _ => 7
  have hM : IsMarySeq M := by
    refine ⟨rfl, fun i hi ↦ ?_⟩
    match i with
    | 0 => omega
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | _ + 4 => change 2 ≤ 7; decide
  have hp : ∀ t ∈ Icc 2 4, ∀ p : ℕ, p.Prime → p ∣ M t → t ≤ p := by
    intro t ht p hp_prime hpd
    obtain ⟨ht2, ht4⟩ := Finset.mem_Icc.mp ht
    interval_cases t
    · rcases Nat.prime_three.eq_one_or_self_of_dvd p hpd with rfl | rfl
      · exact absurd hp_prime Nat.not_prime_one
      · decide
    · rcases Nat.prime_five.eq_one_or_self_of_dvd p hpd with rfl | rfl
      · exact absurd hp_prime Nat.not_prime_one
      · decide
    · rcases (by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hpd with rfl | rfl
      · exact absurd hp_prime Nat.not_prime_one
      · decide
  have hprod1 : (∏ t ∈ Icc 1 4, M t) * 1 - 1 = 2 * 3 * 5 * 7 - 1 := by decide
  have hprod2 : ∏ t ∈ Icc 2 4, M t = 3 * 5 * 7 := by decide
  have hdvd105 : (3 * 5 * 7) ∣ maryPartitionCount M (2 * 3 * 5 * 7 - 1) := by
    rw [← hprod2, ← hprod1]
    exact prod_dvd_maryPartitionCount_of_forall_prime_dvd hM (r := 4) (n := 1)
      (by decide) (by decide) hp
  have h3_eq : (Nat.factorial 3 / folsomFactorialDenom 3) / 2 = 3 := by decide
  have h4_eq : (Nat.factorial 4 / folsomFactorialDenom 4) / 2 = 6 := by decide
  have hdvd3 : 3 ∣ maryPartitionCount factorialMarySeq (Nat.factorial 3 * 1 - 2) := by
    rw [← h3_eq]
    exact factorial_div_two_mul_denom_dvd (r := 3) (n := 1) (by simp) (by decide)
  have hdvd6 : 6 ∣ maryPartitionCount factorialMarySeq (Nat.factorial 4 * 1 - 2) := by
    rw [← h4_eq]
    exact factorial_div_two_mul_denom_dvd (r := 4) (n := 1) (by simp) (by decide)
  exact ⟨hM, hdvd105, hdvd3, hdvd6⟩

end Papers.arxiv_2403_04495
