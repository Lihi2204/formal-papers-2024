module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. May, "Application of the
   Inclusion-Exclusion Principle to Prime Number Subsequences", arXiv:2402.13214 (v1),
   https://arxiv.org/abs/2402.13214, DOI: https://doi.org/10.29020/nybg.ejpam.v17i1.4979.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.ProgressionTwinSieve
public import Papers.arxiv_2402_13214.Asymptotics
public import Papers.arxiv_2402_13214.SieveAndDensity
public import Papers.arxiv_2402_13214.Superprimes

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Interval.Finset.Nat

/-!
# Source Discrepancy Counterexamples and Repaired Statements (`arXiv:2402.13214v1`)

This module records compiling counterexamples on genuine carriers for mathematical discrepancies in
Michael P. May, *Application of the Inclusion-Exclusion Principle to Prime Number Subsequences*
(`EJPAM_4979.tex`, `arXiv:2402.13214v1`), together with the corresponding sharp repaired identities.

## Main declarations

- `Papers.arxiv_2402_13214.erratum_eq8_counterexample_ten`: concrete verification at $x = 10$,
  $r = 2$ ($p_1 = 2, p_2 = 3$) that $A(10, 2) = 2$ while the alternating floor sum in Eq. (8)
  evaluates to $3 = A(10, 2) + 1$ due to the inclusion of $1 \in \{1, \dots, 10\}$.
- `Papers.arxiv_2402_13214.erratum_eq8_repaired`: sharp repaired Legendre inclusion-exclusion
  identity $1 + A(x, r) = \sum_{S \subseteq \{1, \dots, r\}} (-1)^{|S|}
  \lfloor x / \prod_{i \in S} p_i \rfloor$.
- `Papers.arxiv_2402_13214.erratum_small_r_counterexample_ten`: concrete verification at
  $x = 10$, $r = 1$ ($p_1 = 2$) that while $\pi(10) = 4 \le 5 = 1 + 4$ holds unconditionally for
  all $r \in \mathbb{N}$, sieving below $\sqrt{10}$ leaves the odd composite $9 = 3^2$ in $P$
  and fails to justify the heuristic splitting of Eqs. (14), (16), and (19).
- `Papers.arxiv_2402_13214.erratum_twin_half_counterexample_five`: concrete verification at
  $r = 3$ ($p_3 = 5$) that there are $2$ lower twin primes $\le 5$ ($3$ and $5$), whereas
  $\lfloor 3 / 2 \rfloor = 1$.
- `Papers.arxiv_2402_13214.erratum_pi2_comparison_counterexample`,
  `Papers.arxiv_2402_13214.eventually_primeSubseq2_le_twin_imp_infinite`:
  refutation of $\pi''(x) < \pi_2(x)$ at $x = 2, 3$ and proof that any eventual inequality
  $\pi''(n) \le \pi_2(n)$ implies the infinitude of twin primes.

## Source correspondence

- `EJPAM_4979.tex` (`arXiv:2402.13214v1`):
  - Section 4, Eq. (8) (`lines 320–342`).
  - Sections 5–7 (`lines 467–507`, `515–555`, `587–627`).
-/

public section

open Finset

namespace Papers.arxiv_2402_13214

/-- **Erratum 1 Counterexample (`EJPAM_4979.tex:320–342`, Eq. 8)**:
At $x = 10$ and $r = 2$ ($p_1 = 2, p_2 = 3$), the sifted set
$P = \{n \in \mathbb{N} \mid 1 < n \le 10,\, 2 \nmid n,\, 3 \nmid n\} = \{5, 7\}$ has cardinality
$A(10, 2) = 2$, whereas the inclusion-exclusion alternating sum on $\{1, \dots, 10\}$ evaluates
to $\lfloor 10 \rfloor - \lfloor 10/2 \rfloor - \lfloor 10/3 \rfloor + \lfloor 10/6 \rfloor = 3 =
A(10, 2) + 1$ because $1$ is coprime to $2$ and $3$. -/
theorem erratum_eq8_counterexample_ten :
    ((Finset.Ioc 1 10).filter (fun n ↦ ¬ 2 ∣ n ∧ ¬ 3 ∣ n)).card = 2 ∧
      (10 : ℤ) - 10 / 2 - 10 / 3 + 10 / 6 = 3 := by
  decide

/-- **Erratum 1 Repaired Identity (`EJPAM_4979.tex:341`, Eq. 8)**:
Including the unit $1 \in \{1, \dots, \lfloor x \rfloor\}$, $1 + A(x, r)$ equals the exact
Legendre inclusion-exclusion alternating floor sum for all $x \ge 1$ and $r \in \mathbb{N}$. -/
theorem erratum_eq8_repaired {x : ℝ} (hx : 1 ≤ x) (r : ℕ) :
    (1 + unsiftedCount x r : ℤ) =
      ∑ S ∈ (Finset.Icc 1 r).powerset,
        (-1 : ℤ) ^ S.card * ⌊x / ∏ i ∈ S, (nthPrimeOne i : ℝ)⌋ :=
  one_add_unsiftedCount_eq_inclusion_exclusion x hx r

/-- **Erratum 2a Counterexample (`EJPAM_4979.tex:467–507`, `515–555`, `587–625`)**:
The sieve inequality $\pi(x) \le r + A(x, r)$ holds unconditionally for all $r \in \mathbb{N}$
(including $4 = \pi(10) \le 1 + 4 = 5$ at $x = 10, r = 1$). However, at $x = 10$,
$\pi(\lfloor\sqrt{10}\rfloor) = \pi(3) = 2$ primes ($2, 3$) lie below $\sqrt{10}$, so sieving
only by $r = 1$ prime ($p_1 = 2$) leaves $4$ odd integers $\{3, 5, 7, 9\}$ in $(1, 10]$—leaving
the odd composite $9 = 3^2$ in $P$—and small-$r$ substitutions fail to justify the heuristic
splitting of Eqs. (14), (16), and (19). -/
theorem erratum_small_r_counterexample_ten :
    Nat.primeCounting 3 = 2 ∧
      ((Finset.Ioc 1 10).filter (fun n ↦ ¬ 2 ∣ n)).card = 4 ∧
      Nat.primeCounting 10 = 4 := by
  decide

/-- **Erratum 2b Counterexample (`EJPAM_4979.tex:595`)**:
At $r = 3$ ($p_3 = 5$), the lower twin primes $\le 5$ are $3$ and $5$ (count $2$), whereas
$\lfloor r / 2 \rfloor = \lfloor 3 / 2 \rfloor = 1$. -/
theorem erratum_twin_half_counterexample_five :
    Nat.count (fun p : ℕ ↦ p.Prime ∧ (p + 2).Prime) 6 = 2 ∧ 3 / 2 = 1 := by
  decide

/-- **Section 7 Comparison Counterexample (`EJPAM_4979.tex:627`)**:
At $n = 2$ ($\pi''(2) = \pi_2(2) = 0$) and $n = 3$ ($\pi''(3) = \pi_2(3) = 1$), the strict
inequality $\pi''(n) < \pi_2(n)$ claimed in Section 7 fails. -/
theorem erratum_pi2_comparison_counterexample :
    primeSubseq2Counting 2 = 0 ∧ twinPrimeMemberCount 2 = 0 ∧
      primeSubseq2Counting 3 = 1 ∧ twinPrimeMemberCount 3 = 1 := by
  classical
  have hpi2 : primeSubseq2Counting 2 = 0 := by
    rw [primeSubseq2Counting_eq_card]
    have hflt : (Finset.Icc 1 2).filter (· ∈ primeSubseq2) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro hp hp2
      have hcases : p = 1 ∨ p = 2 := by omega
      rcases hcases with rfl | rfl
      · exact absurd (prime_of_mem_primeSubseq2 hp2) (by decide)
      · rw [mem_primeSubseq2_iff, primeOrder_two] at hp2
        exact absurd hp2.2 (by decide)
    rw [hflt, Finset.card_empty]
  have hpi3 : primeSubseq2Counting 3 = 1 := by
    rw [primeSubseq2Counting_eq_card]
    have hflt : (Finset.Icc 1 3).filter (· ∈ primeSubseq2) = {3} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hp2⟩
        have hcases : p = 1 ∨ p = 2 ∨ p = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact absurd (prime_of_mem_primeSubseq2 hp2) (by decide)
        · rw [mem_primeSubseq2_iff, primeOrder_two] at hp2
          exact absurd hp2.2 (by decide)
        · rfl
      · rintro rfl
        refine ⟨by decide, ?_⟩
        rw [mem_primeSubseq2_iff, primeOrder_three]
        exact ⟨by decide, by decide⟩
    rw [hflt, Finset.card_singleton]
  have ht2 : twinPrimeMemberCount 2 = 0 := by
    rw [twinPrimeMemberCount_def]
    decide
  have ht3 : twinPrimeMemberCount 3 = 1 := by
    rw [twinPrimeMemberCount_def]
    decide
  exact ⟨hpi2, ht2, hpi3, ht3⟩

/-- **Section 7 Comparison Obstruction (`EJPAM_4979.tex:627`)**:
Since $\mathbb{P}''$ is unconditionally infinite (`primeSubseq2_infinite`), any eventual bound
$\pi''(n) \le \pi_2(n)$ (and in particular $\pi''(n) < \pi_2(n)$) implies the infinitude of
twin primes (`twinPrimeMemberSet.Infinite`, i.e., the open Twin Prime Conjecture) and cannot be
deduced from comparing the upper bounds in Eq. (15) and Eq. (20). -/
theorem eventually_primeSubseq2_le_twin_imp_infinite
    (h : ∀ᶠ n : ℕ in Filter.atTop, primeSubseq2Counting n ≤ twinPrimeMemberCount n) :
    twinPrimeMemberSet.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  set S : Finset ℕ := hfin.toFinset
  have htwin_le : ∀ n : ℕ, twinPrimeMemberCount n ≤ S.card := by
    intro n
    rw [twinPrimeMemberCount_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2
  obtain ⟨T, hTsub, hTcard⟩ := primeSubseq2_infinite.exists_subset_card_eq (S.card + 1)
  set M : ℕ := T.sup id
  have hpi_ge : ∀ n : ℕ, M ≤ n → S.card + 1 ≤ primeSubseq2Counting n := by
    intro n hn
    rw [primeSubseq2Counting_eq_card, ← hTcard]
    refine Finset.card_le_card fun p hp ↦ ?_
    have hp_sub2 : p ∈ primeSubseq2 := hTsub hp
    have hp1 : 1 ≤ p := (prime_of_mem_primeSubseq2 hp_sub2).one_le
    have hpM : p ≤ M := Finset.le_sup (f := id) hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpM.trans hn⟩, hp_sub2⟩
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  set n : ℕ := max M N
  have h1 : S.card + 1 ≤ primeSubseq2Counting n := hpi_ge n (le_max_left M N)
  have h2 : primeSubseq2Counting n ≤ twinPrimeMemberCount n := hN n (le_max_right M N)
  have h3 : twinPrimeMemberCount n ≤ S.card := htwin_le n
  omega

end Papers.arxiv_2402_13214
