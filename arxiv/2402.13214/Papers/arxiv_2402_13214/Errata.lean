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
public import Papers.arxiv_2402_13214.SieveAndDensity
public import Papers.arxiv_2402_13214.Superprimes

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Source Discrepancy Counterexamples and Repaired Statements (`arXiv:2402.13214v1`)

This module records compiling counterexamples on genuine carriers for two mathematical
discrepancies in Michael P. May, *Application of the Inclusion-Exclusion Principle to Prime
Number Subsequences* (`EJPAM_4979.tex`, `arXiv:2402.13214v1`),
together with the corresponding sharp repaired identities.

## Main declarations

- `Papers.«arxiv-2402.13214».erratum_eq8_counterexample_ten`: concrete verification at $x = 10$,
  $r = 2$ ($p_1 = 2, p_2 = 3$) that $A(10, 2) = 2$ while the alternating floor sum in Eq. (8)
  evaluates to $3 = A(10, 2) + 1$ due to the inclusion of $1 \in \{1, \dots, 10\}$.
- `Papers.«arxiv-2402.13214».erratum_eq8_repaired`: sharp repaired Legendre inclusion-exclusion
  identity $1 + A(x, r) = \sum_{S \subseteq \{1, \dots, r\}} (-1)^{|S|}
  \lfloor x / \prod_{i \in S} p_i \rfloor$.
- `Papers.«arxiv-2402.13214».erratum_small_r_counterexample_ten`: concrete verification at
  $x = 10$, $r = 1$ ($p_1 = 2$) that while $\pi(10) = 4 \le 5 = 1 + 4$ holds unconditionally for
  all $r \in \mathbb{N}$, sieving below $\sqrt{10}$ leaves the odd composite $9 = 3^2$ in $P$
  and fails to justify the heuristic splitting of Eqs. (14), (16), and (19).
- `Papers.«arxiv-2402.13214».erratum_twin_half_counterexample_five`: concrete verification at
  $r = 3$ ($p_3 = 5$) that there are $2$ lower twin primes $\le 5$ ($3$ and $5$), whereas
  $\lfloor 3 / 2 \rfloor = 1$.

## Source correspondence

- `EJPAM_4979.tex` (`arXiv:2402.13214v1`):
  - Section 4, Eq. (`\label{eq:8}`) (`lines 320–342`).
  - Sections 5–7 (`lines 467–507`, `515–555`, `587–625`).
-/

@[expose] public section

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

end Papers.arxiv_2402_13214
