module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mark L. Lewis and Shannon M. Tefft, "The Period of Ducci
Cycles on \mathbb{Z}_{2^l} for Tuples of Length 2^k", arXiv:2401.17502 (August
2024 source), https://arxiv.org/abs/2401.17502. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2401_17502/README.md. -/

public import Papers.arxiv_2401_17502.Defs

import Papers.arxiv_2401_17502.Examples
import Papers.arxiv_2401_17502.TwoPowerCycles

/-!
# Formalization Notes and Counterexamples for Ducci Cycles on $\mathbb{Z}_{2^l}^{2^k}$

This module formalizes concrete counterexamples on genuine Ducci carriers satisfying all standing
assumptions of Mark L. Lewis and Shannon M. Tefft, *The Period of Ducci Cycles on
$\mathbb{Z}_{2^l}$ for Tuples of Length $2^k$* (`main.tex`,
`arXiv:2401.17502`, August 2024 source), documenting each compiled-source discrepancy alongside
the corresponding repaired declarations.

## Main declarations

- **Section 2 index-swap discrepancy (`$L_2(4) = 3$` vs. `$L_4(2) = 3$`)**:
  `Ducci.erratum_zmod4_length2_notation_swap`.
- **Section 3 coordinate-index sign flip (`$x_{s-i+1}$` vs. `$x_{s+i-1}$`)**:
  `Ducci.erratum_coeff_coord_index_sign`.
- **Section 3 self-length corollary index (`$a_{n,1}$` vs. `$a_{n,s}$`)**:
  `Ducci.erratum_corollary_self_lhs`.
- **Section 4 second half-sum lemma (`2 ≤ k` hypothesis and `l = 3` proof term)**:
  `Ducci.erratum_lemma2_k_eq_one_counterexample`,
  `Ducci.erratum_lemma2_proof_term_l_eq_three`,
  `Ducci.erratum_lemma2_repaired_two_three`.
- **Section 4 parity step in the main theorem proof (`h(1, s)` parity)**:
  `Ducci.erratum_mainThm_line607_parity`.

## Source correspondence

- Section 2 (`\label{Background}`, line 200, commentary on Figure `\ref{n_even_figure}`):
  `Ducci.erratum_zmod4_length2_notation_swap` (repaired values `Ducci.ducciMaxLen_two_four` and
  `Ducci.ducciMaxLen_four_two`).
- Section 3 (`\label{Findings_General}`, line 264): `Ducci.erratum_coeff_coord_index_sign`
  (repaired general coordinate formula `Ducci.ducciIterate_apply`).
- Section 3 (`\label{Findings_General}`, unlabelled Corollary after `\label{BigCoeffThm}`,
  lines 340–346): `Ducci.erratum_corollary_self_lhs` (repaired statement
  `Ducci.ducciCoeff_self_eq`).
- Section 4 (`\label{2coeffsumlemma2}`, lines 498–526):
  `Ducci.erratum_lemma2_k_eq_one_counterexample`,
  `Ducci.erratum_lemma2_proof_term_l_eq_three`, and `Ducci.erratum_lemma2_repaired_two_three`
  (repaired lemma `Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero`).
- Section 4 (proof of `\label{MainThm}`, lines 603–611, specifically line 607):
  `Ducci.erratum_mainThm_line607_parity` (repaired theorem `Ducci.ducciMaxLen_two_pow` and
  `Ducci.ducciIterate_two_pow_basicTuple_pred_ne_zero`).

## Formalization Notes

- **Section 2 (line 200)**: the commentary on Figure `\ref{n_even_figure}` for $\mathbb{Z}_4^2$
  writes `$L_2(4) = 3$`, swapping the modulus $m = 4$ and tuple length $n = 2$. Under the
  paper's definition $L_m(n) = \mathrm{Len}(0, \dots, 0, 1)$ on $\mathbb{Z}_m^n$ (line 79), the
  $\mathbb{Z}_4^2$ value is $L_4(2) = 3$ (`Ducci.ducciMaxLen_two_four`), whereas on
  $\mathbb{Z}_2^4$ one has $L_2(4) = 4 \neq 3$ (`Ducci.ducciMaxLen_four_two_ne_three`).
- **Section 3 (line 264)**: the text defines $a_{r,s}$ as the coefficient of $x_{s-i+1}$ in the
  $i$-th coordinate of $D^r(x_1, \dots, x_n)$, whereas line 263 gives $\sum_{s=1}^n x_s
  (a_{r,s}, a_{r,s-1}, \dots, a_{r,s+1})$, so the $i$-th coordinate has coefficient $a_{r,s-i+1}$
  on $x_s$ and hence $a_{r,s}$ is the coefficient of $x_{s+i-1}$ (`Ducci.ducciIterate_apply`).
- **Section 3 (lines 340–346)**: the unlabelled Corollary writes $a_{n,1}$ on the left-hand side
  while the right-hand side depends on $s$; the intended left-hand side is $a_{n,s}$
  (`Ducci.ducciCoeff_self_eq`).
- **Section 4 (lines 498–526)**: the statement omits the hypothesis
  $2 \le k$, which is needed for $l \cdot 2^{k-2} \in \mathbb{Z}$ and for the $k \ge 2$ binomial
  congruences; at $k = 1, l = 4$ ($n = 2$, $l \cdot 2^{k-2} = 2$), the sum equals $4 + 4 = 8
  \not\equiv 0 \pmod{16}$. In the proof, line 519 omits a `+` sign in the second factor, and at
  $k = 2, l = 3$ the separated $i = 1$ summand in lines 519–523 equals $2 \cdot (0 + 2) = 4
  \not\equiv 0 \pmod{8}$, cancelling modulo $8$ only when paired; the full repaired lemma for
  $2 \le k$ and $3 \le l$ holds via `Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero`.
- **Section 4 (lines 536, 560, 607, proof of `\label{MainThm}`)**: line 536 writes $k \ge 1$ for
  $k \ge 2$ after the separate $k = 1$ basis step; line 560 omits `+ 1` in the exclusion
  $i \ne 2^{k-1} + 1$ of $J$; and line 607 asserts that $h(1, s) = a_{2^{k-1}-1, s}$ is odd for
  all $s$, whereas $h(1, s) = 0$ for $2^{k-1} < s \le 2^k$ and at $k = 2, l = 3, i = 1$ the
  paired sum $h(1, 4) + h(1, 2) = 0 + 1 = 1$ is odd.
-/

@[expose] public section

namespace Ducci

private lemma ducciCoeff_four_eq {r s v : ℕ} (hr : r < 4) (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (hv : r.choose (s - 1) = v) :
    ducciCoeff 4 r (s : ZMod 4) = v :=
  (ducciCoeff_eq_choose_of_lt hr hs1 hs4).trans hv

/-- On $\mathbb{Z}_4^2$ the maximal basic Ducci length is $L_4(2) = 3$, whereas on
$\mathbb{Z}_2^4$ one has $L_2(4) = 4 \ne 3$, witnessing the swapped indices in $L_2(4) = 3$. -/
theorem erratum_zmod4_length2_notation_swap :
    ducciMaxLen 4 2 ≠ 3 ∧ ducciMaxLen 2 4 = 3 :=
  ⟨ducciMaxLen_four_two_ne_three, ducciMaxLen_two_four⟩

/-- At $n = 4$, $r = 1$, $i = 2$ (0-based `1 : Fin 4`), and $s = 2$, the coordinate
$x_{s-i+1} = x_1$ (`0 : Fin 4`) has coefficient $0 \ne a_{1,2} = 1$ in the second entry of $D$,
whereas $x_{s+i-1} = x_3$ (`2 : Fin 4`) has coefficient $1 = a_{1,2}$ (matching
`Ducci.ducciIterate_apply`). -/
theorem erratum_coeff_coord_index_sign :
    ((ducciHom 4 ℕ)^[1] (Pi.single (0 : Fin 4) 1)) 1 ≠ ducciCoeff 4 1 2 ∧
      ((ducciHom 4 ℕ)^[1] (Pi.single (2 : Fin 4) 1)) 1 = ducciCoeff 4 1 2 := by
  have h0 : ((ducciHom 4 ℕ)^[1] (Pi.single (0 : Fin 4) 1)) 1 = 0 := by
    rw [Function.iterate_one, ducciHom_apply]
    simp
  have h2 : ((ducciHom 4 ℕ)^[1] (Pi.single (2 : Fin 4) 1)) 1 = 1 := by
    rw [Function.iterate_one, ducciHom_apply]
    simp
  have hc : ducciCoeff 4 1 (2 : ZMod 4) = 1 :=
    ducciCoeff_four_eq (r := 1) (s := 2) (by decide) (by decide) (by decide) (by decide)
  rw [h0, h2, hc]
  exact ⟨by decide, rfl⟩

/-- At $n = 4$ and $s = 2$, $a_{4,1} = 2$ differs from $\binom{4}{2 - 1} = 4$; the sharp
repaired identity with $a_{n,s}$ on the left-hand side is `Ducci.ducciCoeff_self_eq`. -/
theorem erratum_corollary_self_lhs :
    ducciCoeff 4 4 (1 : ZMod 4) ≠ if (2 : ℕ) = 1 then 2 else Nat.choose 4 (2 - 1) := by
  have h1 := ducciCoeff_self_eq (n := 4) (s := 1) (by decide) (by decide)
  rw [Nat.cast_one] at h1
  rw [h1]
  decide

/-- At $k = 1$ ($n = 2$) and $l = 4$ ($l \cdot 2^{k-2} = 2 \in \mathbb{Z}$),
$a_{3,3} + a_{3,2} = 4 + 4 = 8 \not\equiv 0 \pmod{16}$, showing that the hypothesis $2 \le k$ is
required in the second half-sum congruence (`Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero`). -/
theorem erratum_lemma2_k_eq_one_counterexample :
    ¬ (ducciCoeff 2 ((4 - 1) * 2 ^ (1 - 1)) 3 +
        ducciCoeff 2 ((4 - 1) * 2 ^ (1 - 1)) ((3 : ZMod 2) - (2 ^ (1 - 1) : ZMod 2)) ≡
      0 [MOD 2 ^ 4]) := by
  have hidx1 : (4 - 1) * 2 ^ (1 - 1) = 3 := by decide
  have hidx2 : (3 : ZMod 2) - (2 ^ (1 - 1) : ZMod 2) = 0 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  rw [hidx1, hidx2, h3]
  have hc0 : ducciCoeff 2 3 (0 : ZMod 2) = 4 := by
    rw [ducciCoeff_succ, ducciCoeff_succ, ducciCoeff_succ, ducciCoeff_zero, ducciCoeff_zero]
    decide
  have hc1 : ducciCoeff 2 3 (1 : ZMod 2) = 4 := by
    rw [ducciCoeff_succ, ducciCoeff_succ, ducciCoeff_succ, ducciCoeff_zero, ducciCoeff_zero]
    decide
  rw [hc0, hc1]
  decide

/-- At $k = 2$ ($n = 4$) and $l = 3$, the separated $i = 1$ summand
$(a_{2,1} + a_{2,3})(a_{2,4} + a_{2,2})$ equals $(1 + 1)(0 + 2) = 4 \not\equiv 0 \pmod{8}$, so
the individual separated summands do not vanish modulo $2^l$ at $l = 3$ without pairing. -/
theorem erratum_lemma2_proof_term_l_eq_three :
    ¬ ((ducciCoeff 4 2 1 + ducciCoeff 4 2 3) * (ducciCoeff 4 2 4 + ducciCoeff 4 2 2) ≡
      0 [MOD 8]) := by
  have hc1 : ducciCoeff 4 2 (1 : ZMod 4) = 1 :=
    ducciCoeff_four_eq (r := 2) (s := 1) (by decide) (by decide) (by decide) (by decide)
  have hc2 : ducciCoeff 4 2 (2 : ZMod 4) = 2 :=
    ducciCoeff_four_eq (r := 2) (s := 2) (by decide) (by decide) (by decide) (by decide)
  have hc3 : ducciCoeff 4 2 (3 : ZMod 4) = 1 :=
    ducciCoeff_four_eq (r := 2) (s := 3) (by decide) (by decide) (by decide) (by decide)
  have hc4 : ducciCoeff 4 2 (4 : ZMod 4) = 0 :=
    ducciCoeff_four_eq (r := 2) (s := 4) (by decide) (by decide) (by decide) (by decide)
  rw [hc1, hc2, hc3, hc4]
  decide

/-- At $k = 2$ and $l = 3$, the full coefficient sum of the repaired second half-sum congruence
vanishes modulo $2^3 = 8$ by `Ducci.ducciCoeff_two_pow_pred_half_sum_modEq_zero`, complementing
`Ducci.erratum_lemma2_proof_term_l_eq_three`. -/
theorem erratum_lemma2_repaired_two_three :
    ducciCoeff (2 ^ 2) ((3 - 1) * 2 ^ (2 - 1)) ((3 * 2 ^ (2 - 2) + 1 : ℕ) : ZMod (2 ^ 2)) +
        ducciCoeff (2 ^ 2) ((3 - 1) * 2 ^ (2 - 1))
          (((3 * 2 ^ (2 - 2) + 1 : ℕ) : ZMod (2 ^ 2)) - (2 ^ (2 - 1) : ZMod (2 ^ 2))) ≡
      0 [MOD 2 ^ 3] :=
  ducciCoeff_two_pow_pred_half_sum_modEq_zero (by decide) (by decide)

/-- At $k = 2$ ($n = 4$), $l = 3$, and $i = 1$, $a_{1,4} = 0$ is even (not odd) and the paired
sum $a_{1,4} + a_{1,2} = 0 + 1 = 1$ is odd (not even). -/
theorem erratum_mainThm_line607_parity :
    Even (ducciCoeff 4 (2 ^ (2 - 1) - 1) (4 : ZMod 4)) ∧
      Odd (ducciCoeff 4 (2 ^ (2 - 1) - 1) ((3 * 2 ^ (2 - 2) + 2 - 1 : ℤ) : ZMod 4) +
        ducciCoeff 4 (2 ^ (2 - 1) - 1) ((3 * 2 ^ (2 - 2) - 3 * 2 ^ (2 - 1) + 1 : ℤ) : ZMod 4)) := by
  have hr : 2 ^ (2 - 1) - 1 = 1 := by decide
  have hi1 : ((3 * 2 ^ (2 - 2) + 2 - 1 : ℤ) : ZMod 4) = (4 : ZMod 4) := by decide
  have hi2 : ((3 * 2 ^ (2 - 2) - 3 * 2 ^ (2 - 1) + 1 : ℤ) : ZMod 4) = (2 : ZMod 4) := by decide
  have hc4 : ducciCoeff 4 1 (4 : ZMod 4) = 0 :=
    ducciCoeff_four_eq (r := 1) (s := 4) (by decide) (by decide) (by decide) (by decide)
  have hc2 : ducciCoeff 4 1 (2 : ZMod 4) = 1 :=
    ducciCoeff_four_eq (r := 1) (s := 2) (by decide) (by decide) (by decide) (by decide)
  rw [hr, hi1, hi2, hc4, hc2]
  exact ⟨by decide, by decide⟩

end Ducci
