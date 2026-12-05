module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Notes on $2D$
   $\mathbb F_p$-Selberg integrals", arXiv:2409.08442 (v1), https://arxiv.org/abs/2409.08442.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08442.CyclesOneTwoAndHigher

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relations Between $p$-Cycles, Direct $(x_1 - x_2)^p$ Proof, and Source Discrepancies

This module completes the formalization of Alexander Varchenko,
*Notes on $2D$ $\mathbb{F}_p$-Selberg integrals* (`arXiv:2409.08442v1`), proved under standard Lean
axioms:

1. **Section 3.9 (`thm_rels`) & Section 1 (`thm_intro`)**: complete characterization of all tuples
   $(a, b, c)$ with $0 < a, b, c < p$ admitting more than one pair $1 \le l_1 \le l_2$ with
   $\bar S(a, b, c; l_1, l_2) \neq 0$, including non-vanishing witnesses, $-\frac{1}{2}$ cycle
   ratios, closed-form factorial evaluations, and at-most-one-pair exhaustion outside the three
   regimes `(R1)`, `(R2)`, `(R3)`.
2. **Section 3.9, Example 3.14**: numerical evaluations for $p = 7$ at $(3, 4, 3; 1, 1)$,
   $(6, 6, 3; 2, 2)$, and $(6, 6, 6; 2, 2)$.
3. **Section 3.10**: direct characteristic-$p$
   proof of $-\frac{1}{2}\bar S(a, b, c; 2, 2) = \bar S(a, b, c; 1, 3) = \bar S(a, b, c; 3, 1)$
   under `(R3)` using $(x_1 - x_2)^p = x_1^p - x_2^p$ and skew-symmetry of
   $Q = (x_1 - x_2)^{2c - p}\prod_{i=1}^2 x_i^a (1 - x_i)^b$.
4. **Source discrepancy disproofs**: explicit Lean counterexamples on canonical `fpSelberg2D`
   witnessing the three sign discrepancies in `main.tex` (`\label{S12^}`, and
   Section 3.9, Example 3.14 $\bar S(6, 6, 3; 2, 2)$).

## Main declarations

* `Papers.arxiv_2409_08442.RelConditionOne`, `Papers.arxiv_2409_08442.RelConditionTwo`,
  `Papers.arxiv_2409_08442.RelConditionThree`: the three parameter regimes `(R1)`, `(R2)`, `(R3)`.
* `Papers.arxiv_2409_08442.thm_rels_i`, `Papers.arxiv_2409_08442.thm_rels_ii`,
  `Papers.arxiv_2409_08442.thm_rels_iii`,
  `Papers.arxiv_2409_08442.fpSelberg2D_at_most_one_pair_of_not_rels`,
  `Papers.arxiv_2409_08442.thm_rels`, `Papers.arxiv_2409_08442.thm_intro`: full cycle-relations
  classification theorems of Sections 1 and 3.9.
* `Papers.arxiv_2409_08442.ex_3_7_r1`, `Papers.arxiv_2409_08442.ex_3_7_r2`,
  `Papers.arxiv_2409_08442.ex_3_7_r3`: exact Section 3.9 Example 3.14 evaluations at $p = 7$
  (recording the corrected value $\bar S(6, 6, 3; 2, 2) = 5 \pmod 7$).
* `Papers.arxiv_2409_08442.skewSelbergPoly2D`,
  `Papers.arxiv_2409_08442.skewSelbergPoly2D_skew`,
  `Papers.arxiv_2409_08442.skewSelbergPoly2D_coeff_swap_neg`,
  `Papers.arxiv_2409_08442.sec48_coeff_three_one`,
  `Papers.arxiv_2409_08442.sec48_coeff_two_two`,
  `Papers.arxiv_2409_08442.sec48_coeff_one_three`,
  `Papers.arxiv_2409_08442.sec48_rel_22_13`: Section 3.10 direct proof of
  the $(2, 2)$–$(1, 3)$ cycle relation.
* `Papers.arxiv_2409_08442.erratum_S12_hat_counterexample`,
  `Papers.arxiv_2409_08442.erratum_S121_counterexample`,
  `Papers.arxiv_2409_08442.erratum_ex_3_7_counterexample`: counterexamples for all three
  source discrepancies.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{thm intro}`, `\label{irel 11-12}`–`\label{iexc3}`): `thm_intro`.
  - Section 3.9, Theorem 3.13 (`\label{thm rels}`, `\label{R1}`–`\label{exc3}`): `RelConditionOne`,
    `RelConditionTwo`, `RelConditionThree`, `thm_rels_i`, `thm_rels_ii`, `thm_rels_iii`,
    `fpSelberg2D_at_most_one_pair_of_not_rels`, `thm_rels`.
  - Section 3.9, Example 3.14 (`\begin{ex}`): `ex_3_7_r1`, `ex_3_7_r2`, `ex_3_7_r3`.
  - Section 3.10: `skewSelbergPoly2D`,
    `sec48_coeff_three_one`, `sec48_coeff_two_two`, `sec48_coeff_one_three`, `sec48_rel_22_13`.

## Formalization Notes

* `main.tex`, Section 3.5, Lemma 3.7(iii): `erratum_S12_hat_counterexample` proves
  the printed minus sign fails at `(p, a, b, c) = (3, 2, 1, 1)`.
* `main.tex`, Section 3.5, Theorem 3.9(ii): `erratum_S121_counterexample` proves
  the printed minus sign fails at `(p, a, b, c) = (5, 4, 2, 2)`.
* `main.tex`, Section 3.9, Example 3.14 (`\begin{ex}`): `erratum_ex_3_7_counterexample` proves
  $\bar S(6, 6, 3; 2, 2) = 5 \neq 2 \pmod 7$.
-/

@[expose] public section

namespace Papers.arxiv_2409_08442

open scoped Nat
open PaperLib

section CycleRelations

/-- First cycle-relation parameter regime `(R1)`:
$2c < p$, $a + c \le p - 1$, $b + c \ge p$, and $a + b + 2c \ge 2p - 1$. -/
def RelConditionOne (p a b c : ℕ) : Prop :=
  2 * c < p ∧ a + c ≤ p - 1 ∧ p ≤ b + c ∧ 2 * p - 1 ≤ a + b + 2 * c

/-- Second cycle-relation parameter regime `(R2)`:
$2c < p$ and $a + b + c \ge 2p - 1$. -/
def RelConditionTwo (p a b c : ℕ) : Prop :=
  2 * c < p ∧ 2 * p - 1 ≤ a + b + c

/-- Third cycle-relation parameter regime `(R3)`:
$2c > p$ and $a + b + 2c \ge 3p - 1$. -/
def RelConditionThree (p a b c : ℕ) : Prop :=
  p < 2 * c ∧ 3 * p - 1 ≤ a + b + 2 * c

@[simp]
theorem relConditionOne_iff (p a b c : ℕ) :
    RelConditionOne p a b c ↔
      2 * c < p ∧ a + c ≤ p - 1 ∧ p ≤ b + c ∧ 2 * p - 1 ≤ a + b + 2 * c :=
  Iff.rfl

@[simp]
theorem relConditionTwo_iff (p a b c : ℕ) :
    RelConditionTwo p a b c ↔ 2 * c < p ∧ 2 * p - 1 ≤ a + b + c :=
  Iff.rfl

@[simp]
theorem relConditionThree_iff (p a b c : ℕ) :
    RelConditionThree p a b c ↔ p < 2 * c ∧ 3 * p - 1 ≤ a + b + 2 * c :=
  Iff.rfl

private theorem zmod_factorial_two_mul_eq_mul_sub_one {p c : ℕ} [Fact p.Prime] (hcp : 2 * c < p)
    (hc0 : 0 < c) :
    (((2 * c)! / c ! : ℕ) : ZMod p) =
      2 * ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) := by
  have hdvd1 : c ! ∣ (2 * c)! := Nat.factorial_dvd_factorial (by omega)
  have h1 : c ! * ((2 * c)! / c !) = (2 * c)! := Nat.mul_div_cancel' hdvd1
  have h2 : (2 * c)! = (2 * c) * (2 * c - 1)! :=
    (Nat.mul_factorial_pred (Nat.ne_of_gt (by omega : 0 < 2 * c))).symm
  have h3 : c ! = c * (c - 1)! := (Nat.mul_factorial_pred (Nat.ne_of_gt hc0)).symm
  have hnat : c * ((2 * c)! / c !) * (c - 1)! = (2 * c) * (2 * c - 1)! := by
    calc
      c * ((2 * c)! / c !) * (c - 1)! = (c * (c - 1)!) * ((2 * c)! / c !) := by ring
      _ = c ! * ((2 * c)! / c !) := by rw [← h3]
      _ = (2 * c)! := h1
      _ = (2 * c) * (2 * c - 1)! := h2
  have hc_ne : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ absurd (Nat.le_of_dvd hc0 hd) (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hcast : (c : ZMod p) * (((2 * c)! / c ! : ℕ) : ZMod p) * (((c - 1)! : ℕ) : ZMod p) =
      (2 : ZMod p) * (c : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) := by
    have hz := congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
    push_cast at hz
    simpa [mul_assoc] using hz
  have hcancel : (((2 * c)! / c ! : ℕ) : ZMod p) * (((c - 1)! : ℕ) : ZMod p) =
      (2 : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) := by
    apply mul_left_cancel₀ hc_ne
    linear_combination hcast
  have hdiv : (((2 * c)! / c ! : ℕ) : ZMod p) =
      (2 : ZMod p) * (((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p) :=
    (eq_div_iff hc1_ne).mpr hcancel
  rw [hdiv]
  ring

private theorem zmod_factorial_two_mul_sub_prime_eq {p c : ℕ} [hp : Fact p.Prime]
    (hcp : c < p) (h2cp : p < 2 * c) :
    (((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p) =
      2 * ((((2 * c - 1 - p)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) := by
  have hc0 : 0 < c := by omega
  have hc_ne : (c : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hc0 hcp
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have h2c : (2 * c - p : ℕ) = (2 * c - 1 - p) + 1 := by omega
  have h2c_fac : (2 * c - p)! = (2 * c - p) * (2 * c - 1 - p)! := by
    rw [h2c, Nat.factorial_succ]
  have hc_fac : c ! = c * (c - 1)! := (Nat.mul_factorial_pred (Nat.ne_of_gt hc0)).symm
  have h2c_cast : ((2 * c - p : ℕ) : ZMod p) = 2 * (c : ZMod p) := by
    have hsum : 2 * c = p + (2 * c - p) := by omega
    have hz := congrArg (fun n : ℕ ↦ (n : ZMod p)) hsum
    push_cast at hz
    rw [ZMod.natCast_self, zero_add] at hz
    exact hz.symm
  have hf2 : (((2 * c - p)! : ℕ) : ZMod p) =
      (2 * (c : ZMod p)) * (((2 * c - 1 - p)! : ℕ) : ZMod p) := by
    have hz := congrArg (fun n : ℕ ↦ (n : ZMod p)) h2c_fac
    push_cast at hz
    rwa [h2c_cast] at hz
  have hfc : ((c ! : ℕ) : ZMod p) = (c : ZMod p) * (((c - 1)! : ℕ) : ZMod p) := by
    have hz := congrArg (fun n : ℕ ↦ (n : ZMod p)) hc_fac
    push_cast at hz
    exact hz
  rw [hf2, hfc]
  field_simp

private lemma two_ne_zero_zmod (p : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  rw [Ne, ← Nat.cast_two, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hp_odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hdvd)

private theorem factorial_two_mul_div_sub_one_ne_zero {p c : ℕ} [hp : Fact p.Prime]
    (hcp : 2 * c < p) (hc0 : 0 < c) :
    (((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p) ≠ 0 :=
  div_ne_zero (ZMod.factorial_cast_ne_zero_of_lt (by omega))
    (ZMod.factorial_cast_ne_zero_of_lt (by omega))

/-- Under regime `(R1)` ($2c < p$, $a + c \le p - 1$, $b + c \ge p$, $a + b + 2c \ge 2p - 1$) with
$0 < a < p$, $b < p$, and $0 < c < p$, the integrals $\bar S(a, b, c; 1, 1)$,
$\bar S(a, b, c; 1, 2)$, and $\bar S(a, b, c; 2, 1)$ are all non-zero, satisfy
$-\frac{1}{2}\bar S(a, b, c; 1, 1) = \bar S(a, b, c; 1, 2) = \bar S(a, b, c; 2, 1)$,
and admit the closed factorial formula for $\bar S(a, b, c; 1, 1)$. -/
theorem thm_rels_i (p a b c : ℕ) [hp : Fact p.Prime]
    (ha0 : 0 < a) (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (hR1 : RelConditionOne p a b c) :
    fpSelberg2D p a b c 1 1 ≠ 0 ∧
    fpSelberg2D p a b c 1 2 ≠ 0 ∧
    fpSelberg2D p a b c 2 1 ≠ 0 ∧
    -(1 / 2 : ZMod p) * fpSelberg2D p a b c 1 1 = fpSelberg2D p a b c 1 2 ∧
    fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 ∧
    fpSelberg2D p a b c 1 1 =
      (((2 * c)! / c ! : ℕ) : ZMod p) *
        ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  rcases hR1 with ⟨h2c, hac, hbc, hdeg⟩
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hlo : p - 1 ≤ a + b + c := by omega
  have h11_eq :
      fpSelberg2D p a b c 1 1 =
        (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
               (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
    rw [fpSelberg2D_one_one]
    exact thm_2d1_ii p a b c hap hbp hcp hac hlo hbc hdeg
  have h11_ne : fpSelberg2D p a b c 1 1 ≠ 0 := by
    rw [fpSelberg2D_one_one]
    exact (thm_2d1_ii_ne_zero_iff p a b c hap hbp hcp hac hlo hbc hdeg).mpr h2c
  have h12_eq :
      fpSelberg2D p a b c 1 2 =
        -((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
    rcases eq_or_lt_of_le hdeg with hδ0 | hδpos
    · exact lem_12_iii_left p a b c ha0 hap hbp hc0 (by omega) (by omega) hbc
    · exact thm_2d12_i p a b c hap hbp hc0 (by omega) h2c hac hbc
  have hrel : -(1 / 2 : ZMod p) * fpSelberg2D p a b c 1 1 = fpSelberg2D p a b c 1 2 := by
    rw [h11_eq, h12_eq, zmod_factorial_two_mul_eq_mul_sub_one h2c hc0]
    field_simp
  have h12_ne : fpSelberg2D p a b c 1 2 ≠ 0 := by
    rw [← hrel]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero one_ne_zero h2_ne)) h11_ne
  have hswap : fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 := fpSelberg2D_swap p a b c 1 2
  have h21_ne : fpSelberg2D p a b c 2 1 ≠ 0 := hswap ▸ h12_ne
  exact ⟨h11_ne, h12_ne, h21_ne, hrel, hswap, h11_eq⟩

/-- Under regime `(R2)` ($2c < p$ and $a + b + c \ge 2p - 1$) with $a, b < p$ and $0 < c < p$,
the integrals $\bar S(a, b, c; 2, 2)$, $\bar S(a, b, c; 1, 2)$, and $\bar S(a, b, c; 2, 1)$ are
all non-zero, satisfy
$-\frac{1}{2}\bar S(a, b, c; 2, 2) = \bar S(a, b, c; 1, 2) = \bar S(a, b, c; 2, 1)$,
and admit the closed factorial formula for $\bar S(a, b, c; 2, 2)$. -/
theorem thm_rels_ii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (hR2 : RelConditionTwo p a b c) :
    fpSelberg2D p a b c 2 2 ≠ 0 ∧
    fpSelberg2D p a b c 1 2 ≠ 0 ∧
    fpSelberg2D p a b c 2 1 ≠ 0 ∧
    -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 2 ∧
    fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 ∧
    fpSelberg2D p a b c 2 2 =
      -(((2 * c)! / c ! : ℕ) : ZMod p) *
        ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  rcases hR2 with ⟨h2c, hlo⟩
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hhi : a + b + 2 * c ≤ 3 * p - 2 := by omega
  have h22_eq :
      fpSelberg2D p a b c 2 2 =
        -(((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
    rw [fpSelberg2D_eq_fpSelbergIntegral]
    exact thm_2d2_i p a b c hap hbp hcp hlo hhi
  have h22_ne : fpSelberg2D p a b c 2 2 ≠ 0 := by
    rw [fpSelberg2D_eq_fpSelbergIntegral]
    exact (thm_2d2_i_ne_zero_iff p a b c hap hbp hcp hlo hhi).mpr h2c
  have h12_eq := (thm_2d12_iv p a b c hap hbp hc0 hcp h2c hlo).2.2
  have hrel : -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 2 := by
    rw [h22_eq, h12_eq, zmod_factorial_two_mul_eq_mul_sub_one h2c hc0]
    field_simp
  have h12_ne : fpSelberg2D p a b c 1 2 ≠ 0 := by
    rw [← hrel]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero one_ne_zero h2_ne)) h22_ne
  have hswap : fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 := fpSelberg2D_swap p a b c 1 2
  have h21_ne : fpSelberg2D p a b c 2 1 ≠ 0 := hswap ▸ h12_ne
  exact ⟨h22_ne, h12_ne, h21_ne, hrel, hswap, h22_eq⟩

/-- Under regime `(R3)` ($2c > p$ and $a + b + 2c \ge 3p - 1$) with $a, b < p$ and $0 < c < p$,
the integrals $\bar S(a, b, c; 2, 2)$, $\bar S(a, b, c; 1, 3)$, and $\bar S(a, b, c; 3, 1)$ are
all non-zero, satisfy
$-\frac{1}{2}\bar S(a, b, c; 2, 2) = \bar S(a, b, c; 1, 3) = \bar S(a, b, c; 3, 1)$,
and admit the closed factorial formula for $\bar S(a, b, c; 2, 2)$. -/
theorem thm_rels_iii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (hR3 : RelConditionThree p a b c) :
    fpSelberg2D p a b c 2 2 ≠ 0 ∧
    fpSelberg2D p a b c 1 3 ≠ 0 ∧
    fpSelberg2D p a b c 3 1 ≠ 0 ∧
    -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 3 ∧
    fpSelberg2D p a b c 1 3 = fpSelberg2D p a b c 3 1 ∧
    fpSelberg2D p a b c 2 2 =
      -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
        ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p))) := by
  rcases hR3 with ⟨h2c, hdeg⟩
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hlo : 2 * p - 1 ≤ a + b + c := by omega
  have h22_eq :
      fpSelberg2D p a b c 2 2 =
        -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p))) := by
    rw [fpSelberg2D_eq_fpSelbergIntegral]
    exact (thm_2d2_ii p a b c hap hbp hcp hlo hdeg).2
  have h22_ne : fpSelberg2D p a b c 2 2 ≠ 0 := by
    rw [fpSelberg2D_eq_fpSelbergIntegral]
    exact thm_2d2_ii_ne_zero p a b c hap hbp hcp hlo hdeg
  have h13_eq := thm_2d13_ii p a b c hap hbp hc0 hcp hdeg
  have hrel : -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 3 := by
    rw [h22_eq, h13_eq, zmod_factorial_two_mul_sub_prime_eq hcp h2c]
    have hcf_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
    have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
      ZMod.factorial_cast_ne_zero_of_lt (by omega)
    have hd2_ne : (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p) ≠ 0 :=
      ZMod.factorial_cast_ne_zero_of_lt (by omega)
    field_simp
  have h13_ne : fpSelberg2D p a b c 1 3 ≠ 0 := by
    rw [← hrel]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero one_ne_zero h2_ne)) h22_ne
  have hswap : fpSelberg2D p a b c 1 3 = fpSelberg2D p a b c 3 1 := fpSelberg2D_swap p a b c 1 3
  have h31_ne : fpSelberg2D p a b c 3 1 ≠ 0 := hswap ▸ h13_ne
  exact ⟨h22_ne, h13_ne, h31_ne, hrel, hswap, h22_eq⟩

private lemma one_one_zero_of_not_r1 {p a b c : ℕ} [hp : Fact p.Prime]
    (h2c : 2 * c < p) (h12 : fpSelberg2D p a b c 1 2 ≠ 0) (hnR1 : ¬RelConditionOne p a b c) :
    fpSelberg2D p a b c 1 1 = 0 := by
  by_cases hac : a + c ≤ p - 1
  · by_cases hlo : p - 1 ≤ a + b + c
    · by_cases hbc : b + c ≤ p - 1
      · exfalso
        have h12_0 : fpSelberg2D p a b c 1 2 = 0 :=
          (cor_lem_12 p a b c (by omega) hbc).2
        exact h12 h12_0
      · have hbc_ge : p ≤ b + c := by omega
        have hdeg : a + b + 2 * c ≤ 2 * p - 2 := by
          by_contra h
          exact hnR1 ⟨h2c, hac, hbc_ge, by omega⟩
        rw [fpSelberg2D_one_one]
        exact thm_2d1_iii p a b c hac hlo hbc_ge hdeg
    · rw [fpSelberg2D_one_one, ← fpSelbergIntegral_two_one_one_eq,
        fpSelbergIntegral_two_eq_intCast,
        selbergInt2D_one_one_eq_zero_of_add_le p a b c hp.out.two_le (by omega), Int.cast_zero]
  · rw [fpSelberg2D_one_one, ← fpSelbergIntegral_two_one_one_eq]
    exact fpSelberg2D_one_one_eq_zero_of_disj p a b c (Or.inl (by omega))

/-- If $(a, b, c)$ with $0 < a, b, c < p$ satisfies none of `(R1)`, `(R2)`, `(R3)`, then there
exists at most one pair $(l_1, l_2)$ with $1 \le l_1 \le l_2$ such that
$\bar S(a, b, c; l_1, l_2) \neq 0$. -/
theorem fpSelberg2D_at_most_one_pair_of_not_rels (p a b c : ℕ) [hp : Fact p.Prime]
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (h1 : ¬RelConditionOne p a b c)
    (h2 : ¬RelConditionTwo p a b c)
    (h3 : ¬RelConditionThree p a b c) :
    ∀ l₁ l₂ m₁ m₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → 1 ≤ m₁ → m₁ ≤ m₂ →
      fpSelberg2D p a b c l₁ l₂ ≠ 0 → fpSelberg2D p a b c m₁ m₂ ≠ 0 →
      l₁ = m₁ ∧ l₂ = m₂ := by
  have hvanish_outside :
      ∀ u₁ u₂ : ℕ, 1 ≤ u₁ → u₁ ≤ u₂ → fpSelberg2D p a b c u₁ u₂ ≠ 0 →
        (u₁, u₂) = (1, 1) ∨ (u₁, u₂) = (2, 2) ∨ (u₁, u₂) = (1, 2) ∨ (u₁, u₂) = (1, 3) := by
    intro u₁ u₂ hu₁ hu₂ hne
    by_contra hnot
    push Not at hnot
    exact hne (thm_2dl1l2 p a b c u₁ u₂ hap hbp hcp hu₁ hu₂ hnot)
  have h13_zero_odd : p ≠ 2 → fpSelberg2D p a b c 1 3 = 0 := by
    intro hp_odd
    rcases lt_trichotomy (2 * c) p with h2cp | h2cp | h2cp
    · rw [fpSelberg2D_def, selbergInt2D_one_three_eq_zero_of_two_mul_lt p a b c hap hbp h2cp,
        Int.cast_zero]
    · exfalso
      rcases hp.out.eq_two_or_odd with rfl | hmod
      · exact hp_odd rfl
      · have heven : (2 * c) % 2 = 0 := Nat.mul_mod_right 2 c
        omega
    · have hlt : a + b + 2 * c < 3 * p - 1 := by
        by_contra hge
        exact h3 ⟨h2cp, by omega⟩
      rw [fpSelberg2D_def, thm_2d13_i p a b c hlt, Int.cast_zero]
  have h22_zero_of_2c_gt : p < 2 * c → fpSelberg2D p a b c 2 2 = 0 := by
    intro h2cp
    by_cases hlo : 2 * p - 1 ≤ a + b + c
    · have hhi : a + b + 2 * c ≤ 3 * p - 2 := by
        by_contra hge
        exact h3 ⟨h2cp, by omega⟩
      have hnz := thm_2d2_i_ne_zero_iff p a b c hap hbp hcp hlo hhi
      by_contra h22_ne
      rw [fpSelberg2D_eq_fpSelbergIntegral] at h22_ne
      exact absurd (hnz.mp h22_ne) (by omega)
    · rw [fpSelberg2D_eq_fpSelbergIntegral]
      exact fpSelberg2D_two_two_eq_zero_of_add_le p a b c hp.out.pos (by omega)
  have h12_zero_of_2c_gt : p < 2 * c → fpSelberg2D p a b c 1 2 = 0 := by
    intro h2cp
    rcases lt_or_ge (a + b + 2 * c + 1) (2 * p) with hδneg | hδnonneg
    · exact fpSelberg2D_one_two_eq_zero_of_delta_neg p a b c hδneg
    · rcases eq_or_lt_of_le hδnonneg with hδ0 | hδpos
      · have hab_lt : a + b < p - 1 := by omega
        rw [fpSelberg2D_def, lem_12_ii p a b c (by omega) hab_lt,
          Int.cast_zero]
      · by_cases hac : p ≤ a + c
        · exact thm_2d12_v p a b c hap hcp h2cp hac
        · have hbc : p ≤ b + c := by omega
          exact thm_2d12_vi p a b c hap hbp hcp h2cp hbc
  have h11_zero_of_2c_gt : p < 2 * c → fpSelberg2D p a b c 1 1 = 0 := by
    intro h2cp
    by_cases hac : a + c ≤ p - 1
    · by_cases hlo : p - 1 ≤ a + b + c
      · by_cases hbc : b + c ≤ p - 1
        · have hiff := thm_2d1_i_ne_zero_iff p a b c hap hbp hcp hac hlo hbc
          by_contra h11_ne
          rw [fpSelberg2D_one_one] at h11_ne
          exact absurd (hiff.mp h11_ne) (by omega)
        · have hbc_ge : p ≤ b + c := by omega
          by_cases h2c_le : a + b + 2 * c ≤ 2 * p - 2
          · rw [fpSelberg2D_one_one]
            exact thm_2d1_iii p a b c hac hlo hbc_ge h2c_le
          · have hiff :=
              thm_2d1_ii_ne_zero_iff p a b c hap hbp hcp hac hlo hbc_ge (by omega)
            by_contra h11_ne
            rw [fpSelberg2D_one_one] at h11_ne
            exact absurd (hiff.mp h11_ne) (by omega)
      · rw [fpSelberg2D_one_one, ← fpSelbergIntegral_two_one_one_eq,
          fpSelbergIntegral_two_eq_intCast,
          selbergInt2D_one_one_eq_zero_of_add_le p a b c hp.out.two_le (by omega), Int.cast_zero]
    · rw [fpSelberg2D_one_one, ← fpSelbergIntegral_two_one_one_eq]
      exact fpSelberg2D_one_one_eq_zero_of_disj p a b c (Or.inl (by omega))
  have h22_zero_of_2c_lt : 2 * c < p → fpSelberg2D p a b c 2 2 = 0 := by
    intro h2cp
    have habc : a + b + c ≤ 2 * p - 2 := by
      by_contra hge
      exact h2 ⟨h2cp, by omega⟩
    rw [fpSelberg2D_eq_fpSelbergIntegral]
    exact fpSelberg2D_two_two_eq_zero_of_add_le p a b c hp.out.pos habc
  have hpair : ∀ u₁ u₂ v₁ v₂ : ℕ,
      1 ≤ u₁ → u₁ ≤ u₂ → 1 ≤ v₁ → v₁ ≤ v₂ →
      fpSelberg2D p a b c u₁ u₂ ≠ 0 → fpSelberg2D p a b c v₁ v₂ ≠ 0 →
      (u₁, u₂) = (v₁, v₂) := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu_ne hv_ne
    have hcu := hvanish_outside u₁ u₂ hu₁ hu₂ hu_ne
    have hcv := hvanish_outside v₁ v₂ hv₁ hv₂ hv_ne
    have hne_pair : ∀ {x₁ x₂ a₁ a₂ : ℕ}, (x₁, x₂) = (a₁, a₂) →
        fpSelberg2D p a b c x₁ x₂ ≠ 0 → fpSelberg2D p a b c a₁ a₂ = 0 → False := by
      rintro x₁ x₂ a₁ a₂ hpair_eq hx_ne ha0_eq
      rcases Prod.mk.inj hpair_eq with ⟨rfl, rfl⟩
      exact hx_ne ha0_eq
    by_cases hp2 : p = 2
    · subst hp2
      have ha1 : a = 1 := by omega
      have hb1 : b = 1 := by omega
      have hc1 : c = 1 := by omega
      subst ha1 hb1 hc1
      have h11_2 : fpSelberg2D 2 1 1 1 1 1 = 0 := by
        rw [fpSelberg2D_one_one, ← fpSelbergIntegral_two_one_one_eq]
        exact fpSelberg2D_one_one_eq_zero_of_disj 2 1 1 1 (Or.inl (by decide))
      have h22_2 : fpSelberg2D 2 1 1 1 2 2 = 0 := by
        rw [fpSelberg2D_eq_fpSelbergIntegral]
        by_contra hne
        have hlt := (thm_2d2_i_ne_zero_iff 2 1 1 1 (by decide) (by decide) (by decide)
          (by decide) (by decide)).mp hne
        omega
      have h13_2 : fpSelberg2D 2 1 1 1 1 3 = 0 := by
        rw [fpSelberg2D_def, selbergInt2D_def, selbergMasterPoly2D_def]
        have h0 : MvPolynomial.fpIntegral 2 ![1, 3]
            (MvPolynomial.selbergMasterPoly (R := ℤ) 2 1 1 1) = 0 := by
          refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt 2 ![1, 3] (i := 1) ?_
          refine lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le (R := ℤ) 2 1 1 1 1) ?_
          simp
        rw [h0, Int.cast_zero]
      have hu12 : (u₁, u₂) = (1, 2) := by
        rcases hcu with h | h | h | h
        · exact False.elim (hne_pair h hu_ne h11_2)
        · exact False.elim (hne_pair h hu_ne h22_2)
        · exact h
        · exact False.elim (hne_pair h hu_ne h13_2)
      have hv12 : (v₁, v₂) = (1, 2) := by
        rcases hcv with h | h | h | h
        · exact False.elim (hne_pair h hv_ne h11_2)
        · exact False.elim (hne_pair h hv_ne h22_2)
        · exact h
        · exact False.elim (hne_pair h hv_ne h13_2)
      exact hu12.trans hv12.symm
    · have h13_zero : fpSelberg2D p a b c 1 3 = 0 := h13_zero_odd hp2
      rcases lt_trichotomy (2 * c) p with h2cp | h2cp | h2cp
      · have hu' : (u₁, u₂) = (1, 1) ∨ (u₁, u₂) = (1, 2) := by
          rcases hcu with h | h | h | h
          · exact Or.inl h
          · exact False.elim (hne_pair h hu_ne (h22_zero_of_2c_lt h2cp))
          · exact Or.inr h
          · exact False.elim (hne_pair h hu_ne h13_zero)
        have hv' : (v₁, v₂) = (1, 1) ∨ (v₁, v₂) = (1, 2) := by
          rcases hcv with h | h | h | h
          · exact Or.inl h
          · exact False.elim (hne_pair h hv_ne (h22_zero_of_2c_lt h2cp))
          · exact Or.inr h
          · exact False.elim (hne_pair h hv_ne h13_zero)
        rcases hu' with hu | hu <;> rcases hv' with hv | hv
        · exact hu.trans hv.symm
        · exfalso
          rcases Prod.mk.inj hu with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
          exact hu_ne (one_one_zero_of_not_r1 h2cp hv_ne h1)
        · exfalso
          rcases Prod.mk.inj hu with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
          exact hv_ne (one_one_zero_of_not_r1 h2cp hu_ne h1)
        · exact hu.trans hv.symm
      · exfalso
        rcases hp.out.eq_two_or_odd with rfl | hmod
        · exact hp2 rfl
        · have heven : (2 * c) % 2 = 0 := Nat.mul_mod_right 2 c
          omega
      · have hu' : (u₁, u₂) = (2, 2) := by
          rcases hcu with h | h | h | h
          · exact False.elim (hne_pair h hu_ne (h11_zero_of_2c_gt h2cp))
          · exact h
          · exact False.elim (hne_pair h hu_ne (h12_zero_of_2c_gt h2cp))
          · exact False.elim (hne_pair h hu_ne h13_zero)
        have hv' : (v₁, v₂) = (2, 2) := by
          rcases hcv with h | h | h | h
          · exact False.elim (hne_pair h hv_ne (h11_zero_of_2c_gt h2cp))
          · exact h
          · exact False.elim (hne_pair h hv_ne (h12_zero_of_2c_gt h2cp))
          · exact False.elim (hne_pair h hv_ne h13_zero)
        exact hu'.trans hv'.symm
  intro l₁ l₂ m₁ m₂ hl₁ hl₂ hm₁ hm₂ hL hM
  have heq := hpair l₁ l₂ m₁ m₂ hl₁ hl₂ hm₁ hm₂ hL hM
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Complete classification of cycle relations for $\bar S(a, b, c; l_1, l_2)$ under
$0 < a, b, c < p$: combines the explicit evaluations and $-\frac{1}{2}$ cycle relations in regimes
`(R1)`, `(R2)`, `(R3)` with at-most-one-pair uniqueness outside `(R1)`–`(R3)`. -/
theorem thm_rels (p a b c : ℕ) [hp : Fact p.Prime]
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p) :
    (RelConditionOne p a b c →
      fpSelberg2D p a b c 1 1 ≠ 0 ∧
      fpSelberg2D p a b c 1 2 ≠ 0 ∧
      fpSelberg2D p a b c 2 1 ≠ 0 ∧
      -(1 / 2 : ZMod p) * fpSelberg2D p a b c 1 1 = fpSelberg2D p a b c 1 2 ∧
      fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 ∧
      fpSelberg2D p a b c 1 1 =
        (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (RelConditionTwo p a b c →
      fpSelberg2D p a b c 2 2 ≠ 0 ∧
      fpSelberg2D p a b c 1 2 ≠ 0 ∧
      fpSelberg2D p a b c 2 1 ≠ 0 ∧
      -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 2 ∧
      fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 ∧
      fpSelberg2D p a b c 2 2 =
        -(((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (RelConditionThree p a b c →
      fpSelberg2D p a b c 2 2 ≠ 0 ∧
      fpSelberg2D p a b c 1 3 ≠ 0 ∧
      fpSelberg2D p a b c 3 1 ≠ 0 ∧
      -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 3 ∧
      fpSelberg2D p a b c 1 3 = fpSelberg2D p a b c 3 1 ∧
      fpSelberg2D p a b c 2 2 =
        -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)))) ∧
    (¬RelConditionOne p a b c → ¬RelConditionTwo p a b c → ¬RelConditionThree p a b c →
      ∀ l₁ l₂ m₁ m₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → 1 ≤ m₁ → m₁ ≤ m₂ →
        fpSelberg2D p a b c l₁ l₂ ≠ 0 → fpSelberg2D p a b c m₁ m₂ ≠ 0 →
        l₁ = m₁ ∧ l₂ = m₂) :=
  ⟨fun hR1 ↦ thm_rels_i p a b c ha0 hap hbp hc0 hcp hR1,
   fun hR2 ↦ thm_rels_ii p a b c hap hbp hc0 hcp hR2,
   fun hR3 ↦ thm_rels_iii p a b c hap hbp hc0 hcp hR3,
   fun hn1 hn2 hn3 ↦
     fpSelberg2D_at_most_one_pair_of_not_rels p a b c ha0 hap hb0 hbp hc0 hcp hn1 hn2 hn3⟩

/-- Complete classification of multi-cycle non-vanishing for $\bar S(a, b, c; l_1, l_2)$ under
$0 < a, b, c < p$: states both that existence of two distinct ordered pairs $1 \le l_1 \le l_2$
with $\bar S(a, b, c; l_1, l_2) \neq 0$ implies `(R1)`, `(R2)`, or `(R3)`, and the explicit
evaluations and $-\frac{1}{2}$ cycle relations in each regime. -/
theorem thm_intro (p a b c : ℕ) [hp : Fact p.Prime]
    (ha0 : 0 < a) (hap : a < p) (hb0 : 0 < b) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p) :
    ((∃ l₁ l₂ m₁ m₂ : ℕ, 1 ≤ l₁ ∧ l₁ ≤ l₂ ∧ 1 ≤ m₁ ∧ m₁ ≤ m₂ ∧
        (l₁, l₂) ≠ (m₁, m₂) ∧
        fpSelberg2D p a b c l₁ l₂ ≠ 0 ∧ fpSelberg2D p a b c m₁ m₂ ≠ 0) →
      RelConditionOne p a b c ∨ RelConditionTwo p a b c ∨ RelConditionThree p a b c) ∧
    (RelConditionOne p a b c →
      fpSelberg2D p a b c 1 1 ≠ 0 ∧
      fpSelberg2D p a b c 1 2 ≠ 0 ∧
      fpSelberg2D p a b c 2 1 ≠ 0 ∧
      -(1 / 2 : ZMod p) * fpSelberg2D p a b c 1 1 = fpSelberg2D p a b c 1 2 ∧
      fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 ∧
      fpSelberg2D p a b c 1 1 =
        (((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (RelConditionTwo p a b c →
      fpSelberg2D p a b c 2 2 ≠ 0 ∧
      fpSelberg2D p a b c 1 2 ≠ 0 ∧
      fpSelberg2D p a b c 2 1 ≠ 0 ∧
      -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 2 ∧
      fpSelberg2D p a b c 1 2 = fpSelberg2D p a b c 2 1 ∧
      fpSelberg2D p a b c 2 2 =
        -(((2 * c)! / c ! : ℕ) : ZMod p) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (RelConditionThree p a b c →
      fpSelberg2D p a b c 2 2 ≠ 0 ∧
      fpSelberg2D p a b c 1 3 ≠ 0 ∧
      fpSelberg2D p a b c 3 1 ≠ 0 ∧
      -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 3 ∧
      fpSelberg2D p a b c 1 3 = fpSelberg2D p a b c 3 1 ∧
      fpSelberg2D p a b c 2 2 =
        -((((2 * c - p)! : ℕ) : ZMod p) / ((c ! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)))) ∧
    (¬RelConditionOne p a b c → ¬RelConditionTwo p a b c → ¬RelConditionThree p a b c →
      ∀ l₁ l₂ m₁ m₂ : ℕ, 1 ≤ l₁ → l₁ ≤ l₂ → 1 ≤ m₁ → m₁ ≤ m₂ →
        fpSelberg2D p a b c l₁ l₂ ≠ 0 → fpSelberg2D p a b c m₁ m₂ ≠ 0 →
        l₁ = m₁ ∧ l₂ = m₂) := by
  have hrels := thm_rels p a b c ha0 hap hb0 hbp hc0 hcp
  refine ⟨?_, hrels⟩
  rintro ⟨l₁, l₂, m₁, m₂, hl₁, hl₂, hm₁, hm₂, hneq, hL, hM⟩
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hn1, hn2, hn3⟩
  have ⟨e1, e2⟩ := hrels.2.2.2 hn1 hn2 hn3 l₁ l₂ m₁ m₂ hl₁ hl₂ hm₁ hm₂ hL hM
  exact hneq (Prod.ext e1 e2)

end CycleRelations

section SectionThreeSevenExamples

/-- Concrete evaluation at $p = 7$: $\bar S(3, 4, 3; 1, 1) = 1$ (under `(R1)`). -/
theorem ex_3_7_r1 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelberg2D 7 3 4 3 1 1 = 1 := by
  intro _
  rw [(thm_rels_i 7 3 4 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) ⟨by decide, by decide, by decide, by decide⟩).2.2.2.2.2]
  norm_num [Nat.factorial]
  rw [show (103680 : ZMod 7) / 24 = 1 by rw [div_eq_iff (by decide : (24 : ZMod 7) ≠ 0)]; decide]
  decide

/-- Concrete evaluation at $p = 7$ (corrected value): $\bar S(6, 6, 3; 2, 2) = 5$ (under `(R2)`;
the source preprint omits the minus sign and prints `2`). -/
theorem ex_3_7_r2 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelberg2D 7 6 6 3 2 2 = 5 := by
  intro _
  rw [(thm_rels_ii 7 6 6 3 (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩).2.2.2.2.2]
  norm_num [Nat.factorial]
  rw [show (2073600 : ZMod 7) / 240 = 2 by
    rw [div_eq_iff (by decide : (240 : ZMod 7) ≠ 0)]; decide]
  decide

/-- Concrete evaluation at $p = 7$: $\bar S(6, 6, 6; 2, 2) = 5$ (under `(R3)`). -/
theorem ex_3_7_r3 :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelberg2D 7 6 6 6 2 2 = 5 := by
  intro _
  rw [(thm_rels_iii 7 6 6 6 (by decide) (by decide) (by decide) (by decide)
    ⟨by decide, by decide⟩).2.2.2.2.2]
  norm_num [Nat.factorial]
  rw [show (120 : ZMod 7) / 720 = 6 by rw [div_eq_iff (by decide : (720 : ZMod 7) ≠ 0)]; decide]
  rw [show (7464960000 : ZMod 7) / 2880 = 5 by
    rw [div_eq_iff (by decide : (2880 : ZMod 7) ≠ 0)]; decide]
  decide

end SectionThreeSevenExamples

section SectionFourEight

/-- The auxiliary skew-symmetric polynomial
$Q(x_1, x_2) = (x_1 - x_2)^{2c - p} \prod_{i=1}^2 x_i^a (1 - x_i)^b$ over $\mathbb{F}_p$. -/
noncomputable def skewSelbergPoly2D (p a b c : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * c - p) *
    (MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0) ^ b *
      (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b))

@[simp]
theorem skewSelbergPoly2D_def (p a b c : ℕ) :
    skewSelbergPoly2D p a b c =
      (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * c - p) *
        (MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0) ^ b *
          (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b)) :=
  rfl

/-- Master-polynomial factorization `(x₁^p - x₂^p) * Q` under `(R3)` (`2 * c > p`). -/
theorem selbergMasterPoly2D_eq_sub_prime_mul_skew (p a b c : ℕ) [hp : Fact p.Prime]
    (h2c : p < 2 * c) :
    (selbergMasterPoly2D a b c).map (Int.castRingHom (ZMod p)) =
      (MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p) * skewSelbergPoly2D p a b c := by
  have hsub : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ p =
      MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p := by
    let instCharP : CharP (MvPolynomial (Fin 2) (ZMod p)) p := by
      refine ⟨fun n ↦ ?_⟩
      constructor
      · intro hn
        have hc := congrArg (fun P : MvPolynomial (Fin 2) (ZMod p) ↦ P.coeff 0) hn
        change (MvPolynomial.C (n : ZMod p) : MvPolynomial (Fin 2) (ZMod p)).coeff 0 =
          (0 : MvPolynomial (Fin 2) (ZMod p)).coeff 0 at hc
        rw [MvPolynomial.coeff_C, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hc
        exact (ZMod.natCast_eq_zero_iff n p).mp hc
      · intro hd
        change MvPolynomial.C (n : ZMod p) = (0 : MvPolynomial (Fin 2) (ZMod p))
        rw [(ZMod.natCast_eq_zero_iff n p).mpr hd, map_zero]
    exact @sub_pow_char_of_commute (MvPolynomial (Fin 2) (ZMod p)) _
      (MvPolynomial.X 0) (MvPolynomial.X 1) p hp instCharP (Commute.all _ _)
  have hexp : 2 * c = p + (2 * c - p) := by omega
  rw [map_selbergMasterPoly2D, MvPolynomial.selbergMasterPoly_two, skewSelbergPoly2D_def]
  conv_lhs => rw [hexp, pow_add, hsub]
  ring

/-- Skew-symmetry of `skewSelbergPoly2D p a b c` under swapping $(x_1, x_2)$ when `p` is an odd
prime and $p < 2c$. -/
theorem skewSelbergPoly2D_skew (p a b c : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (h2c : p < 2 * c) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (skewSelbergPoly2D p a b c) =
      -skewSelbergPoly2D p a b c := by
  obtain ⟨k, hk⟩ := hp.out.eq_two_or_odd'.resolve_left hp_odd
  have hodd_exp : Odd (2 * c - p) := by
    rw [Nat.odd_iff]
    omega
  rw [skewSelbergPoly2D_def, map_mul, map_pow, map_sub, MvPolynomial.rename_X,
    MvPolynomial.rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← neg_sub (MvPolynomial.X 0) (MvPolynomial.X 1), hodd_exp.neg_pow]
  have hsymm :
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
          (MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ b *
            (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b)) =
        MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ b *
          (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b) := by
    simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [hsymm]
  ring

/-- Coefficient skew-symmetry $\beta_{p-1, 2p-1} = -\beta_{2p-1, p-1}$ for `skewSelbergPoly2D`. -/
theorem skewSelbergPoly2D_coeff_swap_neg (p a b c : ℕ) [hp : Fact p.Prime] (hp_odd : p ≠ 2)
    (h2c : p < 2 * c) :
    MvPolynomial.fpIntegral p ![1, 2] (skewSelbergPoly2D p a b c) =
      -MvPolynomial.fpIntegral p ![2, 1] (skewSelbergPoly2D p a b c) := by
  rw [MvPolynomial.fpIntegral_def, MvPolynomial.fpIntegral_def]
  have hmap :
      Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![1, 2] i * p - 1)) =
        Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![2, 1] i * p - 1) := by
    ext i
    rw [← (Equiv.swap (0 : Fin 2) 1).apply_symm_apply i,
      Finsupp.mapDomain_apply_of_injective (Equiv.injective _)]
    fin_cases i <;> simp
  have hskew := congrArg
    (fun Q : MvPolynomial (Fin 2) (ZMod p) ↦
      Q.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![2, 1] i * p - 1)))
    (skewSelbergPoly2D_skew p a b c hp_odd h2c)
  rw [MvPolynomial.coeff_neg, ← hmap, MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]
    at hskew
  rw [hmap] at hskew
  exact hskew

private lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (k : ℕ) (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    (MvPolynomial.X i ^ k * P).coeff m =
      if k ≤ m i then P.coeff (m - Finsupp.single i k) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial]
  by_cases hkm : k ≤ m i
  · rw [ite_eq_left hkm]
    have hm_eq : Finsupp.single i k + (m - Finsupp.single i k) = m := by
      ext j
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hj : i = j
      · subst hj; simp; omega
      · simp [hj]
    conv_lhs => rw [← hm_eq]
    rw [MvPolynomial.coeff_monomial_mul, one_mul]
  · rw [ite_eq_right hkm, ← MvPolynomial.notMem_support_iff]
    intro hm
    have hm_supp := MvPolynomial.support_mul _ _ hm
    rw [Finset.mem_add] at hm_supp
    obtain ⟨m₁, hm₁, m₂, _, heq⟩ := hm_supp
    have hm₁_le := MvPolynomial.support_monomial_subset (R := R) hm₁
    rw [Finset.mem_singleton] at hm₁_le
    have hi := congrArg (fun u : Fin 2 →₀ ℕ ↦ u i) heq
    rw [hm₁_le] at hi
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hi
    omega

private lemma coeff_X0_prime_mul_sub_prime {R : Type*} [CommRing R] (Q : MvPolynomial (Fin 2) R)
    (p e₁ e₂ : ℕ) :
    ((MvPolynomial.X 0 ^ p - MvPolynomial.X 1 ^ p) * Q).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂] i)) =
      (if p ≤ e₁ then Q.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁ - p, e₂] i))
        else 0) -
      (if p ≤ e₂ then Q.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂ - p] i))
        else 0) := by
  let m := Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂] i)
  rw [sub_mul, MvPolynomial.coeff_sub, coeff_X_pow_mul_eq Q p 0 m, coeff_X_pow_mul_eq Q p 1 m]
  have hm0 : m 0 = e₁ := rfl
  have hm1 : m 1 = e₂ := rfl
  have hsub0 : m - Finsupp.single 0 p =
      Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁ - p, e₂] i) := by
    ext i
    fin_cases i <;> simp [m]
  have hsub1 : m - Finsupp.single 1 p =
      Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![e₁, e₂ - p] i) := by
    ext i
    fin_cases i <;> simp [m]
  rw [hm0, hm1, hsub0, hsub1]

private lemma degreeOf_one_sub_X_le {R : Type*} [CommRing R] (i j : Fin 2) :
    (1 - MvPolynomial.X j : MvPolynomial (Fin 2) R).degreeOf i ≤ if i = j then 1 else 0 := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.degreeOf_add_le i _ _) ?_
  rw [MvPolynomial.degreeOf_one, MvPolynomial.degreeOf_neg]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine max_le (Nat.zero_le 1) ?_
    by_cases hnt : Nontrivial R
    · rw [MvPolynomial.degreeOf_X_self]
    · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
      have hz : (MvPolynomial.X i : MvPolynomial (Fin 2) R) = 0 := Subsingleton.elim _ _
      rw [hz, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le 1
  · rw [ite_eq_right hij, MvPolynomial.degreeOf_X_of_ne (i := i) (j := j) hij]
    exact max_le le_rfl le_rfl

private lemma skewSelbergPoly2D_degreeOf_lt (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p) (h2c : p < 2 * c) (i : Fin 2) :
    (skewSelbergPoly2D p a b c).degreeOf i < 3 * p - 1 := by
  have hdeg : (skewSelbergPoly2D p a b c).degreeOf i ≤ a + b + (2 * c - p) := by
    rw [skewSelbergPoly2D_def]
    have hdiff_le : ((MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^
        (2 * c - p)).degreeOf i ≤ 2 * c - p := by
      refine le_trans (MvPolynomial.degreeOf_pow_le _ _ _) ?_
      have h10 : (MvPolynomial.X 0 - MvPolynomial.X 1 :
          MvPolynomial (Fin 2) (ZMod p)).degreeOf i ≤ 1 := by
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.degreeOf_add_le i _ _) ?_
        rw [MvPolynomial.degreeOf_neg]
        fin_cases i
        · have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 0 = 1 :=
            MvPolynomial.degreeOf_X_self (R := ZMod p) 0
          have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 0 = 0 :=
            MvPolynomial.degreeOf_X_of_ne (by decide)
          change max ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 0)
              ((MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 0) ≤ 1
          rw [hx0, hx1]
          exact max_le le_rfl (Nat.zero_le 1)
        · have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 1 = 0 :=
            MvPolynomial.degreeOf_X_of_ne (by decide)
          have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 1 = 1 :=
            MvPolynomial.degreeOf_X_self (R := ZMod p) 1
          change max ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 1)
              ((MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)).degreeOf 1) ≤ 1
          rw [hx0, hx1]
          exact max_le (Nat.zero_le 1) le_rfl
      have h := Nat.mul_le_mul_left (2 * c - p) h10
      simpa using h
    have hprod_le :
        (MvPolynomial.X 0 ^ a * (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ b *
            (MvPolynomial.X 1 ^ a * (1 - MvPolynomial.X 1) ^ b)).degreeOf i ≤ a + b := by
      refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
      fin_cases i
      · have hx1 : (MvPolynomial.X 1 ^ a *
            (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ b).degreeOf 0 ≤ 0 := by
          refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
          rw [MvPolynomial.degreeOf_X_pow_of_ne a (by decide : (0 : Fin 2) ≠ 1), zero_add]
          have hb1 := le_trans (MvPolynomial.degreeOf_pow_le 0 _ b)
            (Nat.mul_le_mul_left b (degreeOf_one_sub_X_le (R := ZMod p) 0 1))
          simpa using hb1
        have hx0 : (MvPolynomial.X 0 ^ a *
            (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ b).degreeOf 0 ≤ a + b := by
          refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
          have ha_le : (MvPolynomial.X 0 ^ a : MvPolynomial (Fin 2) (ZMod p)).degreeOf 0 ≤ a :=
            le_trans (MvPolynomial.degreeOf_pow_le _ _ _)
              (by rw [MvPolynomial.degreeOf_X_self, mul_one])
          have hb_le : ((1 - MvPolynomial.X 0 :
              MvPolynomial (Fin 2) (ZMod p)) ^ b).degreeOf 0 ≤ b := by
            have hb1 := le_trans (MvPolynomial.degreeOf_pow_le 0 _ b)
              (Nat.mul_le_mul_left b (degreeOf_one_sub_X_le (R := ZMod p) 0 0))
            simpa using hb1
          exact add_le_add ha_le hb_le
        exact le_trans (add_le_add hx0 hx1) (by omega)
      · have hx0 : (MvPolynomial.X 0 ^ a *
            (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ b).degreeOf 1 ≤ 0 := by
          refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
          rw [MvPolynomial.degreeOf_X_pow_of_ne a (by decide : (1 : Fin 2) ≠ 0), zero_add]
          have hb1 := le_trans (MvPolynomial.degreeOf_pow_le 1 _ b)
            (Nat.mul_le_mul_left b (degreeOf_one_sub_X_le (R := ZMod p) 1 0))
          simpa using hb1
        have hx1 : (MvPolynomial.X 1 ^ a *
            (1 - MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ b).degreeOf 1 ≤ a + b := by
          refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
          have ha_le : (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) (ZMod p)).degreeOf 1 ≤ a :=
            le_trans (MvPolynomial.degreeOf_pow_le _ _ _)
              (by rw [MvPolynomial.degreeOf_X_self, mul_one])
          have hb_le : ((1 - MvPolynomial.X 1 :
              MvPolynomial (Fin 2) (ZMod p)) ^ b).degreeOf 1 ≤ b := by
            have hb1 := le_trans (MvPolynomial.degreeOf_pow_le 1 _ b)
              (Nat.mul_le_mul_left b (degreeOf_one_sub_X_le (R := ZMod p) 1 1))
            simpa using hb1
          exact add_le_add ha_le hb_le
        exact le_trans (add_le_add hx0 hx1) (by omega)
    exact le_trans (MvPolynomial.degreeOf_mul_le i _ _) (add_le_add hprod_le hdiff_le |> fun h ↦ by
      rw [add_comm] at h; exact h)
  omega

/-- Coefficient identity $\alpha_{3p-1, p-1} = \beta_{2p-1, p-1}$, i.e.,
$\bar S(a, b, c; 3, 1) = \int_{[2, 1]_p} Q$. -/
theorem sec48_coeff_three_one (p a b c : ℕ) [hp : Fact p.Prime] (h2c : p < 2 * c) :
    fpSelberg2D p a b c 3 1 = MvPolynomial.fpIntegral p ![2, 1] (skewSelbergPoly2D p a b c) := by
  have hp1 : 1 ≤ p := hp.out.pos
  rw [fpSelberg2D_eq_fpIntegral, ← MvPolynomial.map_selbergMasterPoly (Int.castRingHom (ZMod p)),
    ← selbergMasterPoly2D_def, selbergMasterPoly2D_eq_sub_prime_mul_skew p a b c h2c,
    MvPolynomial.fpIntegral_def]
  have hfin :
      (fun i : Fin 2 ↦ ![3, 1] i * p - 1) = fun i : Fin 2 ↦ ![3 * p - 1, p - 1] i := by
    ext i; fin_cases i <;> simp
  rw [hfin, coeff_X0_prime_mul_sub_prime]
  have hp_le1 : p ≤ 3 * p - 1 := by omega
  have hp_not_le2 : ¬p ≤ p - 1 := by omega
  rw [ite_eq_left hp_le1, ite_eq_right hp_not_le2, sub_zero, MvPolynomial.fpIntegral_def]
  congr 1
  ext i
  fin_cases i
  · change 3 * p - 1 - p = (![2, 1] : Fin 2 → ℕ) 0 * p - 1
    simp; omega
  · change p - 1 = (![2, 1] : Fin 2 → ℕ) 1 * p - 1
    simp

/-- Coefficient identity $\alpha_{2p-1, 2p-1} = \beta_{p-1, 2p-1} - \beta_{2p-1, p-1}$,
i.e., $\bar S(a, b, c; 2, 2) = \int_{[1, 2]_p} Q - \int_{[2, 1]_p} Q$. -/
theorem sec48_coeff_two_two (p a b c : ℕ) [hp : Fact p.Prime] (h2c : p < 2 * c) :
    fpSelberg2D p a b c 2 2 =
      MvPolynomial.fpIntegral p ![1, 2] (skewSelbergPoly2D p a b c) -
        MvPolynomial.fpIntegral p ![2, 1] (skewSelbergPoly2D p a b c) := by
  have hp1 : 1 ≤ p := hp.out.pos
  rw [fpSelberg2D_eq_fpIntegral, ← MvPolynomial.map_selbergMasterPoly (Int.castRingHom (ZMod p)),
    ← selbergMasterPoly2D_def, selbergMasterPoly2D_eq_sub_prime_mul_skew p a b c h2c,
    MvPolynomial.fpIntegral_def]
  have hfin :
      (fun i : Fin 2 ↦ ![2, 2] i * p - 1) = fun i : Fin 2 ↦ ![2 * p - 1, 2 * p - 1] i := by
    ext i; fin_cases i <;> simp
  rw [hfin, coeff_X0_prime_mul_sub_prime]
  have hp_le : p ≤ 2 * p - 1 := by omega
  rw [ite_eq_left hp_le, ite_eq_left hp_le, MvPolynomial.fpIntegral_def,
    MvPolynomial.fpIntegral_def]
  congr 1
  · congr 1
    ext i
    fin_cases i
    · change 2 * p - 1 - p = (![1, 2] : Fin 2 → ℕ) 0 * p - 1; simp; omega
    · change 2 * p - 1 = (![1, 2] : Fin 2 → ℕ) 1 * p - 1; simp
  · congr 1
    ext i
    fin_cases i
    · change 2 * p - 1 = (![2, 1] : Fin 2 → ℕ) 0 * p - 1; simp
    · change 2 * p - 1 - p = (![2, 1] : Fin 2 → ℕ) 1 * p - 1; simp; omega

/-- Coefficient identity $\alpha_{p-1, 3p-1} = -\beta_{p-1, 2p-1}$, i.e.,
$\bar S(a, b, c; 1, 3) = -\int_{[1, 2]_p} Q$. -/
theorem sec48_coeff_one_three (p a b c : ℕ) [hp : Fact p.Prime] (h2c : p < 2 * c) :
    fpSelberg2D p a b c 1 3 = -MvPolynomial.fpIntegral p ![1, 2] (skewSelbergPoly2D p a b c) := by
  have hp1 : 1 ≤ p := hp.out.pos
  rw [fpSelberg2D_eq_fpIntegral, ← MvPolynomial.map_selbergMasterPoly (Int.castRingHom (ZMod p)),
    ← selbergMasterPoly2D_def, selbergMasterPoly2D_eq_sub_prime_mul_skew p a b c h2c,
    MvPolynomial.fpIntegral_def]
  have hfin :
      (fun i : Fin 2 ↦ ![1, 3] i * p - 1) = fun i : Fin 2 ↦ ![p - 1, 3 * p - 1] i := by
    ext i; fin_cases i <;> simp
  rw [hfin, coeff_X0_prime_mul_sub_prime]
  have hp_not_le1 : ¬p ≤ p - 1 := by omega
  have hp_le2 : p ≤ 3 * p - 1 := by omega
  rw [ite_eq_right hp_not_le1, ite_eq_left hp_le2, zero_sub, MvPolynomial.fpIntegral_def]
  congr 1
  congr 1
  ext i
  fin_cases i
  · change p - 1 = (![1, 2] : Fin 2 → ℕ) 0 * p - 1; simp
  · change 3 * p - 1 - p = (![1, 2] : Fin 2 → ℕ) 1 * p - 1; simp; omega

/-- Direct characteristic-`p` proof of the $(2, 2)$–$(1, 3)$–$(3, 1)$ cycle relation under `(R3)`
using $(x_1 - x_2)^p = x_1^p - x_2^p$ and skew-symmetry of `skewSelbergPoly2D`, together with the
exact support characterization that $\beta_{p-1, 2p-1}$ and $\beta_{2p-1, p-1}$ are the unique
non-zero $[l_1, l_2]_p$-coefficients ($1 \le l_1, l_2$) of `skewSelbergPoly2D`. -/
theorem sec48_rel_22_13 (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p) (hR3 : RelConditionThree p a b c) :
    -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 3 ∧
      fpSelberg2D p a b c 1 3 = fpSelberg2D p a b c 3 1 ∧
      MvPolynomial.fpIntegral p ![1, 2] (skewSelbergPoly2D p a b c) ≠ 0 ∧
      MvPolynomial.fpIntegral p ![2, 1] (skewSelbergPoly2D p a b c) ≠ 0 ∧
      (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ → (l₁, l₂) ≠ (1, 2) → (l₁, l₂) ≠ (2, 1) →
        MvPolynomial.fpIntegral p ![l₁, l₂] (skewSelbergPoly2D p a b c) = 0) := by
  have h2c : p < 2 * c := hR3.1
  have hc0 : 0 < c := by omega
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod p hp_odd
  have hc31 := sec48_coeff_three_one p a b c h2c
  have hc22 := sec48_coeff_two_two p a b c h2c
  have hc13 := sec48_coeff_one_three p a b c h2c
  have hskew := skewSelbergPoly2D_coeff_swap_neg p a b c hp_odd h2c
  have h31_eq_13 : fpSelberg2D p a b c 1 3 = fpSelberg2D p a b c 3 1 := by
    rw [hc13, hc31, hskew, neg_neg]
  have h22_eq : fpSelberg2D p a b c 2 2 =
      -2 * MvPolynomial.fpIntegral p ![2, 1] (skewSelbergPoly2D p a b c) := by
    rw [hc22, hskew]
    ring
  have hrel : -(1 / 2 : ZMod p) * fpSelberg2D p a b c 2 2 = fpSelberg2D p a b c 1 3 := by
    rw [h22_eq, hc13, hskew, neg_neg]
    field_simp
  have hr3 := thm_rels_iii p a b c hap hbp hc0 hcp hR3
  have h12_ne : MvPolynomial.fpIntegral p ![1, 2] (skewSelbergPoly2D p a b c) ≠ 0 := by
    intro h0
    apply hr3.2.1
    rw [hc13, h0, neg_zero]
  have h21_ne : MvPolynomial.fpIntegral p ![2, 1] (skewSelbergPoly2D p a b c) ≠ 0 := by
    intro h0
    apply hr3.2.2.1
    rw [hc31, h0]
  have hdiag : ∀ l : ℕ, MvPolynomial.fpIntegral p ![l, l] (skewSelbergPoly2D p a b c) = 0 := by
    intro l
    have hmap :
        Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1)
            (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![l, l] i * p - 1)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![l, l] i * p - 1) := by
      ext i
      rw [← (Equiv.swap (0 : Fin 2) 1).apply_symm_apply i,
        Finsupp.mapDomain_apply_of_injective (Equiv.injective _)]
      fin_cases i <;> simp
    have hsk := congrArg
      (fun Q : MvPolynomial (Fin 2) (ZMod p) ↦
        Q.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 2 ↦ ![l, l] i * p - 1)))
      (skewSelbergPoly2D_skew p a b c hp_odd h2c)
    rw [MvPolynomial.coeff_neg, ← hmap,
      MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _), hmap] at hsk
    have hself : MvPolynomial.fpIntegral p ![l, l] (skewSelbergPoly2D p a b c) =
        -MvPolynomial.fpIntegral p ![l, l] (skewSelbergPoly2D p a b c) := hsk
    have hmul2 : (2 : ZMod p) * MvPolynomial.fpIntegral p ![l, l] (skewSelbergPoly2D p a b c) =
        0 := by linear_combination hself
    exact (mul_eq_zero.mp hmul2).resolve_left h2_ne
  refine ⟨hrel, h31_eq_13, h12_ne, h21_ne, ?_⟩
  intro l₁ l₂ hl₁ hl₂ hne12 hne21
  rcases le_or_gt 3 l₁ with hl1_ge | hl1_lt
  · refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![l₁, l₂] (i := 0) ?_
    refine lt_of_lt_of_le (skewSelbergPoly2D_degreeOf_lt p a b c hap hbp hcp h2c 0) ?_
    change 3 * p - 1 ≤ (![l₁, l₂] : Fin 2 → ℕ) 0 * p - 1
    simp only [Matrix.cons_val_zero]
    have hmul : 3 * p ≤ l₁ * p := Nat.mul_le_mul_right p hl1_ge
    omega
  · rcases le_or_gt 3 l₂ with hl2_ge | hl2_lt
    · refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![l₁, l₂] (i := 1) ?_
      refine lt_of_lt_of_le (skewSelbergPoly2D_degreeOf_lt p a b c hap hbp hcp h2c 1) ?_
      change 3 * p - 1 ≤ (![l₁, l₂] : Fin 2 → ℕ) 1 * p - 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hmul : 3 * p ≤ l₂ * p := Nat.mul_le_mul_right p hl2_ge
      omega
    · have hl1_cases : l₁ = 1 ∨ l₁ = 2 := by omega
      have hl2_cases : l₂ = 1 ∨ l₂ = 2 := by omega
      rcases hl1_cases with rfl | rfl <;> rcases hl2_cases with rfl | rfl
      · exact hdiag 1
      · exact False.elim (hne12 rfl)
      · exact False.elim (hne21 rfl)
      · exact hdiag 2

end SectionFourEight

section ErrataCounterexamples

/-- Counterexample on the boundary $\delta = 0$ at $(p, a, b, c) = (3, 2, 1, 1)$: we have
$0 < a, b, c < 3$, $\delta = 0$, $a + b \ge p - 1$, and $a + c \ge p$, yet the formula printed
with a leading minus sign in the source preprint evaluates to $1 \neq 2 = \bar S(2, 1, 1; 1, 2)$ in
$\mathbb{F}_3$; `lem_12_iii_right` establishes the exact `+` formula. -/
theorem erratum_S12_hat_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    fpSelberg2D 3 2 1 1 1 2 = 2 ∧
      -((((2 * 1 - 1)! : ℕ) : ZMod 3) / (((1 - 1)! : ℕ) : ZMod 3)) *
          ((((2 ! : ℕ) : ZMod 3) * (((2 + 1 - 3)! : ℕ) : ZMod 3) *
              ((1 ! : ℕ) : ZMod 3) * (((1 + 1)! : ℕ) : ZMod 3)) /
            ((((2 + 1 + 1 + 1 - 3)! : ℕ) : ZMod 3) *
              (((2 + 1 + 2 * 1 + 1 - 2 * 3)! : ℕ) : ZMod 3))) = 1 ∧
      fpSelberg2D 3 2 1 1 1 2 ≠
        -((((2 * 1 - 1)! : ℕ) : ZMod 3) / (((1 - 1)! : ℕ) : ZMod 3)) *
          ((((2 ! : ℕ) : ZMod 3) * (((2 + 1 - 3)! : ℕ) : ZMod 3) *
              ((1 ! : ℕ) : ZMod 3) * (((1 + 1)! : ℕ) : ZMod 3)) /
            ((((2 + 1 + 1 + 1 - 3)! : ℕ) : ZMod 3) *
              (((2 + 1 + 2 * 1 + 1 - 2 * 3)! : ℕ) : ZMod 3))) := by
  intro _
  have hval : fpSelberg2D 3 2 1 1 1 2 = 2 := by
    rw [lem_12_iii_right 3 2 1 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    norm_num [Nat.factorial]
    rw [show (4 : ZMod 3) / 2 = 2 by rw [div_eq_iff (by decide : (2 : ZMod 3) ≠ 0)]; decide]
  have hprinted :
      -((((2 * 1 - 1)! : ℕ) : ZMod 3) / (((1 - 1)! : ℕ) : ZMod 3)) *
          ((((2 ! : ℕ) : ZMod 3) * (((2 + 1 - 3)! : ℕ) : ZMod 3) *
              ((1 ! : ℕ) : ZMod 3) * (((1 + 1)! : ℕ) : ZMod 3)) /
            ((((2 + 1 + 1 + 1 - 3)! : ℕ) : ZMod 3) *
              (((2 + 1 + 2 * 1 + 1 - 2 * 3)! : ℕ) : ZMod 3))) = 1 := by
    norm_num [Nat.factorial]
    rw [show (4 : ZMod 3) / 2 = 2 by rw [div_eq_iff (by decide : (2 : ZMod 3) ≠ 0)]; decide]
    decide
  refine ⟨hval, hprinted, ?_⟩
  rw [hval, hprinted]
  decide

/-- Counterexample in the positive-$\delta$ regime at $(p, a, b, c) = (5, 4, 2, 2)$: we have
$0 < a, b, c < 5$, $\delta = 1 > 0$, $2c < 5$, $a + c \ge 5$, and $b + c < 5$, yet the formula
printed with a leading minus sign in the source preprint evaluates to
$2 \neq 3 = \bar S(4, 2, 2; 1, 2)$ in $\mathbb{F}_5$; `thm_2d12_ii` establishes the exact `+`
formula. -/
theorem erratum_S121_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelberg2D 5 4 2 2 1 2 = 3 ∧
      -((((2 * 2 - 1)! : ℕ) : ZMod 5) / (((2 - 1)! : ℕ) : ZMod 5)) *
          ((((4 ! : ℕ) : ZMod 5) * (((4 + 2 - 5)! : ℕ) : ZMod 5) *
              ((2 ! : ℕ) : ZMod 5) * (((2 + 2)! : ℕ) : ZMod 5)) /
            ((((4 + 2 + 2 + 1 - 5)! : ℕ) : ZMod 5) *
              (((4 + 2 + 2 * 2 + 1 - 2 * 5)! : ℕ) : ZMod 5))) = 2 ∧
      fpSelberg2D 5 4 2 2 1 2 ≠
        -((((2 * 2 - 1)! : ℕ) : ZMod 5) / (((2 - 1)! : ℕ) : ZMod 5)) *
          ((((4 ! : ℕ) : ZMod 5) * (((4 + 2 - 5)! : ℕ) : ZMod 5) *
              ((2 ! : ℕ) : ZMod 5) * (((2 + 2)! : ℕ) : ZMod 5)) /
            ((((4 + 2 + 2 + 1 - 5)! : ℕ) : ZMod 5) *
              (((4 + 2 + 2 * 2 + 1 - 2 * 5)! : ℕ) : ZMod 5))) := by
  intro _
  have hval : fpSelberg2D 5 4 2 2 1 2 = 3 := by
    rw [thm_2d12_ii 5 4 2 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    norm_num [Nat.factorial]
    rw [show (1152 : ZMod 5) / 24 = 3 by rw [div_eq_iff (by decide : (24 : ZMod 5) ≠ 0)]; decide]
    decide
  have hprinted :
      -((((2 * 2 - 1)! : ℕ) : ZMod 5) / (((2 - 1)! : ℕ) : ZMod 5)) *
          ((((4 ! : ℕ) : ZMod 5) * (((4 + 2 - 5)! : ℕ) : ZMod 5) *
              ((2 ! : ℕ) : ZMod 5) * (((2 + 2)! : ℕ) : ZMod 5)) /
            ((((4 + 2 + 2 + 1 - 5)! : ℕ) : ZMod 5) *
              (((4 + 2 + 2 * 2 + 1 - 2 * 5)! : ℕ) : ZMod 5))) = 2 := by
    norm_num [Nat.factorial]
    rw [show (1152 : ZMod 5) / 24 = 3 by rw [div_eq_iff (by decide : (24 : ZMod 5) ≠ 0)]; decide]
    decide
  refine ⟨hval, hprinted, ?_⟩
  rw [hval, hprinted]
  decide

/-- Counterexample for the $p = 7$, $(a, b, c) = (6, 6, 3)$ numerical example: $(6, 6, 3)$
satisfies `(R2)`, and $\bar S(6, 6, 3; 2, 2) = 5 \neq 2 \pmod 7$ (the source preprint omits the
minus sign in $-2 \equiv 5 \pmod 7$). -/
theorem erratum_ex_3_7_counterexample :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelberg2D 7 6 6 3 2 2 = 5 ∧ fpSelberg2D 7 6 6 3 2 2 ≠ 2 := by
  intro _
  have h5 : fpSelberg2D 7 6 6 3 2 2 = 5 := ex_3_7_r2
  refine ⟨h5, ?_⟩
  rw [h5]
  decide

end ErrataCounterexamples

end Papers.arxiv_2409_08442
