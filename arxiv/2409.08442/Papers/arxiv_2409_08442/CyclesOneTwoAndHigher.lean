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

public import Papers.arxiv_2409_08442.CycleOneTwoBoundary

import PaperLib.NumberTheory.ExponentialSum.FpSelbergIntegral.BetaIntegral
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $2D$ $\mathbb{F}_p$-Selberg Integrals over Higher Cycles

This module formalizes the positive-$\delta$ regime of Section 3.5 (`[1, 2]_p`), together with
Sections 3.6–3.8 (`[1, 3]_p`, `[2, 3]_p`, and general $[l_1, l_2]_p$ vanishing), of Alexander
Varchenko, *Notes on $2D$ $\mathbb{F}_p$-Selberg integrals* (`arXiv:2409.08442v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_08442.thm_2d12_i`, `Papers.arxiv_2409_08442.thm_2d12_ii`,
  `Papers.arxiv_2409_08442.thm_2d12_iii`, `Papers.arxiv_2409_08442.thm_2d12_iv`,
  `Papers.arxiv_2409_08442.thm_2d12_v`, `Papers.arxiv_2409_08442.thm_2d12_vi`,
  `Papers.arxiv_2409_08442.thm_2d12`: complete classification of $\bar S(a, b, c; 1, 2)$ for
  $\delta > 0$.
* `Papers.arxiv_2409_08442.thm_2d13_i`,
  `Papers.arxiv_2409_08442.selbergInt2D_one_three_eq_zero_of_two_mul_lt`,
  `Papers.arxiv_2409_08442.thm_2d13_ii`, `Papers.arxiv_2409_08442.thm_2d13`: classification of
  $\bar S(a, b, c; 1, 3)$.
* `Papers.arxiv_2409_08442.thm_2d23`: vanishing of $\bar S(a, b, c; 2, 3)$.
* `Papers.arxiv_2409_08442.thm_2dl1l2`: vanishing of $\bar S(a, b, c; l_1, l_2)$ outside
  $(l_1, l_2) \in \{(1, 1), (2, 2), (1, 2), (1, 3)\}$ for $1 \le l_1 \le l_2$.

## Source correspondence

* `main.tex`:
  - Section 3.5, `\label{S12.1}`:
    `thm_2d12_i`, `thm_2d12_ii`, `thm_2d12_iii`, `thm_2d12_iv`, `thm_2d12_v`, `thm_2d12_vi`,
    `thm_2d12`.
  - Section 3.6 (`[1, 3]_p`), `\label{S13}`:
    `thm_2d13_i`, `thm_2d13_ii`, `thm_2d13`.
  - Section 3.7 (`[2, 3]_p`), `\label{thm 2d23}`: `thm_2d23`.
  - Section 3.8 (`[l_1, l_2]_p`), `\label{thm 2dl1l2}`: `thm_2dl1l2`.

## Formalization Notes

* In `main.tex`, the sign in front of the rational factorial formula for
  $\bar S(a, b, c; 1, 2)$ when $\delta > 0$, $2c < p$, $a + c \ge p$, and $b + c < p$ is printed
  with a leading minus sign, whereas the exact value carries a plus sign; `thm_2d12_ii` and
  `thm_2d12` prove the sharp corrected plus-sign formula.
-/

@[expose] public section

namespace Papers.arxiv_2409_08442

open scoped Nat
open PaperLib

section CycleOneTwoPositive

private lemma step_down_den_ne_zero {p a b c d k₁ k₂ : ℕ} [hp : Fact p.Prime]
    (h1_lo : k₁ * p + d < a + b + c + 2) (h1_hi : a + b + c + 1 < (k₁ + 1) * p)
    (h2_lo : k₂ * p + d < a + b + 2 * c + 2) (h2_hi : a + b + 2 * c + 1 < (k₂ + 1) * p) :
    ∀ i ∈ Finset.Icc 1 d,
      (((a + b + c + 2 - i : ℕ) : ZMod p) *
        ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) ≠ 0 := fun i hi ↦ by
  rw [Finset.mem_Icc] at hi
  exact mul_ne_zero
    (zmod_natCast_ne_zero_of_mul_lt (k := k₁) (by omega) (by omega))
    (zmod_natCast_ne_zero_of_mul_lt (k := k₂) (by omega) (by omega))

private lemma prod_Icc_cast_sub_succ_mul_prime {p n d m : ℕ} [hp : Fact p.Prime]
    (hlo : m * p + d ≤ n) (hhi : n < (m + 1) * p) :
    (∏ i ∈ Finset.Icc 1 d, ((n + 1 - i : ℕ) : ZMod p)) =
      (((n - m * p)! : ℕ) : ZMod p) / (((n - d - m * p)! : ℕ) : ZMod p) :=
  prod_Icc_cast_sub_mul_prime (p := p) (a := n) (k := d) (m := m) hlo hhi

/-- Evaluation of $\bar S(a, b, c; 1, 2)$ in the positive-$\delta$ regime ($2p \le a + b + 2c$)
when $a, b < p$, $0 < c$, $2c < p$, $a + c \le p - 1$, and $p \le b + c$. -/
theorem thm_2d12_i (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c)
    (hδ : 2 * p ≤ a + b + 2 * c)
    (h2c : 2 * c < p) (hac : a + c ≤ p - 1) (hbc : p ≤ b + c) :
    fpSelberg2D p a b c 1 2 =
      -((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
        ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  set δ := a + b + 2 * c + 1 - 2 * p
  have ha_sub_pos : 0 < a - δ := by omega
  have hden := step_down_den_ne_zero (p := p) (a := a) (b := b) (c := c) (d := δ)
    (k₁ := 1) (k₂ := 2) (by omega) (by omega) (by omega) (by omega)
  have hstep := fpSelberg2D_step_down_a p a b c 1 2 δ hp_odd le_rfl (by omega) (by omega) hden
  have hbase := lem_12_iii_left p (a - δ) b c ha_sub_pos (by omega) hbp hc0
    (by omega) (by omega) hbc
  have h0_base : (((a - δ + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) = 1 := by
    have hz : a - δ + b + 2 * c + 1 - 2 * p = 0 := by omega
    simp [hz]
  have hprod_split :
      (∏ i ∈ Finset.Icc 1 δ,
          (((a + 1 - i : ℕ) : ZMod p) * ((a + c + 1 - i : ℕ) : ZMod p)) /
            (((a + b + c + 2 - i : ℕ) : ZMod p) *
              ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) =
        ((∏ i ∈ Finset.Icc 1 δ, ((a + 1 - i : ℕ) : ZMod p)) *
            (∏ i ∈ Finset.Icc 1 δ, ((a + c + 1 - i : ℕ) : ZMod p))) /
          ((∏ i ∈ Finset.Icc 1 δ, ((a + b + c + 2 - i : ℕ) : ZMod p)) *
            (∏ i ∈ Finset.Icc 1 δ, ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hn1 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + 1 - i : ℕ) : ZMod p)) =
        ((a ! : ℕ) : ZMod p) / (((a - δ)! : ℕ) : ZMod p) :=
    ZMod.prod_Icc_cast_sub_eq_factorial_div (by omega) hap
  have hn2 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + c + 1 - i : ℕ) : ZMod p)) =
        (((a + c)! : ℕ) : ZMod p) / (((a - δ + c)! : ℕ) : ZMod p) := by
    rw [ZMod.prod_Icc_cast_sub_eq_factorial_div (by omega) (by omega)]
    have hsub : a + c - δ = a - δ + c := by omega
    rw [hsub]
  have hd1 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + b + c + 2 - i : ℕ) : ZMod p)) =
        (((a + b + c + 1 - p)! : ℕ) : ZMod p) / (((a - δ + b + c + 1 - p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_succ_mul_prime (p := p) (n := a + b + c + 1) (d := δ) (m := 1)
      (by omega) (by omega)
    have hs1 : a + b + c + 1 - 1 * p = a + b + c + 1 - p := by omega
    have hs2 : a + b + c + 1 - δ - 1 * p = a - δ + b + c + 1 - p := by omega
    rwa [hs1, hs2] at hres
  have hd2 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) =
        (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_succ_mul_prime (p := p) (n := a + b + 2 * c + 1) (d := δ)
      (m := 2) (by omega) (by omega)
    have hs2 : a + b + 2 * c + 1 - δ - 2 * p = 0 := by omega
    rw [hs2, Nat.factorial_zero, Nat.cast_one, div_one] at hres
    exact hres
  have ha0_ne : (((a - δ)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hac0_ne : (((a - δ + c)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden0_ne : (((a - δ + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hfac_eq : a + b + 2 * c + 1 - 2 * p = δ := rfl
  rw [hstep, hbase, h0_base, mul_one, hprod_split, hn1, hn2, hd1, hd2, hfac_eq]
  field_simp

/-- Evaluation of $\bar S(a, b, c; 1, 2)$ in the positive-$\delta$ regime ($2p \le a + b + 2c$)
when $a, b < p$, $0 < c$, $2c < p$, $p \le a + c$, and $b + c < p$
(correcting the printed leading minus sign in the source preprint). -/
theorem thm_2d12_ii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c)
    (hδ : 2 * p ≤ a + b + 2 * c)
    (h2c : 2 * c < p) (hac : p ≤ a + c) (hbc : b + c < p) :
    fpSelberg2D p a b c 1 2 =
      ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
        ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  set δ := a + b + 2 * c + 1 - 2 * p
  have hb_sub_pos : 0 < b - δ := by omega
  have hden := step_down_den_ne_zero (p := p) (a := a) (b := b) (c := c) (d := δ)
    (k₁ := 1) (k₂ := 2) (by omega) (by omega) (by omega) (by omega)
  have hstep := fpSelberg2D_step_down_b p a b c 1 2 δ hp_odd le_rfl (by omega) (by omega) hden
  have hbase := lem_12_iii_right p a (b - δ) c hap hb_sub_pos (by omega) hc0
    (by omega) (by omega) hac
  have h0_base : (((a + (b - δ) + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) = 1 := by
    have hz : a + (b - δ) + 2 * c + 1 - 2 * p = 0 := by omega
    simp [hz]
  have hprod_split :
      (∏ i ∈ Finset.Icc 1 δ,
          (((b + 1 - i : ℕ) : ZMod p) * ((b + c + 1 - i : ℕ) : ZMod p)) /
            (((a + b + c + 2 - i : ℕ) : ZMod p) *
              ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) =
        ((∏ i ∈ Finset.Icc 1 δ, ((b + 1 - i : ℕ) : ZMod p)) *
            (∏ i ∈ Finset.Icc 1 δ, ((b + c + 1 - i : ℕ) : ZMod p))) /
          ((∏ i ∈ Finset.Icc 1 δ, ((a + b + c + 2 - i : ℕ) : ZMod p)) *
            (∏ i ∈ Finset.Icc 1 δ, ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hn1 :
      (∏ i ∈ Finset.Icc 1 δ, ((b + 1 - i : ℕ) : ZMod p)) =
        ((b ! : ℕ) : ZMod p) / (((b - δ)! : ℕ) : ZMod p) :=
    ZMod.prod_Icc_cast_sub_eq_factorial_div (by omega) hbp
  have hn2 :
      (∏ i ∈ Finset.Icc 1 δ, ((b + c + 1 - i : ℕ) : ZMod p)) =
        (((b + c)! : ℕ) : ZMod p) / (((b - δ + c)! : ℕ) : ZMod p) := by
    rw [ZMod.prod_Icc_cast_sub_eq_factorial_div (by omega) (by omega)]
    have hsub : b + c - δ = b - δ + c := by omega
    rw [hsub]
  have hd1 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + b + c + 2 - i : ℕ) : ZMod p)) =
        (((a + b + c + 1 - p)! : ℕ) : ZMod p) / (((a + (b - δ) + c + 1 - p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_succ_mul_prime (p := p) (n := a + b + c + 1) (d := δ) (m := 1)
      (by omega) (by omega)
    have hs1 : a + b + c + 1 - 1 * p = a + b + c + 1 - p := by omega
    have hs2 : a + b + c + 1 - δ - 1 * p = a + (b - δ) + c + 1 - p := by omega
    rwa [hs1, hs2] at hres
  have hd2 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) =
        (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_succ_mul_prime (p := p) (n := a + b + 2 * c + 1) (d := δ)
      (m := 2) (by omega) (by omega)
    have hs2 : a + b + 2 * c + 1 - δ - 2 * p = 0 := by omega
    rw [hs2, Nat.factorial_zero, Nat.cast_one, div_one] at hres
    exact hres
  have hb0_ne : (((b - δ)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hbc0_ne : (((b - δ + c)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden0_ne : (((a + (b - δ) + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hfac_eq : a + b + 2 * c + 1 - 2 * p = δ := rfl
  rw [hstep, hbase, h0_base, mul_one, hprod_split, hn1, hn2, hd1, hd2, hfac_eq]
  field_simp

/-- Vanishing of $\bar S(a, b, c; 1, 2)$ in the positive-$\delta$ regime when $a, b, c < p$,
$2c < p$, $a + b + c < 2p - 1$, $p \le a + c$, and $p \le b + c$. -/
theorem thm_2d12_iii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hδ : 2 * p ≤ a + b + 2 * c)
    (h2c : 2 * c < p) (habc : a + b + c < 2 * p - 1) (hac : p ≤ a + c) (hbc : p ≤ b + c) :
    fpSelberg2D p a b c 1 2 = 0 := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  set d := a + c - p + 1
  have hd_le_a : d ≤ a := by omega
  have hden := step_down_den_ne_zero (p := p) (a := a) (b := b) (c := c) (d := d)
    (k₁ := 1) (k₂ := 2) (by omega) (by omega) (by omega) (by omega)
  have hstep := fpSelberg2D_step_down_a p a b c 1 2 d hp_odd le_rfl (by omega) hd_le_a hden
  have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hprod0 :
      (∏ i ∈ Finset.Icc 1 d,
          (((a + 1 - i : ℕ) : ZMod p) * ((a + c + 1 - i : ℕ) : ZMod p)) /
            (((a + b + c + 2 - i : ℕ) : ZMod p) *
              ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) = 0 := by
    refine Finset.prod_eq_zero hd_mem ?_
    have hp_eq : a + c + 1 - d = p := by omega
    rw [hp_eq, ZMod.natCast_self, mul_zero, zero_div]
  rw [hstep, hprod0, mul_zero]

/-- Evaluation of $\bar S(a, b, c; 1, 2)$ when $a, b < p$, $0 < c < p$, $2c < p$, and
$2p - 1 \le a + b + c$; this implies $p \le a + c$ and $p \le b + c$. -/
theorem thm_2d12_iv (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (h2c : 2 * c < p) (habc : 2 * p - 1 ≤ a + b + c) :
    p ≤ a + c ∧ p ≤ b + c ∧
      fpSelberg2D p a b c 1 2 =
        ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p))) := by
  have hac : p ≤ a + c := by omega
  have hbc : p ≤ b + c := by omega
  refine ⟨hac, hbc, ?_⟩
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have hbase_a :
      fpSelberg2D p (p - 1) b c 1 2 =
        -((((2 * c - 1)! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p)) /
          (((b + 2 * c - p)! : ℕ) : ZMod p) := by
    rw [fpSelberg2D_prime_sub_one_two p b c hp.out.pos]
    have hshift : 2 * c + p - 1 = p + (2 * c - 1) := by omega
    rw [hshift, Polynomial.fpIntegral_two_X_pow_prime_add_one_sub_pow p (2 * c - 1) b hp.out.pos,
      Polynomial.fpBetaIntegral_eq p (2 * c - 1) b (by omega) hbp (by omega)]
    have hsub : 2 * c - 1 + b + 1 - p = b + 2 * c - p := by omega
    rw [hsub]
  have hp1_ne : ((((p - 1)! : ℕ) : ZMod p)) = -1 := by simp [ZMod.wilsons_lemma p]
  set d := p - 1 - a
  have hstep := fpSelberg2D_step_up_a p a b c 1 2 d hp_odd le_rfl (by omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact mul_ne_zero
        (zmod_natCast_ne_zero_of_mul_lt (k := 0) (by omega) (by omega))
        (zmod_natCast_ne_zero_of_mul_lt (k := 1) (by omega) (by omega)))
  have ha_add : a + d = p - 1 := by omega
  rw [ha_add, hbase_a, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib] at hstep
  have hn1 :
      (∏ i ∈ Finset.Icc 1 d, ((a + b + c + 1 + i : ℕ) : ZMod p)) =
        (((b + c - p)! : ℕ) : ZMod p) / (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_add_mul_prime (p := p) (a := a + b + c + 1) (k := d) (m := 2)
      (by omega) (by omega)
    have hs1 : a + b + c + 1 + d - 2 * p = b + c - p := by omega
    rwa [hs1] at hres
  have hn2 :
      (∏ i ∈ Finset.Icc 1 d, ((a + b + 2 * c + 1 + i : ℕ) : ZMod p)) =
        (((b + 2 * c - p)! : ℕ) : ZMod p) / (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_add_mul_prime (p := p) (a := a + b + 2 * c + 1) (k := d) (m := 2)
      (by omega) (by omega)
    have hs1 : a + b + 2 * c + 1 + d - 2 * p = b + 2 * c - p := by omega
    rwa [hs1] at hres
  have hd1 :
      (∏ i ∈ Finset.Icc 1 d, ((a + i : ℕ) : ZMod p)) = (-1 : ZMod p) / ((a ! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_add_mul_prime (p := p) (a := a) (k := d) (m := 0)
      (by omega) (by omega)
    have hs1 : a + d - 0 * p = p - 1 := by omega
    have hs2 : a - 0 * p = a := by omega
    rw [hs1, hs2, hp1_ne] at hres
    exact hres
  have hd2 :
      (∏ i ∈ Finset.Icc 1 d, ((a + c + i : ℕ) : ZMod p)) =
        (((c - 1)! : ℕ) : ZMod p) / (((a + c - p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_add_mul_prime (p := p) (a := a + c) (k := d) (m := 1)
      (by omega) (by omega)
    have hs1 : a + c + d - 1 * p = c - 1 := by omega
    have hs2 : a + c - 1 * p = a + c - p := by omega
    rwa [hs1, hs2] at hres
  have ha_ne : ((a ! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt hap
  have hac_ne : (((a + c - p)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hbc2_ne : (((b + 2 * c - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  rw [hstep, hn1, hn2, hd1, hd2]
  field_simp

private theorem fpSelberg2D_one_two_eq_zero_of_prime_lt_two_mul_left (p a b c : ℕ)
    [hp : Fact p.Prime] (hap : a < p) (hcp : c < p) (h2c : p < 2 * c) (hac : p ≤ a + c) :
    fpSelberg2D p a b c 1 2 = 0 := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have hbase_a : fpSelberg2D p (p - 1) b c 1 2 = 0 := by
    rw [fpSelberg2D_prime_sub_one_two p b c hp.out.pos]
    have hshift : 2 * c + p - 1 = p + (2 * c - 1) := by omega
    rw [hshift, Polynomial.fpIntegral_two_X_pow_prime_add_one_sub_pow p (2 * c - 1) b hp.out.pos]
    exact Polynomial.fpBetaIntegral_eq_zero_of_prime_le p (2 * c - 1) b hp.out.pos (by omega)
  set d := p - 1 - a
  have hstep := fpSelberg2D_step_up_a p a b c 1 2 d hp_odd le_rfl (by omega)
    (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact mul_ne_zero
        (zmod_natCast_ne_zero_of_mul_lt (k := 0) (by omega) (by omega))
        (zmod_natCast_ne_zero_of_mul_lt (k := 1) (by omega) (by omega)))
  have ha_add : a + d = p - 1 := by omega
  rw [ha_add, hbase_a, zero_mul] at hstep
  exact hstep

/-- Vanishing of $\bar S(a, b, c; 1, 2)$ when $a < p$, $c < p$, $p < 2c$, and $p \le a + c$. -/
theorem thm_2d12_v (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hcp : c < p) (h2c : p < 2 * c) (hac : p ≤ a + c) :
    fpSelberg2D p a b c 1 2 = 0 :=
  fpSelberg2D_one_two_eq_zero_of_prime_lt_two_mul_left p a b c hap hcp h2c hac

/-- Vanishing of $\bar S(a, b, c; 1, 2)$ when $a, b, c < p$, $p < 2c$, and $p \le b + c$. -/
theorem thm_2d12_vi (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p) (h2c : p < 2 * c) (hbc : p ≤ b + c) :
    fpSelberg2D p a b c 1 2 = 0 := by
  by_cases hac : p ≤ a + c
  · exact fpSelberg2D_one_two_eq_zero_of_prime_lt_two_mul_left p a b c hap hcp h2c hac
  · have hdeg : a + b + 2 * c < 3 * p - 1 := by omega
    rw [fpSelberg2D_one_two_symm_sub_one p a b c hdeg]
    have h12_zero : fpSelberg2D p b a c 1 2 = 0 :=
      fpSelberg2D_one_two_eq_zero_of_prime_lt_two_mul_left p b a c hbp hcp h2c hbc
    have h22_zero : fpSelberg2D p b a c 2 2 = 0 := by
      rw [fpSelberg2D_eq_fpSelbergIntegral]
      exact fpSelberg2D_two_two_eq_zero_of_add_le p b a c hp.out.pos (by omega)
    rw [h12_zero, h22_zero, neg_zero, sub_self]

/-- Complete classification of $\bar S(a, b, c; 1, 2)$ in the positive-$\delta$ regime
($2p \le a + b + 2c$) for $a, b < p$ and $0 < c < p$, combining all six sub-regimes together
with the sharp plus-sign evaluation when $2c < p$, $p \le a + c$, and $b + c < p$. -/
theorem thm_2d12 (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (hδ : 2 * p ≤ a + b + 2 * c) :
    (2 * c < p → a + c ≤ p - 1 → p ≤ b + c →
      fpSelberg2D p a b c 1 2 =
        -((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (2 * c < p → p ≤ a + c → b + c < p →
      fpSelberg2D p a b c 1 2 =
        ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (2 * c < p → a + b + c < 2 * p - 1 → p ≤ a + c → p ≤ b + c →
      fpSelberg2D p a b c 1 2 = 0) ∧
    (2 * c < p → 2 * p - 1 ≤ a + b + c →
      p ≤ a + c ∧ p ≤ b + c ∧
        fpSelberg2D p a b c 1 2 =
          ((((2 * c - 1)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
            ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
                ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
              ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
                (((a + b + 2 * c + 1 - 2 * p)! : ℕ) : ZMod p)))) ∧
    (p < 2 * c → p ≤ a + c → fpSelberg2D p a b c 1 2 = 0) ∧
    (p < 2 * c → p ≤ b + c → fpSelberg2D p a b c 1 2 = 0) :=
  ⟨fun h2c hac hbc ↦ thm_2d12_i p a b c hap hbp hc0 hδ h2c hac hbc,
   fun h2c hac hbc ↦ thm_2d12_ii p a b c hap hbp hc0 hδ h2c hac hbc,
   fun h2c habc hac hbc ↦ thm_2d12_iii p a b c hap hbp hcp hδ h2c habc hac hbc,
   fun h2c habc ↦ thm_2d12_iv p a b c hap hbp hc0 hcp h2c habc,
   fun h2c hac ↦ thm_2d12_v p a b c hap hcp h2c hac,
   fun h2c hbc ↦ thm_2d12_vi p a b c hap hbp hcp h2c hbc⟩

end CycleOneTwoPositive

section HigherCycles

/-- Part (i) for $[1, 3]_p$: if $a + b + 2c < 3p - 1$, then $S(a, b, c; 1, 3) = 0$. -/
theorem thm_2d13_i (p a b c : ℕ)
    (h : a + b + 2 * c < 3 * p - 1) :
    selbergInt2D p a b c 1 3 = 0 := by
  rw [selbergInt2D_def, selbergMasterPoly2D_def]
  refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![1, 3] (i := 1) ?_
  refine lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le (R := ℤ) 2 a b c 1) ?_
  change a + b + (2 * 2 - 2) * c < ![1, 3] (1 : Fin 2) * p - 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  omega

/-- Specialization of `thm_2d13_i` when $a, b < p$ and $2c < p$. -/
theorem selbergInt2D_one_three_eq_zero_of_two_mul_lt (p a b c : ℕ)
    (hap : a < p) (hbp : b < p) (h2c : 2 * c < p) :
    selbergInt2D p a b c 1 3 = 0 :=
  thm_2d13_i p a b c (by omega)

/-- Part (ii) for $[1, 3]_p$: when $a, b < p$, $0 < c < p$, and $a + b + 2c \ge 3p - 1$, we have
$\bar S(a, b, c; 1, 3) =
  \frac{(2c - 1 - p)!}{(c - 1)!}
  \frac{a!\,(a + c - p)!\,b!\,(b + c - p)!}{(a + b + c - 2p + 1)!\,(a + b + 2c - 3p + 1)!}$. -/
theorem thm_2d13_ii (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p)
    (hdeg : 3 * p - 1 ≤ a + b + 2 * c) :
    fpSelberg2D p a b c 1 3 =
      ((((2 * c - 1 - p)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
        ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
            ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
          ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
            (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p))) := by
  have hp_odd : p ≠ 2 := by
    intro h
    subst h
    omega
  have h2cp : p < 2 * c := by omega
  have hac : p < a + c := by omega
  have hbc : p < b + c := by omega
  set δ := a + b + 2 * c + 1 - 3 * p
  have hden := step_down_den_ne_zero (p := p) (a := a) (b := b) (c := c) (d := δ)
    (k₁ := 2) (k₂ := 3) (by omega) (by omega) (by omega) (by omega)
  have hstep := fpSelberg2D_step_down_a p a b c 1 3 δ hp_odd le_rfl (by omega) (by omega) hden
  have hbase :
      fpSelberg2D p (a - δ) b c 1 3 =
        (-1 : ZMod p) ^ (b + 1) *
          ((((a - δ)! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) /
            (((2 * p - 2 * c)! : ℕ) : ZMod p)) := by
    rw [fpSelberg2D_edge_eq_beta p (a - δ) b c 1 3 (by omega), ← Polynomial.fpBetaIntegral_def,
      Polynomial.fpBetaIntegral_eq p (a - δ) b (by omega) hbp (by omega), pow_succ]
    have hsub : a - δ + b + 1 - p = 2 * p - 2 * c := by omega
    rw [hsub]
    ring
  have hcomp_2c :
      (((2 * p - 2 * c)! : ℕ) : ZMod p) * (((2 * c - 1 - p)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (2 * c - p) := by
    rw [mul_comm]
    have h := ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p)
      (a := 2 * c - 1 - p) (b := 2 * p - 2 * c) (by omega)
    have hexp : 2 * c - 1 - p + 1 = 2 * c - p := by omega
    rwa [hexp] at h
  have hneg_2cp : (-1 : ZMod p) ^ (2 * c - p) = -1 := by
    have hppow : (-1 : ZMod p) ^ p = -1 := zmod_neg_one_pow_prime_odd p hp_odd
    have hmul : (-1 : ZMod p) ^ (2 * c - p) * (-1 : ZMod p) ^ p = 1 := by
      rw [← pow_add, show 2 * c - p + p = 2 * c by omega, pow_mul, neg_one_sq, one_pow]
    rw [hppow] at hmul
    linear_combination -hmul
  have h2p2c_ne : (((2 * p - 2 * c)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hinv_2c : ((((2 * p - 2 * c)! : ℕ) : ZMod p))⁻¹ = -(((2 * c - 1 - p)! : ℕ) : ZMod p) := by
    rw [hneg_2cp] at hcomp_2c
    have hmul := congrArg (· * ((((2 * p - 2 * c)! : ℕ) : ZMod p))⁻¹) hcomp_2c
    rw [mul_right_comm, mul_inv_cancel₀ h2p2c_ne, one_mul] at hmul
    linear_combination hmul
  have hcomp_ac :
      (((a - δ + c - p)! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ (a - δ + c - p + 1) :=
    ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p)
      (a := a - δ + c - p) (b := b + c - p) (by omega)
  have hcomp_c :
      (((a - δ + b + c + 1 - 2 * p)! : ℕ) : ZMod p) * (((c - 1)! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ c := by
    rw [mul_comm]
    have h := ZMod.factorial_mul_factorial_eq_neg_one_pow (p := p)
      (a := c - 1) (b := a - δ + b + c + 1 - 2 * p) (by omega)
    have hc1 : c - 1 + 1 = c := Nat.sub_add_cancel hc0
    rwa [hc1] at h
  have hprod_split :
      (∏ i ∈ Finset.Icc 1 δ,
          (((a + 1 - i : ℕ) : ZMod p) * ((a + c + 1 - i : ℕ) : ZMod p)) /
            (((a + b + c + 2 - i : ℕ) : ZMod p) *
              ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) =
        ((∏ i ∈ Finset.Icc 1 δ, ((a + 1 - i : ℕ) : ZMod p)) *
            (∏ i ∈ Finset.Icc 1 δ, ((a + c + 1 - i : ℕ) : ZMod p))) /
          ((∏ i ∈ Finset.Icc 1 δ, ((a + b + c + 2 - i : ℕ) : ZMod p)) *
            (∏ i ∈ Finset.Icc 1 δ, ((a + b + 2 * c + 2 - i : ℕ) : ZMod p))) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hn1 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + 1 - i : ℕ) : ZMod p)) =
        ((a ! : ℕ) : ZMod p) / (((a - δ)! : ℕ) : ZMod p) :=
    ZMod.prod_Icc_cast_sub_eq_factorial_div (by omega) hap
  have hn2 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + c + 1 - i : ℕ) : ZMod p)) =
        (((a + c - p)! : ℕ) : ZMod p) / (((a - δ + c - p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_mul_prime (p := p) (a := a + c) (k := δ) (m := 1)
      (by omega) (by omega)
    rw [hres]
    have hs1 : a + c - 1 * p = a + c - p := by omega
    have hs2 : a + c - δ - 1 * p = a - δ + c - p := by omega
    rw [hs1, hs2]
  have hd1 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + b + c + 2 - i : ℕ) : ZMod p)) =
        (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) /
          (((a - δ + b + c + 1 - 2 * p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_succ_mul_prime (p := p) (n := a + b + c + 1) (d := δ) (m := 2)
      (by omega) (by omega)
    have hs2 : a + b + c + 1 - δ - 2 * p = a - δ + b + c + 1 - 2 * p := by omega
    rwa [hs2] at hres
  have hd2 :
      (∏ i ∈ Finset.Icc 1 δ, ((a + b + 2 * c + 2 - i : ℕ) : ZMod p)) =
        (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p) := by
    have hres := prod_Icc_cast_sub_succ_mul_prime (p := p) (n := a + b + 2 * c + 1) (d := δ)
      (m := 3) (by omega) (by omega)
    have hs2 : a + b + 2 * c + 1 - δ - 3 * p = 0 := by omega
    rw [hs2, Nat.factorial_zero, Nat.cast_one, div_one] at hres
    exact hres
  have ha0_ne : (((a - δ)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hac0_ne : (((a - δ + c - p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hden0_ne : (((a - δ + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hc1_ne : (((c - 1)! : ℕ) : ZMod p) ≠ 0 := ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd1_ne : (((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hd2_ne : (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p) ≠ 0 :=
    ZMod.factorial_cast_ne_zero_of_lt (by omega)
  have hinv_ac : ((((a - δ + c - p)! : ℕ) : ZMod p))⁻¹ =
      (-1 : ZMod p) ^ (a - δ + c - p + 1) * (((b + c - p)! : ℕ) : ZMod p) := by
    have h1 : ((((a - δ + c - p)! : ℕ) : ZMod p))⁻¹ =
        (((b + c - p)! : ℕ) : ZMod p) / (-1 : ZMod p) ^ (a - δ + c - p + 1) := by
      rw [eq_div_iff (pow_ne_zero _ (by norm_num : (-1 : ZMod p) ≠ 0)), ← hcomp_ac,
        inv_mul_cancel_left₀ hac0_ne]
    have hpow_inv : (((-1 : ZMod p) ^ (a - δ + c - p + 1)))⁻¹ =
        (-1 : ZMod p) ^ (a - δ + c - p + 1) := by
      refine inv_eq_of_mul_eq_one_left ?_
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1, div_eq_mul_inv, hpow_inv, mul_comm]
  have hsub_sign :
      (-1 : ZMod p) ^ (b + 1) * (-(-1 : ZMod p) ^ (a - δ + c - p + 1) * (-1 : ZMod p) ^ c) = 1 := by
    have hppow : (-1 : ZMod p) ^ p = -1 := zmod_neg_one_pow_prime_odd p hp_odd
    obtain ⟨k, hk⟩ := hp.out.eq_two_or_odd'.resolve_left hp_odd
    have hneg : (-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a - δ + c - p + 1) *
        (-1 : ZMod p) ^ c = (-1 : ZMod p) ^ p := by
      rw [← pow_add, ← pow_add]
      have ha_sub_c : a - δ + c - p = 2 * p - 1 - b - c := by omega
      rw [ha_sub_c]
      exact zmod_neg_one_pow_eq_of_mod_two (by omega)
    rw [hppow] at hneg
    calc
      (-1 : ZMod p) ^ (b + 1) * (-(-1 : ZMod p) ^ (a - δ + c - p + 1) * (-1 : ZMod p) ^ c)
        = -((-1 : ZMod p) ^ (b + 1) * (-1 : ZMod p) ^ (a - δ + c - p + 1) * (-1 : ZMod p) ^ c) := by
          ring
      _ = -(-1 : ZMod p) := by rw [hneg]
      _ = 1 := neg_neg 1
  have hden0_eq : (((a - δ + b + c + 1 - 2 * p)! : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ c / (((c - 1)! : ℕ) : ZMod p) := by
    rw [eq_div_iff hc1_ne, hcomp_c]
  have hd2_def : (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p) = ((δ ! : ℕ) : ZMod p) := rfl
  have hδ_ne : ((δ ! : ℕ) : ZMod p) ≠ 0 := hd2_ne
  rw [hstep, hbase, hprod_split, hn1, hn2, hd1, hd2, hd2_def]
  rw [div_eq_mul_inv (((a - δ)! : ℕ) * ((b ! : ℕ) : ZMod p)), hinv_2c,
    div_eq_mul_inv (((a + c - p)! : ℕ) : ZMod p), hinv_ac, hden0_eq]
  field_simp
  calc
    -((-1 : ZMod p) ^ (b + 1) * ((b ! : ℕ) : ZMod p) * (((2 * c - 1 - p)! : ℕ) : ZMod p) *
        ((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
        (-1 : ZMod p) ^ (a - δ + c - p + 1) * (((b + c - p)! : ℕ) : ZMod p) *
        (-1 : ZMod p) ^ c)
      = ((-1 : ZMod p) ^ (b + 1) * (-(-1 : ZMod p) ^ (a - δ + c - p + 1) * (-1 : ZMod p) ^ c)) *
          ((((2 * c - 1 - p)! : ℕ) : ZMod p) * ((a ! : ℕ) : ZMod p) *
            (((a + c - p)! : ℕ) : ZMod p) * ((b ! : ℕ) : ZMod p) *
            (((b + c - p)! : ℕ) : ZMod p)) := by ring
    _ = _ := by rw [hsub_sign, one_mul]; ring

/-- Complete classification of $\bar S(a, b, c; 1, 3)$ for $a, b < p$ and $0 < c < p$, combining
degree-vanishing when $a + b + 2c < 3p - 1$ (in particular when $2c < p$) and the closed
factorial evaluation when $3p - 1 \le a + b + 2c$. -/
theorem thm_2d13 (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hc0 : 0 < c) (hcp : c < p) :
    (a + b + 2 * c < 3 * p - 1 → selbergInt2D p a b c 1 3 = 0) ∧
    (2 * c < p → selbergInt2D p a b c 1 3 = 0) ∧
    (3 * p - 1 ≤ a + b + 2 * c →
      fpSelberg2D p a b c 1 3 =
        ((((2 * c - 1 - p)! : ℕ) : ZMod p) / (((c - 1)! : ℕ) : ZMod p)) *
          ((((a ! : ℕ) : ZMod p) * (((a + c - p)! : ℕ) : ZMod p) *
              ((b ! : ℕ) : ZMod p) * (((b + c - p)! : ℕ) : ZMod p)) /
            ((((a + b + c + 1 - 2 * p)! : ℕ) : ZMod p) *
              (((a + b + 2 * c + 1 - 3 * p)! : ℕ) : ZMod p)))) :=
  ⟨fun hlt ↦ thm_2d13_i p a b c hlt,
   fun h2c ↦ selbergInt2D_one_three_eq_zero_of_two_mul_lt p a b c hap hbp h2c,
   fun hge ↦ thm_2d13_ii p a b c hap hbp hc0 hcp hge⟩

/-- Vanishing of $\bar S(a, b, c; 2, 3)$ for all $a, b, c < p$. -/
theorem thm_2d23 (p a b c : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p) :
    fpSelberg2D p a b c 2 3 = 0 := by
  by_cases hlt : a + b + 2 * c < 3 * p - 1
  · rw [fpSelberg2D_def]
    have h0 : selbergInt2D p a b c 2 3 = 0 := by
      rw [selbergInt2D_def, selbergMasterPoly2D_def]
      refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![2, 3] (i := 1) ?_
      refine lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le (R := ℤ) 2 a b c 1) ?_
      change a + b + (2 * 2 - 2) * c < ![2, 3] (1 : Fin 2) * p - 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      omega
    rw [h0, Int.cast_zero]
  · have hdeg : 3 * p - 1 ≤ a + b + 2 * c := by omega
    have hp_odd : p ≠ 2 := by
      intro h
      subst h
      omega
    have h2cp : p < 2 * c := by omega
    set δ := a + b + 2 * c + 1 - 3 * p
    have hden := step_down_den_ne_zero (p := p) (a := a) (b := b) (c := c) (d := δ)
      (k₁ := 2) (k₂ := 3) (by omega) (by omega) (by omega) (by omega)
    have hstep := fpSelberg2D_step_down_a p a b c 2 3 δ hp_odd
      (by decide) (by decide) (by omega) hden
    have hbase : fpSelberg2D p (a - δ) b c 2 3 = 0 := by
      rw [fpSelberg2D_edge_eq_beta p (a - δ) b c 2 3 (by omega),
        Polynomial.fpIntegral_two_X_pow_one_sub_pow_eq_zero_of_add_lt p (a - δ) b (by omega),
        mul_zero]
    rw [hbase, zero_mul] at hstep
    exact hstep

/-- Vanishing of $\bar S(a, b, c; l_1, l_2)$ whenever $a, b, c < p$, $1 \le l_1 \le l_2$,
and $(l_1, l_2) \notin \{(1, 1), (2, 2), (1, 2), (1, 3)\}$. -/
theorem thm_2dl1l2 (p a b c l₁ l₂ : ℕ) [hp : Fact p.Prime]
    (hap : a < p) (hbp : b < p) (hcp : c < p)
    (hl₁ : 1 ≤ l₁) (hle : l₁ ≤ l₂)
    (hnot : (l₁, l₂) ≠ (1, 1) ∧ (l₁, l₂) ≠ (2, 2) ∧ (l₁, l₂) ≠ (1, 2) ∧ (l₁, l₂) ≠ (1, 3)) :
    fpSelberg2D p a b c l₁ l₂ = 0 := by
  rcases lt_or_ge l₂ 4 with hl₂_lt | hl₂_ge
  · have hl₁_cases : l₁ = 1 ∨ l₁ = 2 ∨ l₁ = 3 := by omega
    have hl₂_cases : l₂ = 1 ∨ l₂ = 2 ∨ l₂ = 3 := by omega
    rcases hl₂_cases with rfl | rfl | rfl
    · have : l₁ = 1 := by omega
      subst this
      exact False.elim (hnot.1 rfl)
    · rcases hl₁_cases with rfl | rfl | rfl
      · exact False.elim (hnot.2.2.1 rfl)
      · exact False.elim (hnot.2.1 rfl)
      · exfalso; omega
    · rcases hl₁_cases with rfl | rfl | rfl
      · exact False.elim (hnot.2.2.2 rfl)
      · exact thm_2d23 p a b c hap hbp hcp
      · rw [fpSelberg2D_def]
        have h33 : selbergInt2D p a b c 3 3 = 0 := by
          rw [selbergInt2D_def, selbergMasterPoly2D_def]
          refine MvPolynomial.fpIntegral_eq_zero_of_totalDegree_lt p ![3, 3] ?_
          refine lt_of_le_of_lt (MvPolynomial.totalDegree_selbergMasterPoly_le (R := ℤ) 2 a b c) ?_
          rw [Fin.sum_univ_two]
          change _ < (![3, 3] : Fin 2 → ℕ) 0 * p - 1 + (![3, 3] (1 : Fin 2) * p - 1)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          omega
        rw [h33, Int.cast_zero]
  · rw [fpSelberg2D_def]
    have h4 : selbergInt2D p a b c l₁ l₂ = 0 := by
      rw [selbergInt2D_def, selbergMasterPoly2D_def]
      refine MvPolynomial.fpIntegral_eq_zero_of_degreeOf_lt p ![l₁, l₂] (i := 1) ?_
      refine lt_of_le_of_lt (MvPolynomial.degreeOf_selbergMasterPoly_le (R := ℤ) 2 a b c 1) ?_
      change a + b + (2 * 2 - 2) * c < ![l₁, l₂] (1 : Fin 2) * p - 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hlp : 4 * p ≤ l₂ * p := Nat.mul_le_mul_right p hl₂_ge
      omega
    rw [h4, Int.cast_zero]

end HigherCycles

section Examples

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelberg2D 5 1 4 2 1 2 = 1 := by
  intro _
  rw [lem_12_iii_left 5 1 4 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]
  rw [show (144 : ZMod 5) / 6 = 4 by rw [div_eq_iff (by decide)]; decide]
  decide

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelberg2D 5 4 2 2 1 2 = 3 := by
  intro _
  rw [thm_2d12_ii 5 4 2 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]
  rw [show (1152 : ZMod 5) / 24 = 3 by rw [div_eq_iff (by decide)]; decide]
  decide

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    fpSelberg2D 5 4 4 3 1 3 = 1 := by
  intro _
  rw [thm_2d13_ii 5 4 4 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]
  rw [show ((2304 : ZMod 5) / 2) = 2 by
    rw [div_eq_iff (by decide : (2 : ZMod 5) ≠ 0)]
    decide]
  rw [show (2 : ZMod 5)⁻¹ = 3 by
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by decide)]
  decide

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelberg2D 7 6 6 6 1 3 = 1 := by
  intro _
  rw [thm_2d13_ii 7 6 6 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
  norm_num [Nat.factorial]
  rw [show (24 : ZMod 7) / 120 = 3 by rw [div_eq_iff (by decide)]; decide]
  rw [show (7464960000 : ZMod 7) / 2880 = 5 by rw [div_eq_iff (by decide)]; decide]
  decide

example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    fpSelberg2D 7 6 6 6 2 3 = 0 := by
  intro _
  exact thm_2d23 7 6 6 6 (by decide) (by decide) (by decide)

end Examples

end Papers.arxiv_2409_08442
