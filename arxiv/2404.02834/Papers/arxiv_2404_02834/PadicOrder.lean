module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $p$-adic Orders of Hypergeometric Coefficients and Zig-Zag Heights

This module formalizes the $p$-adic valuation and fractional-part machinery of Section 3 (together
with the hypergeometric parameter list construction from Section 2) of Long and Yang,
*Hodge numbers of hypergeometric data* (`arXiv:2404.02834`).

## Main declarations

- `Papers.«arxiv-2404.02834».firstPadicDigit`, `Papers.«arxiv-2404.02834».ratToPadicInt`,
  `Papers.«arxiv-2404.02834».firstPadicDigit_neg_nat_div`,
  `Papers.«arxiv-2404.02834».firstPadicDigit_neg_rat`:
  first base-$p$ digit $[a]_0$ of $a \in \mathbb{Z}_p$ and exact evaluation $[-c/d]_0 = c(p-1)/d$
  when $p \equiv 1 \pmod{d}$.
- `Papers.«arxiv-2404.02834».padicValRat_ratPochhammer_eq_ite`,
  `Papers.«arxiv-2404.02834».padicValRat_ratPochhammer_eq_neg_floor`:
  $p$-adic valuation $\mathrm{ord}_p (a)_k = -\lfloor a - k/(p-1) \rfloor$ for $a \in (0, 1]$
  and $1 \le k < p$.
- `Papers.«arxiv-2404.02834».hypergeomCoeff`,
  `Papers.«arxiv-2404.02834».padicValRat_hypergeomCoeff`,
  `Papers.«arxiv-2404.02834».padicValRat_hypergeomCoeff_pred_prime`:
  the hypergeometric coefficient ratio $A_{HD}(k)$, its general $p$-adic order formula, and its
  specialization at $k = p - 1$.
- `Papers.«arxiv-2404.02834».taggedZigZagHeight`,
  `Papers.«arxiv-2404.02834».sortedCombinedList`,
  `Papers.«arxiv-2404.02834».taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add`,
  `Papers.«arxiv-2404.02834».taggedZigZagHeight_eq_padicValRat_mul_pred_prime`:
  step-function identity relating the zig-zag height $\Phi_{HD}(i)$ to
  $\mathrm{ord}_p A_{HD}(k) + r$.
- `Papers.«arxiv-2404.02834».fract_add_fract_neg_cases`,
  `Papers.«arxiv-2404.02834».rat_fract_add_fract_neg`,
  `Papers.«arxiv-2404.02834».fract_mul_natCast_eq_sum_Icc`:
  fractional-part reflection identity $\{r\} + \{-r\}$ and Hermite's fractional-part identity.
- `Papers.«arxiv-2404.02834».alphaList`, `Papers.«arxiv-2404.02834».betaList`,
  `Papers.«arxiv-2404.02834».padicValRat_hypergeomCoeff_gamma_mul_pred_prime`:
  hypergeometric parameter lists from a Gamma vector and the fractional-part valuation formula
  $\mathrm{ord}_p A_{HD_\Gamma}(\mu(p - 1)) = s - r + \sum \{-\mu p_i\} - \sum \{-\mu q_j\}$.

## Source correspondence

- `Hodge-arxiv.tex`, §2–§3:
  - `\label{eq:HD-G}`, `\label{eq:nb}`: `alphaList`, `betaList`, `count_alphaList_eq_card_filter`.
  - `\label{eq:mu}`, `\label{eq:Phi}`: `sortedCombinedList`, `taggedZigZagHeight`.
  - `\label{eq:0-digit}`: `firstPadicDigit`, `firstPadicDigit_neg_nat_div`,
    `firstPadicDigit_neg_rat`.
  - `\label{eq:(a)k-porder}`: `padicValRat_ratPochhammer_eq_ite`,
    `padicValRat_ratPochhammer_eq_neg_floor`.
  - `\label{eq:AHD(k)}`, `\label{eq:ordpA}`: `hypergeomCoeff`, `padicValRat_hypergeomCoeff`,
    `padicValRat_hypergeomCoeff_pred_prime`.
  - `\label{prop:1}` (`\label{eq:Phi-A}`, `\label{eq:ordpA-Phi}`):
    `taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add`,
    `taggedZigZagHeight_eq_padicValRat_mul_pred_prime`.
  - `\label{eq:fracsum}`, `\label{eq:fr}`: `fract_add_fract_neg_cases`,
    `rat_fract_add_fract_neg`, `fract_mul_natCast_eq_sum_Icc`.
  - `\label{lem:1.1}` (`\label{eq:p-ord-mu(p-1)}`):
    `padicValRat_hypergeomCoeff_gamma_mul_pred_prime`.

## Formalization notes

Minor typos in the source LaTeX (swapped index variables in
the displayed definition of $\alpha$ in Section 2 and reversed signs inside the floor terms in the
intermediate line of the proof of `\label{lem:1.1}`) are bypassed directly in the formalization.
-/

@[expose] public section

namespace Papers.arxiv_2404_02834

/-! ### First $p$-adic Digit and Rising Pochhammer Valuations -/

section FirstPadicDigit

variable (p : ℕ) [hp : Fact p.Prime]

/-- The first base-$p$ digit $[a]_0 \in \{0, \dots, p - 1\}$ of a $p$-adic integer
$a \in \mathbb{Z}_p$, given by its $0$-th canonical base-$p$ digit `a.digit 0`. -/
noncomputable def firstPadicDigit (a : ℤ_[p]) : ℕ :=
  a.digit 0

/-- Definitional unfolding of `firstPadicDigit`. -/
theorem firstPadicDigit_def (a : ℤ_[p]) : firstPadicDigit p a = a.digit 0 :=
  rfl

/-- The first base-$p$ digit equals the level-$1$ truncation `a.appr 1`. -/
theorem firstPadicDigit_eq_appr_one (a : ℤ_[p]) : firstPadicDigit p a = a.appr 1 :=
  PadicInt.digit_zero a

/-- Every first base-$p$ digit is strictly less than $p$. -/
theorem firstPadicDigit_lt (a : ℤ_[p]) : firstPadicDigit p a < p :=
  PadicInt.digit_lt a 0

/-- A $p$-adic integer $a$ is congruent to its first base-$p$ digit modulo $p$ in $\mathbb{Z}_p$. -/
theorem dvd_sub_firstPadicDigit (a : ℤ_[p]) :
    (p : ℤ_[p]) ∣ a - (firstPadicDigit p a : ℤ_[p]) := by
  rw [firstPadicDigit_eq_appr_one]
  simpa using PadicInt.dvd_sub_appr a 1

/-- Uniqueness characterization of `firstPadicDigit`: $d = [a]_0$ if and only if $d < p$ and
$p \mid a - d$ in $\mathbb{Z}_p$. -/
theorem firstPadicDigit_eq_iff (a : ℤ_[p]) (d : ℕ) :
    firstPadicDigit p a = d ↔ d < p ∧ (p : ℤ_[p]) ∣ a - (d : ℤ_[p]) := by
  refine ⟨fun h ↦ h ▸ ⟨firstPadicDigit_lt p a, dvd_sub_firstPadicDigit p a⟩, fun ⟨hd, hdvd⟩ ↦ ?_⟩
  have hdiff : (p : ℤ_[p]) ∣ (d : ℤ_[p]) - (firstPadicDigit p a : ℤ_[p]) := by
    simpa [sub_sub_sub_cancel_left] using (dvd_sub_firstPadicDigit p a).sub hdvd
  have hmod : (d : ZMod p) = (firstPadicDigit p a : ZMod p) := by
    rw [← sub_eq_zero]
    simpa using (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdiff
  have hval := congrArg ZMod.val hmod
  rw [ZMod.val_natCast_of_lt hd, ZMod.val_natCast_of_lt (firstPadicDigit_lt p a)] at hval
  exact hval.symm

/-- Determining `firstPadicDigit p a` from $d < p$ and $p \mid a - d$ in $\mathbb{Z}_p$. -/
theorem firstPadicDigit_eq_of_lt_of_dvd_sub {a : ℤ_[p]} {d : ℕ} (hd : d < p)
    (hdvd : (p : ℤ_[p]) ∣ a - (d : ℤ_[p])) : firstPadicDigit p a = d :=
  (firstPadicDigit_eq_iff p a d).mpr ⟨hd, hdvd⟩

/-- Two $p$-adic integers congruent modulo $p$ have the same first base-$p$ digit. -/
theorem firstPadicDigit_eq_of_dvd_sub {a b : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a - b) :
    firstPadicDigit p a = firstPadicDigit p b := by
  refine firstPadicDigit_eq_of_lt_of_dvd_sub p (firstPadicDigit_lt p b) ?_
  simpa [sub_add_sub_cancel] using h.add (dvd_sub_firstPadicDigit p b)

/-- The first base-$p$ digit of $0 \in \mathbb{Z}_p$ is $0$. -/
@[simp, grind =]
theorem firstPadicDigit_zero : firstPadicDigit p (0 : ℤ_[p]) = 0 :=
  PadicInt.zero_digit 0

/-- The first base-$p$ digit of $-1 \in \mathbb{Z}_p$ is $p - 1$. -/
@[simp, grind =]
theorem firstPadicDigit_neg_one : firstPadicDigit p (-1 : ℤ_[p]) = p - 1 :=
  PadicInt.neg_one_digit 0

/-- The first base-$p$ digit of a natural number $n \in \mathbb{Z}_p$ is $n \bmod p$. -/
@[simp, grind =]
theorem firstPadicDigit_natCast (n : ℕ) : firstPadicDigit p (n : ℤ_[p]) = n % p := by
  rw [firstPadicDigit_eq_appr_one, PadicInt.appr_natCast, pow_one]

/-- Canonical lift into $\mathbb{Z}_p$ of a rational number $q \in \mathbb{Q}$ whose reduced
denominator is not divisible by $p$. -/
noncomputable def ratToPadicInt (q : ℚ) (hq : ¬ p ∣ q.den) : ℤ_[p] :=
  Padic.lift (q : ℚ_[p]) (Padic.norm_rat_le_one hq)

/-- Definitional unfolding of `ratToPadicInt`. -/
theorem ratToPadicInt_def (q : ℚ) (hq : ¬ p ∣ q.den) :
    ratToPadicInt p q hq = Padic.lift (q : ℚ_[p]) (Padic.norm_rat_le_one hq) :=
  rfl

/-- Coercion of `ratToPadicInt p q hq` to $\mathbb{Q}_p$ equals `(q : ℚ_[p])`. -/
@[simp, grind =]
theorem coe_ratToPadicInt (q : ℚ) (hq : ¬ p ∣ q.den) :
    ((ratToPadicInt p q hq : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]) :=
  rfl

variable {p}

private lemma dvd_sub_one_of_modEq_one {d : ℕ} (hmod : p ≡ 1 [MOD d]) : d ∣ p - 1 :=
  (Nat.modEq_iff_dvd' hp.out.pos).mp hmod.symm

private lemma pos_of_modEq_one {d : ℕ} (hmod : p ≡ 1 [MOD d]) : 0 < d := by
  by_contra h
  have hd0 : d = 0 := by omega
  subst hd0
  have hdvd := dvd_sub_one_of_modEq_one hmod
  rw [zero_dvd_iff] at hdvd
  have := hp.out.one_lt
  omega

private lemma lt_of_modEq_one {d : ℕ} (hmod : p ≡ 1 [MOD d]) : d < p := by
  have hdvd := dvd_sub_one_of_modEq_one hmod
  have hle : d ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) hdvd
  have hpos := hp.out.pos
  omega

private lemma not_dvd_of_modEq_one {d : ℕ} (hmod : p ≡ 1 [MOD d]) : ¬ p ∣ d := by
  intro hpd
  have hpos := pos_of_modEq_one hmod
  have hle := Nat.le_of_dvd hpos hpd
  have hlt := lt_of_modEq_one hmod
  omega

private lemma coprime_of_modEq_one {d : ℕ} (hmod : p ≡ 1 [MOD d]) : p.Coprime d :=
  hp.out.coprime_iff_not_dvd.mpr (not_dvd_of_modEq_one hmod)

/-- First $p$-adic digit formula for negative rationals $-c/d$: if $c \le d$ and
$p \equiv 1 \pmod{d}$, then any $x \in \mathbb{Z}_p$ representing $-c/d \in \mathbb{Q}_p$ satisfies
$[x]_0 = c(p - 1) / d$. -/
theorem firstPadicDigit_neg_nat_div {c d : ℕ} (hc : c ≤ d) (hmod : p ≡ 1 [MOD d])
    {x : ℤ_[p]} (hx : (x : ℚ_[p]) = (-((c : ℚ) / (d : ℚ)) : ℚ_[p])) :
    firstPadicDigit p x = c * (p - 1) / d := by
  have hd_pos : 0 < d := pos_of_modEq_one hmod
  have hdvd : d ∣ p - 1 := dvd_sub_one_of_modEq_one hmod
  let digitVal : ℕ := c * ((p - 1) / d)
  have hdigitEq : c * (p - 1) / d = digitVal := Nat.mul_div_assoc c hdvd
  have hdigit_lt : digitVal < p := by
    have hmul : digitVal ≤ d * ((p - 1) / d) := Nat.mul_le_mul_right _ hc
    rw [Nat.mul_div_cancel' hdvd] at hmul
    exact lt_of_le_of_lt hmul (Nat.sub_lt hp.out.pos one_pos)
  have hd_mul_digit : d * digitVal = c * (p - 1) := by
    calc d * digitVal = c * (d * ((p - 1) / d)) := by dsimp [digitVal]; ring
      _ = c * (p - 1) := by rw [Nat.mul_div_cancel' hdvd]
  have hdx : (d : ℤ_[p]) * x = -(c : ℤ_[p]) := by
    apply PadicInt.coe_inj.mp
    push_cast
    rw [hx]
    have hrat : (d : ℚ) * (-((c : ℚ) / (d : ℚ))) = -(c : ℚ) := by
      have hdq0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hdq0]
    exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hrat
  have hd_mul_sub : (d : ℤ_[p]) * (x - (digitVal : ℤ_[p])) = -(c : ℤ_[p]) * (p : ℤ_[p]) := by
    have hmul_cast : (d : ℤ_[p]) * (digitVal : ℤ_[p]) = (c : ℤ_[p]) * ((p : ℤ_[p]) - 1) := by
      have hnat : ((d * digitVal : ℕ) : ℤ_[p]) = ((c * (p - 1) : ℕ) : ℤ_[p]) := by
        rw [hd_mul_digit]
      push_cast [Nat.cast_sub hp.out.pos] at hnat
      exact hnat
    calc (d : ℤ_[p]) * (x - (digitVal : ℤ_[p]))
        = (d : ℤ_[p]) * x - (d : ℤ_[p]) * (digitVal : ℤ_[p]) := by ring
      _ = -(c : ℤ_[p]) - (c : ℤ_[p]) * ((p : ℤ_[p]) - 1) := by rw [hdx, hmul_cast]
      _ = -(c : ℤ_[p]) * (p : ℤ_[p]) := by ring
  obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (coprime_of_modEq_one hmod))
  have hdvd_p : (p : ℤ_[p]) ∣ x - (digitVal : ℤ_[p]) := by
    refine ⟨-(c : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ), ?_⟩
    have hu_sub : (u : ℤ_[p]) * (x - (digitVal : ℤ_[p])) = -(c : ℤ_[p]) * (p : ℤ_[p]) := by
      rw [hu]; exact hd_mul_sub
    calc x - (digitVal : ℤ_[p])
        = (u⁻¹ : ℤ_[p]ˣ) * ((u : ℤ_[p]) * (x - (digitVal : ℤ_[p]))) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : ℤ_[p]ˣ) * (-(c : ℤ_[p]) * (p : ℤ_[p])) := by rw [hu_sub]
      _ = (p : ℤ_[p]) * (-(c : ℤ_[p]) * (u⁻¹ : ℤ_[p]ˣ)) := by ring
  rw [hdigitEq]
  exact firstPadicDigit_eq_of_lt_of_dvd_sub p hdigit_lt hdvd_p

/-- Alternative form $[-c/d]_0 = (cp - c) / d$ of the first $p$-adic digit formula. -/
theorem firstPadicDigit_neg_nat_div_eq_sub {c d : ℕ} (hc : c ≤ d) (hmod : p ≡ 1 [MOD d])
    {x : ℤ_[p]} (hx : (x : ℚ_[p]) = (-((c : ℚ) / (d : ℚ)) : ℚ_[p])) :
    firstPadicDigit p x = (c * p - c) / d := by
  rw [firstPadicDigit_neg_nat_div hc hmod hx, Nat.mul_sub_one]

/-- Rational form of the first $p$-adic digit formula: for $a \in \mathbb{Q} \cap [0, 1]$ with
$p \equiv 1 \pmod{a.\mathrm{den}}$, any $x \in \mathbb{Z}_p$ representing $-a \in \mathbb{Q}_p$
satisfies $[x]_0 = a \cdot (p - 1)$ in $\mathbb{Q}$. -/
theorem firstPadicDigit_neg_rat {a : ℚ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hmod : p ≡ 1 [MOD a.den]) {x : ℤ_[p]} (hx : (x : ℚ_[p]) = (-a : ℚ_[p])) :
    (firstPadicDigit p x : ℚ) = a * ((p : ℚ) - 1) := by
  have ha_num_nonneg : 0 ≤ a.num := Rat.num_nonneg.mpr ha₀
  let c : ℕ := a.num.toNat
  have hc_cast : (c : ℚ) = (a.num : ℚ) := by
    dsimp [c]; exact_mod_cast Int.toNat_of_nonneg ha_num_nonneg
  have hc_le : c ≤ a.den := by
    have hd_pos : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
    have h1 : (a.num : ℚ) / (a.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using ha₁
    have h2 : a.num ≤ (a.den : ℤ) := by exact_mod_cast (div_le_one hd_pos).mp h1
    omega
  have hx' : (x : ℚ_[p]) = (-((c : ℚ) / (a.den : ℚ)) : ℚ_[p]) := by
    rw [hx, hc_cast, ← Rat.cast_div, Rat.num_div_den]
  have hd := firstPadicDigit_neg_nat_div hc_le hmod hx'
  have hdvd : a.den ∣ p - 1 := dvd_sub_one_of_modEq_one hmod
  have hmul_nat : a.den * (c * ((p - 1) / a.den)) = c * (p - 1) := by
    calc a.den * (c * ((p - 1) / a.den)) = c * (a.den * ((p - 1) / a.den)) := by ring
      _ = c * (p - 1) := by rw [Nat.mul_div_cancel' hdvd]
  have hmulQ : (a.den : ℚ) * ((c * ((p - 1) / a.den) : ℕ) : ℚ) = (c : ℚ) * ((p : ℚ) - 1) := by
    have h1 := congrArg (Nat.cast : ℕ → ℚ) hmul_nat
    simpa [Nat.cast_sub hp.out.pos] using h1
  rw [hd, Nat.mul_div_assoc c hdvd]
  calc ((c * ((p - 1) / a.den) : ℕ) : ℚ)
      = ((a.den : ℚ) * ((c * ((p - 1) / a.den) : ℕ) : ℚ)) / (a.den : ℚ) := by
          rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a.den_ne_zero)]
    _ = ((c : ℚ) * ((p : ℚ) - 1)) / (a.den : ℚ) := by rw [hmulQ]
    _ = a * ((p : ℚ) - 1) := by rw [hc_cast, mul_div_right_comm, Rat.num_div_den]

/-- Natural-number form of `firstPadicDigit_neg_rat` for `ratToPadicInt`. -/
theorem firstPadicDigit_ratToPadicInt_neg {a : ℚ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hmod : p ≡ 1 [MOD a.den]) (hq : ¬ p ∣ (-a).den) :
    firstPadicDigit p (ratToPadicInt p (-a) hq) = a.num.toNat * (p - 1) / a.den := by
  have ha_num_nonneg : 0 ≤ a.num := Rat.num_nonneg.mpr ha₀
  have hc_le : a.num.toNat ≤ a.den := by
    have hd_pos : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
    have h1 : (a.num : ℚ) / (a.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using ha₁
    have h2 : a.num ≤ (a.den : ℤ) := by exact_mod_cast (div_le_one hd_pos).mp h1
    omega
  refine firstPadicDigit_neg_nat_div hc_le hmod ?_
  have hc_cast : ((a.num.toNat : ℕ) : ℚ) = (a.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg ha_num_nonneg
  rw [coe_ratToPadicInt, hc_cast, Rat.cast_neg, ← Rat.cast_div, Rat.num_div_den]

private lemma ratPochhammer_pos_of_pos {a : ℚ} (ha : 0 < a) (k : ℕ) :
    0 < NumberTheory.ratPochhammer a k := by
  rw [NumberTheory.ratPochhammer_eq_prod_range]
  exact Finset.prod_pos fun j _ ↦ by positivity

private lemma ratPochhammer_ne_zero_of_pos {a : ℚ} (ha : 0 < a) (k : ℕ) :
    NumberTheory.ratPochhammer a k ≠ 0 :=
  (ratPochhammer_pos_of_pos ha k).ne'

private lemma padicValRat_ratPochhammer_eq_sum_multiplicity {a : ℚ} (ha : 0 < a)
    (hd_not_dvd : ¬ p ∣ a.den) (k : ℕ) :
    padicValRat p (NumberTheory.ratPochhammer a k) =
      ∑ j ∈ Finset.range k, (multiplicity p (a.num.toNat + a.den * j) : ℤ) := by
  let c : ℕ := a.num.toNat
  have ha_num_pos : 0 < a.num := Rat.num_pos.mpr ha
  have hc_pos : 0 < c := by dsimp [c]; omega
  have hc_cast : (c : ℚ) = (a.num : ℚ) := by
    dsimp [c]; exact_mod_cast Int.toNat_of_nonneg ha_num_pos.le
  have hprod : NumberTheory.ratPochhammer a k =
      ((∏ j ∈ Finset.range k, (c + a.den * j) : ℕ) : ℚ) / ((a.den ^ k : ℕ) : ℚ) := by
    rw [NumberTheory.ratPochhammer_eq_prod_range]
    have hcongr : ∏ j ∈ Finset.range k, (a + (j : ℚ)) =
        ∏ j ∈ Finset.range k, (((c + a.den * j : ℕ) : ℚ) / (a.den : ℚ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hd0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
      push_cast [hc_cast]
      rw [add_div, mul_div_cancel_left₀ _ hd0, Rat.num_div_den]
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      Nat.cast_prod, Nat.cast_pow]
  have hnum_ne (m : ℕ) : (∏ j ∈ Finset.range m, (c + a.den * j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by omega
  have hmul_mult (m : ℕ) :
      (multiplicity p (∏ j ∈ Finset.range m, (c + a.den * j)) : ℤ) =
        ∑ j ∈ Finset.range m, (multiplicity p (c + a.den * j) : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.multiplicity_mul (hnum_ne m) (by omega),
        Nat.cast_add, Finset.sum_range_succ, ih]
  have hden_ne : a.den ^ k ≠ 0 := pow_ne_zero k a.den_ne_zero
  have hden_not_dvd : ¬ p ∣ a.den ^ k := fun h ↦ hd_not_dvd (hp.out.dvd_of_dvd_pow h)
  rw [hprod, padicValRat.div (Nat.cast_ne_zero.mpr (hnum_ne k)) (Nat.cast_ne_zero.mpr hden_ne),
    padicValRat.of_nat, padicValRat.of_nat,
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hden_not_dvd)), Nat.cast_zero, sub_zero]
  exact hmul_mult k

/-- Exact $p$-adic valuation of $(a)_k$ for $a \in (0, 1] \cap \mathbb{Q}$ with
$p \equiv 1 \pmod{a.\mathrm{den}}$ and $k < p$: it equals $0$ when $k \le a(p - 1)$ and $1$ when
$a(p - 1) < k$. -/
theorem padicValRat_ratPochhammer_eq_ite {a : ℚ} (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (hmod : p ≡ 1 [MOD a.den]) {k : ℕ} (hk : k < p) :
    padicValRat p (NumberTheory.ratPochhammer a k) =
      if (k : ℚ) ≤ a * ((p : ℚ) - 1) then 0 else 1 := by
  have hd_not_dvd : ¬ p ∣ a.den := not_dvd_of_modEq_one hmod
  have hdvd : a.den ∣ p - 1 := dvd_sub_one_of_modEq_one hmod
  have hd_lt : a.den < p := lt_of_modEq_one hmod
  have ha_num_pos : 0 < a.num := Rat.num_pos.mpr ha₀
  let c : ℕ := a.num.toNat
  have hc_pos : 0 < c := by dsimp [c]; omega
  have hc_le : c ≤ a.den := by
    have hd_pos : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
    have h1 : (a.num : ℚ) / (a.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using ha₁
    have h2 : a.num ≤ (a.den : ℤ) := by exact_mod_cast (div_le_one hd_pos).mp h1
    omega
  let d₀ : ℕ := c * ((p - 1) / a.den)
  have hd_mul_d₀ : a.den * d₀ = c * (p - 1) := by
    calc a.den * d₀ = c * (a.den * ((p - 1) / a.den)) := by dsimp [d₀]; ring
      _ = c * (p - 1) := by rw [Nat.mul_div_cancel' hdvd]
  have hd₀_lt : d₀ < p := by
    have hmul : d₀ ≤ a.den * ((p - 1) / a.den) := Nat.mul_le_mul_right _ hc_le
    rw [Nat.mul_div_cancel' hdvd] at hmul
    have := hp.out.pos
    omega
  have hd₀_rat : (d₀ : ℚ) = a * ((p : ℚ) - 1) := by
    have hc_cast : (c : ℚ) = (a.num : ℚ) := by
      dsimp [c]; exact_mod_cast Int.toNat_of_nonneg ha_num_pos.le
    have hmulQ : (a.den : ℚ) * (d₀ : ℚ) = (c : ℚ) * ((p : ℚ) - 1) := by
      have h1 := congrArg (Nat.cast : ℕ → ℚ) hd_mul_d₀
      simpa [Nat.cast_sub hp.out.pos] using h1
    calc (d₀ : ℚ) = ((a.den : ℚ) * (d₀ : ℚ)) / (a.den : ℚ) := by
            rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr a.den_ne_zero)]
      _ = ((c : ℚ) * ((p : ℚ) - 1)) / (a.den : ℚ) := by rw [hmulQ]
      _ = a * ((p : ℚ) - 1) := by rw [hc_cast, mul_div_right_comm, Rat.num_div_den]
  have hterm (j : ℕ) (hj : j < k) :
      multiplicity p (c + a.den * j) = if j = d₀ then 1 else 0 := by
    have hj_lt_p : j < p := hj.trans hk
    have hterm_pos : 0 < c + a.den * j := by omega
    have hnot_sq : ¬ p ^ 2 ∣ c + a.den * j := by
      have h1 : c + a.den * j ≤ a.den + a.den * (p - 2) :=
        Nat.add_le_add hc_le (Nat.mul_le_mul_left _ (by omega))
      have h2 : a.den + a.den * (p - 2) = a.den * (p - 1) := by
        calc a.den + a.den * (p - 2) = a.den * (1 + (p - 2)) := by ring
          _ = a.den * (p - 1) := by have := hp.out.two_le; rw [show 1 + (p - 2) = p - 1 by omega]
      have h3 : a.den * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
      intro hd2
      have hle := Nat.le_of_dvd hterm_pos hd2
      rw [sq] at hle
      nlinarith [hp.out.two_le]
    have hdvd_iff : p ∣ c + a.den * j ↔ j = d₀ := by
      have hid : (c : ℤ) + (a.den : ℤ) * (j : ℤ) =
          (c : ℤ) * (p : ℤ) + (a.den : ℤ) * ((j : ℤ) - (d₀ : ℤ)) := by
        have hmulZ : (a.den : ℤ) * (d₀ : ℤ) = (c : ℤ) * ((p : ℤ) - 1) := by
          have h1 := congrArg (Nat.cast : ℕ → ℤ) hd_mul_d₀
          simpa [Nat.cast_sub hp.out.pos] using h1
        linarith
      constructor
      · intro hpd
        have hpdZ : (p : ℤ) ∣ (c : ℤ) + (a.den : ℤ) * (j : ℤ) := Int.natCast_dvd_natCast.mpr hpd
        rw [hid] at hpdZ
        have hpd_mul : (p : ℤ) ∣ (a.den : ℤ) * ((j : ℤ) - (d₀ : ℤ)) :=
          (dvd_add_right (dvd_mul_left (p : ℤ) (c : ℤ))).mp hpdZ
        have hcopZ : IsCoprime (p : ℤ) (a.den : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (coprime_of_modEq_one hmod)
        obtain ⟨m, hm⟩ := hcopZ.dvd_of_dvd_mul_left hpd_mul
        have hm0 : m = 0 := by nlinarith
        subst hm0
        omega
      · rintro rfl
        have : (p : ℤ) ∣ (c : ℤ) + (a.den : ℤ) * (d₀ : ℤ) := by
          rw [hid, sub_self, mul_zero, add_zero]; exact dvd_mul_left _ _
        exact Int.natCast_dvd_natCast.mp this
    by_cases hjd : j = d₀
    · rw [ite_eq_left hjd]
      have hge := one_le_multiplicity_of_dvd hterm_pos.ne' (hdvd_iff.mpr hjd)
      have hlt : multiplicity p (c + a.den * j) < 2 := by
        by_contra hge2
        push Not at hge2
        exact hnot_sq ((Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one hterm_pos.ne').mpr hge2)
      omega
    · rw [ite_eq_right hjd]
      exact Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (mt hdvd_iff.mp hjd)))
  rw [padicValRat_ratPochhammer_eq_sum_multiplicity ha₀ hd_not_dvd k]
  have hsum_nat : (∑ j ∈ Finset.range k, multiplicity p (c + a.den * j)) =
      if d₀ < k then 1 else 0 := by
    calc (∑ j ∈ Finset.range k, multiplicity p (c + a.den * j))
        = ∑ j ∈ Finset.range k, (if j = d₀ then 1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj)
      _ = if d₀ < k then 1 else 0 := by simp [Finset.sum_ite_eq', Finset.mem_range]
  have hsum_int : (∑ j ∈ Finset.range k, (multiplicity p (c + a.den * j) : ℤ)) =
      if d₀ < k then 1 else 0 := by
    rw [← Nat.cast_sum, hsum_nat]
    split_ifs <;> rfl
  rw [hsum_int, ← hd₀_rat]
  by_cases hle : k ≤ d₀
  · rw [ite_eq_right (by omega : ¬ d₀ < k), ite_eq_left (by exact_mod_cast hle : (k : ℚ) ≤ d₀)]
  · rw [ite_eq_left (by omega : d₀ < k),
      ite_eq_right (by push Not; exact_mod_cast (by omega : d₀ < k))]

/-- First-digit variant of `padicValRat_ratPochhammer_eq_ite`. -/
theorem padicValRat_ratPochhammer_eq_ite_firstPadicDigit {a : ℚ} (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (hmod : p ≡ 1 [MOD a.den]) {x : ℤ_[p]} (hx : (x : ℚ_[p]) = (-a : ℚ_[p]))
    {k : ℕ} (hk : k < p) :
    padicValRat p (NumberTheory.ratPochhammer a k) =
      if k ≤ firstPadicDigit p x then 0 else 1 := by
  rw [padicValRat_ratPochhammer_eq_ite ha₀ ha₁ hmod hk,
    ← firstPadicDigit_neg_rat ha₀.le ha₁ hmod hx]
  by_cases h : k ≤ firstPadicDigit p x
  · rw [ite_eq_left h, ite_eq_left (by exact_mod_cast h)]
  · rw [ite_eq_right h, ite_eq_right (by exact_mod_cast h)]

private lemma neg_floor_sub_div_eq_ite {a : ℚ} (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < p) :
    -⌊a - (k : ℚ) / ((p : ℚ) - 1)⌋ = if (k : ℚ) ≤ a * ((p : ℚ) - 1) then 0 else 1 := by
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk₁
  have hk_le : (k : ℚ) ≤ (p : ℚ) - 1 := by
    have hnat : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by exact_mod_cast Nat.cast_sub hp.out.pos
    rw [← hnat]
    exact_mod_cast (by omega : k ≤ p - 1)
  have hdiv_pos : 0 < (k : ℚ) / ((p : ℚ) - 1) := div_pos hk_pos hp1
  have hdiv_le : (k : ℚ) / ((p : ℚ) - 1) ≤ 1 := (div_le_one hp1).mpr hk_le
  by_cases hle : (k : ℚ) ≤ a * ((p : ℚ) - 1)
  · rw [ite_eq_left hle]
    have hfl : ⌊a - (k : ℚ) / ((p : ℚ) - 1)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨sub_nonneg.mpr ((div_le_iff₀ hp1).mpr hle), by linarith⟩
    rw [hfl, neg_zero]
  · rw [ite_eq_right hle]
    push Not at hle
    have ha_lt_div : a < (k : ℚ) / ((p : ℚ) - 1) := (lt_div_iff₀ hp1).mpr hle
    have hfl : ⌊a - (k : ℚ) / ((p : ℚ) - 1)⌋ = -1 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl, neg_neg]

/-- Floor formula for the $p$-adic order of $(a)_k$: for $a \in (0, 1] \cap \mathbb{Q}$ with
$p \equiv 1 \pmod{a.\mathrm{den}}$ and $1 \le k < p$,
$\mathrm{ord}_p (a)_k = -\lfloor a - k / (p - 1) \rfloor$. -/
theorem padicValRat_ratPochhammer_eq_neg_floor {a : ℚ} (ha₀ : 0 < a) (ha₁ : a ≤ 1)
    (hmod : p ≡ 1 [MOD a.den]) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < p) :
    padicValRat p (NumberTheory.ratPochhammer a k) = -⌊a - (k : ℚ) / ((p : ℚ) - 1)⌋ := by
  rw [padicValRat_ratPochhammer_eq_ite ha₀ ha₁ hmod hk₂,
    neg_floor_sub_div_eq_ite ha₀ ha₁ hk₁ hk₂]

end FirstPadicDigit

/-! ### Hypergeometric Quotients $A_{HD}(k)$ and Zig-Zag Height Correspondence -/

section HypergeometricQuotient

/-- The hypergeometric coefficient ratio
$A_{HD}(k) = \frac{\prod_{a \in \alpha} (a)_k}{\prod_{b \in \beta} (b)_k}$ for lists of rational
parameters $\alpha, \beta$ and $k \in \mathbb{N}$. -/
noncomputable def hypergeomCoeff (α β : List ℚ) (k : ℕ) : ℚ :=
  (α.map (fun a ↦ NumberTheory.ratPochhammer a k)).prod /
    (β.map (fun b ↦ NumberTheory.ratPochhammer b k)).prod

/-- Definitional unfolding of `hypergeomCoeff`. -/
theorem hypergeomCoeff_def (α β : List ℚ) (k : ℕ) :
    hypergeomCoeff α β k =
      (α.map (fun a ↦ NumberTheory.ratPochhammer a k)).prod /
        (β.map (fun b ↦ NumberTheory.ratPochhammer b k)).prod :=
  rfl

/-- At $k = 0$, the hypergeometric coefficient ratio equals $1$. -/
@[simp, grind =]
theorem hypergeomCoeff_zero (α β : List ℚ) : hypergeomCoeff α β 0 = 1 := by
  simp [hypergeomCoeff]

/-- Permuting the parameter lists $\alpha$ and $\beta$ preserves `hypergeomCoeff`. -/
theorem hypergeomCoeff_perm {α₁ α₂ β₁ β₂ : List ℚ} (hα : α₁.Perm α₂) (hβ : β₁.Perm β₂)
    (k : ℕ) : hypergeomCoeff α₁ β₁ k = hypergeomCoeff α₂ β₂ k := by
  rw [hypergeomCoeff_def, hypergeomCoeff_def, (hα.map _).prod_eq, (hβ.map _).prod_eq]

/-- Positivity of `hypergeomCoeff α β k` when all parameters in $\alpha$ and $\beta$ are positive.
-/
theorem hypergeomCoeff_pos {α β : List ℚ} (hα : ∀ a ∈ α, 0 < a) (hβ : ∀ b ∈ β, 0 < b) (k : ℕ) :
    0 < hypergeomCoeff α β k := by
  rw [hypergeomCoeff_def]
  refine div_pos (List.prod_pos fun x hx ↦ ?_) (List.prod_pos fun x hx ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact ratPochhammer_pos_of_pos (hα a ha) k
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ratPochhammer_pos_of_pos (hβ b hb) k

/-- Non-vanishing of `hypergeomCoeff α β k` when all parameters in $\alpha$ and $\beta$ are
positive. -/
theorem hypergeomCoeff_ne_zero {α β : List ℚ} (hα : ∀ a ∈ α, 0 < a) (hβ : ∀ b ∈ β, 0 < b)
    (k : ℕ) : hypergeomCoeff α β k ≠ 0 :=
  (hypergeomCoeff_pos hα hβ k).ne'

private lemma padicValRat_list_prod {p : ℕ} [Fact p.Prime] {l : List ℚ} (hl : ∀ x ∈ l, x ≠ 0) :
    padicValRat p l.prod = (l.map (padicValRat p)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : x ≠ 0 := hl x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ≠ 0 := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    have hprod : xs.prod ≠ 0 := List.prod_ne_zero (fun h0 ↦ hxs 0 h0 rfl)
    rw [List.prod_cons, List.map_cons, List.sum_cons, padicValRat.mul hx hprod, ih hxs]

private lemma hypergeomCoeff_num_den_ne_zero {α β : List ℚ}
    (hα : ∀ a ∈ α, 0 < a) (hβ : ∀ b ∈ β, 0 < b) (k : ℕ) :
    (∀ x ∈ α.map (fun a ↦ NumberTheory.ratPochhammer a k), x ≠ 0) ∧
    (∀ x ∈ β.map (fun b ↦ NumberTheory.ratPochhammer b k), x ≠ 0) := by
  constructor <;> intro x hx <;> obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  · exact ratPochhammer_ne_zero_of_pos (hα a ha) k
  · exact ratPochhammer_ne_zero_of_pos (hβ a ha) k

/-- Count characterization of $\mathrm{ord}_p A_{HD}(k)$ for $k < p$: it equals the number of
$a \in \alpha$ with $a(p - 1) < k$ minus the number of $b \in \beta$ with $b(p - 1) < k$. -/
theorem padicValRat_hypergeomCoeff_eq_countP {p : ℕ} [Fact p.Prime] {α β : List ℚ}
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den]) {k : ℕ} (hk : k < p) :
    padicValRat p (hypergeomCoeff α β k) =
      (α.countP (fun a ↦ a * ((p : ℚ) - 1) < (k : ℚ)) : ℤ) -
        (β.countP (fun b ↦ b * ((p : ℚ) - 1) < (k : ℚ)) : ℤ) := by
  classical
  rw [hypergeomCoeff_def]
  obtain ⟨hα_ne, hβ_ne⟩ :=
    hypergeomCoeff_num_den_ne_zero (fun a ha ↦ (hα a ha).1) (fun b hb ↦ (hβ b hb).1) k
  rw [padicValRat.div (List.prod_ne_zero (fun h0 ↦ hα_ne 0 h0 rfl))
      (List.prod_ne_zero (fun h0 ↦ hβ_ne 0 h0 rfl)),
    padicValRat_list_prod hα_ne, padicValRat_list_prod hβ_ne, List.map_map, List.map_map]
  have hsum_count (l : List ℚ) (hl : ∀ x ∈ l, 0 < x ∧ x ≤ 1 ∧ p ≡ 1 [MOD x.den]) :
      (l.map (padicValRat p ∘ fun x ↦ NumberTheory.ratPochhammer x k)).sum =
        (l.countP (fun x ↦ x * ((p : ℚ) - 1) < (k : ℚ)) : ℤ) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, 0 < y ∧ y ≤ 1 ∧ p ≡ 1 [MOD y.den] :=
        fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      rw [List.map_cons, List.sum_cons, Function.comp_apply,
        padicValRat_ratPochhammer_eq_ite hx.1 hx.2.1 hx.2.2 hk, ih hxs, List.countP_cons]
      by_cases hlt : x * ((p : ℚ) - 1) < (k : ℚ)
      · simp [hlt, not_le_of_gt hlt, add_comm]
      · simp [hlt, not_lt.mp hlt]
  rw [hsum_count α hα, hsum_count β hβ]

private lemma neg_list_sum_eq (l : List ℤ) : -l.sum = (l.map Neg.neg).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_comm]

/-- Floor-sum formula for $\mathrm{ord}_p A_{HD}(k)$ when $1 \le k < p$:
$\mathrm{ord}_p A_{HD}(k) = \sum_{a \in \alpha} -\lfloor a - k/(p-1) \rfloor +
\sum_{b \in \beta} \lfloor b - k/(p-1) \rfloor$. -/
theorem padicValRat_hypergeomCoeff {p : ℕ} [Fact p.Prime] {α β : List ℚ}
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den]) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < p) :
    padicValRat p (hypergeomCoeff α β k) =
      (α.map (fun a ↦ -⌊a - (k : ℚ) / ((p : ℚ) - 1)⌋)).sum +
        (β.map (fun b ↦ ⌊b - (k : ℚ) / ((p : ℚ) - 1)⌋)).sum := by
  rw [hypergeomCoeff_def]
  obtain ⟨hα_ne, hβ_ne⟩ :=
    hypergeomCoeff_num_den_ne_zero (fun a ha ↦ (hα a ha).1) (fun b hb ↦ (hβ b hb).1) k
  rw [padicValRat.div (List.prod_ne_zero (fun h0 ↦ hα_ne 0 h0 rfl))
      (List.prod_ne_zero (fun h0 ↦ hβ_ne 0 h0 rfl)),
    padicValRat_list_prod hα_ne, padicValRat_list_prod hβ_ne,
    List.map_map, List.map_map, sub_eq_add_neg, neg_list_sum_eq, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left fun a ha ↦ ?_
    have ha' := hα a ha
    exact padicValRat_ratPochhammer_eq_neg_floor ha'.1 ha'.2.1 ha'.2.2 hk₁ hk₂
  · congr 1
    refine List.map_congr_left fun b hb ↦ ?_
    have hb' := hβ b hb
    simp [padicValRat_ratPochhammer_eq_neg_floor hb'.1 hb'.2.1 hb'.2.2 hk₁ hk₂]

/-- Evaluation of $\mathrm{ord}_p A_{HD}(p - 1)$ as the difference of strict-sub-$1$ counts. -/
theorem padicValRat_hypergeomCoeff_pred_prime {p : ℕ} [hp : Fact p.Prime] {α β : List ℚ}
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den]) :
    padicValRat p (hypergeomCoeff α β (p - 1)) =
      (α.countP (fun a ↦ a < 1) : ℤ) - (β.countP (fun b ↦ b < 1) : ℤ) := by
  rw [padicValRat_hypergeomCoeff_eq_countP hα hβ (Nat.sub_lt hp.out.pos one_pos)]
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hp1_cast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by exact_mod_cast Nat.cast_sub hp.out.pos
  have hcnt (l : List ℚ) :
      l.countP (fun a ↦ a * ((p : ℚ) - 1) < ((p - 1 : ℕ) : ℚ)) = l.countP (fun a ↦ a < 1) := by
    refine List.countP_congr fun a _ ↦ ?_
    simp only [hp1_cast, mul_lt_iff_lt_one_left hp1_pos]
  rw [hcnt α, hcnt β]

/-- When `α.length = β.length` and all parameters lie in $(0, 1]$,
$\mathrm{ord}_p A_{HD}(p - 1) = \#\{1 \in \beta\} - \#\{1 \in \alpha\}$. -/
theorem padicValRat_hypergeomCoeff_pred_prime_of_length_eq {p : ℕ} [Fact p.Prime]
    {α β : List ℚ} (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den]) (hlen : α.length = β.length) :
    padicValRat p (hypergeomCoeff α β (p - 1)) = (β.count 1 : ℤ) - (α.count 1 : ℤ) := by
  classical
  rw [padicValRat_hypergeomCoeff_pred_prime hα hβ]
  have hsplit (l : List ℚ) (hl : ∀ x ∈ l, x ≤ 1) :
      l.countP (fun x ↦ x < 1) + l.count 1 = l.length := by
    rw [List.count_eq_countP]
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x ≤ 1 := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ≤ 1 := fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      rw [List.countP_cons, List.countP_cons, List.length_cons]
      rcases lt_or_eq_of_le hx with hlt | rfl
      · simp [hlt, ne_of_lt hlt]; have := ih hxs; omega
      · simp; have := ih hxs; omega
  have hα_sp := hsplit α (fun a ha ↦ (hα a ha).2.1)
  have hβ_sp := hsplit β (fun b hb ↦ (hβ b hb).2.1)
  omega

/-- Comparator on tagged hypergeometric parameters `ℚ × Bool` placing smaller rational values
first, and placing `false` ($\beta$) before `true` ($\alpha$) on ties. -/
def zigZagRel (x y : ℚ × Bool) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

/-- Decidability of `zigZagRel`. -/
instance instDecidableRelZigZagRel : DecidableRel zigZagRel := fun x y ↦
  inferInstanceAs (Decidable (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)))

/-- Definitional unfolding of `zigZagRel`. -/
theorem zigZagRel_def (x y : ℚ × Bool) :
    zigZagRel x y = (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)) :=
  rfl

/-- Characterization of `zigZagRel`. -/
@[simp, grind =]
theorem zigZagRel_iff {x y : ℚ × Bool} :
    zigZagRel x y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) :=
  Iff.rfl

instance : Std.Total zigZagRel where
  total x y := by
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases Bool.le_total x.2 y.2 with hb | hb
      · exact Or.inl (Or.inr ⟨h, hb⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hb⟩)
    · exact Or.inr (Or.inl h)

instance : Std.Antisymm zigZagRel where
  antisymm x y hxy hyx := by
    rcases hxy with hlt | ⟨heq, hb⟩
    · rcases hyx with hlt' | ⟨heq', _⟩
      · exact absurd (hlt.trans hlt') (lt_irrefl _)
      · exact absurd heq' (ne_of_gt hlt)
    · rcases hyx with hlt' | ⟨_, hb'⟩
      · exact absurd heq.symm (ne_of_lt hlt')
      · exact Prod.ext heq (le_antisymm hb hb')

instance : IsTrans (ℚ × Bool) zigZagRel where
  trans x y z hxy hyz := by
    rcases hxy with h1 | ⟨h1, b1⟩ <;> rcases hyz with h2 | ⟨h2, b2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h1.trans h2, b1.trans b2⟩

/-- Combined sorted list of tagged hypergeometric parameters from $\alpha$ (tagged `true`) and
$\beta$ (tagged `false`), sorted non-decreasingly with $\beta$-entries before $\alpha$-entries on
ties. -/
def sortedCombinedList (α β : List ℚ) : List (ℚ × Bool) :=
  (α.map (·, true) ++ β.map (·, false)).insertionSort zigZagRel

/-- Definitional unfolding of `sortedCombinedList`. -/
theorem sortedCombinedList_def (α β : List ℚ) :
    sortedCombinedList α β = (α.map (·, true) ++ β.map (·, false)).insertionSort zigZagRel :=
  rfl

/-- `sortedCombinedList α β` is a permutation of the tagged concatenation of $\alpha$ and $\beta$.
-/
theorem sortedCombinedList_perm (α β : List ℚ) :
    (sortedCombinedList α β).Perm (α.map (·, true) ++ β.map (·, false)) :=
  List.perm_insertionSort zigZagRel _

/-- `sortedCombinedList α β` is pairwise ordered by `zigZagRel` (hence non-decreasing in value,
with $\beta$ before $\alpha$ on ties). -/
theorem sortedCombinedList_pairwise (α β : List ℚ) :
    (sortedCombinedList α β).Pairwise zigZagRel :=
  List.pairwise_insertionSort zigZagRel _

/-- `sortedCombinedList α β` is pairwise non-decreasing in the rational coordinate. -/
theorem sortedCombinedList_pairwise_fst_le (α β : List ℚ) :
    (sortedCombinedList α β).Pairwise (fun x y ↦ x.1 ≤ y.1) :=
  (sortedCombinedList_pairwise α β).imp fun h ↦ by
    rcases h with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- Length of `sortedCombinedList α β`. -/
@[simp, grind =]
theorem sortedCombinedList_length (α β : List ℚ) :
    (sortedCombinedList α β).length = α.length + β.length := by
  rw [sortedCombinedList_def, List.length_insertionSort, List.length_append,
    List.length_map, List.length_map]

/-- Previous rational value $\mu_i$ at step $i$ (with $\mu_0 = 0$) along a tagged parameter list.
-/
def prevParam (μ : List (ℚ × Bool)) : ℕ → ℚ
  | 0 => 0
  | j + 1 => (μ[j]?).elim 0 Prod.fst

/-- Definitional base case of `prevParam` at $i = 0$. -/
@[simp, grind =]
theorem prevParam_zero (μ : List (ℚ × Bool)) : prevParam μ 0 = 0 :=
  rfl

/-- Evaluation of `prevParam` at $j + 1$ when $j < \mu.\mathrm{length}$. -/
@[simp, grind =]
theorem prevParam_succ {μ : List (ℚ × Bool)} {j : ℕ} (hj : j < μ.length) :
    prevParam μ (j + 1) = μ[j].1 := by
  simp [prevParam, List.getElem?_eq_getElem hj]

/-- Recursive zig-zag height function $\Phi(i)$ along a tagged parameter list $\mu$: starting at
$\Phi(0) = r$, each `true` ($\alpha$) entry increments by $+1$ and each `false` ($\beta$) entry
decrements by $-1$. -/
def taggedZigZagHeight (r : ℤ) (μ : List (ℚ × Bool)) : ℕ → ℤ
  | 0 => r
  | i + 1 =>
    match μ[i]? with
    | some (_, true) => taggedZigZagHeight r μ i + 1
    | some (_, false) => taggedZigZagHeight r μ i - 1
    | none => taggedZigZagHeight r μ i

/-- Definitional base case of `taggedZigZagHeight` at $i = 0$. -/
@[simp, grind =]
theorem taggedZigZagHeight_zero (r : ℤ) (μ : List (ℚ × Bool)) :
    taggedZigZagHeight r μ 0 = r :=
  rfl

/-- Recursive step of `taggedZigZagHeight` at $i < \mu.\mathrm{length}$. -/
theorem taggedZigZagHeight_succ (r : ℤ) (μ : List (ℚ × Bool)) {i : ℕ} (hi : i < μ.length) :
    taggedZigZagHeight r μ (i + 1) =
      taggedZigZagHeight r μ i + if μ[i].2 then 1 else -1 := by
  rcases hμ : μ[i] with ⟨q, b⟩
  rw [taggedZigZagHeight, List.getElem?_eq_getElem hi, hμ]
  cases b <;> simp [sub_eq_add_neg]

/-- Closed count formula for `taggedZigZagHeight r μ i` via the prefix `μ.take i`. -/
theorem taggedZigZagHeight_eq_add_countP (r : ℤ) (μ : List (ℚ × Bool)) (i : ℕ) :
    taggedZigZagHeight r μ i =
      r + ((μ.take i).countP (fun x ↦ x.2) : ℤ) -
        ((μ.take i).countP (fun x ↦ !x.2) : ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : i < μ.length
    · rw [taggedZigZagHeight_succ r μ hi, ih, List.take_succ_eq_append_getElem hi,
        List.countP_append, List.countP_append, List.countP_singleton, List.countP_singleton]
      cases hb : μ[i].2 <;> simp <;> omega
    · have hge : μ.length ≤ i := Nat.le_of_not_lt hi
      have hnone : μ[i]? = none := List.getElem?_eq_none hge
      have hstep : taggedZigZagHeight r μ (i + 1) = taggedZigZagHeight r μ i := by
        simp [taggedZigZagHeight, hnone]
      rw [hstep, ih]
      simp [List.take_of_length_le, hge, Nat.le_succ_of_le hge]

/-- Step-function correspondence relating the zig-zag height $\Phi(i)$ to
$\mathrm{ord}_p A_{HD}(k) + r$ whenever $\mu_i (p - 1) < k \le \mu_{i+1}(p - 1)$
(taking $\mu_0 = 0$). -/
theorem taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add {p : ℕ} [hp : Fact p.Prime]
    {α β : List ℚ} {μ : List (ℚ × Bool)}
    (hperm : μ.Perm (α.map (·, true) ++ β.map (·, false)))
    (hpw : μ.Pairwise (fun x y ↦ x.1 ≤ y.1))
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den])
    (r : ℤ) {i k : ℕ} (hi : i < μ.length)
    (hk_lo : prevParam μ i * ((p : ℚ) - 1) < (k : ℚ))
    (hk_hi : (k : ℚ) ≤ μ[i].1 * ((p : ℚ) - 1)) :
    taggedZigZagHeight r μ i = padicValRat p (hypergeomCoeff α β k) + r := by
  classical
  have hμ_mem : ∀ x ∈ μ, 0 < x.1 ∧ x.1 ≤ 1 ∧ p ≡ 1 [MOD x.1.den] := by
    intro x hx
    rcases List.mem_append.mp (hperm.mem_iff.mp hx) with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1; exact hα a ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2; exact hβ b hb
  have hμi : μ[i].1 ≤ 1 := (hμ_mem μ[i] (List.getElem_mem hi)).2.1
  have hp1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.pos
    linarith
  have hk_lt_p : k < p := by
    have hk_le : (k : ℚ) ≤ (p : ℚ) - 1 := hk_hi.trans (mul_le_of_le_one_left hp1 hμi)
    exact_mod_cast (by linarith : (k : ℚ) < (p : ℚ))
  rw [padicValRat_hypergeomCoeff_eq_countP hα hβ hk_lt_p, taggedZigZagHeight_eq_add_countP]
  let P : ℚ → Bool := fun q ↦ decide (q * ((p : ℚ) - 1) < (k : ℚ))
  have hα_cnt : α.countP (fun a ↦ P a) = μ.countP (fun x ↦ P x.1 && x.2) := by
    have h0 : β.countP ((fun x : ℚ × Bool ↦ P x.1 && x.2) ∘ (·, false)) = 0 := by
      simp [List.countP_eq_zero]
    rw [← hperm.symm.countP_eq, List.countP_append, List.countP_map, List.countP_map, h0, add_zero]
    congr 1; funext a; simp
  have hβ_cnt : β.countP (fun b ↦ P b) = μ.countP (fun x ↦ P x.1 && !x.2) := by
    have h0 : α.countP ((fun x : ℚ × Bool ↦ P x.1 && !x.2) ∘ (·, true)) = 0 := by
      simp [List.countP_eq_zero]
    rw [← hperm.symm.countP_eq, List.countP_append, List.countP_map, List.countP_map, h0, zero_add]
    congr 1; funext b; simp
  have htake_eq (q : ℚ × Bool → Bool) :
      (μ.take i).countP (fun x ↦ P x.1 && q x) = (μ.take i).countP q := by
    refine List.countP_congr fun x hx ↦ ?_
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx
    have hj_i : j < i := by
      rw [List.length_take] at hj_lt; exact (lt_min_iff.mp hj_lt).1
    cases i with
    | zero => omega
    | succ m =>
      have hm_lt : m < μ.length := by omega
      have hjm_le : μ[j].1 ≤ μ[m].1 := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj_i) with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hpw) j m (by omega) hm_lt hlt
      have hk_lo' : μ[m].1 * ((p : ℚ) - 1) < (k : ℚ) := by simpa [prevParam_succ hm_lt] using hk_lo
      have hlt_k : μ[j].1 * ((p : ℚ) - 1) < (k : ℚ) :=
        (mul_le_mul_of_nonneg_right hjm_le hp1).trans_lt hk_lo'
      rw [List.getElem_take]
      simp [P, hlt_k]
  have hdrop_zero (q : ℚ × Bool → Bool) :
      (μ.drop i).countP (fun x ↦ P x.1 && q x) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx
    have hij : i + j < μ.length := by rw [List.length_drop] at hj_lt; omega
    have hi_le : μ[i].1 ≤ μ[i + j].1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · exact (List.pairwise_iff_getElem.mp hpw) i (i + j) hi hij (by omega)
    have hk_le_x : (k : ℚ) ≤ μ[i + j].1 * ((p : ℚ) - 1) :=
      hk_hi.trans (mul_le_mul_of_nonneg_right hi_le hp1)
    rw [List.getElem_drop]
    simp [P, not_lt.mpr hk_le_x]
  have hsplit (q : ℚ × Bool → Bool) : μ.countP (fun x ↦ P x.1 && q x) = (μ.take i).countP q := by
    conv_lhs => rw [← List.take_append_drop i μ]
    rw [List.countP_append, htake_eq q, hdrop_zero q, add_zero]
  have hα_cnt' : α.countP (fun a ↦ a * ((p : ℚ) - 1) < (k : ℚ)) = (μ.take i).countP (·.2) := by
    simpa [P] using hα_cnt.trans (hsplit (·.2))
  have hβ_cnt' :
      β.countP (fun b ↦ b * ((p : ℚ) - 1) < (k : ℚ)) = (μ.take i).countP (fun x ↦ !x.2) := by
    simpa [P] using hβ_cnt.trans (hsplit (fun x ↦ !x.2))
  rw [hα_cnt', hβ_cnt']
  ring

/-- First-$p$-adic-digit version of `taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add`, with
interval condition $[-\mu_i]_0 < k \le [-\mu_{i+1}]_0$. -/
theorem taggedZigZagHeight_eq_padicValRat_of_firstPadicDigit {p : ℕ} [Fact p.Prime]
    {α β : List ℚ} {μ : List (ℚ × Bool)}
    (hperm : μ.Perm (α.map (·, true) ++ β.map (·, false)))
    (hpw : μ.Pairwise (fun x y ↦ x.1 ≤ y.1))
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den])
    (r : ℤ) {i k : ℕ} (hi : i < μ.length)
    {xUpper : ℤ_[p]} (hxUpper : (xUpper : ℚ_[p]) = (-μ[i].1 : ℚ_[p]))
    (hk_lo : (∀ j, i = j + 1 → ∃ xLower : ℤ_[p], (xLower : ℚ_[p]) = (-prevParam μ i : ℚ_[p]) ∧
        firstPadicDigit p xLower < k) ∧ (i = 0 → 0 < k))
    (hk_hi : k ≤ firstPadicDigit p xUpper) :
    taggedZigZagHeight r μ i = padicValRat p (hypergeomCoeff α β k) + r := by
  have hμ_mem : ∀ x ∈ μ, 0 < x.1 ∧ x.1 ≤ 1 ∧ p ≡ 1 [MOD x.1.den] := by
    intro x hx
    rcases List.mem_append.mp (hperm.mem_iff.mp hx) with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1; exact hα a ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2; exact hβ b hb
  have hi_mem := hμ_mem μ[i] (List.getElem_mem hi)
  have hup := firstPadicDigit_neg_rat hi_mem.1.le hi_mem.2.1 hi_mem.2.2 hxUpper
  have hk_hi' : (k : ℚ) ≤ μ[i].1 * ((p : ℚ) - 1) := by rw [← hup]; exact_mod_cast hk_hi
  have hk_lo' : prevParam μ i * ((p : ℚ) - 1) < (k : ℚ) := by
    cases i with
    | zero => rw [prevParam_zero, zero_mul]; exact_mod_cast hk_lo.2 rfl
    | succ j =>
      obtain ⟨xLower, hxLower, hlt⟩ := hk_lo.1 j rfl
      have hj_mem := hμ_mem μ[j] (List.getElem_mem (by omega))
      have hlo := firstPadicDigit_neg_rat hj_mem.1.le hj_mem.2.1 hj_mem.2.2
        (by simpa [prevParam_succ (by omega : j < μ.length)] using hxLower)
      rw [prevParam_succ (by omega : j < μ.length), ← hlo]
      exact_mod_cast hlt
  exact taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add
    hperm hpw hα hβ r hi hk_lo' hk_hi'

/-- Evaluation of the zig-zag height at a strict jump $\mu_i < \mu_{i+1}$ via
$k = \mu_{i+1}(p - 1)$. -/
theorem taggedZigZagHeight_eq_padicValRat_mul_pred_prime {p : ℕ} [hp : Fact p.Prime]
    {α β : List ℚ} {μ : List (ℚ × Bool)}
    (hperm : μ.Perm (α.map (·, true) ++ β.map (·, false)))
    (hpw : μ.Pairwise (fun x y ↦ x.1 ≤ y.1))
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den])
    (r : ℤ) {i : ℕ} (hi : i < μ.length) (hjump : prevParam μ i < μ[i].1) :
    taggedZigZagHeight r μ i =
      padicValRat p (hypergeomCoeff α β (μ[i].1.num.toNat * (p - 1) / μ[i].1.den)) + r := by
  have hi_mem : 0 < μ[i].1 ∧ μ[i].1 ≤ 1 ∧ p ≡ 1 [MOD μ[i].1.den] := by
    rcases List.mem_append.mp (hperm.mem_iff.mp (List.getElem_mem hi)) with h1 | h2
    · obtain ⟨a, ha, hμi⟩ := List.mem_map.mp h1; rw [← hμi]; exact hα a ha
    · obtain ⟨b, hb, hμi⟩ := List.mem_map.mp h2; rw [← hμi]; exact hβ b hb
  have hnd : ¬ p ∣ (-μ[i].1).den := by simpa using not_dvd_of_modEq_one hi_mem.2.2
  have hk_eq_dig : μ[i].1.num.toNat * (p - 1) / μ[i].1.den =
      firstPadicDigit p (ratToPadicInt p (-μ[i].1) hnd) :=
    (firstPadicDigit_ratToPadicInt_neg hi_mem.1.le hi_mem.2.1 hi_mem.2.2 hnd).symm
  have hk_rat : ((μ[i].1.num.toNat * (p - 1) / μ[i].1.den : ℕ) : ℚ) =
      μ[i].1 * ((p : ℚ) - 1) := by
    rw [hk_eq_dig]
    exact firstPadicDigit_neg_rat hi_mem.1.le hi_mem.2.1 hi_mem.2.2
      (coe_ratToPadicInt p (-μ[i].1) hnd)
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hk_lo : prevParam μ i * ((p : ℚ) - 1) <
      ((μ[i].1.num.toNat * (p - 1) / μ[i].1.den : ℕ) : ℚ) := by
    rw [hk_rat]
    exact mul_lt_mul_of_pos_right hjump hp1_pos
  exact taggedZigZagHeight_eq_padicValRat_hypergeomCoeff_add
    hperm hpw hα hβ r hi hk_lo hk_rat.le

/-- Specialization of `taggedZigZagHeight_eq_padicValRat_mul_pred_prime` to
`sortedCombinedList α β`. -/
theorem taggedZigZagHeight_sortedCombinedList_eq_padicValRat_mul_pred_prime
    {p : ℕ} [Fact p.Prime] {α β : List ℚ}
    (hα : ∀ a ∈ α, 0 < a ∧ a ≤ 1 ∧ p ≡ 1 [MOD a.den])
    (hβ : ∀ b ∈ β, 0 < b ∧ b ≤ 1 ∧ p ≡ 1 [MOD b.den])
    (r : ℤ) {i : ℕ} (hi : i < (sortedCombinedList α β).length)
    (hjump : prevParam (sortedCombinedList α β) i < (sortedCombinedList α β)[i].1) :
    taggedZigZagHeight r (sortedCombinedList α β) i =
      padicValRat p (hypergeomCoeff α β
        ((sortedCombinedList α β)[i].1.num.toNat * (p - 1) /
          (sortedCombinedList α β)[i].1.den)) + r :=
  taggedZigZagHeight_eq_padicValRat_mul_pred_prime (sortedCombinedList_perm α β)
    (sortedCombinedList_pairwise_fst_le α β) hα hβ r hi hjump

end HypergeometricQuotient

/-! ### Fractional-Part Identities and Hypergeometric Valuation Formula -/

section FractionalPartAndGamma

section GeneralFloorRing

variable {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]

private lemma fract_add_fract_neg_of_mem_range {x : R}
    (hx : x ∈ Set.range (Int.cast : ℤ → R)) :
    Int.fract x + Int.fract (-x) = 0 := by
  have h1 : Int.fract x = 0 := Int.fract_eq_zero_iff.mpr hx
  have h2 : Int.fract (-x) = 0 := Int.fract_neg_eq_zero.mpr h1
  rw [h1, h2, add_zero]

private lemma fract_add_fract_neg_of_notMem_range [IsOrderedAddMonoid R] {x : R}
    (hx : x ∉ Set.range (Int.cast : ℤ → R)) : Int.fract x + Int.fract (-x) = 1 := by
  rw [Int.fract_neg (Int.fract_ne_zero_iff.mpr hx), add_sub_cancel]

/-- Reflection identity for the fractional part in any linearly ordered floor ring:
$\{x\} + \{-x\} = 0$ when $x$ is an integer, and $\{x\} + \{-x\} = 1$ otherwise. -/
theorem fract_add_fract_neg_cases [IsOrderedAddMonoid R] (x : R) :
    (x ∈ Set.range (Int.cast : ℤ → R) → Int.fract x + Int.fract (-x) = 0) ∧
      (x ∉ Set.range (Int.cast : ℤ → R) → Int.fract x + Int.fract (-x) = 1) :=
  ⟨fract_add_fract_neg_of_mem_range, fract_add_fract_neg_of_notMem_range⟩

end GeneralFloorRing

/-- Reflection identity on $\mathbb{Q}$: $\{q\} + \{-q\} = 0$ if $q.\mathrm{den} = 1$, and $1$
otherwise. -/
theorem rat_fract_add_fract_neg (q : ℚ) :
    Int.fract q + Int.fract (-q) = if q.den = 1 then 0 else 1 := by
  by_cases hden : q.den = 1
  · rw [ite_eq_left hden]
    exact fract_add_fract_neg_of_mem_range ⟨q.num, (Rat.den_eq_one_iff q).mp hden ▸ rfl⟩
  · rw [ite_eq_right hden]
    refine fract_add_fract_neg_of_notMem_range ?_
    rintro ⟨z, rfl⟩
    simp at hden

/-- Reflection identity on $\mathbb{Q}$: $\{q\} + \{-q\} = 0$ if $\{q\} = 0$, and $1$ otherwise. -/
theorem rat_fract_add_fract_neg_eq_ite_fract (q : ℚ) :
    Int.fract q + Int.fract (-q) = if Int.fract q = 0 then 0 else 1 := by
  by_cases hf : Int.fract q = 0
  · rw [ite_eq_left hf]
    exact fract_add_fract_neg_of_mem_range (Int.fract_eq_zero_iff.mp hf)
  · rw [ite_eq_right hf]
    exact fract_add_fract_neg_of_notMem_range (Int.fract_ne_zero_iff.mp hf)

section HermiteFractional

variable {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K] [FloorRing K]

private lemma sum_Icc_fract_add_div_eq_sum_range (r : K) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.Icc 1 m, Int.fract (r + (i : K) / (m : K)) =
      ∑ i ∈ Finset.range m, Int.fract (r + (i : K) / (m : K)) := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hIcc : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  congr 1
  rw [Nat.cast_zero, zero_div, add_zero, div_self hm_ne, Int.fract_add_one]

private lemma sum_range_natCast_div (m : ℕ) (hm : 0 < m) :
    ∑ i ∈ Finset.range m, (i : K) / (m : K) = ((m : K) - 1) / 2 := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  have hid : 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
    simpa [Nat.mul_comm] using Finset.sum_range_id_mul_two m
  have hidK : 2 * ∑ i ∈ Finset.range m, (i : K) = (m : K) * ((m : K) - 1) := by
    have h1 := congrArg (Nat.cast : ℕ → K) hid
    have hcast : ((m - 1 : ℕ) : K) = (m : K) - 1 := by exact_mod_cast Nat.cast_sub hm
    simpa [hcast] using h1
  rw [← Finset.sum_div, div_eq_iff hm_ne, div_mul_eq_mul_div, eq_div_iff h2_ne]
  nlinarith

/-- Sum of $\{i / m\}$ over $1 \le i \le m$ equals $(m - 1) / 2$. -/
theorem sum_Icc_fract_div_natCast {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ Finset.Icc 1 m, Int.fract ((i : K) / (m : K))) = ((m : K) - 1) / 2 := by
  have hshift := sum_Icc_fract_add_div_eq_sum_range (0 : K) hm
  simp only [zero_add] at hshift
  rw [hshift]
  have hterm (i : ℕ) (hi : i ∈ Finset.range m) :
      Int.fract ((i : K) / (m : K)) = (i : K) / (m : K) := by
    rw [Int.fract_eq_self]
    have hm_pos : (0 : K) < m := by exact_mod_cast hm
    exact ⟨div_nonneg (Nat.cast_nonneg i) hm_pos.le,
      (div_lt_one hm_pos).mpr (by exact_mod_cast Finset.mem_range.mp hi)⟩
  rw [Finset.sum_congr rfl hterm, sum_range_natCast_div m hm]

/-- Hermite's fractional-part identity: for $m \in \mathbb{N}_{>0}$ and any $r$ in a linearly
ordered floor field, $\{r m\} = \sum_{i=1}^m \{r + i / m\} - (m - 1)/2$. -/
theorem fract_mul_natCast_eq_sum_Icc (r : K) {m : ℕ} (hm : 0 < m) :
    Int.fract (r * (m : K)) =
      (∑ i ∈ Finset.Icc 1 m, Int.fract (r + (i : K) / (m : K))) - ((m : K) - 1) / 2 := by
  rw [sum_Icc_fract_add_div_eq_sum_range r hm]
  have hsum_fract :
      ∑ i ∈ Finset.range m, Int.fract (r + (i : K) / (m : K)) =
        (∑ i ∈ Finset.range m, r) + (∑ i ∈ Finset.range m, (i : K) / (m : K)) -
          ((∑ i ∈ Finset.range m, ⌊r + (i : K) / (m : K)⌋ : ℤ) : K) := by
    simp only [Int.fract, Finset.sum_sub_distrib, Finset.sum_add_distrib, Int.cast_sum]
  rw [hsum_fract, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_natCast_div m hm,
    Int.sum_floor_add_div r m, Int.fract, mul_comm (m : K) r]
  ring

/-- Equivalent form $\{rm\} + \sum_{i=1}^m \{i / m\} = \sum_{i=1}^m \{r + i / m\}$. -/
theorem fract_mul_natCast_add_sum_fract_div (r : K) {m : ℕ} (hm : 0 < m) :
    Int.fract (r * (m : K)) + ∑ i ∈ Finset.Icc 1 m, Int.fract ((i : K) / (m : K)) =
      ∑ i ∈ Finset.Icc 1 m, Int.fract (r + (i : K) / (m : K)) := by
  rw [fract_mul_natCast_eq_sum_Icc r hm, sum_Icc_fract_div_natCast hm]
  ring

end HermiteFractional

/-- Parameter block $\{1/m, 2/m, \dots, m/m\}$ associated to a positive integer $m$. -/
def gammaBlock (m : ℕ) : List ℚ :=
  (List.range m).map (fun k ↦ ((k + 1 : ℕ) : ℚ) / (m : ℚ))

/-- Definitional unfolding of `gammaBlock`. -/
theorem gammaBlock_def (m : ℕ) :
    gammaBlock m = (List.range m).map (fun k ↦ ((k + 1 : ℕ) : ℚ) / (m : ℚ)) :=
  rfl

/-- Length of `gammaBlock m` equals $m$. -/
@[simp, grind =]
theorem length_gammaBlock (m : ℕ) : (gammaBlock m).length = m := by
  simp [gammaBlock_def]

/-- Upper hypergeometric parameter list $\alpha = \bigcup_{i=1}^r \{1/p_i, \dots, p_i/p_i\}$. -/
def alphaList {r : ℕ} (p : Fin r → ℕ) : List ℚ :=
  (List.finRange r).flatMap (fun i ↦ gammaBlock (p i))

/-- Definitional unfolding of `alphaList`. -/
theorem alphaList_def {r : ℕ} (p : Fin r → ℕ) :
    alphaList p = (List.finRange r).flatMap (fun i ↦ gammaBlock (p i)) :=
  rfl

/-- Lower hypergeometric parameter list $\beta = \bigcup_{j=1}^s \{1/q_j, \dots, q_j/q_j\}$. -/
def betaList {s : ℕ} (q : Fin s → ℕ) : List ℚ :=
  (List.finRange s).flatMap (fun j ↦ gammaBlock (q j))

/-- Definitional unfolding of `betaList`. -/
theorem betaList_def {s : ℕ} (q : Fin s → ℕ) :
    betaList q = (List.finRange s).flatMap (fun j ↦ gammaBlock (q j)) :=
  rfl

/-- Length of `alphaList p` equals $\sum_i p_i$. -/
@[simp, grind =]
theorem length_alphaList {r : ℕ} (p : Fin r → ℕ) : (alphaList p).length = ∑ i : Fin r, p i := by
  rw [alphaList_def, List.length_flatMap]
  simp [length_gammaBlock, Fin.sum_univ_def]

/-- Length of `betaList q` equals $\sum_j q_j$. -/
@[simp, grind =]
theorem length_betaList {s : ℕ} (q : Fin s → ℕ) : (betaList q).length = ∑ j : Fin s, q j :=
  length_alphaList q

/-- Membership characterization for `gammaBlock m`. -/
theorem mem_gammaBlock_iff {m : ℕ} {x : ℚ} :
    x ∈ gammaBlock m ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ x = (k : ℚ) / (m : ℚ) := by
  rw [gammaBlock_def, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by have := List.mem_range.mp hj; omega, rfl⟩
  · rintro ⟨k, hk1, hkm, rfl⟩
    refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [Nat.sub_add_cancel hk1]

private lemma gammaBlock_props {P m : ℕ} (hm_pos : 0 < m)
    (hmod : P ≡ 1 [MOD m]) {x : ℚ} (hx : x ∈ gammaBlock m) :
    0 < x ∧ x ≤ 1 ∧ P ≡ 1 [MOD x.den] := by
  obtain ⟨k, hk1, hkm, rfl⟩ := mem_gammaBlock_iff.mp hx
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm_pos
  refine ⟨div_pos (by exact_mod_cast hk1) hmQ, (div_le_one hmQ).mpr (by exact_mod_cast hkm), ?_⟩
  have hden_dvd : (((k : ℚ) / (m : ℚ)).den) ∣ m := by
    have h1 := Rat.den_dvd (k : ℤ) (m : ℤ)
    have h2 : ((k : ℚ) / (m : ℚ)) = Rat.divInt (k : ℤ) (m : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
    rw [h2]
    exact Int.natCast_dvd_natCast.mp h1
  exact hmod.of_dvd hden_dvd

/-- Every entry of `alphaList p` lies in $(0, 1]$ and has denominator dividing $P - 1$ when
$P \equiv 1 \pmod{p_i}$ for all $i$. -/
theorem mem_alphaList_props {P r : ℕ} {p : Fin r → ℕ}
    (hp_pos : ∀ i, 0 < p i) (hp_mod : ∀ i, P ≡ 1 [MOD p i]) {a : ℚ} (ha : a ∈ alphaList p) :
    0 < a ∧ a ≤ 1 ∧ P ≡ 1 [MOD a.den] := by
  rw [alphaList_def, List.mem_flatMap] at ha
  obtain ⟨i, _, hai⟩ := ha
  exact gammaBlock_props (hp_pos i) (hp_mod i) hai

/-- Every entry of `betaList q` lies in $(0, 1]$ and has denominator dividing $P - 1$ when
$P \equiv 1 \pmod{q_j}$ for all $j$. -/
theorem mem_betaList_props {P s : ℕ} {q : Fin s → ℕ}
    (hq_pos : ∀ j, 0 < q j) (hq_mod : ∀ j, P ≡ 1 [MOD q j]) {b : ℚ} (hb : b ∈ betaList q) :
    0 < b ∧ b ≤ 1 ∧ P ≡ 1 [MOD b.den] :=
  mem_alphaList_props hq_pos hq_mod hb

private lemma gammaBlock_count_eq {m : ℕ} (hm : 0 < m) {b : ℚ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    (gammaBlock m).count b = if (b * (m : ℚ)).den = 1 then 1 else 0 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnodup : (gammaBlock m).Nodup := by
    rw [gammaBlock_def]
    refine List.Nodup.map (fun j₁ j₂ h ↦ ?_) List.nodup_range
    have hmul := congrArg (· * (m : ℚ)) h
    rw [div_mul_cancel₀ _ hm_ne, div_mul_cancel₀ _ hm_ne] at hmul
    have hnat : j₁ + 1 = j₂ + 1 := by exact_mod_cast hmul
    omega
  by_cases hden : (b * (m : ℚ)).den = 1
  · rw [ite_eq_left hden]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, b * (m : ℚ) = (z : ℚ) :=
      ⟨(b * (m : ℚ)).num, ((Rat.den_eq_one_iff _).mp hden).symm⟩
    have hz_pos : 0 < z := by
      have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
      exact_mod_cast (hz ▸ mul_pos hb₀ hmQ : (0 : ℚ) < (z : ℚ))
    have hz_le : z ≤ m := by
      have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
      exact_mod_cast (hz ▸ mul_le_of_le_one_left hmQ.le hb₁ : (z : ℚ) ≤ (m : ℚ))
    have hmem : b ∈ gammaBlock m := by
      refine mem_gammaBlock_iff.mpr ⟨z.toNat, by omega, by omega, ?_⟩
      have hzc : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz_pos.le
      rw [hzc, ← hz, mul_div_cancel_right₀ _ hm_ne]
    exact List.count_eq_one_of_mem hnodup hmem
  · rw [ite_eq_right hden]
    refine List.count_eq_zero.mpr fun hmem ↦ ?_
    obtain ⟨k, _, _, rfl⟩ := mem_gammaBlock_iff.mp hmem
    apply hden
    have hmul : ((k : ℚ) / (m : ℚ)) * (m : ℚ) = ((k : ℤ) : ℚ) := by
      rw [div_mul_cancel₀ _ hm_ne, Int.cast_natCast]
    rw [hmul, Rat.den_intCast]

/-- Multiplicity formula for an element $b \in (0, 1]$ in `alphaList p` (and hence in `betaList q`):
$n_{b, \alpha} = \#\{i \mid b p_i \in \mathbb{Z}\}$. -/
theorem count_alphaList_eq_card_filter {r : ℕ} (p : Fin r → ℕ) (hp_pos : ∀ i, 0 < p i)
    {b : ℚ} (hb₀ : 0 < b) (hb₁ : b ≤ 1) :
    (alphaList p).count b =
      (Finset.univ.filter (fun i : Fin r ↦ (b * (p i : ℚ)).den = 1)).card := by
  rw [alphaList_def, List.count_flatMap]
  change (List.map (fun i ↦ (gammaBlock (p i)).count b) (List.finRange r)).sum = _
  rw [← Fin.sum_univ_def (fun i ↦ (gammaBlock (p i)).count b)]
  calc ∑ i : Fin r, (gammaBlock (p i)).count b
      = ∑ i : Fin r, (if (b * (p i : ℚ)).den = 1 then 1 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ gammaBlock_count_eq (hp_pos i) hb₀ hb₁
    _ = (Finset.univ.filter (fun i : Fin r ↦ (b * (p i : ℚ)).den = 1)).card := by
          rw [Finset.card_filter]

/-- Multiplicity of $1$ in `alphaList p` equals $r$ when all $p_i > 0$. -/
theorem count_one_alphaList {r : ℕ} (p : Fin r → ℕ) (hp_pos : ∀ i, 0 < p i) :
    (alphaList p).count 1 = r := by
  rw [count_alphaList_eq_card_filter p hp_pos zero_lt_one le_rfl]
  have hfilt :
      Finset.univ.filter (fun i : Fin r ↦ ((1 : ℚ) * (p i : ℚ)).den = 1) = Finset.univ := by
    ext i; simp
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Specialization of $\mathrm{ord}_P A_{HD_\Gamma}(P - 1) = s - r$ for a Gamma vector
$[p_1, \dots, p_r, -q_1, \dots, -q_s]$ with $\sum p_i = \sum q_j$. -/
theorem padicValRat_hypergeomCoeff_gamma_pred_prime {P r s : ℕ} [Fact P.Prime]
    {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    (hp_mod : ∀ i, P ≡ 1 [MOD p i]) (hq_mod : ∀ j, P ≡ 1 [MOD q j]) :
    padicValRat P (hypergeomCoeff (alphaList p) (betaList q) (P - 1)) = (s : ℤ) - (r : ℤ) := by
  have hlen : (alphaList p).length = (betaList q).length := by
    rw [length_alphaList, length_betaList, h_sum]
  rw [padicValRat_hypergeomCoeff_pred_prime_of_length_eq
    (fun a ha ↦ mem_alphaList_props hp_pos hp_mod ha)
    (fun b hb ↦ mem_betaList_props hq_pos hq_mod hb) hlen]
  change ((alphaList q).count 1 : ℤ) - ((alphaList p).count 1 : ℤ) = (s : ℤ) - (r : ℤ)
  rw [count_one_alphaList q hq_pos, count_one_alphaList p hp_pos]

private lemma sum_map_flatMap_rat {ι : Type*} (l : List ι) (g : ι → List ℚ) (f : ℚ → ℚ) :
    ((l.flatMap g).map f).sum = (l.map (fun a ↦ ((g a).map f).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma sum_map_range_rat (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma sum_range_succ_eq_sum_Icc (n : ℕ) (g : ℕ → ℚ) :
    ∑ k ∈ Finset.range n, g (k + 1) = ∑ l ∈ Finset.Icc 1 n, g l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]

private lemma sum_map_alphaList {r : ℕ} (p : Fin r → ℕ) (f : ℚ → ℚ) :
    ((alphaList p).map f).sum =
      ∑ i : Fin r, ∑ l ∈ Finset.Icc 1 (p i), f ((l : ℚ) / (p i : ℚ)) := by
  rw [alphaList_def, sum_map_flatMap_rat,
    ← Fin.sum_univ_def (fun i ↦ ((gammaBlock (p i)).map f).sum)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gammaBlock_def, List.map_map, sum_map_range_rat]
  exact sum_range_succ_eq_sum_Icc (p i) (fun l ↦ f ((l : ℚ) / (p i : ℚ)))

private lemma sum_Icc_sub_add_div_eq {m : ℕ} (hm : 0 < m) (μ : ℚ) :
    ∑ l ∈ Finset.Icc 1 m, (-μ + (l : ℚ) / (m : ℚ)) = -μ * (m : ℚ) + ((m : ℚ) + 1) / 2 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show m + 1 - 1 = m by omega, ← Finset.sum_div]
  have hnat : ∀ n : ℕ, 2 * ∑ l ∈ Finset.Icc 1 n, l = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), mul_add, ihn]
      ring
  have hid : ∑ l ∈ Finset.Icc 1 m, (l : ℚ) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
    have hQ : (2 : ℚ) * ∑ l ∈ Finset.Icc 1 m, (l : ℚ) = (m : ℚ) * ((m : ℚ) + 1) := by
      simpa using congrArg (Nat.cast : ℕ → ℚ) (hnat m)
    linarith
  rw [hid, div_div, mul_comm (2 : ℚ) (m : ℚ), mul_div_mul_left _ _ hm_ne]
  ring

/-- Fractional-part valuation formula: for $P \equiv 1 \pmod{M(HD_\Gamma)}$ and
$\mu \in (0, 1] \cap \mathbb{Q}$ with $P \equiv 1 \pmod{\mu.\mathrm{den}}$ (in particular for
any $\mu \in \alpha \cup \beta$),
$\mathrm{ord}_P A_{HD_\Gamma}(\mu(P - 1)) = s - r + \sum_i \{-\mu p_i\} - \sum_j \{-\mu q_j\}$. -/
theorem padicValRat_hypergeomCoeff_gamma_mul_pred_prime {P r s : ℕ} [hp : Fact P.Prime]
    {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    (hp_mod : ∀ i, P ≡ 1 [MOD p i]) (hq_mod : ∀ j, P ≡ 1 [MOD q j])
    {μ : ℚ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1)
    {k : ℕ} (hk : (k : ℚ) = μ * ((P : ℚ) - 1)) :
    (padicValRat P (hypergeomCoeff (alphaList p) (betaList q) k) : ℚ) =
      (s : ℚ) - (r : ℚ) + (∑ i : Fin r, Int.fract (-μ * (p i : ℚ))) -
        (∑ j : Fin s, Int.fract (-μ * (q j : ℚ))) := by
  have hp1_pos : (0 : ℚ) < (P : ℚ) - 1 := by
    have : (2 : ℚ) ≤ P := by exact_mod_cast hp.out.two_le
    linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (hk ▸ mul_pos hμ_pos hp1_pos : (0 : ℚ) < (k : ℚ))
  have hk2 : k < P := by
    have hle : (k : ℚ) ≤ (P : ℚ) - 1 := hk ▸ mul_le_of_le_one_left hp1_pos.le hμ_le
    exact_mod_cast (by linarith : (k : ℚ) < (P : ℚ))
  have hdiv_eq : (k : ℚ) / ((P : ℚ) - 1) = μ := by
    rw [hk, mul_div_cancel_right₀ _ hp1_pos.ne']
  have hord := padicValRat_hypergeomCoeff
    (fun a ha ↦ mem_alphaList_props hp_pos hp_mod ha)
    (fun b hb ↦ mem_betaList_props hq_pos hq_mod hb) hk1 hk2
  change padicValRat P (hypergeomCoeff (alphaList p) (alphaList q) k) =
    ((alphaList p).map (fun a ↦ -⌊a - (k : ℚ) / ((P : ℚ) - 1)⌋)).sum +
      ((alphaList q).map (fun b ↦ ⌊b - (k : ℚ) / ((P : ℚ) - 1)⌋)).sum at hord
  have hordQ : (padicValRat P (hypergeomCoeff (alphaList p) (alphaList q) k) : ℚ) =
      ((alphaList p).map (fun a ↦ (-(⌊a - μ⌋ : ℤ) : ℚ))).sum +
        ((alphaList q).map (fun b ↦ ((⌊b - μ⌋ : ℤ) : ℚ))).sum := by
    have hcast := congrArg (Int.cast : ℤ → ℚ) hord
    rw [Int.cast_add, Int.cast_list_sum, Int.cast_list_sum, List.map_map, List.map_map] at hcast
    simpa [Function.comp_def, hdiv_eq] using hcast
  change (padicValRat P (hypergeomCoeff (alphaList p) (alphaList q) k) : ℚ) = _
  rw [hordQ, sum_map_alphaList p, sum_map_alphaList q]
  have hfr {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, 0 < f i) (i : Fin n) :
      Int.fract (-μ * (f i : ℚ)) =
        (-μ * (f i : ℚ) + ((f i : ℚ) + 1) / 2 -
          ∑ l ∈ Finset.Icc 1 (f i), (⌊(l : ℚ) / (f i : ℚ) - μ⌋ : ℚ)) -
          ((f i : ℚ) - 1) / 2 := by
    rw [fract_mul_natCast_eq_sum_Icc (-μ) (hf i)]
    congr 1
    simp_rw [Int.fract, Finset.sum_sub_distrib, sum_Icc_sub_add_div_eq (hf i) μ]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [add_comm (-μ) ((l : ℚ) / (f i : ℚ)), sub_eq_add_neg]
  have hsum_fr {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, 0 < f i) :
      ∑ i : Fin n, Int.fract (-μ * (f i : ℚ)) =
        -μ * ∑ i : Fin n, (f i : ℚ) + (n : ℚ) -
          ∑ i : Fin n, ∑ l ∈ Finset.Icc 1 (f i), (⌊(l : ℚ) / (f i : ℚ) - μ⌋ : ℚ) := by
    have hsimp (i : Fin n) : Int.fract (-μ * (f i : ℚ)) =
        -μ * (f i : ℚ) + 1 - ∑ l ∈ Finset.Icc 1 (f i), (⌊(l : ℚ) / (f i : ℚ) - μ⌋ : ℚ) := by
      rw [hfr f hf i]; ring
    simp_rw [hsimp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum_fr p hp_pos, hsum_fr q hq_pos]
  have hsumQ : ∑ i : Fin r, (p i : ℚ) = ∑ j : Fin s, (q j : ℚ) := by exact_mod_cast h_sum
  rw [hsumQ]
  simp_rw [Finset.sum_neg_distrib]
  ring

/-- Corollary of the fractional-part valuation formula specialized to
$\mu \in \alpha \cup \beta$. -/
theorem padicValRat_hypergeomCoeff_gamma_mem {P r s : ℕ} [hp : Fact P.Prime]
    {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    (hp_mod : ∀ i, P ≡ 1 [MOD p i]) (hq_mod : ∀ j, P ≡ 1 [MOD q j])
    {μ : ℚ} (hμ : μ ∈ alphaList p ∨ μ ∈ betaList q) :
    (padicValRat P (hypergeomCoeff (alphaList p) (betaList q)
        (μ.num.toNat * (P - 1) / μ.den)) : ℚ) =
      (s : ℚ) - (r : ℚ) + (∑ i : Fin r, Int.fract (-μ * (p i : ℚ))) -
        (∑ j : Fin s, Int.fract (-μ * (q j : ℚ))) := by
  have hμ_props : 0 < μ ∧ μ ≤ 1 ∧ P ≡ 1 [MOD μ.den] := by
    rcases hμ with ha | hb
    · exact mem_alphaList_props hp_pos hp_mod ha
    · exact mem_betaList_props hq_pos hq_mod hb
  have hnd : ¬ P ∣ (-μ).den := by simpa using not_dvd_of_modEq_one hμ_props.2.2
  have hk : ((μ.num.toNat * (P - 1) / μ.den : ℕ) : ℚ) = μ * ((P : ℚ) - 1) := by
    have hd := firstPadicDigit_ratToPadicInt_neg hμ_props.1.le hμ_props.2.1 hμ_props.2.2 hnd
    have hq := firstPadicDigit_neg_rat hμ_props.1.le hμ_props.2.1 hμ_props.2.2
      (coe_ratToPadicInt P (-μ) hnd)
    rw [hd] at hq
    exact hq
  exact padicValRat_hypergeomCoeff_gamma_mul_pred_prime hp_pos hq_pos h_sum hp_mod hq_mod
    hμ_props.1 hμ_props.2.1 hk

/-- Variant of `padicValRat_hypergeomCoeff_gamma_mem` taking an explicit $k$ satisfying
$k = \mu (P - 1)$. -/
theorem padicValRat_hypergeomCoeff_gamma_mem_of_eq {P r s : ℕ} [Fact P.Prime]
    {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    (hp_mod : ∀ i, P ≡ 1 [MOD p i]) (hq_mod : ∀ j, P ≡ 1 [MOD q j])
    {μ : ℚ} (hμ : μ ∈ alphaList p ∨ μ ∈ betaList q)
    {k : ℕ} (hk : (k : ℚ) = μ * ((P : ℚ) - 1)) :
    (padicValRat P (hypergeomCoeff (alphaList p) (betaList q) k) : ℚ) =
      (s : ℚ) - (r : ℚ) + (∑ i : Fin r, Int.fract (-μ * (p i : ℚ))) -
        (∑ j : Fin s, Int.fract (-μ * (q j : ℚ))) := by
  have hμ_props : 0 < μ ∧ μ ≤ 1 ∧ P ≡ 1 [MOD μ.den] := by
    rcases hμ with ha | hb
    · exact mem_alphaList_props hp_pos hp_mod ha
    · exact mem_betaList_props hq_pos hq_mod hb
  exact padicValRat_hypergeomCoeff_gamma_mul_pred_prime hp_pos hq_pos h_sum hp_mod hq_mod
    hμ_props.1 hμ_props.2.1 hk

/-- Weight-computation bridge identity combining the reflection law $\{r\} + \{-r\}$, parameter
multiplicity in $\beta$, and the fractional-part valuation formula:
$\sum_i \{-\mu p_i\} + \sum_j \{\mu q_j\} = r + \mathrm{ord}_P A_{HD_\Gamma}(\mu(P - 1)) -
n_{\mu, \beta}$. -/
theorem sum_fract_neg_add_sum_fract_eq {P r s : ℕ} [Fact P.Prime]
    {p : Fin r → ℕ} {q : Fin s → ℕ}
    (hp_pos : ∀ i, 0 < p i) (hq_pos : ∀ j, 0 < q j)
    (h_sum : ∑ i : Fin r, p i = ∑ j : Fin s, q j)
    (hp_mod : ∀ i, P ≡ 1 [MOD p i]) (hq_mod : ∀ j, P ≡ 1 [MOD q j])
    {μ : ℚ} (hμ_pos : 0 < μ) (hμ_le : μ ≤ 1)
    {k : ℕ} (hk : (k : ℚ) = μ * ((P : ℚ) - 1)) :
    (∑ i : Fin r, Int.fract (-μ * (p i : ℚ))) + (∑ j : Fin s, Int.fract (μ * (q j : ℚ))) =
      (r : ℚ) + (padicValRat P (hypergeomCoeff (alphaList p) (betaList q) k) : ℚ) -
        ((betaList q).count μ : ℚ) := by
  have hord := padicValRat_hypergeomCoeff_gamma_mul_pred_prime hp_pos hq_pos h_sum hp_mod hq_mod
    hμ_pos hμ_le hk
  have hcnt : ((betaList q).count μ : ℚ) =
      ∑ j : Fin s, (if (μ * (q j : ℚ)).den = 1 then (1 : ℚ) else 0) := by
    have h1 : (betaList q).count μ =
        (Finset.univ.filter (fun j : Fin s ↦ (μ * (q j : ℚ)).den = 1)).card :=
      count_alphaList_eq_card_filter q hq_pos hμ_pos hμ_le
    rw [h1, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hrefl (j : Fin s) :
      Int.fract (μ * (q j : ℚ)) =
        (1 - if (μ * (q j : ℚ)).den = 1 then (1 : ℚ) else 0) -
          Int.fract (-μ * (q j : ℚ)) := by
    have h := rat_fract_add_fract_neg (μ * (q j : ℚ))
    rw [show -(μ * (q j : ℚ)) = -μ * (q j : ℚ) by ring] at h
    by_cases hf : (μ * (q j : ℚ)).den = 1
    · rw [ite_eq_left hf] at h ⊢; linarith
    · rw [ite_eq_right hf] at h ⊢; linarith
  have hsum_refl : ∑ j : Fin s, Int.fract (μ * (q j : ℚ)) =
      (s : ℚ) - ((betaList q).count μ : ℚ) - ∑ j : Fin s, Int.fract (-μ * (q j : ℚ)) := by
    simp_rw [hrefl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hcnt]
  linarith

end FractionalPartAndGamma

end Papers.arxiv_2404_02834
