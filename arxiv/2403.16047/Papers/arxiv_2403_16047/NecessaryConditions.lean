module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "Elemental Patterns from the
   Erdős Straus Conjecture", arXiv:2403.16047, https://arxiv.org/abs/2403.16047. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2403_16047.SufficientConditions

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Necessary Divisor Conditions and One-to-One Solution Correspondence

This module formalizes the necessary divisor conditions for Type I and Type II solutions of the
Erdős–Straus equation `(4 : ℚ) / p = 1 / x + 1 / y + 1 / z` for prime `p`, the prime-square
non-divisibility properties and universal `⌈(p : ℚ) / 4⌉₊ ≤ x ≤ ⌈(p : ℚ) / 2⌉₊` bounds, the
pairwise-GCD parametrizations of Type I and Type II solutions, explicit bijections (`Equiv`) between
modular divisor witnesses and ordered Erdős–Straus solutions, and the full equivalence between
`BradfordDivisorConjecture` and `Nat.ErdosStrausConjecture`, from Kyle Bradford,
*Elemental Patterns from the Erdős Straus Conjecture* (`arXiv:2403.16047v1`).

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms, including
self-contained proofs of all auxiliary identities cited from Bradford (*Integers* **21**, 2021,
A24).

## Main declarations

- Prime-square non-divisibility and universal first-denominator bounds:
  `ceil_quarter_le_fst_of_isErdosStrausSolution`, `not_sq_dvd_fst_of_isErdosStrausSolution`,
  `not_sq_dvd_snd_of_isErdosStrausSolution`, `not_sq_dvd_thd_of_isErdosStrausSolution`,
  `fst_le_ceil_half_of_isErdosStrausSolution`.
- Pairwise-GCD parametrizations and concrete counterexample:
  `typeI_gcd_parametrization`, `not_typeI_thd_eq_mul_gcd_five`, `typeII_gcd_parametrization`.
- Canonical divisor extractors and necessary conditions:
  `typeIDivisor`, `isTypeIDivisorWitness_typeIDivisor`, `typeISnd_typeIDivisor`,
  `typeIThd_typeIDivisor`, `typeIDivisor_typeISnd`, `prop_three`, `prop_three_typeI`,
  `prop_three_rat`, `typeIIDivisor`, `isTypeIIDivisorWitness_typeIIDivisor`,
  `typeIISnd_typeIIDivisor`, `typeIIThd_typeIIDivisor`, `typeIIDivisor_typeIISnd`, `prop_four`,
  `prop_four_typeII`, `prop_four_rat`.
- Explicit one-to-one correspondences and conjecture equivalence:
  `typeIWitnessEquiv`, `typeIIWitnessEquiv`, `divisorWitnessSumEquiv`,
  `exists_divisorWitness_iff_exists_isErdosStrausSolution`,
  `bradfordDivisorConjecture_of_erdosStrausConjecture`,
  `bradfordDivisorConjecture_iff_erdosStrausConjecture`.

## Source correspondence

- `divisors.tex` (`arXiv:2403.16047v1`):
  - Section 1 introductory divisibility properties (`p ^ 2 ∤ x, y, z`, line 39) and universal
    bounds `⌈p / 4⌉ ≤ x ≤ ⌈p / 2⌉` (lines 412, 461):
    `ceil_quarter_le_fst_of_isErdosStrausSolution`, `fst_le_ceil_half_of_isErdosStrausSolution`,
    `not_sq_dvd_fst_of_isErdosStrausSolution`, `not_sq_dvd_snd_of_isErdosStrausSolution`,
    `not_sq_dvd_thd_of_isErdosStrausSolution`.
  - Pairwise-GCD parametrizations in the proofs of Propositions 3 and 4 (lines 414–428, 465–480):
    `typeI_gcd_parametrization`, `not_typeI_thd_eq_mul_gcd_five`, `typeII_gcd_parametrization`.
  - Proposition 3 (lines 105–115; proof lines 407–452):
    `typeIDivisor`, `isTypeIDivisorWitness_typeIDivisor`, `typeISnd_typeIDivisor`,
    `typeIThd_typeIDivisor`, `typeIDivisor_typeISnd`, `prop_three`, `prop_three_typeI`,
    `prop_three_rat`.
  - Proposition 4 (lines 119–130; proof lines 456–501):
    `typeIIDivisor`, `isTypeIIDivisorWitness_typeIIDivisor`, `typeIISnd_typeIIDivisor`,
    `typeIIThd_typeIIDivisor`, `typeIIDivisor_typeIISnd`, `prop_four`, `prop_four_typeII`,
    `prop_four_rat`.
  - Abstract (line 26) and Section 2 one-to-one correspondence & Conjecture 1 equivalence
    (lines 134–144): `typeIWitnessEquiv`, `typeIIWitnessEquiv`, `divisorWitnessSumEquiv`,
    `exists_divisorWitness_iff_exists_isErdosStrausSolution`,
    `bradfordDivisorConjecture_of_erdosStrausConjecture`,
    `bradfordDivisorConjecture_iff_erdosStrausConjecture`.
-/

public section

namespace Papers.arxiv_2403_16047

open PaperLib

/-! ### 1. Elementary Lower Bound and Prime-Square Non-Divisibility -/

private lemma lt_four_mul_fst_of_solution {n x y z : ℕ}
    (h : Nat.IsErdosStrausSolution n x y z) : n < 4 * x := by
  have hyz : 0 < y * z := Nat.mul_pos h.pos_snd h.pos_thd
  have hpos : 0 < n * (x * z + x * y) :=
    Nat.mul_pos h.pos_left (Nat.add_pos_left (Nat.mul_pos h.pos_fst h.pos_thd) _)
  have hlt : n * (y * z) < 4 * x * (y * z) := by
    calc n * (y * z) < n * (y * z) + n * (x * z + x * y) := Nat.lt_add_of_pos_right hpos
      _ = 4 * x * (y * z) := by linear_combination -h.eq_mul
  exact (Nat.mul_lt_mul_right hyz).mp hlt

private lemma four_mul_fst_le_three_mul_of_solution {n x y z : ℕ}
    (h : Nat.IsErdosStrausSolution n x y z) : 4 * x ≤ 3 * n := by
  have hyz : 0 < y * z := Nat.mul_pos h.pos_snd h.pos_thd
  have hxz : x * z ≤ y * z := Nat.mul_le_mul_right z h.le_fst_snd
  have hxy : x * y ≤ y * z := le_trans (Nat.mul_le_mul_left x h.le_snd_thd) hxz
  have hle : 4 * x * (y * z) ≤ 3 * n * (y * z) := by
    calc 4 * x * (y * z) = n * (y * z + x * z + x * y) := by linear_combination h.eq_mul
      _ ≤ n * (3 * (y * z)) := Nat.mul_le_mul_left n (by omega)
      _ = 3 * n * (y * z) := by ring
  exact Nat.le_of_mul_le_mul_right hle hyz

private lemma factor_mul_eq_sq {p x y z : ℕ} (h : Nat.IsErdosStrausSolution p x y z) :
    p * x < (4 * x - p) * y ∧ p * x < (4 * x - p) * z ∧
      ((4 * x - p) * y - p * x) * ((4 * x - p) * z - p * x) = p ^ 2 * x ^ 2 := by
  have h4x : p < 4 * x := lt_four_mul_fst_of_solution h
  have hp_pos : 0 < p := h.pos_left
  have hx_pos : 0 < x := h.pos_fst
  have hy_pos : 0 < y := h.pos_snd
  have hz_pos : 0 < z := h.pos_thd
  have heqZ : (4 : ℤ) * x * y * z = (p : ℤ) * (y * z + x * z + x * y) := by
    exact_mod_cast h.eq_mul
  have hmy : p * x < (4 * x - p) * y := by
    have hmul : (p * x) * z < ((4 * x - p) * y) * z := by
      have hpxy : (0 : ℤ) < (p : ℤ) * x * y := by positivity
      zify [h4x.le]; linarith
    exact (Nat.mul_lt_mul_right hz_pos).mp hmul
  have hmz : p * x < (4 * x - p) * z := by
    have hmul : (p * x) * y < ((4 * x - p) * z) * y := by
      have hpxz : (0 : ℤ) < (p : ℤ) * x * z := by positivity
      zify [h4x.le]; linarith
    exact (Nat.mul_lt_mul_right hy_pos).mp hmul
  refine ⟨hmy, hmz, ?_⟩
  zify [h4x.le, hmy.le, hmz.le]
  linear_combination (4 * (x : ℤ) - p) * heqZ

private lemma lt_mul_div_of_dvd_snd {p x y z : ℕ}
    (h : Nat.IsErdosStrausSolution p x y z) (hpy : p ∣ y) :
    x < (4 * x - p) * (y / p) := by
  have hmy : p * x < (4 * x - p) * y := (factor_mul_eq_sq h).1
  have hmul : p * x < p * ((4 * x - p) * (y / p)) := by
    calc p * x < (4 * x - p) * y := hmy
      _ = (4 * x - p) * (p * (y / p)) := by rw [Nat.mul_div_cancel' hpy]
      _ = p * ((4 * x - p) * (y / p)) := by ring
  exact (Nat.mul_lt_mul_left h.pos_left).mp hmul

private lemma eq_thd_of_solutions {p x y z₁ z₂ : ℕ}
    (h₁ : Nat.IsErdosStrausSolution p x y z₁) (h₂ : Nat.IsErdosStrausSolution p x y z₂) :
    z₁ = z₂ := by
  have h4x : p < 4 * x := lt_four_mul_fst_of_solution h₁
  have hmy : p * x < (4 * x - p) * y := (factor_mul_eq_sq h₁).1
  have hd_pos : 0 < (4 * x - p) * y - p * x := by omega
  have hz₁ : ((4 * x - p) * y - p * x) * z₁ = p * x * y := by
    zify [h4x.le, hmy.le]
    have hZ : 4 * (x : ℤ) * y * z₁ = (p : ℤ) * (y * z₁ + x * z₁ + x * y) := by
      exact_mod_cast h₁.eq_mul
    linear_combination hZ
  have hz₂ : ((4 * x - p) * y - p * x) * z₂ = p * x * y := by
    zify [h4x.le, hmy.le]
    have hZ : 4 * (x : ℤ) * y * z₂ = (p : ℤ) * (y * z₂ + x * z₂ + x * y) := by
      exact_mod_cast h₂.eq_mul
    linear_combination hZ
  exact Nat.eq_of_mul_eq_mul_left hd_pos (hz₁.trans hz₂.symm)

/-- Universal lower bound `⌈(p : ℚ) / 4⌉₊ ≤ x` on the smallest denominator of any Erdős–Straus
solution `(x, y, z)` for a prime `p`. -/
theorem ceil_quarter_le_fst_of_isErdosStrausSolution {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution p x y z) : ⌈(p : ℚ) / 4⌉₊ ≤ x := by
  rw [ceil_quarter_eq]
  have hyz : 0 < y * z := Nat.mul_pos h.pos_snd h.pos_thd
  have hpos : 0 < p * (x * z + x * y) :=
    Nat.mul_pos hp.pos (Nat.add_pos_left (Nat.mul_pos h.pos_fst h.pos_thd) _)
  have hlt : p < 4 * x := (Nat.mul_lt_mul_right hyz).mp <| by
    calc p * (y * z) < p * (y * z) + p * (x * z + x * y) := Nat.lt_add_of_pos_right hpos
      _ = 4 * x * (y * z) := by linear_combination -h.eq_mul
  omega

/-- For any prime `p` and any Erdős–Straus solution `(x, y, z)` for `p`, `p ^ 2` does not divide
the first denominator `x`. -/
theorem not_sq_dvd_fst_of_isErdosStrausSolution {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution p x y z) : ¬ p ^ 2 ∣ x := by
  intro hsq
  exact h.not_dvd_fst hp (dvd_trans (dvd_pow_self p (by decide)) hsq)

/-- For any prime `p` and any Erdős–Straus solution `(x, y, z)` for `p`, `p ^ 2` does not divide
the middle denominator `y`. -/
theorem not_sq_dvd_snd_of_isErdosStrausSolution {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution p x y z) : ¬ p ^ 2 ∣ y := by
  rintro ⟨u, rfl⟩
  have hu_pos : 0 < u := by
    have hy := h.pos_snd
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy; exact Nat.lt_irrefl 0 hy
  obtain ⟨v, rfl⟩ := h.dvd_thd hp
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  have heq1 : 4 * p * x * u * v = p ^ 2 * u * v + x * v + p * x * u := by
    refine Nat.eq_of_mul_eq_mul_left hp2_pos ?_
    linear_combination h.eq_mul
  have hp_xv : p ∣ x * v := by
    refine Int.ofNat_dvd.mp ⟨4 * (x : ℤ) * u * v - p * u * v - x * u, ?_⟩
    have hZ : 4 * (p : ℤ) * x * u * v = (p : ℤ) ^ 2 * u * v + x * v + p * x * u := by
      exact_mod_cast heq1
    push_cast; linear_combination -hZ
  rcases (hp.dvd_mul.mp hp_xv).resolve_left (h.not_dvd_fst hp) with ⟨w, rfl⟩
  have hw_pos : 0 < w := by
    have hz := h.pos_thd
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hz
  have huw : u ≤ w := by
    have hyz : p ^ 2 * u ≤ p ^ 2 * w := by simpa [sq, mul_assoc] using h.le_snd_thd
    exact Nat.le_of_mul_le_mul_left hyz hp2_pos
  have heq2 : 4 * p * x * u * w = p ^ 2 * u * w + x * w + x * u := by
    refine Nat.eq_of_mul_eq_mul_left hp_pos ?_
    linear_combination heq1
  have h4x : p < 4 * x := lt_four_mul_fst_of_solution h
  have hM_eq : (4 * x - p) * p * u * w = x * u + x * w := by
    zify [h4x.le]
    have hZ : 4 * (p : ℤ) * x * u * w = (p : ℤ) ^ 2 * u * w + x * w + x * u := by
      exact_mod_cast heq2
    linear_combination hZ
  set M : ℕ := 4 * x - p
  have hM_pos : 0 < M := by omega
  have hx_lt_u : x < M * p * u := by
    have hxu : 0 < x * u := Nat.mul_pos h.pos_fst hu_pos
    exact (Nat.mul_lt_mul_right hw_pos).mp (show x * w < (M * p * u) * w by linarith)
  have hx_lt_w : x < M * p * w := by
    have hxw : 0 < x * w := Nat.mul_pos h.pos_fst hw_pos
    exact (Nat.mul_lt_mul_right hu_pos).mp (show x * u < (M * p * w) * u by linarith)
  have hprod : (M * p * u - x) * (M * p * w - x) = x ^ 2 := by
    zify [hx_lt_u.le, hx_lt_w.le]
    have hMZ : (M : ℤ) * p * u * w = (x : ℤ) * u + x * w := by exact_mod_cast hM_eq
    linear_combination (M : ℤ) * p * hMZ
  have hfac_le : M * p * u - x ≤ M * p * w - x :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_left (M * p) huw) x
  have hsq_le : (M * p * u - x) * (M * p * u - x) ≤ x * x := by
    calc (M * p * u - x) * (M * p * u - x)
      _ ≤ (M * p * u - x) * (M * p * w - x) := Nat.mul_le_mul_left _ hfac_le
      _ = x * x := by rw [hprod, sq]
  have hsub_le_x : M * p * u - x ≤ x := by
    by_contra hgt
    push Not at hgt
    have : x * x < (M * p * u - x) * (M * p * u - x) := Nat.mul_lt_mul'' hgt hgt
    omega
  have hMpu_le : M * p * u ≤ 2 * x := by omega
  have h4x_le : 4 * x ≤ 3 * p := four_mul_fst_le_three_mul_of_solution h
  have hp2 : 2 ≤ p := hp.two_le
  have hMu_lt : M * u < 2 := by
    refine (Nat.mul_lt_mul_right hp_pos).mp ?_
    calc (M * u) * p = M * p * u := by ring
      _ ≤ 2 * x := hMpu_le
      _ < 2 * p := by omega
  have hMu_eq1 : M * u = 1 := by
    have : 1 ≤ M * u := Nat.mul_pos hM_pos hu_pos
    omega
  have hM1 : M = 1 := Nat.eq_one_of_mul_eq_one_right hMu_eq1
  have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_left hMu_eq1
  have hp_le_2x : p ≤ 2 * x := by simpa [hM1, hu1] using hMpu_le
  omega

/-- For any prime `p` and any Erdős–Straus solution `(x, y, z)` for `p`, `p ^ 2` does not divide
the largest denominator `z`. -/
theorem not_sq_dvd_thd_of_isErdosStrausSolution {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution p x y z) : ¬ p ^ 2 ∣ z := by
  rintro ⟨w, rfl⟩
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  by_cases hpy : p ∣ y
  · rcases hpy with ⟨u, rfl⟩
    have heq1 : 4 * p * x * u * w = p ^ 2 * u * w + p * x * w + x * u := by
      refine Nat.eq_of_mul_eq_mul_left hp2_pos ?_
      linear_combination h.eq_mul
    have hp_xu : p ∣ x * u := by
      refine Int.ofNat_dvd.mp ⟨4 * (x : ℤ) * u * w - p * u * w - x * w, ?_⟩
      have hZ : 4 * (p : ℤ) * x * u * w = (p : ℤ) ^ 2 * u * w + p * x * w + x * u := by
        exact_mod_cast heq1
      push_cast; linear_combination -hZ
    rcases (hp.dvd_mul.mp hp_xu).resolve_left (h.not_dvd_fst hp) with ⟨u', rfl⟩
    exact not_sq_dvd_snd_of_isErdosStrausSolution hp h ⟨u', by ring⟩
  · have heq1 : 4 * p * x * y * w = p ^ 2 * y * w + p ^ 2 * x * w + x * y := by
      refine Nat.eq_of_mul_eq_mul_left hp_pos ?_
      linear_combination h.eq_mul
    have hp_xy : p ∣ x * y := by
      refine Int.ofNat_dvd.mp ⟨4 * (x : ℤ) * y * w - p * y * w - p * x * w, ?_⟩
      have hZ : 4 * (p : ℤ) * x * y * w = (p : ℤ) ^ 2 * y * w + p ^ 2 * x * w + x * y := by
        exact_mod_cast heq1
      push_cast; linear_combination -hZ
    rcases hp.dvd_mul.mp hp_xy with hpx | hpy'
    · exact h.not_dvd_fst hp hpx
    · exact hpy hpy'

/-! ### 2. Pairwise-GCD Parametrizations and Universal Upper Bound -/

private lemma gcd_triple_decomp {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let m := Nat.gcd x (Nat.gcd y z)
    let a := Nat.gcd x y / m
    let b := Nat.gcd x z / m
    let c := Nat.gcd y z / m
    0 < m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c ∧
      ∃ u v w : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧
        x = a * b * u * m ∧ y = a * c * v * m ∧ z = b * c * w * m ∧
        Nat.Coprime (b * u) (c * v) ∧
        Nat.Coprime (a * u) (c * w) ∧
        Nat.Coprime (a * v) (b * w) := by
  intro m a b c
  have hmx : m ∣ x := Nat.gcd_dvd_left x (Nat.gcd y z)
  have hmyz : m ∣ Nat.gcd y z := Nat.gcd_dvd_right x (Nat.gcd y z)
  have hmy : m ∣ y := dvd_trans hmyz (Nat.gcd_dvd_left y z)
  have hmz : m ∣ z := dvd_trans hmyz (Nat.gcd_dvd_right y z)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hmx; omega
  set x' : ℕ := x / m
  set y' : ℕ := y / m
  set z' : ℕ := z / m
  have hx_eq : x = x' * m := (Nat.div_mul_cancel hmx).symm
  have hy_eq : y = y' * m := (Nat.div_mul_cancel hmy).symm
  have hz_eq : z = z' * m := (Nat.div_mul_cancel hmz).symm
  have hx'_pos : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hx_eq; omega
  have hy'_pos : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hy_eq; omega
  have hz'_pos : 0 < z' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hz_eq; omega
  have hgcd_xy : Nat.gcd x y = Nat.gcd x' y' * m := by rw [hx_eq, hy_eq, Nat.gcd_mul_right]
  have hgcd_xz : Nat.gcd x z = Nat.gcd x' z' * m := by rw [hx_eq, hz_eq, Nat.gcd_mul_right]
  have hgcd_yz : Nat.gcd y z = Nat.gcd y' z' * m := by rw [hy_eq, hz_eq, Nat.gcd_mul_right]
  have ha_eq : a = Nat.gcd x' y' := by
    change Nat.gcd x y / m = _; rw [hgcd_xy, Nat.mul_div_left _ hm_pos]
  have hb_eq : b = Nat.gcd x' z' := by
    change Nat.gcd x z / m = _; rw [hgcd_xz, Nat.mul_div_left _ hm_pos]
  have hc_eq : c = Nat.gcd y' z' := by
    change Nat.gcd y z / m = _; rw [hgcd_yz, Nat.mul_div_left _ hm_pos]
  have hgcd_all : Nat.gcd x' (Nat.gcd y' z') = 1 := by
    have hm_mul : 1 * m = Nat.gcd x' (Nat.gcd y' z') * m := by
      calc 1 * m = m := one_mul m
        _ = Nat.gcd (x' * m) (Nat.gcd y' z' * m) := by
          change Nat.gcd x (Nat.gcd y z) = _; rw [← hx_eq, ← hgcd_yz]
        _ = Nat.gcd x' (Nat.gcd y' z') * m := Nat.gcd_mul_right _ _ _
    exact (Nat.mul_left_inj hm_pos.ne').mp hm_mul.symm
  have ha_pos : 0 < a := by
    rw [ha_eq]; exact Nat.pos_of_ne_zero fun h0 ↦ by have := Nat.gcd_eq_zero_iff.mp h0; omega
  have hb_pos : 0 < b := by
    rw [hb_eq]; exact Nat.pos_of_ne_zero fun h0 ↦ by have := Nat.gcd_eq_zero_iff.mp h0; omega
  have hc_pos : 0 < c := by
    rw [hc_eq]; exact Nat.pos_of_ne_zero fun h0 ↦ by have := Nat.gcd_eq_zero_iff.mp h0; omega
  have cop_of_dvd {r s : ℕ} (hx_d : Nat.gcd r s ∣ x') (hy_d : Nat.gcd r s ∣ y')
      (hz_d : Nat.gcd r s ∣ z') : Nat.Coprime r s :=
    Nat.eq_one_of_dvd_one (hgcd_all ▸ Nat.dvd_gcd hx_d (Nat.dvd_gcd hy_d hz_d))
  have hab : Nat.Coprime a b := cop_of_dvd
    (dvd_trans (Nat.gcd_dvd_left a b) (ha_eq ▸ Nat.gcd_dvd_left x' y'))
    (dvd_trans (Nat.gcd_dvd_left a b) (ha_eq ▸ Nat.gcd_dvd_right x' y'))
    (dvd_trans (Nat.gcd_dvd_right a b) (hb_eq ▸ Nat.gcd_dvd_right x' z'))
  have hac : Nat.Coprime a c := cop_of_dvd
    (dvd_trans (Nat.gcd_dvd_left a c) (ha_eq ▸ Nat.gcd_dvd_left x' y'))
    (dvd_trans (Nat.gcd_dvd_left a c) (ha_eq ▸ Nat.gcd_dvd_right x' y'))
    (dvd_trans (Nat.gcd_dvd_right a c) (hc_eq ▸ Nat.gcd_dvd_right y' z'))
  have hbc : Nat.Coprime b c := cop_of_dvd
    (dvd_trans (Nat.gcd_dvd_left b c) (hb_eq ▸ Nat.gcd_dvd_left x' z'))
    (dvd_trans (Nat.gcd_dvd_right b c) (hc_eq ▸ Nat.gcd_dvd_left y' z'))
    (dvd_trans (Nat.gcd_dvd_left b c) (hb_eq ▸ Nat.gcd_dvd_right x' z'))
  rcases hab.mul_dvd_of_dvd_of_dvd (ha_eq ▸ Nat.gcd_dvd_left x' y')
      (hb_eq ▸ Nat.gcd_dvd_left x' z') with ⟨u, hx'_eq⟩
  rcases hac.mul_dvd_of_dvd_of_dvd (ha_eq ▸ Nat.gcd_dvd_right x' y')
      (hc_eq ▸ Nat.gcd_dvd_left y' z') with ⟨v, hy'_eq⟩
  rcases hbc.mul_dvd_of_dvd_of_dvd (hb_eq ▸ Nat.gcd_dvd_right x' z')
      (hc_eq ▸ Nat.gcd_dvd_right y' z') with ⟨w, hz'_eq⟩
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hx'_eq; omega
  have hv_pos : 0 < v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy'_eq; omega
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hz'_eq; omega
  have hcop_xy : Nat.Coprime (b * u) (c * v) := Nat.eq_of_mul_eq_mul_left ha_pos <| by
    rw [← Nat.gcd_mul_left, ← mul_assoc, ← hx'_eq, ← mul_assoc, ← hy'_eq, ← ha_eq, mul_one]
  have hcop_xz : Nat.Coprime (a * u) (c * w) := Nat.eq_of_mul_eq_mul_left hb_pos <| by
    rw [← Nat.gcd_mul_left, show b * (a * u) = a * b * u by ring, ← hx'_eq, ← mul_assoc,
      ← hz'_eq, ← hb_eq, mul_one]
  have hcop_yz : Nat.Coprime (a * v) (b * w) := Nat.eq_of_mul_eq_mul_left hc_pos <| by
    rw [← Nat.gcd_mul_left, show c * (a * v) = a * c * v by ring, ← hy'_eq,
      show c * (b * w) = b * c * w by ring, ← hz'_eq, ← hc_eq, mul_one]
  exact ⟨hm_pos, ha_pos, hb_pos, hc_pos, hab, hac, hbc, u, v, w, hu_pos, hv_pos, hw_pos,
    by rw [hx_eq, hx'_eq], by rw [hy_eq, hy'_eq], by rw [hz_eq, hz'_eq],
    hcop_xy, hcop_xz, hcop_yz⟩

private lemma sol_gcd_core {p x y z : ℕ} (hp : p.Prime)
    (hsol : Nat.IsErdosStrausSolution p x y z) :
    let m := Nat.gcd x (Nat.gcd y z)
    let a := Nat.gcd x y / m
    let b := Nat.gcd x z / m
    let c := Nat.gcd y z / m
    x = a * b * m ∧ y = a * c * m ∧
      ∃ w : ℕ, (w = 1 ∨ w = p) ∧ z = b * c * w * m ∧
        4 * a * b * c * m * w = p * (c * w + b * w + a) := by
  intro m a b c
  have hpx : ¬ p ∣ x := hsol.not_dvd_fst hp
  have hpz : p ∣ z := hsol.dvd_thd hp
  have hnp2y : ¬ p ^ 2 ∣ y := not_sq_dvd_snd_of_isErdosStrausSolution hp hsol
  obtain ⟨hm_pos, ha_pos, hb_pos, hc_pos, _, _, _,
    u, v, w, _, _, _, hx_eq, hy_eq, hz_eq,
    hcop_xy, hcop_xz, hcop_yz⟩ :=
    gcd_triple_decomp hsol.pos_fst hsol.pos_snd hsol.pos_thd
  change 0 < m at hm_pos
  change 0 < a at ha_pos
  change 0 < b at hb_pos
  change 0 < c at hc_pos
  change x = a * b * u * m at hx_eq
  change y = a * c * v * m at hy_eq
  change z = b * c * w * m at hz_eq
  change Nat.Coprime (b * u) (c * v) at hcop_xy
  change Nat.Coprime (a * u) (c * w) at hcop_xz
  change Nat.Coprime (a * v) (b * w) at hcop_yz
  have habcm2_pos : 0 < a * b * c * m ^ 2 := by positivity
  have hred : 4 * a * b * c * m * u * v * w = p * (c * v * w + b * u * w + a * u * v) := by
    refine Nat.eq_of_mul_eq_mul_left habcm2_pos ?_
    have heq := hsol.eq_mul
    rw [hx_eq, hy_eq, hz_eq] at heq
    linear_combination heq
  have hu1 : u = 1 := by
    have hu_dvd : u ∣ p * (c * v * w) := by
      refine Int.ofNat_dvd.mp ⟨4 * (a : ℤ) * b * c * m * v * w - p * b * w - p * a * v, ?_⟩
      have hredZ : 4 * (a : ℤ) * b * c * m * u * v * w =
          (p : ℤ) * (c * v * w + b * u * w + a * u * v) := by exact_mod_cast hred
      push_cast; linear_combination -hredZ
    have hup : Nat.Coprime u p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      rintro ⟨u', rfl⟩
      exact hpx ⟨a * b * u' * m, by rw [hx_eq]; ring⟩
    have hucv : Nat.Coprime u (c * v) := hcop_xy.coprime_dvd_left (dvd_mul_left u b)
    have huw : Nat.Coprime u w :=
      (hcop_xz.coprime_dvd_left (dvd_mul_left u a)).coprime_dvd_right (dvd_mul_left w c)
    have hcop_all : Nat.Coprime u (p * (c * v * w)) :=
      hup.mul_right (by simpa [mul_assoc] using hucv.mul_right huw)
    exact (Nat.gcd_eq_left hu_dvd).symm.trans hcop_all
  have hv1 : v = 1 := by
    have hv_dvd : v ∣ p * (b * u * w) := by
      refine Int.ofNat_dvd.mp ⟨4 * (a : ℤ) * b * c * m * u * w - p * c * w - p * a * u, ?_⟩
      have hredZ : 4 * (a : ℤ) * b * c * m * u * v * w =
          (p : ℤ) * (c * v * w + b * u * w + a * u * v) := by exact_mod_cast hred
      push_cast; linear_combination -hredZ
    have hvp : Nat.Coprime v p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      rintro ⟨v', rfl⟩
      have hpy : p ∣ y := ⟨a * c * v' * m, by rw [hy_eq]; ring⟩
      have hpyz : p ∣ c * m :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_right x (Nat.gcd y z))) ▸ Nat.dvd_gcd hpy hpz
      rcases (hp.dvd_mul.mp hpyz).resolve_right
          (fun hpm ↦ hpx (dvd_trans hpm (Nat.gcd_dvd_left x (Nat.gcd y z)))) with ⟨c₀, hc₀⟩
      exact hnp2y ⟨a * c₀ * v' * m, by rw [hy_eq, hc₀]; ring⟩
    have hvbu : Nat.Coprime v (b * u) := hcop_xy.symm.coprime_dvd_left (dvd_mul_left v c)
    have hvw : Nat.Coprime v w :=
      (hcop_yz.coprime_dvd_left (dvd_mul_left v a)).coprime_dvd_right (dvd_mul_left w b)
    have hcop_all : Nat.Coprime v (p * (b * u * w)) :=
      hvp.mul_right (by simpa [mul_assoc] using hvbu.mul_right hvw)
    exact (Nat.gcd_eq_left hv_dvd).symm.trans hcop_all
  have hw_or : w = 1 ∨ w = p := by
    have hw_dvd_ap : w ∣ a * p := by
      refine Int.ofNat_dvd.mp ⟨4 * (a : ℤ) * b * c * m - p * c - p * b, ?_⟩
      have hred1 := hred; rw [hu1, hv1] at hred1
      have hredZ : 4 * (a : ℤ) * b * c * m * w = (p : ℤ) * (c * w + b * w + a) := by
        exact_mod_cast (by linear_combination hred1 :
          4 * a * b * c * m * w = p * (c * w + b * w + a))
      push_cast; linear_combination -hredZ
    have hwa : Nat.Coprime w a :=
      (hcop_xz.symm.coprime_dvd_left (dvd_mul_left w c)).coprime_dvd_right (dvd_mul_right a u)
    exact hp.eq_one_or_self_of_dvd w (hwa.dvd_of_dvd_mul_left hw_dvd_ap)
  refine ⟨by rw [hx_eq, hu1, mul_one], by rw [hy_eq, hv1, mul_one], w, hw_or, hz_eq, ?_⟩
  rw [hu1, hv1] at hred; linear_combination hred

/-- Pairwise-GCD parametrization of any Type I Erdős–Straus solution `(x, y, z)` for a prime `p`:
setting `m = gcd(x, gcd(y, z))`, `a = gcd(x, y) / m`, `b = gcd(x, z) / m`, and
`c = gcd(y, z) / m`, one has `x = a * b * m`, `y = a * c * m`, `z = p * b * c * m`,
`(b + c) * p = 4 * a * b * c * m - a`, and `(4 * x - p) * y - p * x = a ^ 2 * m`. -/
theorem typeI_gcd_parametrization {p x y z : ℕ} (hp : p.Prime)
    (hI : Nat.IsErdosStrausSolution.IsTypeI p x y z) :
    let m := Nat.gcd x (Nat.gcd y z)
    let a := Nat.gcd x y / m
    let b := Nat.gcd x z / m
    let c := Nat.gcd y z / m
    x = a * b * m ∧ y = a * c * m ∧ z = p * b * c * m ∧
      (b + c) * p = 4 * a * b * c * m - a ∧
      (4 * x - p) * y - p * x = a ^ 2 * m := by
  intro m a b c
  have ⟨hsol, hpy⟩ := Nat.IsErdosStrausSolution.isTypeI_iff.mp hI
  have hpx : ¬ p ∣ x := hsol.not_dvd_fst hp
  have hpz : p ∣ z := hsol.dvd_thd hp
  obtain ⟨hx_fin, hy_fin, w, hw_or, hz_eq, hred⟩ := sol_gcd_core hp hsol
  change x = a * b * m at hx_fin
  change y = a * c * m at hy_fin
  change z = b * c * w * m at hz_eq
  change 4 * a * b * c * m * w = p * (c * w + b * w + a) at hred
  have hwp : w = p := by
    rcases hw_or with rfl | hweq
    · exfalso
      have hpz' : p ∣ (b * c) * m := by rw [hz_eq, mul_one] at hpz; exact hpz
      rcases hp.dvd_mul.mp hpz' with hpbc | ⟨m', hm'⟩
      · rcases hp.dvd_mul.mp hpbc with ⟨b', hb'⟩ | ⟨c', hc'⟩
        · exact hpx ⟨a * b' * m, by rw [hx_fin, hb']; ring⟩
        · exact hpy ⟨a * c' * m, by rw [hy_fin, hc']; ring⟩
      · exact hpx ⟨a * b * m', by rw [hx_fin, hm']; ring⟩
    · exact hweq
  have hz_fin : z = p * b * c * m := by rw [hz_eq, hwp]; ring
  have hp_rel : (b + c) * p + a = 4 * a * b * c * m := by
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    rw [hwp] at hred
    linear_combination -hred
  have hbc_eq : (b + c) * p = 4 * a * b * c * m - a := by omega
  have hd_eq : (4 * x - p) * y - p * x = a ^ 2 * m := by
    have h4x : p < 4 * x := lt_four_mul_fst_of_solution hsol
    have hmy : p * x < (4 * x - p) * y := (factor_mul_eq_sq hsol).1
    zify [h4x.le, hmy.le]
    have hxZ : (x : ℤ) = (a : ℤ) * b * m := by exact_mod_cast hx_fin
    have hyZ : (y : ℤ) = (a : ℤ) * c * m := by exact_mod_cast hy_fin
    have hpZ : ((b : ℤ) + c) * p + a = 4 * (a : ℤ) * b * c * m := by exact_mod_cast hp_rel
    rw [hxZ, hyZ]
    linear_combination -((a : ℤ) * m) * hpZ
  exact ⟨hx_fin, hy_fin, hz_fin, hbc_eq, hd_eq⟩

/-- Counterexample on the Type I solution `(x, y, z) = (2, 4, 20)` at the prime `p = 5`:
for `m = gcd(2, gcd(4, 20)) = 2`, `b = gcd(2, 20) / m = 1`, and `c = gcd(4, 20) / m = 2`, the
third denominator `z = 20` satisfies `z ≠ b * c * m` (`20 ≠ 4`), whereas `z = 5 * b * c * m`. -/
theorem not_typeI_thd_eq_mul_gcd_five :
    Nat.Prime 5 ∧ Nat.IsErdosStrausSolution.IsTypeI 5 2 4 20 ∧
      (let m := Nat.gcd 2 (Nat.gcd 4 20)
       let b := Nat.gcd 2 20 / m
       let c := Nat.gcd 4 20 / m
       20 ≠ b * c * m ∧ 20 = 5 * b * c * m) :=
  ⟨by decide, Nat.isErdosStrausSolution_five_typeI, by decide⟩

/-- Pairwise-GCD parametrization of any Type II Erdős–Straus solution `(x, y, z)` for a prime `p`:
setting `m = gcd(x, gcd(y, z))`, `a = gcd(x, y) / m`, `b = gcd(x, z) / m`, `c = gcd(y, z) / m`,
and `c' = c / p`, one has `x = a * b * m`, `y = a * c * m`, `z = b * c * m`, `p ∣ c`,
`c' * p = 4 * a * b * c' * m - (a + b)`, and `(4 * x - p) * (y / p) - x = a ^ 2 * m`. -/
theorem typeII_gcd_parametrization {p x y z : ℕ} (hp : p.Prime)
    (hII : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    let m := Nat.gcd x (Nat.gcd y z)
    let a := Nat.gcd x y / m
    let b := Nat.gcd x z / m
    let c := Nat.gcd y z / m
    let c' := c / p
    x = a * b * m ∧ y = a * c * m ∧ z = b * c * m ∧ p ∣ c ∧
      c' * p = 4 * a * b * c' * m - (a + b) ∧
      (4 * x - p) * (y / p) - x = a ^ 2 * m := by
  intro m a b c c'
  have ⟨hsol, hpy⟩ := Nat.IsErdosStrausSolution.isTypeII_iff.mp hII
  have hpx : ¬ p ∣ x := hsol.not_dvd_fst hp
  have hpz : p ∣ z := hsol.dvd_thd hp
  have hnp2z : ¬ p ^ 2 ∣ z := not_sq_dvd_thd_of_isErdosStrausSolution hp hsol
  obtain ⟨hx_fin, hy_fin, w, hw_or, hz_eq, hred⟩ := sol_gcd_core hp hsol
  change x = a * b * m at hx_fin
  change y = a * c * m at hy_fin
  change z = b * c * w * m at hz_eq
  change 4 * a * b * c * m * w = p * (c * w + b * w + a) at hred
  have hpc : p ∣ c := by
    have hpyz : p ∣ c * m :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_right x (Nat.gcd y z))) ▸ Nat.dvd_gcd hpy hpz
    exact (hp.dvd_mul.mp hpyz).resolve_right
      fun hpm ↦ hpx (dvd_trans hpm (Nat.gcd_dvd_left x (Nat.gcd y z)))
  have hw1 : w = 1 := hw_or.resolve_right fun hweqp ↦ by
    rcases hpc with ⟨c₀, hc₀⟩
    exact hnp2z ⟨b * c₀ * m, by rw [hz_eq, hweqp, hc₀]; ring⟩
  have hz_fin : z = b * c * m := by rw [hz_eq, hw1, mul_one]
  have hc_eq' : c = c' * p := (Nat.div_mul_cancel hpc).symm
  have hp_rel : c' * p + (a + b) = 4 * a * b * c' * m := by
    refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
    rw [hw1, hc_eq'] at hred; linear_combination -hred
  have hc'_eq : c' * p = 4 * a * b * c' * m - (a + b) := by omega
  have hy_div_p : y / p = a * c' * m := by
    rw [show y = p * (a * c' * m) by rw [hy_fin, hc_eq']; ring, Nat.mul_div_right _ hp.pos]
  have hd_eq : (4 * x - p) * (y / p) - x = a ^ 2 * m := by
    have h4x : p < 4 * x := lt_four_mul_fst_of_solution hsol
    have hx_lt_yp : x < (4 * x - p) * (a * c' * m) :=
      hy_div_p ▸ lt_mul_div_of_dvd_snd hsol hpy
    rw [hy_div_p]; zify [h4x.le, hx_lt_yp.le]
    have hxZ : (x : ℤ) = (a : ℤ) * b * m := by exact_mod_cast hx_fin
    have hpZ : (c' : ℤ) * p + (a + b) = 4 * (a : ℤ) * b * c' * m := by exact_mod_cast hp_rel
    rw [hxZ]; linear_combination -((a : ℤ) * m) * hpZ
  exact ⟨hx_fin, hy_fin, hz_fin, hpc, hc'_eq, hd_eq⟩

/-- Universal upper bound `x ≤ ⌈(p : ℚ) / 2⌉₊` on the smallest denominator of any Erdős–Straus
solution `(x, y, z)` for a prime `p`. -/
theorem fst_le_ceil_half_of_isErdosStrausSolution {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution p x y z) : x ≤ ⌈(p : ℚ) / 2⌉₊ := by
  rw [ceil_half_eq]
  set m := Nat.gcd x (Nat.gcd y z)
  set a := Nat.gcd x y / m
  set b := Nat.gcd x z / m
  set c := Nat.gcd y z / m
  obtain ⟨hm_pos, ha_pos, hb_pos, hc_pos, _, _, hbc, _⟩ :=
    gcd_triple_decomp h.pos_fst h.pos_snd h.pos_thd
  change 0 < m at hm_pos; change 0 < a at ha_pos; change 0 < b at hb_pos; change 0 < c at hc_pos
  change Nat.Coprime b c at hbc
  rcases h.isTypeI_or_isTypeII with hI | hII
  · obtain ⟨hx_eq, hy_eq, _, hbc_eq, _⟩ := typeI_gcd_parametrization hp hI
    change x = a * b * m at hx_eq; change y = a * c * m at hy_eq
    change (b + c) * p = 4 * a * b * c * m - a at hbc_eq
    have h4bcm_pos : 0 < 4 * b * c * m := by positivity
    have habcm_ge : a ≤ 4 * a * b * c * m := by
      calc a = a * 1 := (mul_one a).symm
        _ ≤ a * (4 * b * c * m) := Nat.mul_le_mul_left a h4bcm_pos
        _ = 4 * a * b * c * m := by ring
    have hp_rel : (b + c) * p + a = 4 * a * b * c * m := by omega
    have hbc_le : b ≤ c := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos ha_pos hm_pos)
      calc (a * m) * b = x := by rw [hx_eq]; ring
        _ ≤ y := h.le_fst_snd
        _ = (a * m) * c := by rw [hy_eq]; ring
    rcases eq_or_lt_of_le hbc_le with hbc_same | hbc_lt
    · have hb1 : b = 1 := by
        have hbb : Nat.Coprime b b := by rwa [← hbc_same] at hbc
        simpa [Nat.Coprime, Nat.gcd_self] using hbb
      have hc1 : c = 1 := by omega
      have h1 : 2 * p + a = 4 * a * m := by rw [hb1, hc1] at hp_rel; linarith
      have h2p : 2 * p = a * (4 * m - 1) := by
        zify [show 1 ≤ 4 * m by omega]
        have h1Z : 2 * (p : ℤ) + a = 4 * (a : ℤ) * m := by exact_mod_cast h1
        linear_combination h1Z
      have hpa : ¬ p ∣ a := fun ⟨a', ha'⟩ ↦
        (h.not_dvd_fst hp) ⟨a' * b * m, by rw [hx_eq, ha']; ring⟩
      have hp_le_4m : p ≤ 4 * m - 1 := Nat.le_of_dvd (by omega)
        ((hp.dvd_mul.mp ⟨2, by linear_combination -h2p⟩).resolve_left hpa)
      have ha_le2 : a ≤ 2 := Nat.le_of_mul_le_mul_right
        (le_trans (Nat.mul_le_mul_left a hp_le_4m) h2p.symm.le) hp.pos
      rcases (by omega : a = 1 ∨ a = 2) with ha1 | ha2
      · rw [ha1] at h1; omega
      · rw [ha2] at h1
        have hx2m : x = 2 * m := by rw [hx_eq, ha2, hb1, mul_one]
        omega
    · have hbc_lt_4 : b + c < 4 * b * c * m - 1 := by
        have hbm : 1 ≤ b * m := Nat.mul_pos hb_pos hm_pos
        have h4c : 4 * c ≤ 4 * b * c * m := by
          calc 4 * c = 4 * 1 * c := by ring
            _ ≤ 4 * (b * m) * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 4 hbm)
            _ = 4 * b * c * m := by ring
        omega
      have ha_lt_p : a < p := by
        have hmul : a * (4 * b * c * m - 1) = p * (b + c) := by
          zify [h4bcm_pos]
          have hpZ : ((b : ℤ) + c) * p + a = 4 * (a : ℤ) * b * c * m := by exact_mod_cast hp_rel
          linear_combination -hpZ
        refine (Nat.mul_lt_mul_right (by omega : 0 < b + c)).mp ?_
        calc a * (b + c) < a * (4 * b * c * m - 1) := (Nat.mul_lt_mul_left ha_pos).mpr hbc_lt_4
          _ = p * (b + c) := hmul
      have h4cx : 4 * c * x ≤ 2 * c * p := by
        have hcx : 4 * c * x = (b + c) * p + a := by
          calc 4 * c * x = 4 * a * b * c * m := by rw [hx_eq]; ring
            _ = (b + c) * p + a := hp_rel.symm
        have hbcp : (b + c) * p + p ≤ 2 * c * p := by
          have : (b + c + 1) * p ≤ (2 * c) * p := Nat.mul_le_mul_right p (by omega)
          linarith
        omega
      have h2x_le_p : 2 * x ≤ p :=
        Nat.le_of_mul_le_mul_left (show (2 * c) * (2 * x) ≤ (2 * c) * p by linarith) (by omega)
      omega
  · obtain ⟨hx_eq, _, _, hpc, hc'_eq, _⟩ := typeII_gcd_parametrization hp hII
    set c' : ℕ := c / p
    change x = a * b * m at hx_eq
    change p ∣ c at hpc
    change c' * p = 4 * a * b * c' * m - (a + b) at hc'_eq
    have hc'_pos : 0 < c' := by
      have hc_eq' : c' * p = c := Nat.div_mul_cancel hpc
      exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hc_eq'; omega
    have ha_le_x : a ≤ x := by
      rw [hx_eq, mul_assoc]
      exact Nat.le_mul_of_pos_right a (Nat.mul_pos hb_pos hm_pos)
    have hb_le_x : b ≤ x := by
      rw [hx_eq, show a * b * m = b * (a * m) by ring]
      exact Nat.le_mul_of_pos_right b (Nat.mul_pos ha_pos hm_pos)
    have hab_le_4 : a + b ≤ 4 * a * b * c' * m := by
      calc a + b ≤ 4 * x := by omega
        _ = 4 * (a * b * m * 1) := by rw [hx_eq, mul_one]
        _ ≤ 4 * (a * b * m * c') := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hc'_pos)
        _ = 4 * a * b * c' * m := by ring
    have hp_rel : c' * p + (a + b) = 4 * x * c' := by
      calc c' * p + (a + b) = 4 * a * b * c' * m := by omega
        _ = 4 * x * c' := by rw [hx_eq]; ring
    have h4x : p < 4 * x := lt_four_mul_fst_of_solution h
    have hsub_eq : c' * (4 * x - p) = a + b := by
      zify [h4x.le]
      have hpZ : (c' : ℤ) * p + (a + b) = 4 * (x : ℤ) * c' := by exact_mod_cast hp_rel
      linear_combination -hpZ
    have hsub_le : 4 * x - p ≤ 2 * x := by
      calc 4 * x - p = 1 * (4 * x - p) := (one_mul _).symm
        _ ≤ c' * (4 * x - p) := Nat.mul_le_mul_right _ hc'_pos
        _ = a + b := hsub_eq
        _ ≤ 2 * x := by omega
    omega

/-! ### 3. Canonical Divisor Extractors and Necessary Conditions -/

/-- Canonical divisor witness `d = (4 * x - p) * y - p * x` extracted from a Type I Erdős–Straus
solution `(x, y, z)` for `p`. -/
@[expose]
def typeIDivisor (p x y : ℕ) : ℕ :=
  (4 * x - p) * y - p * x

/-- Definitional equality for `typeIDivisor`. -/
lemma typeIDivisor_def (p x y : ℕ) :
    typeIDivisor p x y = (4 * x - p) * y - p * x :=
  rfl

/-- Evaluation formula for `typeIDivisor`. -/
@[simp, grind =]
theorem typeIDivisor_apply (p x y : ℕ) : typeIDivisor p x y = (4 * x - p) * y - p * x := rfl

/-- Canonical divisor witness `d = (4 * x - p) * (y / p) - x` extracted from a Type II Erdős–Straus
solution `(x, y, z)` for `p`. -/
@[expose]
def typeIIDivisor (p x y : ℕ) : ℕ := (4 * x - p) * (y / p) - x

/-- Definitional equality for `typeIIDivisor`. -/
lemma typeIIDivisor_def (p x y : ℕ) : typeIIDivisor p x y = (4 * x - p) * (y / p) - x := rfl

/-- Evaluation formula for `typeIIDivisor`. -/
@[simp, grind =]
theorem typeIIDivisor_apply (p x y : ℕ) : typeIIDivisor p x y = (4 * x - p) * (y / p) - x := rfl

/-- For any prime `p` and any Type I Erdős–Straus solution `(x, y, z)` for `p`, the extracted
integer `typeIDivisor p x y` is a valid Type I divisor witness for `(p, x)`. -/
theorem isTypeIDivisorWitness_typeIDivisor {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution.IsTypeI p x y z) :
    IsTypeIDivisorWitness p x (typeIDivisor p x y) := by
  have ⟨hsol, _⟩ := Nat.IsErdosStrausSolution.isTypeI_iff.mp h
  obtain ⟨hx_eq, _, _, _, hd_eq⟩ := typeI_gcd_parametrization hp h
  set m := Nat.gcd x (Nat.gcd y z)
  set a := Nat.gcd x y / m
  set b := Nat.gcd x z / m
  change x = a * b * m at hx_eq
  change (4 * x - p) * y - p * x = a ^ 2 * m at hd_eq
  have h4x : p < 4 * x := lt_four_mul_fst_of_solution hsol
  have hmy : p * x < (4 * x - p) * y := (factor_mul_eq_sq hsol).1
  rw [isTypeIDivisorWitness_iff, typeIDivisor_apply]
  refine ⟨hsol.pos_fst, ceil_quarter_le_fst_of_isErdosStrausSolution hp hsol,
    fst_le_ceil_half_of_isErdosStrausSolution hp hsol, by omega, ?_, ?_⟩
  · rw [hd_eq, hx_eq]
    exact ⟨b ^ 2 * m, by ring⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨-(y : ℤ), ?_⟩
    push_cast [h4x.le, hmy.le]; ring

/-- Recovering the middle denominator `y` from `typeIDivisor p x y` for any Type I solution. -/
theorem typeISnd_typeIDivisor {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution.IsTypeI p x y z) :
    typeISnd p x (typeIDivisor p x y) = y := by
  have ⟨hsol, _⟩ := Nat.IsErdosStrausSolution.isTypeI_iff.mp h
  have h4x : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp
    (ceil_quarter_le_fst_of_isErdosStrausSolution hp hsol)
  have hmy : p * x < (4 * x - p) * y := (factor_mul_eq_sq hsol).1
  rw [typeISnd_apply, typeIDivisor_apply, Nat.add_sub_of_le hmy.le, mul_comm (4 * x - p) y]
  exact Nat.mul_div_left y (by omega)

/-- Recovering the largest denominator `z` from `typeIDivisor p x y` for any Type I solution. -/
theorem typeIThd_typeIDivisor {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution.IsTypeI p x y z) :
    typeIThd p x (typeIDivisor p x y) = z := by
  have ⟨hsol, _⟩ := Nat.IsErdosStrausSolution.isTypeI_iff.mp h
  have hI' := (isTypeIDivisorWitness_typeIDivisor hp h).isTypeI hp
  rw [typeISnd_typeIDivisor hp h] at hI'
  exact eq_thd_of_solutions (Nat.IsErdosStrausSolution.isTypeI_iff.mp hI').1 hsol

/-- Extracting `typeIDivisor` from `typeISnd p x d` recovers `d` for any Type I divisor witness. -/
theorem typeIDivisor_typeISnd {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIDivisorWitness p x d) :
    typeIDivisor p x (typeISnd p x d) = d := by
  rw [typeIDivisor_apply, h.mul_typeISnd hp]
  omega

/-- Necessary modular divisor condition for any Type I Erdős–Straus solution `(x, y, z)` for a
prime `p`: `⌈(p : ℚ) / 4⌉₊ ≤ x ≤ ⌈(p : ℚ) / 2⌉₊` and there exists a positive divisor `d ∣ x ^ 2`
with `d ≡ -p * x (mod 4 * x - p)` expressing `y` and `z` by exact rational closed forms. -/
theorem prop_three {p x y z : ℕ} (hp : p.Prime)
    (hsol : Nat.IsErdosStrausSolution p x y z) (hpy : ¬ p ∣ y) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
        (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] ∧
        (y : ℚ) = ((p : ℚ) * x + d) / (4 * x - p) ∧
        (z : ℚ) = (p : ℚ) * (x + p * ((x : ℚ) ^ 2 / d)) / (4 * x - p) := by
  have hI : Nat.IsErdosStrausSolution.IsTypeI p x y z :=
    Nat.IsErdosStrausSolution.isTypeI_iff.mpr ⟨hsol, hpy⟩
  have hw : IsTypeIDivisorWitness p x (typeIDivisor p x y) :=
    isTypeIDivisorWitness_typeIDivisor hp hI
  refine ⟨hw.ceil_quarter_le, hw.le_ceil_half, typeIDivisor p x y,
    hw.pos_snd, hw.dvd_sq, hw.modEq, ?_, ?_⟩
  · have hy := hw.cast_typeISnd_rat hp
    rwa [typeISnd_typeIDivisor hp hI] at hy
  · have hz := hw.cast_typeIThd_rat hp
    rwa [typeIThd_typeIDivisor hp hI] at hz

/-- Bundled `IsTypeI` form of the Type I necessary modular divisor condition. -/
theorem prop_three_typeI {p x y z : ℕ} (hp : p.Prime)
    (hI : Nat.IsErdosStrausSolution.IsTypeI p x y z) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
        (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] ∧
        (y : ℚ) = ((p : ℚ) * x + d) / (4 * x - p) ∧
        (z : ℚ) = (p : ℚ) * (x + p * ((x : ℚ) ^ 2 / d)) / (4 * x - p) := by
  have ⟨hsol, hpy⟩ := Nat.IsErdosStrausSolution.isTypeI_iff.mp hI
  exact prop_three hp hsol hpy

/-- Unpacked rational unit-fraction form of the Type I necessary modular divisor condition. -/
theorem prop_three_rat {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) (hpy : ¬ p ∣ y) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧
        (d : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)] ∧
        (y : ℚ) = ((p : ℚ) * x + d) / (4 * x - p) ∧
        (z : ℚ) = (p : ℚ) * (x + p * ((x : ℚ) ^ 2 / d)) / (4 * x - p) :=
  prop_three hp (Nat.isErdosStrausSolution_iff_rat.mpr ⟨hp.pos, hx, hxy, hyz, heq⟩) hpy

/-- For any prime `p` and any Type II Erdős–Straus solution `(x, y, z)` for `p`, the extracted
integer `typeIIDivisor p x y` is a valid Type II divisor witness for `(p, x)`. -/
theorem isTypeIIDivisorWitness_typeIIDivisor {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    IsTypeIIDivisorWitness p x (typeIIDivisor p x y) := by
  have ⟨hsol, hpy⟩ := Nat.IsErdosStrausSolution.isTypeII_iff.mp h
  set m := Nat.gcd x (Nat.gcd y z); set a := Nat.gcd x y / m
  set b := Nat.gcd x z / m; set c := Nat.gcd y z / m
  obtain ⟨hm_pos, _, _, hc_pos, _⟩ := gcd_triple_decomp hsol.pos_fst hsol.pos_snd hsol.pos_thd
  change 0 < m at hm_pos; change 0 < c at hc_pos
  obtain ⟨hx_eq, hy_eq, hz_eq, _, _, hd_eq⟩ := typeII_gcd_parametrization hp h
  change x = a * b * m at hx_eq; change y = a * c * m at hy_eq; change z = b * c * m at hz_eq
  change (4 * x - p) * (y / p) - x = a ^ 2 * m at hd_eq
  have h4x : p < 4 * x := lt_four_mul_fst_of_solution hsol
  have hx_lt_yp : x < (4 * x - p) * (y / p) := lt_mul_div_of_dvd_snd hsol hpy
  have ha_le_b : a ≤ b := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hc_pos hm_pos)
    calc a * (c * m) = y := by rw [hy_eq]; ring
      _ ≤ z := hsol.le_snd_thd
      _ = b * (c * m) := by rw [hz_eq]; ring
  rw [isTypeIIDivisorWitness_iff, typeIIDivisor_apply]
  refine ⟨hsol.pos_fst, ceil_quarter_le_fst_of_isErdosStrausSolution hp hsol,
    fst_le_ceil_half_of_isErdosStrausSolution hp hsol, by omega, ?_, ?_, ?_⟩
  · rw [hd_eq, hx_eq]; exact ⟨b ^ 2 * m, by ring⟩
  · rw [hd_eq, hx_eq]
    calc a ^ 2 * m = a * (a * m) := by ring
      _ ≤ b * (a * m) := Nat.mul_le_mul_right (a * m) ha_le_b
      _ = a * b * m := by ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨-((y / p : ℕ) : ℤ), ?_⟩
    push_cast [h4x.le, hx_lt_yp.le]; ring

/-- Recovering the middle denominator `y` from `typeIIDivisor p x y` for any Type II solution. -/
theorem typeIISnd_typeIIDivisor {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    typeIISnd p x (typeIIDivisor p x y) = y := by
  have ⟨hsol, hpy⟩ := Nat.IsErdosStrausSolution.isTypeII_iff.mp h
  have h4x : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp
    (ceil_quarter_le_fst_of_isErdosStrausSolution hp hsol)
  have hx_lt_yp : x < (4 * x - p) * (y / p) := lt_mul_div_of_dvd_snd hsol hpy
  rw [typeIISnd_apply, typeIIDivisor_apply]
  have hadd : p * (x + ((4 * x - p) * (y / p) - x)) = y * (4 * x - p) := by
    calc p * (x + ((4 * x - p) * (y / p) - x))
      _ = (4 * x - p) * (p * (y / p)) := by rw [Nat.add_sub_of_le hx_lt_yp.le]; ring
      _ = y * (4 * x - p) := by rw [Nat.mul_div_cancel' hpy, mul_comm]
  rw [hadd]
  exact Nat.mul_div_left y (by omega)

/-- Recovering the largest denominator `z` from `typeIIDivisor p x y` for any Type II solution. -/
theorem typeIIThd_typeIIDivisor {p x y z : ℕ} (hp : p.Prime)
    (h : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    typeIIThd p x (typeIIDivisor p x y) = z := by
  have ⟨hsol, _⟩ := Nat.IsErdosStrausSolution.isTypeII_iff.mp h
  have hII' := (isTypeIIDivisorWitness_typeIIDivisor hp h).isTypeII hp
  rw [typeIISnd_typeIIDivisor hp h] at hII'
  exact eq_thd_of_solutions (Nat.IsErdosStrausSolution.isTypeII_iff.mp hII').1 hsol

/-- Extracting `typeIIDivisor` from `typeIISnd p x d` recovers `d` for any Type II divisor
witness. -/
theorem typeIIDivisor_typeIISnd {p x d : ℕ} (hp : p.Prime)
    (h : IsTypeIIDivisorWitness p x d) :
    typeIIDivisor p x (typeIISnd p x d) = d := by
  have hy_div : typeIISnd p x d / p = (x + d) / (4 * x - p) := by
    rw [typeIISnd_apply, Nat.mul_div_assoc p (h.sub_dvd_add hp), Nat.mul_div_right _ hp.pos]
  rw [typeIIDivisor_apply, hy_div, Nat.mul_div_cancel' (h.sub_dvd_add hp)]
  omega

/-- Necessary modular divisor condition for any Type II Erdős–Straus solution `(x, y, z)` for a
prime `p`: `⌈(p : ℚ) / 4⌉₊ ≤ x ≤ ⌈(p : ℚ) / 2⌉₊` and there exists a positive divisor `d ∣ x ^ 2`
with `d ≤ x` and `d ≡ -x (mod 4 * x - p)` expressing `y` and `z` by exact rational closed forms. -/
theorem prop_four {p x y z : ℕ} (hp : p.Prime)
    (hsol : Nat.IsErdosStrausSolution p x y z) (hpy : p ∣ y) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧
        (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)] ∧
        (y : ℚ) = (p : ℚ) * (x + d) / (4 * x - p) ∧
        (z : ℚ) = (p : ℚ) * (x + (x : ℚ) ^ 2 / d) / (4 * x - p) := by
  have hII : Nat.IsErdosStrausSolution.IsTypeII p x y z :=
    Nat.IsErdosStrausSolution.isTypeII_iff.mpr ⟨hsol, hpy⟩
  have hw : IsTypeIIDivisorWitness p x (typeIIDivisor p x y) :=
    isTypeIIDivisorWitness_typeIIDivisor hp hII
  refine ⟨hw.ceil_quarter_le, hw.le_ceil_half, typeIIDivisor p x y,
    hw.pos_snd, hw.dvd_sq, hw.le_fst, hw.modEq, ?_, ?_⟩
  · have hy := hw.cast_typeIISnd_rat hp
    rwa [typeIISnd_typeIIDivisor hp hII] at hy
  · have hz := hw.cast_typeIIThd_rat hp
    rwa [typeIIThd_typeIIDivisor hp hII] at hz

/-- Bundled `IsTypeII` form of the Type II necessary modular divisor condition. -/
theorem prop_four_typeII {p x y z : ℕ} (hp : p.Prime)
    (hII : Nat.IsErdosStrausSolution.IsTypeII p x y z) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧
        (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)] ∧
        (y : ℚ) = (p : ℚ) * (x + d) / (4 * x - p) ∧
        (z : ℚ) = (p : ℚ) * (x + (x : ℚ) ^ 2 / d) / (4 * x - p) := by
  have ⟨hsol, hpy⟩ := Nat.IsErdosStrausSolution.isTypeII_iff.mp hII
  exact prop_four hp hsol hpy

/-- Unpacked rational unit-fraction form of the Type II necessary modular divisor condition. -/
theorem prop_four_rat {p x y z : ℕ} (hp : p.Prime) (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) (hpy : p ∣ y) :
    ⌈(p : ℚ) / 4⌉₊ ≤ x ∧ x ≤ ⌈(p : ℚ) / 2⌉₊ ∧
      ∃ d : ℕ, 0 < d ∧ d ∣ x ^ 2 ∧ d ≤ x ∧
        (d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)] ∧
        (y : ℚ) = (p : ℚ) * (x + d) / (4 * x - p) ∧
        (z : ℚ) = (p : ℚ) * (x + (x : ℚ) ^ 2 / d) / (4 * x - p) :=
  prop_four hp (Nat.isErdosStrausSolution_iff_rat.mpr ⟨hp.pos, hx, hxy, hyz, heq⟩) hpy

/-! ### 4. One-to-One Correspondences (`Equiv`) and Equivalence with `ErdosStrausConjecture` -/

/-- Explicit bijection between Type I divisor witnesses `(x, d)` and Type I Erdős–Straus solutions
`(x, y, z)` for any prime `p`. -/
@[expose]
def typeIWitnessEquiv {p : ℕ} (hp : p.Prime) :
    {wd : ℕ × ℕ // IsTypeIDivisorWitness p wd.1 wd.2} ≃
      {sol : ℕ × ℕ × ℕ // Nat.IsErdosStrausSolution.IsTypeI p sol.1 sol.2.1 sol.2.2} where
  toFun wd := ⟨(wd.1.1, typeISnd p wd.1.1 wd.1.2, typeIThd p wd.1.1 wd.1.2), wd.2.isTypeI hp⟩
  invFun sol := ⟨(sol.1.1, typeIDivisor p sol.1.1 sol.1.2.1),
    isTypeIDivisorWitness_typeIDivisor hp sol.2⟩
  left_inv wd := Subtype.ext (Prod.ext rfl (typeIDivisor_typeISnd hp wd.2))
  right_inv sol := Subtype.ext (Prod.ext rfl
    (Prod.ext (typeISnd_typeIDivisor hp sol.2) (typeIThd_typeIDivisor hp sol.2)))

/-- Forward evaluation formula for `typeIWitnessEquiv`. -/
@[simp, grind =]
theorem typeIWitnessEquiv_apply {p : ℕ} (hp : p.Prime)
    (wd : {wd : ℕ × ℕ // IsTypeIDivisorWitness p wd.1 wd.2}) :
    typeIWitnessEquiv hp wd =
      ⟨(wd.1.1, typeISnd p wd.1.1 wd.1.2, typeIThd p wd.1.1 wd.1.2), wd.2.isTypeI hp⟩ :=
  rfl

/-- Inverse evaluation formula for `typeIWitnessEquiv`. -/
@[simp, grind =]
theorem typeIWitnessEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    (sol : {sol : ℕ × ℕ × ℕ // Nat.IsErdosStrausSolution.IsTypeI p sol.1 sol.2.1 sol.2.2}) :
    (typeIWitnessEquiv hp).symm sol =
      ⟨(sol.1.1, typeIDivisor p sol.1.1 sol.1.2.1),
        isTypeIDivisorWitness_typeIDivisor hp sol.2⟩ :=
  rfl

/-- Explicit bijection between Type II divisor witnesses `(x, d)` and Type II Erdős–Straus
solutions `(x, y, z)` for any prime `p`. -/
@[expose]
def typeIIWitnessEquiv {p : ℕ} (hp : p.Prime) :
    {wd : ℕ × ℕ // IsTypeIIDivisorWitness p wd.1 wd.2} ≃
      {sol : ℕ × ℕ × ℕ // Nat.IsErdosStrausSolution.IsTypeII p sol.1 sol.2.1 sol.2.2} where
  toFun wd := ⟨(wd.1.1, typeIISnd p wd.1.1 wd.1.2, typeIIThd p wd.1.1 wd.1.2), wd.2.isTypeII hp⟩
  invFun sol := ⟨(sol.1.1, typeIIDivisor p sol.1.1 sol.1.2.1),
    isTypeIIDivisorWitness_typeIIDivisor hp sol.2⟩
  left_inv wd := Subtype.ext (Prod.ext rfl (typeIIDivisor_typeIISnd hp wd.2))
  right_inv sol := Subtype.ext (Prod.ext rfl
    (Prod.ext (typeIISnd_typeIIDivisor hp sol.2) (typeIIThd_typeIIDivisor hp sol.2)))

/-- Forward evaluation formula for `typeIIWitnessEquiv`. -/
@[simp, grind =]
theorem typeIIWitnessEquiv_apply {p : ℕ} (hp : p.Prime)
    (wd : {wd : ℕ × ℕ // IsTypeIIDivisorWitness p wd.1 wd.2}) :
    typeIIWitnessEquiv hp wd =
      ⟨(wd.1.1, typeIISnd p wd.1.1 wd.1.2, typeIIThd p wd.1.1 wd.1.2), wd.2.isTypeII hp⟩ :=
  rfl

/-- Inverse evaluation formula for `typeIIWitnessEquiv`. -/
@[simp, grind =]
theorem typeIIWitnessEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    (sol : {sol : ℕ × ℕ × ℕ // Nat.IsErdosStrausSolution.IsTypeII p sol.1 sol.2.1 sol.2.2}) :
    (typeIIWitnessEquiv hp).symm sol =
      ⟨(sol.1.1, typeIIDivisor p sol.1.1 sol.1.2.1),
        isTypeIIDivisorWitness_typeIIDivisor hp sol.2⟩ :=
  rfl

/-- Explicit bijection between the disjoint union of Type I and Type II modular divisor witnesses
and all ordered Erdős–Straus solutions `(x, y, z)` for a prime `p`. -/
@[expose]
def divisorWitnessSumEquiv {p : ℕ} (hp : p.Prime) :
    ({wd : ℕ × ℕ // IsTypeIDivisorWitness p wd.1 wd.2} ⊕
      {wd : ℕ × ℕ // IsTypeIIDivisorWitness p wd.1 wd.2}) ≃
      {sol : ℕ × ℕ × ℕ // Nat.IsErdosStrausSolution p sol.1 sol.2.1 sol.2.2} where
  toFun
    | Sum.inl wd => ⟨(typeIWitnessEquiv hp wd).1,
        (Nat.IsErdosStrausSolution.isTypeI_iff.mp (typeIWitnessEquiv hp wd).2).1⟩
    | Sum.inr wd => ⟨(typeIIWitnessEquiv hp wd).1,
        (Nat.IsErdosStrausSolution.isTypeII_iff.mp (typeIIWitnessEquiv hp wd).2).1⟩
  invFun sol :=
    if hpy : p ∣ sol.1.2.1 then
      Sum.inr ((typeIIWitnessEquiv hp).symm
        ⟨sol.1, Nat.IsErdosStrausSolution.isTypeII_iff.mpr ⟨sol.2, hpy⟩⟩)
    else
      Sum.inl ((typeIWitnessEquiv hp).symm
        ⟨sol.1, Nat.IsErdosStrausSolution.isTypeI_iff.mpr ⟨sol.2, hpy⟩⟩)
  left_inv
    | Sum.inl wd => by
      have hnp : ¬ p ∣ typeISnd p wd.1.1 wd.1.2 :=
        (Nat.IsErdosStrausSolution.isTypeI_iff.mp (wd.2.isTypeI hp)).2
      dsimp only
      split_ifs with hpy
      · exact absurd hpy hnp
      · exact congrArg Sum.inl ((typeIWitnessEquiv hp).symm_apply_apply wd)
    | Sum.inr wd => by
      have hpy' : p ∣ typeIISnd p wd.1.1 wd.1.2 :=
        (Nat.IsErdosStrausSolution.isTypeII_iff.mp (wd.2.isTypeII hp)).2
      dsimp only
      split_ifs with hpy
      · exact congrArg Sum.inr ((typeIIWitnessEquiv hp).symm_apply_apply wd)
      · exact absurd hpy' hpy
  right_inv sol := by
    dsimp only
    split_ifs with hpy
    · have heq := (typeIIWitnessEquiv hp).apply_symm_apply
        ⟨sol.1, Nat.IsErdosStrausSolution.isTypeII_iff.mpr ⟨sol.2, hpy⟩⟩
      have hval := congrArg Subtype.val heq
      dsimp only; exact Subtype.ext hval
    · have heq := (typeIWitnessEquiv hp).apply_symm_apply
        ⟨sol.1, Nat.IsErdosStrausSolution.isTypeI_iff.mpr ⟨sol.2, hpy⟩⟩
      have hval := congrArg Subtype.val heq
      dsimp only; exact Subtype.ext hval

/-- Forward evaluation of `divisorWitnessSumEquiv` on a Type I divisor witness. -/
@[simp, grind =]
theorem divisorWitnessSumEquiv_apply_inl {p : ℕ} (hp : p.Prime)
    (wd : {wd : ℕ × ℕ // IsTypeIDivisorWitness p wd.1 wd.2}) :
    divisorWitnessSumEquiv hp (Sum.inl wd) =
      ⟨(wd.1.1, typeISnd p wd.1.1 wd.1.2, typeIThd p wd.1.1 wd.1.2),
        (Nat.IsErdosStrausSolution.isTypeI_iff.mp (wd.2.isTypeI hp)).1⟩ :=
  rfl

/-- Forward evaluation of `divisorWitnessSumEquiv` on a Type II divisor witness. -/
@[simp, grind =]
theorem divisorWitnessSumEquiv_apply_inr {p : ℕ} (hp : p.Prime)
    (wd : {wd : ℕ × ℕ // IsTypeIIDivisorWitness p wd.1 wd.2}) :
    divisorWitnessSumEquiv hp (Sum.inr wd) =
      ⟨(wd.1.1, typeIISnd p wd.1.1 wd.1.2, typeIIThd p wd.1.1 wd.1.2),
        (Nat.IsErdosStrausSolution.isTypeII_iff.mp (wd.2.isTypeII hp)).1⟩ :=
  rfl

/-- Inverse evaluation formula for `divisorWitnessSumEquiv`. -/
@[simp, grind =]
theorem divisorWitnessSumEquiv_symm_apply {p : ℕ} (hp : p.Prime)
    (sol : {sol : ℕ × ℕ × ℕ // Nat.IsErdosStrausSolution p sol.1 sol.2.1 sol.2.2}) :
    (divisorWitnessSumEquiv hp).symm sol =
      if hpy : p ∣ sol.1.2.1 then
        Sum.inr ⟨(sol.1.1, typeIIDivisor p sol.1.1 sol.1.2.1),
          isTypeIIDivisorWitness_typeIIDivisor hp
            (Nat.IsErdosStrausSolution.isTypeII_iff.mpr ⟨sol.2, hpy⟩)⟩
      else
        Sum.inl ⟨(sol.1.1, typeIDivisor p sol.1.1 sol.1.2.1),
          isTypeIDivisorWitness_typeIDivisor hp
            (Nat.IsErdosStrausSolution.isTypeI_iff.mpr ⟨sol.2, hpy⟩)⟩ :=
  rfl

/-- Prime-by-prime equivalence: a prime `p` admits a Type I or Type II modular divisor witness if
and only if `p` admits an ordered Erdős–Straus solution `(x, y, z)`. -/
theorem exists_divisorWitness_iff_exists_isErdosStrausSolution {p : ℕ} (hp : p.Prime) :
    (∃ x d : ℕ, IsTypeIDivisorWitness p x d ∨ IsTypeIIDivisorWitness p x d) ↔
      ∃ x y z : ℕ, Nat.IsErdosStrausSolution p x y z := by
  constructor
  · rintro ⟨x, d, hI | hII⟩
    · have sol := divisorWitnessSumEquiv hp (Sum.inl ⟨(x, d), hI⟩)
      exact ⟨sol.1.1, sol.1.2.1, sol.1.2.2, sol.2⟩
    · have sol := divisorWitnessSumEquiv hp (Sum.inr ⟨(x, d), hII⟩)
      exact ⟨sol.1.1, sol.1.2.1, sol.1.2.2, sol.2⟩
  · rintro ⟨x, y, z, hsol⟩
    rcases (divisorWitnessSumEquiv hp).symm ⟨(x, y, z), hsol⟩ with ⟨⟨x', d⟩, hw⟩ | ⟨⟨x', d⟩, hw⟩
    · exact ⟨x', d, Or.inl hw⟩
    · exact ⟨x', d, Or.inr hw⟩

/-- Necessity direction for Bradford's modular divisor conjecture: if `Nat.ErdosStrausConjecture`
holds for every integer `n ≥ 2`, then `BradfordDivisorConjecture` holds for every prime `p`. -/
theorem bradfordDivisorConjecture_of_erdosStrausConjecture
    (h : Nat.ErdosStrausConjecture) : BradfordDivisorConjecture := by
  rw [bradfordDivisorConjecture_iff_witness]
  intro p hp
  exact (exists_divisorWitness_iff_exists_isErdosStrausSolution hp).mpr
    ((Nat.erdosStrausConjecture_iff_prime.mp h) p hp)

/-- Full logical equivalence between Bradford's modular divisor conjecture and the Erdős–Straus
conjecture (`∀ n ≥ 2, ∃ x ≤ y ≤ z, 4 / n = 1 / x + 1 / y + 1 / z`). -/
theorem bradfordDivisorConjecture_iff_erdosStrausConjecture :
    BradfordDivisorConjecture ↔ Nat.ErdosStrausConjecture :=
  ⟨erdosStrausConjecture_of_bradfordDivisorConjecture,
    bradfordDivisorConjecture_of_erdosStrausConjecture⟩

end Papers.arxiv_2403_16047
