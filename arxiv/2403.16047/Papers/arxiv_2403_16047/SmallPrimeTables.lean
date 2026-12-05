module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Bradford, "Elemental Patterns from the
   Erd\H{o}s Straus Conjecture", arXiv:2403.16047, https://arxiv.org/abs/2403.16047. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2403_16047.NecessaryConditions
public import Papers.arxiv_2403_16047.ResiduePatterns

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Small-Prime Offset Tables and Computable Divisor Search

This module formalizes the computable divisor-witness search and the complete small-prime tables
(`p < 100`) from Section 3 of Kyle Bradford, *Elemental Patterns from the Erdős Straus Conjecture*
(`arXiv:2403.16047`).

Every declaration in this module is proved under standard Lean axioms (zero `megatheorem`, zero
`@[megatheorem_corollary]`, zero `sorry`, zero custom axioms).

## Main declarations

- Computable divisor-witness predicates: `hasTypeIDivisorWitness`,
  `hasTypeIDivisorWitness_eq_true_iff`, `hasTypeIIDivisorWitness`,
  `hasTypeIIDivisorWitness_eq_true_iff`.
- Exact finite sets of Type I offsets, Type II offsets, and admissible smallest denominators:
  `typeIOffsets`, `mem_typeIOffsets_iff`, `typeIIOffsets`, `mem_typeIIOffsets_iff`,
  `admissibleSmallDenominators`, `mem_admissibleSmallDenominators_iff`.
- Complete verification of Table 1 (`p < 100`, including the repaired `p = 47` offset set
  `{0, 1, 2, 3, 4, 6, 8, 9, 12}`): `typeIOffsets_lt_thirty`, `typeIOffsets_thirty_to_sixty`,
  `typeIOffsets_sixty_to_hundred`, `typeIOffsets_fortySeven_ne_table_one`.
- Complete verification of Table 2 (`p < 100`) and small-prime conjecture verification:
  `typeIIOffsets_lt_thirty`, `typeIIOffsets_thirty_to_sixty`, `typeIIOffsets_sixty_to_hundred`,
  `exists_divisorWitness_of_prime_lt_hundred`, `exists_isErdosStrausSolution_of_prime_lt_hundred`.

## Source correspondence

- `divisors.tex`, Section 3 (`Computation motivation toward a
  solution`, lines 146–239):
  - Figure 1 (`\label{fig: one}`, lines 150–153): `admissibleSmallDenominators`,
    `mem_admissibleSmallDenominators_iff`, `exists_isErdosStrausSolution_of_prime_lt_hundred`.
  - Table 1 (`\label{tab: one}`, lines 158–193): `typeIOffsets`, `mem_typeIOffsets_iff`,
    `typeIOffsets_lt_thirty`, `typeIOffsets_thirty_to_sixty`, `typeIOffsets_sixty_to_hundred`,
    `typeIOffsets_fortySeven_ne_table_one`.
  - Table 2 (`\label{tab: two}`, lines 200–235): `typeIIOffsets`, `mem_typeIIOffsets_iff`,
    `typeIIOffsets_lt_thirty`, `typeIIOffsets_thirty_to_sixty`, `typeIIOffsets_sixty_to_hundred`.

## Formalization Notes

- In `divisors.tex`, Section 3, Table 1 (`\label{tab: one}`,
  line 175), the row for `p = 47` (`⌈47 / 4⌉ = 12`) lists `{0, 1, 2, 3, 4, 5, 9, 12}`. As verified
  in `typeIOffsets_thirty_to_sixty` and `typeIOffsets_fortySeven_ne_table_one`, `k = 5` (`x = 17`)
  admits no Type I solution whereas `k = 6` (`x = 18`) and `k = 8` (`x = 20`) do, so the exact set
  of Type I offsets for `p = 47` is `{0, 1, 2, 3, 4, 6, 8, 9, 12}`. All other rows of Table 1 and
  all rows of Table 2 match their exact solution sets.
-/

public section

namespace Papers.arxiv_2403_16047

open PaperLib

/-! ### 1. Computable Divisor-Witness Predicates and Offset Finsets -/

private lemma pos_dvd_sq_iff_exists_mul {x d : ℕ} (hx : 0 < x) :
    (0 < d ∧ d ∣ x ^ 2) ↔
      ∃ u < x + 1, 1 ≤ u ∧ x % u = 0 ∧
        ∃ v < x + 1, 1 ≤ v ∧ x % v = 0 ∧ d = u * v := by
  constructor
  · rintro ⟨hd0, hddvd⟩
    set u : ℕ := Nat.gcd d x
    have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left x hd0
    have hud : u ∣ d := Nat.gcd_dvd_left d x
    have hux : u ∣ x := Nat.gcd_dvd_right d x
    have hu_le : u ≤ x := Nat.le_of_dvd hx hux
    set v : ℕ := d / u
    have huv : u * v = d := Nat.mul_div_cancel' hud
    have hv_pos : 0 < v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at huv; omega
    have hcop : Nat.Coprime v (x / u) := Nat.coprime_div_gcd_div_gcd hu_pos
    have hmul_dvd : u * v ∣ u * (x * (x / u)) := by
      rw [huv, ← mul_assoc, mul_comm u x, mul_assoc x u (x / u), Nat.mul_div_cancel' hux, ← sq]
      exact hddvd
    have hv_dvd_mul : v ∣ x * (x / u) := (Nat.mul_dvd_mul_iff_left hu_pos).mp hmul_dvd
    have hvx : v ∣ x := hcop.dvd_of_dvd_mul_right hv_dvd_mul
    have hv_le : v ≤ x := Nat.le_of_dvd hx hvx
    exact ⟨u, Nat.lt_succ_of_le hu_le, hu_pos, Nat.mod_eq_zero_of_dvd hux,
      v, Nat.lt_succ_of_le hv_le, hv_pos, Nat.mod_eq_zero_of_dvd hvx, huv.symm⟩
  · rintro ⟨u, _, hu1, hux, v, _, hv1, hvx, rfl⟩
    refine ⟨Nat.mul_pos hu1 hv1, ?_⟩
    rw [sq]
    exact mul_dvd_mul (Nat.dvd_of_mod_eq_zero hux) (Nat.dvd_of_mod_eq_zero hvx)

private lemma int_modEq_neg_iff_add_mod_eq_zero {p x a : ℕ} (hlt : p < 4 * x) :
    ((a : ℤ) ≡ -((p : ℤ) * x) [ZMOD (4 * (x : ℤ) - p)]) ↔ (a + p * x) % (4 * x - p) = 0 := by
  rw [Int.modEq_iff_dvd, ← Nat.dvd_iff_mod_eq_zero, ← Int.ofNat_dvd]
  have hsub : ((4 * x - p : ℕ) : ℤ) = 4 * (x : ℤ) - p := by omega
  have hadd : ((a + p * x : ℕ) : ℤ) = (a : ℤ) - -((p : ℤ) * x) := by push_cast; ring
  rw [hsub, hadd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩

private lemma int_modEq_neg_fst_iff_add_mod_eq_zero {p x d : ℕ} (hlt : p < 4 * x) :
    ((d : ℤ) ≡ -(x : ℤ) [ZMOD (4 * (x : ℤ) - p)]) ↔ (d + x) % (4 * x - p) = 0 := by
  rw [Int.modEq_iff_dvd, ← Nat.dvd_iff_mod_eq_zero, ← Int.ofNat_dvd]
  have hsub : ((4 * x - p : ℕ) : ℤ) = 4 * (x : ℤ) - p := by omega
  have hadd : ((d + x : ℕ) : ℤ) = (d : ℤ) - -(x : ℤ) := by push_cast; ring
  rw [hsub, hadd]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩

/-- Computable Boolean check deciding whether `(p, x)` admits a Type I divisor witness
`d ∣ x ^ 2`, expressed via pairs of divisors `(u, v)` of `x` (`d = u * v`). -/
@[expose]
def hasTypeIDivisorWitness (p x : ℕ) : Bool :=
  decide (0 < x ∧ (p + 3) / 4 ≤ x ∧ x ≤ (p + 1) / 2 ∧
    ∃ u < x + 1, 1 ≤ u ∧ x % u = 0 ∧
      ∃ v < x + 1, 1 ≤ v ∧ x % v = 0 ∧ (u * v + p * x) % (4 * x - p) = 0)

/-- Definitional equality for `hasTypeIDivisorWitness`. -/
lemma hasTypeIDivisorWitness_def (p x : ℕ) :
    hasTypeIDivisorWitness p x =
      decide (0 < x ∧ (p + 3) / 4 ≤ x ∧ x ≤ (p + 1) / 2 ∧
        ∃ u < x + 1, 1 ≤ u ∧ x % u = 0 ∧
          ∃ v < x + 1, 1 ≤ v ∧ x % v = 0 ∧ (u * v + p * x) % (4 * x - p) = 0) :=
  rfl

/-- Characterization of `hasTypeIDivisorWitness p x = true` as the existence of a Type I divisor
witness for `(p, x)`. -/
@[simp, grind =]
theorem hasTypeIDivisorWitness_eq_true_iff {p x : ℕ} (hp : p.Prime) :
    hasTypeIDivisorWitness p x = true ↔ ∃ d : ℕ, IsTypeIDivisorWitness p x d := by
  rw [hasTypeIDivisorWitness_def, decide_eq_true_eq]
  constructor
  · rintro ⟨hx0, hxlo, hxhi, u, hult, hu1, hux, v, hvlt, hv1, hvx, hmod⟩
    have hlt : p < 4 * x :=
      lt_four_mul_of_prime_of_ceil_quarter_le hp (by rw [ceil_quarter_eq]; exact hxlo)
    have hd := (pos_dvd_sq_iff_exists_mul hx0).mpr ⟨u, hult, hu1, hux, v, hvlt, hv1, hvx, rfl⟩
    refine ⟨u * v, ?_⟩
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    exact ⟨hx0, hxlo, hxhi, hd.1, hd.2, (int_modEq_neg_iff_add_mod_eq_zero hlt).mpr hmod⟩
  · rintro ⟨d, hw⟩
    have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp hw.ceil_quarter_le
    rw [isTypeIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq] at hw
    rcases hw with ⟨hx0, hxlo, hxhi, hd0, hddvd, hmod⟩
    rcases (pos_dvd_sq_iff_exists_mul hx0).mp ⟨hd0, hddvd⟩ with
      ⟨u, hult, hu1, hux, v, hvlt, hv1, hvx, rfl⟩
    exact ⟨hx0, hxlo, hxhi, u, hult, hu1, hux, v, hvlt, hv1, hvx,
      (int_modEq_neg_iff_add_mod_eq_zero hlt).mp hmod⟩

/-- Computable Boolean check deciding whether `(p, x)` admits a Type II divisor witness
`1 ≤ d ≤ x` with `x ^ 2 % d = 0` and `(d + x) % (4 * x - p) = 0`. -/
@[expose]
def hasTypeIIDivisorWitness (p x : ℕ) : Bool :=
  decide (0 < x ∧ (p + 3) / 4 ≤ x ∧ x ≤ (p + 1) / 2 ∧
    ∃ d < x + 1, 1 ≤ d ∧ x ^ 2 % d = 0 ∧ (d + x) % (4 * x - p) = 0)

/-- Definitional equality for `hasTypeIIDivisorWitness`. -/
lemma hasTypeIIDivisorWitness_def (p x : ℕ) :
    hasTypeIIDivisorWitness p x =
      decide (0 < x ∧ (p + 3) / 4 ≤ x ∧ x ≤ (p + 1) / 2 ∧
        ∃ d < x + 1, 1 ≤ d ∧ x ^ 2 % d = 0 ∧ (d + x) % (4 * x - p) = 0) :=
  rfl

/-- Characterization of `hasTypeIIDivisorWitness p x = true` as the existence of a Type II divisor
witness for `(p, x)`. -/
@[simp, grind =]
theorem hasTypeIIDivisorWitness_eq_true_iff {p x : ℕ} (hp : p.Prime) :
    hasTypeIIDivisorWitness p x = true ↔ ∃ d : ℕ, IsTypeIIDivisorWitness p x d := by
  rw [hasTypeIIDivisorWitness_def, decide_eq_true_eq]
  constructor
  · rintro ⟨hx0, hxlo, hxhi, d, hdlt, hd1, hddvd, hmod⟩
    have hlt : p < 4 * x :=
      lt_four_mul_of_prime_of_ceil_quarter_le hp (by rw [ceil_quarter_eq]; exact hxlo)
    refine ⟨d, ?_⟩
    rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq]
    exact ⟨hx0, hxlo, hxhi, hd1, Nat.dvd_of_mod_eq_zero hddvd, Nat.lt_succ_iff.mp hdlt,
      (int_modEq_neg_fst_iff_add_mod_eq_zero hlt).mpr hmod⟩
  · rintro ⟨d, hw⟩
    have hlt : p < 4 * x := lt_four_mul_of_prime_of_ceil_quarter_le hp hw.ceil_quarter_le
    rw [isTypeIIDivisorWitness_iff, ceil_quarter_eq, ceil_half_eq] at hw
    rcases hw with ⟨hx0, hxlo, hxhi, hd0, hddvd, hdle, hmod⟩
    exact ⟨hx0, hxlo, hxhi, d, Nat.lt_succ_of_le hdle, hd0,
      Nat.mod_eq_zero_of_dvd hddvd, (int_modEq_neg_fst_iff_add_mod_eq_zero hlt).mp hmod⟩

/-- Computable finite set of all Type I offsets `k` (`x = ⌈p / 4⌉₊ + k`) for `p`. -/
@[expose]
def typeIOffsets (p : ℕ) : Finset ℕ :=
  (Finset.Icc 0 ((p + 3) / 4)).filter fun k ↦ hasTypeIDivisorWitness p ((p + 3) / 4 + k)

/-- Definitional equality for `typeIOffsets`. -/
lemma typeIOffsets_def (p : ℕ) :
    typeIOffsets p =
      (Finset.Icc 0 ((p + 3) / 4)).filter fun k ↦ hasTypeIDivisorWitness p ((p + 3) / 4 + k) :=
  rfl

/-- For any prime `p` and offset `k : ℕ`, `k ∈ typeIOffsets p` if and only if there exists a Type I
Erdős–Straus solution `(⌈(p : ℚ) / 4⌉₊ + k, y, z)` for `p`. -/
@[simp, grind =]
theorem mem_typeIOffsets_iff {p k : ℕ} (hp : p.Prime) :
    k ∈ typeIOffsets p ↔
      ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeI p (⌈(p : ℚ) / 4⌉₊ + k) y z := by
  rw [typeIOffsets_def, Finset.mem_filter, Finset.mem_Icc, hasTypeIDivisorWitness_eq_true_iff hp,
    ← ceil_quarter_eq]
  constructor
  · rintro ⟨_, d, hw⟩
    exact ⟨typeISnd p (⌈(p : ℚ) / 4⌉₊ + k) d, typeIThd p (⌈(p : ℚ) / 4⌉₊ + k) d, hw.isTypeI hp⟩
  · rintro ⟨y, z, hI⟩
    have hw := isTypeIDivisorWitness_typeIDivisor hp hI
    have hk_le : k ≤ ⌈(p : ℚ) / 4⌉₊ := le_ceil_quarter_of_add_le_ceil_half hw.le_ceil_half
    exact ⟨⟨Nat.zero_le k, hk_le⟩, typeIDivisor p (⌈(p : ℚ) / 4⌉₊ + k) y, hw⟩

/-- Computable finite set of all Type II offsets `k` (`x = ⌈p / 4⌉₊ + k`) for `p`. -/
@[expose]
def typeIIOffsets (p : ℕ) : Finset ℕ :=
  (Finset.Icc 0 ((p + 3) / 4)).filter fun k ↦ hasTypeIIDivisorWitness p ((p + 3) / 4 + k)

/-- Definitional equality for `typeIIOffsets`. -/
lemma typeIIOffsets_def (p : ℕ) :
    typeIIOffsets p =
      (Finset.Icc 0 ((p + 3) / 4)).filter fun k ↦ hasTypeIIDivisorWitness p ((p + 3) / 4 + k) :=
  rfl

/-- For any prime `p` and offset `k : ℕ`, `k ∈ typeIIOffsets p` if and only if there exists a
Type II Erdős–Straus solution `(⌈(p : ℚ) / 4⌉₊ + k, y, z)` for `p`. -/
@[simp, grind =]
theorem mem_typeIIOffsets_iff {p k : ℕ} (hp : p.Prime) :
    k ∈ typeIIOffsets p ↔
      ∃ y z : ℕ, Nat.IsErdosStrausSolution.IsTypeII p (⌈(p : ℚ) / 4⌉₊ + k) y z := by
  rw [typeIIOffsets_def, Finset.mem_filter, Finset.mem_Icc, hasTypeIIDivisorWitness_eq_true_iff hp,
    ← ceil_quarter_eq]
  constructor
  · rintro ⟨_, d, hw⟩
    exact ⟨typeIISnd p (⌈(p : ℚ) / 4⌉₊ + k) d, typeIIThd p (⌈(p : ℚ) / 4⌉₊ + k) d, hw.isTypeII hp⟩
  · rintro ⟨y, z, hII⟩
    have hw := isTypeIIDivisorWitness_typeIIDivisor hp hII
    have hk_le : k ≤ ⌈(p : ℚ) / 4⌉₊ := le_ceil_quarter_of_add_le_ceil_half hw.le_ceil_half
    exact ⟨⟨Nat.zero_le k, hk_le⟩, typeIIDivisor p (⌈(p : ℚ) / 4⌉₊ + k) y, hw⟩

/-- Computable finite set of all admissible smallest denominators `x` for which `p` admits an
ordered Erdős–Straus solution `(x, y, z)`. -/
@[expose]
def admissibleSmallDenominators (p : ℕ) : Finset ℕ :=
  (Finset.Icc ((p + 3) / 4) ((p + 1) / 2)).filter fun x ↦
    hasTypeIDivisorWitness p x || hasTypeIIDivisorWitness p x

/-- Definitional equality for `admissibleSmallDenominators`. -/
lemma admissibleSmallDenominators_def (p : ℕ) :
    admissibleSmallDenominators p =
      (Finset.Icc ((p + 3) / 4) ((p + 1) / 2)).filter fun x ↦
        hasTypeIDivisorWitness p x || hasTypeIIDivisorWitness p x :=
  rfl

/-- For any prime `p` and natural number `x`, `x ∈ admissibleSmallDenominators p` if and only if
there exist `y, z : ℕ` such that `(x, y, z)` is an ordered Erdős–Straus solution for `p`. -/
@[simp, grind =]
theorem mem_admissibleSmallDenominators_iff {p x : ℕ} (hp : p.Prime) :
    x ∈ admissibleSmallDenominators p ↔ ∃ y z : ℕ, Nat.IsErdosStrausSolution p x y z := by
  rw [admissibleSmallDenominators_def, Finset.mem_filter, Finset.mem_Icc, Bool.or_eq_true,
    hasTypeIDivisorWitness_eq_true_iff hp, hasTypeIIDivisorWitness_eq_true_iff hp,
    ← ceil_quarter_eq, ← ceil_half_eq]
  constructor
  · rintro ⟨_, ⟨d, hw⟩ | ⟨d, hw⟩⟩
    · exact ⟨typeISnd p x d, typeIThd p x d,
        (Nat.IsErdosStrausSolution.isTypeI_iff.mp (hw.isTypeI hp)).1⟩
    · exact ⟨typeIISnd p x d, typeIIThd p x d,
        (Nat.IsErdosStrausSolution.isTypeII_iff.mp (hw.isTypeII hp)).1⟩
  · rintro ⟨y, z, hsol⟩
    refine ⟨⟨ceil_quarter_le_fst_of_isErdosStrausSolution hp hsol,
      fst_le_ceil_half_of_isErdosStrausSolution hp hsol⟩, ?_⟩
    rcases hsol.isTypeI_or_isTypeII with hI | hII
    · exact Or.inl ⟨typeIDivisor p x y, isTypeIDivisorWitness_typeIDivisor hp hI⟩
    · exact Or.inr ⟨typeIIDivisor p x y, isTypeIIDivisorWitness_typeIIDivisor hp hII⟩

private lemma typeIOffsets_eq_of_forall {p : ℕ} {S : Finset ℕ} {L : List ℕ}
    (hL : L.toFinset = S)
    (hS : ∀ k ∈ L, k ≤ (p + 3) / 4)
    (h : ∀ k : Fin ((p + 3) / 4 + 1),
      hasTypeIDivisorWitness p ((p + 3) / 4 + k.1) = decide (k.1 ∈ L)) :
    typeIOffsets p = S := by
  subst hL
  ext k
  rw [typeIOffsets_def, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨_, hle⟩, hw⟩
    have hk := h ⟨k, Nat.lt_succ_of_le hle⟩
    rw [hw, eq_comm, decide_eq_true_eq] at hk
    exact hk
  · intro hkL
    have hle := hS k hkL
    refine ⟨⟨Nat.zero_le k, hle⟩, ?_⟩
    have hk := h ⟨k, Nat.lt_succ_of_le hle⟩
    rw [decide_eq_true hkL] at hk
    exact hk

private lemma typeIIOffsets_eq_of_forall {p : ℕ} {S : Finset ℕ} {L : List ℕ}
    (hL : L.toFinset = S)
    (hS : ∀ k ∈ L, k ≤ (p + 3) / 4)
    (h : ∀ k : Fin ((p + 3) / 4 + 1),
      hasTypeIIDivisorWitness p ((p + 3) / 4 + k.1) = decide (k.1 ∈ L)) :
    typeIIOffsets p = S := by
  subst hL
  ext k
  rw [typeIIOffsets_def, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset]
  constructor
  · rintro ⟨⟨_, hle⟩, hw⟩
    have hk := h ⟨k, Nat.lt_succ_of_le hle⟩
    rw [hw, eq_comm, decide_eq_true_eq] at hk
    exact hk
  · intro hkL
    have hle := hS k hkL
    refine ⟨⟨Nat.zero_le k, hle⟩, ?_⟩
    have hk := h ⟨k, Nat.lt_succ_of_le hle⟩
    rw [decide_eq_true hkL] at hk
    exact hk

/-! ### 2. Table 1 Verification: All Type I Offsets for Primes `p < 100` -/

/-- Exact Type I offset sets (`Table 1`) for primes `p < 30`:
`2, 3, 5, 7, 11, 13, 17, 19, 23, 29`. -/
theorem typeIOffsets_lt_thirty :
    typeIOffsets 2 = ∅ ∧
    typeIOffsets 3 = {0, 1} ∧
    typeIOffsets 5 = {0} ∧
    typeIOffsets 7 = {0, 1, 2} ∧
    typeIOffsets 11 = {0, 1, 3} ∧
    typeIOffsets 13 = {0, 1} ∧
    typeIOffsets 17 = {0, 1} ∧
    typeIOffsets 19 = {0, 1, 3, 5} ∧
    typeIOffsets 23 = {0, 1, 2, 3, 4, 6} ∧
    typeIOffsets 29 = {0, 3} := by
  refine ⟨typeIOffsets_eq_of_forall (L := []) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 2]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3, 5]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 2, 3, 4, 6]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 3]) (by simp) (by simp) (by decide)⟩

/-- Exact Type I offset sets (`Table 1`, with repaired `p = 47` row `{0, 1, 2, 3, 4, 6, 8, 9, 12}`)
for primes `30 < p < 60`: `31, 37, 41, 43, 47, 53, 59`. -/
theorem typeIOffsets_thirty_to_sixty :
    typeIOffsets 31 = {0, 1, 2, 4, 8} ∧
    typeIOffsets 37 = {0, 2, 4, 6} ∧
    typeIOffsets 41 = {0, 1, 7} ∧
    typeIOffsets 43 = {0, 1, 4, 7, 11} ∧
    typeIOffsets 47 = {0, 1, 2, 3, 4, 6, 8, 9, 12} ∧
    typeIOffsets 53 = {0, 1, 2, 6, 7, 10} ∧
    typeIOffsets 59 = {0, 1, 3, 4, 5, 9, 10, 15} := by
  refine ⟨typeIOffsets_eq_of_forall (L := [0, 1, 2, 4, 8]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 2, 4, 6]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 7]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 4, 7, 11]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 2, 3, 4, 6, 8, 9, 12]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 2, 6, 7, 10]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3, 4, 5, 9, 10, 15]) (by simp) (by simp) (by decide)⟩

/-- Exact Type I offset sets (`Table 1`) for primes `60 < p < 100`:
`61, 67, 71, 73, 79, 83, 89, 97`. -/
theorem typeIOffsets_sixty_to_hundred :
    typeIOffsets 61 = {0, 2, 5, 7, 8} ∧
    typeIOffsets 67 = {0, 1, 3, 4, 7, 11, 13, 17} ∧
    typeIOffsets 71 = {0, 1, 2, 3, 4, 6, 8, 9, 12, 14, 18} ∧
    typeIOffsets 73 = {1, 2, 3} ∧
    typeIOffsets 79 = {0, 1, 2, 4, 5, 8, 10, 16, 20} ∧
    typeIOffsets 83 = {0, 1, 3, 5, 6, 7, 9, 15, 21} ∧
    typeIOffsets 89 = {0, 1, 3, 16} ∧
    typeIOffsets 97 = {0, 1, 3, 9} := by
  refine ⟨typeIOffsets_eq_of_forall (L := [0, 2, 5, 7, 8]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3, 4, 7, 11, 13, 17]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 2, 3, 4, 6, 8, 9, 12, 14, 18])
      (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [1, 2, 3]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 2, 4, 5, 8, 10, 16, 20])
      (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3, 5, 6, 7, 9, 15, 21])
      (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3, 16]) (by simp) (by simp) (by decide),
    typeIOffsets_eq_of_forall (L := [0, 1, 3, 9]) (by simp) (by simp) (by decide)⟩

/-- Refutation of the printed `p = 47` row `{0, 1, 2, 3, 4, 5, 9, 12}` in Table 1:
`5 ∉ typeIOffsets 47` while `6 ∈ typeIOffsets 47` and `8 ∈ typeIOffsets 47`. -/
theorem typeIOffsets_fortySeven_ne_table_one :
    typeIOffsets 47 ≠ ({0, 1, 2, 3, 4, 5, 9, 12} : Finset ℕ) ∧
      5 ∉ typeIOffsets 47 ∧ 6 ∈ typeIOffsets 47 ∧ 8 ∈ typeIOffsets 47 := by
  have h5 : 5 ∉ typeIOffsets 47 := by
    rw [typeIOffsets_thirty_to_sixty.2.2.2.2.1]; decide
  have h6 : 6 ∈ typeIOffsets 47 := by
    rw [typeIOffsets_thirty_to_sixty.2.2.2.2.1]; decide
  have h8 : 8 ∈ typeIOffsets 47 := by
    rw [typeIOffsets_thirty_to_sixty.2.2.2.2.1]; decide
  refine ⟨fun h ↦ h5 (h ▸ by simp), h5, h6, h8⟩

/-! ### 3. Table 2 Verification: All Type II Offsets for Primes `p < 100` -/

/-- Exact Type II offset sets (`Table 2`) for primes `p < 30`:
`2, 3, 5, 7, 11, 13, 17, 19, 23, 29`. -/
theorem typeIIOffsets_lt_thirty :
    typeIIOffsets 2 = {0} ∧
    typeIIOffsets 3 = {0} ∧
    typeIIOffsets 5 = {0} ∧
    typeIIOffsets 7 = {0} ∧
    typeIIOffsets 11 = {0, 1} ∧
    typeIIOffsets 13 = {0} ∧
    typeIIOffsets 17 = {0, 1} ∧
    typeIIOffsets 19 = {0, 1} ∧
    typeIIOffsets 23 = {0, 2} ∧
    typeIIOffsets 29 = {0, 2} := by
  refine ⟨typeIIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 2]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 2]) (by simp) (by simp) (by decide)⟩

/-- Exact Type II offset sets (`Table 2`) for primes `30 < p < 60`:
`31, 37, 41, 43, 47, 53, 59`. -/
theorem typeIIOffsets_thirty_to_sixty :
    typeIIOffsets 31 = {0, 1} ∧
    typeIIOffsets 37 = {0} ∧
    typeIIOffsets 41 = {0, 1, 3} ∧
    typeIIOffsets 43 = {0, 1} ∧
    typeIIOffsets 47 = {0, 2, 4} ∧
    typeIIOffsets 53 = {0, 4} ∧
    typeIIOffsets 59 = {0, 1, 2, 5} := by
  refine ⟨typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1, 3]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 2, 4]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 4]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1, 2, 5]) (by simp) (by simp) (by decide)⟩

/-- Exact Type II offset sets (`Table 2`) for primes `60 < p < 100`:
`61, 67, 71, 73, 79, 83, 89, 97`. -/
theorem typeIIOffsets_sixty_to_hundred :
    typeIIOffsets 61 = {0, 2} ∧
    typeIIOffsets 67 = {0, 1} ∧
    typeIIOffsets 71 = {0, 1, 2, 6} ∧
    typeIIOffsets 73 = {1, 2} ∧
    typeIIOffsets 79 = {0, 1} ∧
    typeIIOffsets 83 = {0, 3, 7} ∧
    typeIIOffsets 89 = {0, 1, 3, 7} ∧
    typeIIOffsets 97 = {0, 1, 3} := by
  refine ⟨typeIIOffsets_eq_of_forall (L := [0, 2]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1, 2, 6]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [1, 2]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 3, 7]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1, 3, 7]) (by simp) (by simp) (by decide),
    typeIIOffsets_eq_of_forall (L := [0, 1, 3]) (by simp) (by simp) (by decide)⟩

/-! ### 4. Unconditional Verification for All Primes `p < 100` -/

/-- Every prime `p < 100` admits a Type I or Type II modular divisor witness (in particular
`p = 73`, the unique prime `< 100` with `p % 24 = 1`, admits witnesses at `k ∈ {1, 2, 3}`). -/
theorem exists_divisorWitness_of_prime_lt_hundred {p : ℕ} (hp : p.Prime) (hlt : p < 100) :
    ∃ x d : ℕ, IsTypeIDivisorWitness p x d ∨ IsTypeIIDivisorWitness p x d := by
  rcases eq_or_ne p 73 with rfl | hp73
  · exact ⟨20, 10, Or.inl isTypeIDivisorWitness_seventyThree_twenty_ten.2.1⟩
  · have h840 : p % 840 ∉ mordellExceptionalResidues := by
      rw [mem_mordellExceptionalResidues, Nat.mod_eq_of_lt (by omega)]
      have hp2 : 2 ≤ p := hp.two_le
      omega
    exact exists_divisorWitness_of_not_mem_mordellExceptionalResidues hp h840

/-- Every prime `p < 100` admits an ordered Erdős–Straus solution `(x, y, z)`. -/
theorem exists_isErdosStrausSolution_of_prime_lt_hundred {p : ℕ} (hp : p.Prime) (hlt : p < 100) :
    ∃ x y z : ℕ, Nat.IsErdosStrausSolution p x y z :=
  (exists_divisorWitness_iff_exists_isErdosStrausSolution hp).mp
    (exists_divisorWitness_of_prime_lt_hundred hp hlt)

end Papers.arxiv_2403_16047
