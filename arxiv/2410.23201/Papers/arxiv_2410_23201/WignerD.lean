module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Monteverdi, Elizabeth
   Winstanley, "Some addition theorems for spin-weighted spherical harmonics", arXiv:2410.23201
   (v1), https://arxiv.org/abs/2410.23201v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Wigner $D$-Matrices and Spin-Weighted Spherical Harmonics

Formalizes integer and half-integer spin quantum numbers `SpinHalfInt`, the Wigner small-$d$
matrices `wignerSmallD`, the Wigner $D$-matrices `wignerDConj`, and the spin-weighted spherical
harmonics `swsh` (${}_s Y_\ell^m(\theta, \phi)$) following Definition 1 of Monteverdi and
Winstanley (`arXiv:2410.23201v1`), together with the Rodrigues derivative representation on
$(0, \pi)$, the coincidence evaluation ${}_s Y_\ell^m(0, 0)$, and the spin-0 bridge to
`SphericalHarmonic.sphericalHarmonic`.

## Main declarations

* `Papers.arxiv_2410_23201.SpinHalfInt`, `Papers.arxiv_2410_23201.SpinHalfInt.Admissible`,
  `Papers.arxiv_2410_23201.azimRange`, `Papers.arxiv_2410_23201.negOnePow`.
* `Papers.arxiv_2410_23201.wignerSmallD`, `Papers.arxiv_2410_23201.wignerSmallD_eq_rodrigues`,
  `Papers.arxiv_2410_23201.wignerSmallD_zero`, `Papers.arxiv_2410_23201.wignerSmallD_neg`,
  `Papers.arxiv_2410_23201.wignerDConj`.
* `Papers.arxiv_2410_23201.swsh`, `Papers.arxiv_2410_23201.swsh_zero_zero`,
  `Papers.arxiv_2410_23201.swsh_zero_eq_sphericalHarmonic`.

## Source correspondence

* `swsh.tex` (`arXiv:2410.23201v1`, Section III):
  - `\label{def:swsh}` (Definition 1, eqs. `(3.1)`–`(3.3)`): `SpinHalfInt`, `wignerSmallD`,
    `wignerSmallDRodrigues`, `wignerSmallD_eq_rodrigues`, `wignerDConj`, `swsh`.
  - Remark after `\label{def:swsh}`: `negOnePow_re_eq_zero_of_isHalfInt`.
  - `\label{eq:swsh2}` (Lemma 7, eq. `(3.9)`): `swsh_zero_zero`.

## Formalization Notes

None.
-/

noncomputable section

open scoped Real Topology Polynomial

namespace Papers.arxiv_2410_23201

section SpinHalfIntAPI

@[expose] public section

-- ## Integer and half-integer spin quantum numbers

/-- Half-integer (or integer) quantum number represented by its doubled integer value `twice = 2s`.
Supports both integer spins (`Even s.twice`) and half-integer spins (`Odd s.twice`). -/
@[ext]
structure SpinHalfInt : Type where
  /-- Doubled integer value `2s`. -/
  twice : ℤ
  deriving DecidableEq

namespace SpinHalfInt

/-- Zero spin `0 = ⟨0⟩`. -/
instance instZeroSpinHalfInt : Zero SpinHalfInt := ⟨⟨0⟩⟩

/-- Unit integer spin `1 = ⟨2⟩`. -/
instance instOneSpinHalfInt : One SpinHalfInt := ⟨⟨2⟩⟩

/-- Addition of half-integer spin quantum numbers via their doubled integer values. -/
instance instAddSpinHalfInt : Add SpinHalfInt := ⟨fun a b ↦ ⟨a.twice + b.twice⟩⟩

/-- Subtraction of half-integer spin quantum numbers via their doubled integer values. -/
instance instSubSpinHalfInt : Sub SpinHalfInt := ⟨fun a b ↦ ⟨a.twice - b.twice⟩⟩

/-- Negation of a half-integer spin quantum number via its doubled integer value. -/
instance instNegSpinHalfInt : Neg SpinHalfInt := ⟨fun a ↦ ⟨-a.twice⟩⟩

/-- Strict order on half-integer spin quantum numbers induced by `twice`. -/
instance instLTSpinHalfInt : LT SpinHalfInt := ⟨fun a b ↦ a.twice < b.twice⟩

/-- Weak order on half-integer spin quantum numbers induced by `twice`. -/
instance instLESpinHalfInt : LE SpinHalfInt := ⟨fun a b ↦ a.twice ≤ b.twice⟩

/-- Decidable strict inequality on `SpinHalfInt`. -/
instance instDecidableLT (a b : SpinHalfInt) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.twice < b.twice))

/-- Decidable weak inequality on `SpinHalfInt`. -/
instance instDecidableLE (a b : SpinHalfInt) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.twice ≤ b.twice))

@[simp] lemma zero_twice : (0 : SpinHalfInt).twice = 0 := rfl
@[simp] lemma one_twice : (1 : SpinHalfInt).twice = 2 := rfl
@[simp] lemma add_twice (a b : SpinHalfInt) : (a + b).twice = a.twice + b.twice := rfl
@[simp] lemma sub_twice (a b : SpinHalfInt) : (a - b).twice = a.twice - b.twice := rfl
@[simp] lemma neg_twice (a : SpinHalfInt) : (-a).twice = -a.twice := rfl
@[simp] lemma lt_iff_twice (a b : SpinHalfInt) : a < b ↔ a.twice < b.twice := Iff.rfl
@[simp] lemma le_iff_twice (a b : SpinHalfInt) : a ≤ b ↔ a.twice ≤ b.twice := Iff.rfl

/-- Additive commutative group structure on `SpinHalfInt` isomorphic to `(1/2)ℤ`. -/
instance instAddCommGroupSpinHalfInt : AddCommGroup SpinHalfInt where
  add_assoc a b c := by ext; simp [add_assoc]
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  neg_add_cancel a := by ext; simp
  add_comm a b := by ext; simp [add_comm]
  sub_eq_add_neg a b := by ext; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Linear order on `SpinHalfInt` induced by `twice : ℤ`. -/
instance instLinearOrderSpinHalfInt : LinearOrder SpinHalfInt where
  le_refl a := le_refl a.twice
  le_trans a b c h1 h2 := _root_.le_trans (a := a.twice) h1 h2
  le_antisymm a b h1 h2 := by ext; exact le_antisymm h1 h2
  le_total a b := le_total a.twice b.twice
  toDecidableLE := instDecidableLE
  lt_iff_le_not_ge a b := _root_.lt_iff_le_not_ge (a := a.twice) (b := b.twice)

/-- Embed an integer `n : ℤ` as the integer spin `ofInt n = ⟨2 * n⟩`. -/
def ofInt (n : ℤ) : SpinHalfInt := ⟨2 * n⟩

/-- The fundamental half-integer spin `1/2 = ⟨1⟩`. -/
def half : SpinHalfInt := ⟨1⟩

@[simp] lemma ofInt_twice (n : ℤ) : (ofInt n).twice = 2 * n := rfl
@[simp] lemma ofInt_zero : ofInt 0 = 0 := rfl
@[simp] lemma ofInt_one : ofInt 1 = 1 := rfl
@[simp] lemma half_twice : half.twice = 1 := rfl

/-- Real value `s = s.twice / 2` of a `SpinHalfInt`. -/
def toReal (s : SpinHalfInt) : ℝ := (s.twice : ℝ) / 2

/-- Coercion from `SpinHalfInt` to `ℝ` sending `s` to `(s.twice : ℝ) / 2`. -/
instance instCoeSpinHalfIntReal : Coe SpinHalfInt ℝ := ⟨toReal⟩

lemma toReal_def (s : SpinHalfInt) : (s : ℝ) = (s.twice : ℝ) / 2 := rfl

@[simp] lemma coe_zero : ((0 : SpinHalfInt) : ℝ) = 0 := by simp [toReal]
@[simp] lemma coe_one : ((1 : SpinHalfInt) : ℝ) = 1 := by norm_num [toReal]
@[simp] lemma coe_ofInt (n : ℤ) : ((ofInt n : SpinHalfInt) : ℝ) = (n : ℝ) := by
  simp [toReal, ofInt]
@[simp] lemma coe_half : ((half : SpinHalfInt) : ℝ) = 1 / 2 := by norm_num [toReal, half]
@[simp] lemma coe_add (a b : SpinHalfInt) :
    ((a + b : SpinHalfInt) : ℝ) = (a : ℝ) + (b : ℝ) := by
  simp [toReal]; ring
@[simp] lemma coe_sub (a b : SpinHalfInt) :
    ((a - b : SpinHalfInt) : ℝ) = (a : ℝ) - (b : ℝ) := by
  simp [toReal]; ring
@[simp] lemma coe_neg (a : SpinHalfInt) : ((-a : SpinHalfInt) : ℝ) = -(a : ℝ) := by
  simp [toReal]; ring
@[simp] lemma coe_inj {a b : SpinHalfInt} : ((a : ℝ) = (b : ℝ)) ↔ a = b := by
  simp only [toReal, div_left_inj₀ (show (2 : ℝ) ≠ 0 by norm_num), Int.cast_inj,
    SpinHalfInt.ext_iff]

/-- `s.IsInt` holds when `s` is an integer (`2s` is even). -/
def IsInt (s : SpinHalfInt) : Prop := Even s.twice

/-- `s.IsHalfInt` holds when `s` is a half-integer (`2s` is odd). -/
def IsHalfInt (s : SpinHalfInt) : Prop := Odd s.twice

/-- Decidability of `SpinHalfInt.IsInt`. -/
instance instDecidableIsInt (s : SpinHalfInt) : Decidable s.IsInt :=
  inferInstanceAs (Decidable (Even s.twice))

/-- Decidability of `SpinHalfInt.IsHalfInt`. -/
instance instDecidableIsHalfInt (s : SpinHalfInt) : Decidable s.IsHalfInt :=
  inferInstanceAs (Decidable (Odd s.twice))

lemma isInt_iff_even (s : SpinHalfInt) : s.IsInt ↔ Even s.twice := Iff.rfl
lemma isHalfInt_iff_odd (s : SpinHalfInt) : s.IsHalfInt ↔ Odd s.twice := Iff.rfl

@[simp] lemma isInt_zero : (0 : SpinHalfInt).IsInt := Even.zero
@[simp] lemma isInt_one : (1 : SpinHalfInt).IsInt := even_two
@[simp] lemma isInt_ofInt (n : ℤ) : (ofInt n).IsInt := even_two_mul n
@[simp] lemma isHalfInt_half : half.IsHalfInt := odd_one

lemma isInt_add {a b : SpinHalfInt} (ha : a.IsInt) (hb : b.IsInt) : (a + b).IsInt :=
  ha.add hb

lemma isInt_sub {a b : SpinHalfInt} (ha : a.IsInt) (hb : b.IsInt) : (a - b).IsInt :=
  ha.sub hb

lemma isInt_neg {a : SpinHalfInt} (ha : a.IsInt) : (-a).IsInt :=
  ha.neg

@[simp] lemma isInt_add_one_iff (s : SpinHalfInt) : (s + 1).IsInt ↔ s.IsInt := by
  simp [IsInt]

@[simp] lemma isInt_sub_one_iff (s : SpinHalfInt) : (s - 1).IsInt ↔ s.IsInt := by
  simp [IsInt]

/-- Integer quotient `s.twice / 2` for an integer `SpinHalfInt`. -/
def intPart (s : SpinHalfInt) : ℤ := s.twice / 2

lemma two_mul_intPart {s : SpinHalfInt} (hs : s.IsInt) : 2 * s.intPart = s.twice := by
  obtain ⟨k, hk⟩ := hs
  simp [intPart, hk]; omega

lemma coe_intPart {s : SpinHalfInt} (hs : s.IsInt) : (s.intPart : ℝ) = (s : ℝ) := by
  have h := two_mul_intPart hs
  have hR : (2 : ℝ) * (s.intPart : ℝ) = (s.twice : ℝ) := by exact_mod_cast h
  simp [toReal]; linarith

/-- Natural-number value `(s.twice / 2).toNat` when `0 ≤ s` and `s.IsInt`. -/
def natPart (s : SpinHalfInt) : ℕ := s.intPart.toNat

lemma natPart_cast_int {s : SpinHalfInt} (hs : 0 ≤ s) : (s.natPart : ℤ) = s.intPart :=
  Int.toNat_of_nonneg (Int.ediv_nonneg hs (by omega))

lemma coe_natPart {s : SpinHalfInt} (hs0 : 0 ≤ s) (hsi : s.IsInt) :
    (s.natPart : ℝ) = (s : ℝ) := by
  have hi : (s.natPart : ℤ) = s.intPart := natPart_cast_int hs0
  have hR : (s.natPart : ℝ) = (s.intPart : ℝ) := by exact_mod_cast hi
  rw [hR, coe_intPart hsi]

@[simp] lemma natPart_ofInt_natCast (n : ℕ) : (ofInt (n : ℤ)).natPart = n := by
  simp [natPart, intPart, ofInt]

@[simp] lemma intPart_ofInt (n : ℤ) : (ofInt n).intPart = n := by
  simp [intPart, ofInt]

/-- Absolute value `|s|` of a `SpinHalfInt`. -/
def abs (s : SpinHalfInt) : SpinHalfInt := ⟨|s.twice|⟩

@[simp] lemma abs_twice (s : SpinHalfInt) : s.abs.twice = |s.twice| := rfl
lemma abs_nonneg (s : SpinHalfInt) : 0 ≤ s.abs := _root_.abs_nonneg s.twice
@[simp] lemma abs_neg (s : SpinHalfInt) : (-s).abs = s.abs := by ext; simp [_root_.abs_neg]

lemma abs_le_iff {s ℓ : SpinHalfInt} : s.abs ≤ ℓ ↔ -ℓ ≤ s ∧ s ≤ ℓ := by
  simp only [le_iff_twice, abs_twice, neg_twice]
  exact _root_.abs_le

/-- Admissibility condition for quantum numbers `(ℓ, s)`: `0 ≤ ℓ`, `ℓ - s ∈ ℤ`, and `|s| ≤ ℓ`
(so `ℓ ∈ {|s|, |s| + 1, ...}` and `s ∈ {-ℓ, -ℓ + 1, ..., ℓ}`). -/
def Admissible (ℓ s : SpinHalfInt) : Prop :=
  0 ≤ ℓ ∧ IsInt (ℓ - s) ∧ s.abs ≤ ℓ

/-- Decidability of `SpinHalfInt.Admissible`. -/
instance instDecidableAdmissible (ℓ s : SpinHalfInt) : Decidable (Admissible ℓ s) :=
  inferInstanceAs (Decidable (0 ≤ ℓ ∧ IsInt (ℓ - s) ∧ s.abs ≤ ℓ))

lemma admissible_iff {ℓ s : SpinHalfInt} :
    Admissible ℓ s ↔ 0 ≤ ℓ ∧ IsInt (ℓ - s) ∧ -ℓ ≤ s ∧ s ≤ ℓ := by
  rw [Admissible, abs_le_iff]

lemma Admissible.nonneg {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : 0 ≤ ℓ := h.1
lemma Admissible.isInt_sub {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : IsInt (ℓ - s) := h.2.1
lemma Admissible.abs_le {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : s.abs ≤ ℓ := h.2.2

lemma Admissible.isInt_add {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : IsInt (ℓ + s) := by
  obtain ⟨k, hk⟩ := h.isInt_sub
  refine ⟨k + s.twice, ?_⟩
  simp only [sub_twice] at hk
  simp only [add_twice]
  omega

lemma Admissible.sub_nonneg {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : 0 ≤ ℓ - s := by
  have := (abs_le_iff.mp h.abs_le).2
  simp only [le_iff_twice, sub_twice, zero_twice] at this ⊢
  omega

lemma Admissible.add_nonneg {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : 0 ≤ ℓ + s := by
  have := (abs_le_iff.mp h.abs_le).1
  simp only [le_iff_twice, neg_twice, add_twice, zero_twice] at this ⊢
  omega

lemma Admissible.neg {ℓ s : SpinHalfInt} (h : Admissible ℓ s) : Admissible ℓ (-s) := by
  refine ⟨h.nonneg, ?_, by simpa using h.abs_le⟩
  simpa [sub_neg_eq_add] using h.isInt_add

lemma Admissible.add_one_of_lt {ℓ s : SpinHalfInt} (h : Admissible ℓ s) (hsl : s < ℓ) :
    Admissible ℓ (s + 1) := by
  obtain ⟨k, hk⟩ := h.isInt_sub
  have h1 := (abs_le_iff.mp h.abs_le).1
  simp only [le_iff_twice, neg_twice, lt_iff_twice] at h1 hsl
  simp only [sub_twice] at hk
  refine ⟨h.nonneg, ?_, abs_le_iff.mpr ⟨?_, ?_⟩⟩
  · refine ⟨k - 1, ?_⟩; simp only [sub_twice, add_twice, one_twice]; omega
  · simp only [le_iff_twice, neg_twice, add_twice, one_twice]; omega
  · simp only [le_iff_twice, add_twice, one_twice]; omega

lemma Admissible.sub_one_of_neg_lt {ℓ s : SpinHalfInt} (h : Admissible ℓ s) (hsl : -ℓ < s) :
    Admissible ℓ (s - 1) := by
  have hlt : -s < ℓ := by
    simp only [lt_iff_twice, neg_twice] at hsl ⊢; omega
  simpa [sub_eq_add_neg, add_comm] using (h.neg.add_one_of_lt hlt).neg

lemma isInt_sub_of_admissible {ℓ s s' : SpinHalfInt}
    (hs : Admissible ℓ s) (hs' : Admissible ℓ s') : IsInt (s - s') := by
  obtain ⟨k1, hk1⟩ := hs.isInt_sub
  obtain ⟨k2, hk2⟩ := hs'.isInt_sub
  refine ⟨k2 - k1, ?_⟩
  simp only [sub_twice] at hk1 hk2 ⊢
  omega

lemma isInt_add_of_admissible {ℓ s s' : SpinHalfInt}
    (hs : Admissible ℓ s) (hs' : Admissible ℓ s') : IsInt (s + s') := by
  simpa [sub_neg_eq_add] using isInt_sub_of_admissible hs hs'.neg

lemma Admissible.le_ofReal {ℓ s : SpinHalfInt} (h : Admissible ℓ s) :
    |(s : ℝ)| ≤ (ℓ : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le_iff.mp h.abs_le
  simp only [le_iff_twice, neg_twice] at h1 h2
  rw [_root_.abs_le]
  constructor <;> simp only [toReal] <;> linarith [show (s.twice : ℝ) ≤ (ℓ.twice : ℝ) by
    exact_mod_cast h2, show -(ℓ.twice : ℝ) ≤ (s.twice : ℝ) by exact_mod_cast h1]

end SpinHalfInt

end

end SpinHalfIntAPI

public section

-- ## Azimuthal summation range and `(-1)^s` phase factor

/-- Finite set of azimuthal quantum numbers `m ∈ {-ℓ, -ℓ + 1, ..., ℓ}` for `0 ≤ ℓ`. -/
def azimRange (ℓ : SpinHalfInt) : Finset SpinHalfInt :=
  if 0 ≤ ℓ then
    (Finset.range (ℓ.twice.toNat + 1)).image fun (k : ℕ) ↦ ⟨-ℓ.twice + 2 * (k : ℤ)⟩
  else ∅

lemma azimRange_def (ℓ : SpinHalfInt) :
    azimRange ℓ = if 0 ≤ ℓ then
      (Finset.range (ℓ.twice.toNat + 1)).image fun (k : ℕ) ↦ ⟨-ℓ.twice + 2 * (k : ℤ)⟩
    else ∅ := by rfl

lemma mem_azimRange_iff {ℓ m : SpinHalfInt} (hℓ : 0 ≤ ℓ) :
    m ∈ azimRange ℓ ↔ SpinHalfInt.Admissible ℓ m := by
  rw [azimRange_def, ite_eq_left hℓ, Finset.mem_image]
  simp only [Finset.mem_range, SpinHalfInt.admissible_iff, SpinHalfInt.isInt_iff_even]
  have hℓ0 : 0 ≤ ℓ.twice := hℓ
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨hℓ, ⟨ℓ.twice.toNat - k, ?_⟩, ?_, ?_⟩
    · simp only [SpinHalfInt.sub_twice]; omega
    · simp only [SpinHalfInt.le_iff_twice, SpinHalfInt.neg_twice]; omega
    · simp only [SpinHalfInt.le_iff_twice]; omega
  · rintro ⟨_, ⟨r, hr⟩, hm1, hm2⟩
    simp only [SpinHalfInt.sub_twice] at hr
    simp only [SpinHalfInt.le_iff_twice, SpinHalfInt.neg_twice] at hm1
    simp only [SpinHalfInt.le_iff_twice] at hm2
    have hr0 : 0 ≤ r := by omega
    refine ⟨ℓ.twice.toNat - r.toNat, ?_, ?_⟩
    · omega
    · ext; simp only; omega

lemma neg_mem_azimRange {ℓ m : SpinHalfInt} (hm : m ∈ azimRange ℓ) :
    -m ∈ azimRange ℓ := by
  by_cases hℓ : 0 ≤ ℓ
  · rw [mem_azimRange_iff hℓ] at hm ⊢; exact hm.neg
  · rw [azimRange_def, ite_eq_right hℓ] at hm; exact False.elim (Finset.notMem_empty _ hm)

/-- Summation over `m ∈ {-ℓ, ..., ℓ}` is invariant under `m ↦ -m`. -/
lemma sum_azimRange_neg {M : Type*} [AddCommMonoid M] (ℓ : SpinHalfInt) (f : SpinHalfInt → M) :
    ∑ m ∈ azimRange ℓ, f (-m) = ∑ m ∈ azimRange ℓ, f m := by
  refine Finset.sum_bij (fun m _ ↦ -m) (fun _ hm ↦ neg_mem_azimRange hm)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun m hm ↦ ⟨-m, neg_mem_azimRange hm, neg_neg m⟩)
    (fun _ _ ↦ rfl)

/-- Phase factor `(-1)^s = exp(i π s)` valid for both integer and half-integer `s`. -/
def negOnePow (s : SpinHalfInt) : ℂ :=
  Complex.exp (Complex.I * Real.pi * (s : ℝ))

lemma negOnePow_def (s : SpinHalfInt) :
    negOnePow s = Complex.exp (Complex.I * Real.pi * (s : ℝ)) := by rfl

@[simp] lemma negOnePow_zero : negOnePow 0 = 1 := by simp [negOnePow]

lemma negOnePow_ofInt (n : ℤ) : negOnePow (SpinHalfInt.ofInt n) = (-1 : ℂ) ^ n := by
  rw [negOnePow_def, SpinHalfInt.coe_ofInt]
  have h1 : Complex.I * (Real.pi : ℂ) * ((n : ℝ) : ℂ) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_intCast]; ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- For a half-integer spin `s`, `(-1)^s` is purely imaginary (`re ((-1)^s) = 0`). -/
lemma negOnePow_re_eq_zero_of_isHalfInt {s : SpinHalfInt} (hs : s.IsHalfInt) :
    (negOnePow s).re = 0 := by
  rw [negOnePow_def]
  have harg : Complex.I * (Real.pi : ℂ) * ((s : ℝ) : ℂ) =
      (((Real.pi * (s : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
  obtain ⟨k, hk⟩ := hs
  have hsR : Real.pi * (s : ℝ) = (k : ℝ) * Real.pi + Real.pi / 2 := by
    have : (s : ℝ) = (k : ℝ) + 1 / 2 := by
      simp only [SpinHalfInt.toReal_def, hk]; push_cast; ring
    rw [this]; ring
  rw [hsR, Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]

@[simp] lemma negOnePow_add_one (s : SpinHalfInt) : negOnePow (s + 1) = -negOnePow s := by
  rw [negOnePow_def, negOnePow_def, SpinHalfInt.coe_add, SpinHalfInt.coe_one]
  have h : Complex.I * (Real.pi : ℂ) * (((s : ℝ) + 1 : ℝ) : ℂ) =
      Complex.I * (Real.pi : ℂ) * ((s : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]; ring

@[simp] lemma negOnePow_sub_one (s : SpinHalfInt) : negOnePow (s - 1) = -negOnePow s := by
  have h := negOnePow_add_one (s - 1)
  rw [sub_add_cancel] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

@[simp] lemma negOnePow_neg_mul_self (s : SpinHalfInt) :
    negOnePow (-s) * negOnePow s = 1 := by
  rw [negOnePow_def, negOnePow_def, ← Complex.exp_add, SpinHalfInt.coe_neg]
  have h : Complex.I * (Real.pi : ℂ) * ((-(s : ℝ) : ℝ) : ℂ) +
      Complex.I * (Real.pi : ℂ) * ((s : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [h, Complex.exp_zero]

@[simp] lemma negOnePow_mul_neg_self (s : SpinHalfInt) :
    negOnePow s * negOnePow (-s) = 1 := by
  rw [mul_comm, negOnePow_neg_mul_self]

lemma star_negOnePow (s : SpinHalfInt) : star (negOnePow s) = negOnePow (-s) := by
  rw [negOnePow_def, negOnePow_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, SpinHalfInt.coe_neg,
    Complex.ofReal_neg]
  ring

lemma negOnePow_mul_star_negOnePow (a b : SpinHalfInt) :
    negOnePow a * star (negOnePow b) = negOnePow (a - b) := by
  rw [star_negOnePow, negOnePow_def, negOnePow_def, negOnePow_def, ← Complex.exp_add]
  congr 1
  simp only [SpinHalfInt.coe_neg, SpinHalfInt.coe_sub, Complex.ofReal_neg, Complex.ofReal_sub]
  ring

lemma negOnePow_add_of_isInt {s t : SpinHalfInt} (ht : t.IsInt) :
    negOnePow (s + t) = negOnePow s * (-1 : ℂ) ^ t.intPart := by
  rw [negOnePow_def, negOnePow_def, SpinHalfInt.coe_add, ← SpinHalfInt.coe_intPart ht]
  have hexp : Complex.I * (Real.pi : ℂ) * (((s : ℝ) + (t.intPart : ℝ) : ℝ) : ℂ) =
      Complex.I * (Real.pi : ℂ) * ((s : ℝ) : ℂ) +
        (t.intPart : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma negOnePow_sub_of_isInt {s t : SpinHalfInt} (ht : t.IsInt) :
    negOnePow (s - t) = negOnePow s * (-1 : ℂ) ^ (-t.intPart) := by
  have ht_neg : (-t).IsInt := ht.neg
  rw [sub_eq_add_neg, negOnePow_add_of_isInt ht_neg]
  congr 1
  have h1 := SpinHalfInt.two_mul_intPart ht
  have h2 := SpinHalfInt.two_mul_intPart ht_neg
  simp only [SpinHalfInt.neg_twice] at h2
  have : (-t).intPart = -t.intPart := by omega
  rw [this]

lemma negOnePow_of_isInt {t : SpinHalfInt} (ht : t.IsInt) :
    negOnePow t = (-1 : ℂ) ^ t.intPart := by
  simpa using negOnePow_add_of_isInt (s := 0) ht

-- ## Wigner small-d matrix and Wigner D-matrix

/-- Wigner small-$d$ matrix element $d^\ell_{m, m'}(\theta)$ defined via the exact half-angle
binomial expansion, valid smoothly for all $\theta \in \mathbb{R}$ and all integer or
half-integer quantum numbers $(\ell, m, m')$ with $|m|, |m'| \le \ell$ and
$\ell - m, \ell - m' \in \mathbb{Z}$. -/
def wignerSmallD (ℓ m m' : SpinHalfInt) (θ : ℝ) : ℝ :=
  if SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ m' then
    let n := (ℓ + m).natPart
    let nm := (ℓ - m).natPart
    let a := (ℓ + m').natPart
    let b := (ℓ - m').natPart
    let pre := Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
      (a.factorial : ℝ) * (b.factorial : ℝ))
    pre * ∑ k ∈ Finset.range (n + 1),
      if k ≤ a ∧ n - k ≤ b then
        ((-1 : ℝ) ^ (n + k)) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
            ((a - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ)) *
          (Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
          (Real.cos (θ / 2)) ^ (k + (b - (n - k)))
      else 0
  else 0

lemma wignerSmallD_def (ℓ m m' : SpinHalfInt) (θ : ℝ) :
    wignerSmallD ℓ m m' θ =
      if SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ m' then
        let n := (ℓ + m).natPart
        let nm := (ℓ - m).natPart
        let a := (ℓ + m').natPart
        let b := (ℓ - m').natPart
        let pre := Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
          (a.factorial : ℝ) * (b.factorial : ℝ))
        pre * ∑ k ∈ Finset.range (n + 1),
          if k ≤ a ∧ n - k ≤ b then
            ((-1 : ℝ) ^ (n + k)) /
              ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
                ((a - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ)) *
              (Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
              (Real.cos (θ / 2)) ^ (k + (b - (n - k)))
          else 0
      else 0 := by rfl

lemma wignerSmallD_of_not_admissible {ℓ m m' : SpinHalfInt}
    (h : ¬(SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ m')) (θ : ℝ) :
    wignerSmallD ℓ m m' θ = 0 := by
  rw [wignerSmallD_def, ite_eq_right h]

/-- At $\theta = 0$, $d^\ell_{m, m'}(0) = \delta_{m, m'}$ for admissible $(\ell, m, m')$. -/
theorem wignerSmallD_zero {ℓ m m' : SpinHalfInt}
    (hm : SpinHalfInt.Admissible ℓ m) (hm' : SpinHalfInt.Admissible ℓ m') :
    wignerSmallD ℓ m m' 0 = if m = m' then 1 else 0 := by
  have hadm : SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ m' := ⟨hm, hm'⟩
  rw [wignerSmallD_def, ite_eq_left hadm]
  simp only [zero_div, Real.sin_zero, Real.cos_zero, one_pow, mul_one]
  set n := (ℓ + m).natPart
  set nm := (ℓ - m).natPart
  set a := (ℓ + m').natPart
  set b := (ℓ - m').natPart
  have h2n : 2 * (n : ℤ) = ℓ.twice + m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_add
  have h2nm : 2 * (nm : ℤ) = ℓ.twice - m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.sub_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_sub
  have h2a : 2 * (a : ℤ) = ℓ.twice + m'.twice := by
    rw [SpinHalfInt.natPart_cast_int hm'.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm'.isInt_add
  have h2b : 2 * (b : ℤ) = ℓ.twice - m'.twice := by
    rw [SpinHalfInt.natPart_cast_int hm'.sub_nonneg]
    exact SpinHalfInt.two_mul_intPart hm'.isInt_sub
  by_cases heq : m = m'
  · subst heq
    have ha_eq : a = n := rfl
    have hb_eq : b = nm := rfl
    rw [ite_eq_left rfl, ha_eq, hb_eq, Finset.sum_eq_single n]
    · have hcond : n ≤ n ∧ n - n ≤ nm := ⟨le_rfl, by simp⟩
      rw [ite_eq_left hcond, Nat.sub_self, Nat.sub_zero, show n + n = 2 * n by omega,
        show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num,
        Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_zero, mul_one]
      have hsq : Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
          (n.factorial : ℝ) * (nm.factorial : ℝ)) =
          (n.factorial : ℝ) * (nm.factorial : ℝ) := by
        rw [show (n.factorial : ℝ) * (nm.factorial : ℝ) *
            (n.factorial : ℝ) * (nm.factorial : ℝ) =
            ((n.factorial : ℝ) * (nm.factorial : ℝ)) ^ 2 by ring]
        exact Real.sqrt_sq (by positivity)
      have hne : (n.factorial : ℝ) * (nm.factorial : ℝ) ≠ 0 := by positivity
      rw [hsq]; field_simp [hne]
    · intro k hk hkne
      have hlt : k < n := by rw [Finset.mem_range] at hk; omega
      split_ifs with hcond
      · have hpos : 0 < (n - k) + (n - k) := by omega
        rw [zero_pow hpos.ne', mul_zero]
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
  · rw [ite_eq_right heq]
    have hne_an : a ≠ n := by
      intro h; apply heq; ext; omega
    have hzero : ∑ k ∈ Finset.range (n + 1),
        (if k ≤ a ∧ n - k ≤ b then
          ((-1 : ℝ) ^ (n + k)) /
            ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
              ((a - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ)) *
            (0 : ℝ) ^ ((a - k) + (n - k))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      split_ifs with hcond
      · have hpos : 0 < (a - k) + (n - k) := by omega
        rw [zero_pow hpos.ne', mul_zero]
      · rfl
    rw [hzero, mul_zero]

/-- Symmetry $d^\ell_{-m, -m'}(\theta) = (-1)^{m - m'} d^\ell_{m, m'}(\theta)$ for admissible
$(\ell, m, m')$. -/
theorem wignerSmallD_neg {ℓ m m' : SpinHalfInt}
    (hm : SpinHalfInt.Admissible ℓ m) (hm' : SpinHalfInt.Admissible ℓ m') (θ : ℝ) :
    wignerSmallD ℓ (-m) (-m') θ =
      ((-1 : ℝ) ^ (m - m').intPart) * wignerSmallD ℓ m m' θ := by
  have hadm : SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ m' := ⟨hm, hm'⟩
  have hadm_neg : SpinHalfInt.Admissible ℓ (-m) ∧ SpinHalfInt.Admissible ℓ (-m') :=
    ⟨hm.neg, hm'.neg⟩
  rw [wignerSmallD_def, ite_eq_left hadm_neg, wignerSmallD_def, ite_eq_left hadm]
  dsimp only
  have hsum_int : (m + m').IsInt := SpinHalfInt.isInt_add_of_admissible hm hm'
  have hdiff_int : (m - m').IsInt := SpinHalfInt.isInt_sub_of_admissible hm hm'
  have h2sum : 2 * (m + m').intPart = m.twice + m'.twice := SpinHalfInt.two_mul_intPart hsum_int
  have h2diff : 2 * (m - m').intPart = m.twice - m'.twice := SpinHalfInt.two_mul_intPart hdiff_int
  have h2n : 2 * ((ℓ + m).natPart : ℤ) = ℓ.twice + m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_add
  have h2nm : 2 * ((ℓ - m).natPart : ℤ) = ℓ.twice - m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.sub_nonneg]
    exact SpinHalfInt.two_mul_intPart hm.isInt_sub
  have h2a : 2 * ((ℓ + m').natPart : ℤ) = ℓ.twice + m'.twice := by
    rw [SpinHalfInt.natPart_cast_int hm'.add_nonneg]
    exact SpinHalfInt.two_mul_intPart hm'.isInt_add
  have h2b : 2 * ((ℓ - m').natPart : ℤ) = ℓ.twice - m'.twice := by
    rw [SpinHalfInt.natPart_cast_int hm'.sub_nonneg]
    exact SpinHalfInt.two_mul_intPart hm'.isInt_sub
  have h2n_neg : 2 * ((ℓ + -m).natPart : ℤ) = ℓ.twice - m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.neg.add_nonneg]
    simpa [SpinHalfInt.add_twice, SpinHalfInt.neg_twice, sub_eq_add_neg] using
      SpinHalfInt.two_mul_intPart hm.neg.isInt_add
  have h2nm_neg : 2 * ((ℓ - -m).natPart : ℤ) = ℓ.twice + m.twice := by
    rw [SpinHalfInt.natPart_cast_int hm.neg.sub_nonneg]
    simpa [SpinHalfInt.sub_twice, SpinHalfInt.neg_twice, sub_neg_eq_add] using
      SpinHalfInt.two_mul_intPart hm.neg.isInt_sub
  have h2a_neg : 2 * ((ℓ + -m').natPart : ℤ) = ℓ.twice - m'.twice := by
    rw [SpinHalfInt.natPart_cast_int hm'.neg.add_nonneg]
    simpa [SpinHalfInt.add_twice, SpinHalfInt.neg_twice, sub_eq_add_neg] using
      SpinHalfInt.two_mul_intPart hm'.neg.isInt_add
  have h2b_neg : 2 * ((ℓ - -m').natPart : ℤ) = ℓ.twice + m'.twice := by
    rw [SpinHalfInt.natPart_cast_int hm'.neg.sub_nonneg]
    simpa [SpinHalfInt.sub_twice, SpinHalfInt.neg_twice, sub_neg_eq_add] using
      SpinHalfInt.two_mul_intPart hm'.neg.isInt_sub
  have hn_eq : (ℓ + -m).natPart = (ℓ - m).natPart := by omega
  have hnm_eq : (ℓ - -m).natPart = (ℓ + m).natPart := by omega
  have ha_eq : (ℓ + -m').natPart = (ℓ - m').natPart := by omega
  have hb_eq : (ℓ - -m').natPart = (ℓ + m').natPart := by omega
  set n := (ℓ + m).natPart
  set nm := (ℓ - m).natPart
  set a := (ℓ + m').natPart
  set b := (ℓ - m').natPart
  have htot : n + nm = a + b := by omega
  rw [hn_eq, hnm_eq, ha_eq, hb_eq]
  have hpre : Real.sqrt ((nm.factorial : ℝ) * (n.factorial : ℝ) *
      (b.factorial : ℝ) * (a.factorial : ℝ)) =
      Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
        (a.factorial : ℝ) * (b.factorial : ℝ)) := by
    congr 1; ring
  rw [hpre, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  let S₁ := (Finset.range (nm + 1)).filter fun j ↦ j ≤ b ∧ nm - j ≤ a
  let S₂ := (Finset.range (n + 1)).filter fun k ↦ k ≤ a ∧ n - k ≤ b
  rw [← Finset.sum_filter (p := fun j ↦ j ≤ b ∧ nm - j ≤ a),
    ← Finset.sum_filter (p := fun k ↦ k ≤ a ∧ n - k ≤ b)]
  refine Finset.sum_bij (s := S₁) (t := S₂) (fun j _ ↦ n + j - b) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    omega
  · intro k hk
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨k + b - n, ?_, by omega⟩
    omega
  · intro j hj
    simp only [S₁, Finset.mem_filter, Finset.mem_range] at hj
    set k := n + j - b
    have hidx : ((b - j) + (nm - j) = (a - k) + (n - k)) ∧
        (j + (a - (nm - j)) = k + (b - (n - k))) ∧
        (b - j = n - k) ∧ (nm - j = a - k) ∧
        (a - (nm - j) = k) ∧ (b - (n - k) = j) := by
      have aux : ∀ n' nm' a' b' j' : ℕ, n' + nm' = a' + b' → j' < nm' + 1 →
          j' ≤ b' → nm' - j' ≤ a' →
          ((b' - j') + (nm' - j') = (a' - (n' + j' - b')) + (n' - (n' + j' - b'))) ∧
          (j' + (a' - (nm' - j')) = (n' + j' - b') + (b' - (n' - (n' + j' - b')))) ∧
          (b' - j' = n' - (n' + j' - b')) ∧ (nm' - j' = a' - (n' + j' - b')) ∧
          (a' - (nm' - j') = n' + j' - b') ∧ (b' - (n' - (n' + j' - b')) = j') := by
        clear * -
        intro n' nm' a' b' j' h1 h2 h3 h4
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      exact aux n nm a b j htot hj.1 hj.2.1 hj.2.2
    rw [hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.2.1, hidx.2.2.2.1, hidx.2.2.2.2.2]
    have hsign_nk : (-1 : ℝ) ^ (n + k) =
        (-1 : ℝ) ^ (m - m').intPart * (-1 : ℝ) ^ (nm + j) := by
      have hexp : ((n + k : ℕ) : ℤ) =
          (m - m').intPart + ((nm + j : ℕ) : ℤ) + 2 * (m + m').intPart := by
        have aux2 : ∀ (n' nm' a' b' j' ms' md' lt' mt' mpt' : ℤ),
            2 * ms' = mt' + mpt' → 2 * md' = mt' - mpt' →
            2 * n' = lt' + mt' → 2 * nm' = lt' - mt' →
            2 * a' = lt' + mpt' → 2 * b' = lt' - mpt' →
            j' ≤ b' → n' + j' ≥ b' →
            n' + (n' + j' - b') = md' + (nm' + j') + 2 * ms' := by
          clear * -; intros; omega
        have hk_ge : b ≤ n + j := by
          have aux3 : ∀ n' nm' a' b' j' : ℕ,
              n' + nm' = a' + b' → nm' - j' ≤ a' → b' ≤ n' + j' := by
            clear * -; intros; omega
          exact aux3 n nm a b j htot hj.2.2
        have hcast := aux2 (n : ℤ) (nm : ℤ) (a : ℤ) (b : ℤ) (j : ℤ)
          (m + m').intPart (m - m').intPart ℓ.twice m.twice m'.twice
          h2sum h2diff h2n h2nm h2a h2b (Int.ofNat_le.mpr hj.2.1)
          (by exact_mod_cast hk_ge)
        have hkZ : ((k : ℕ) : ℤ) = (n : ℤ) + (j : ℤ) - (b : ℤ) := by
          dsimp only [k]; omega
        push_cast; rw [hkZ]; exact hcast
      rw [← zpow_natCast, hexp, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast,
        zpow_mul, zpow_ofNat]
      norm_num
    have hsq1 : (-1 : ℝ) ^ (m - m').intPart * (-1 : ℝ) ^ (m - m').intPart = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_ofNat]; norm_num
    rw [hsign_nk]
    linear_combination (-((-1 : ℝ) ^ (nm + j)) /
      ((j.factorial : ℝ) * ((a - k).factorial : ℝ) *
        ((n - k).factorial : ℝ) * ((k : ℕ).factorial : ℝ)) *
      (Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
      (Real.cos (θ / 2)) ^ (k + j)) * hsq1

/-- Smoothness (`ContDiff ℝ ⊤`) of `wignerSmallD ℓ m m'` on all of `ℝ`. -/
theorem contDiff_wignerSmallD (ℓ m m' : SpinHalfInt) :
    ContDiff ℝ ⊤ (wignerSmallD ℓ m m') := by
  have hfn : wignerSmallD ℓ m m' = fun θ ↦
      if SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ m' then
        let n := (ℓ + m).natPart
        let nm := (ℓ - m).natPart
        let a := (ℓ + m').natPart
        let b := (ℓ - m').natPart
        let pre := Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
          (a.factorial : ℝ) * (b.factorial : ℝ))
        pre * ∑ k ∈ Finset.range (n + 1),
          if k ≤ a ∧ n - k ≤ b then
            ((-1 : ℝ) ^ (n + k)) /
              ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
                ((a - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ)) *
              (Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
              (Real.cos (θ / 2)) ^ (k + (b - (n - k)))
          else 0
      else 0 := funext (wignerSmallD_def ℓ m m')
  rw [hfn]
  split_ifs with hadm
  · refine ContDiff.mul contDiff_const (ContDiff.sum fun k _ ↦ ?_)
    split_ifs with hcond
    · refine ContDiff.mul ?_ ((Real.contDiff_cos.comp (contDiff_id.div_const 2)).pow _)
      exact ContDiff.mul contDiff_const ((Real.contDiff_sin.comp (contDiff_id.div_const 2)).pow _)
    · exact contDiff_const
  · exact contDiff_const

/-- Wigner $D$-matrix complex conjugate element
$D^{\ell *}_{m, -s}(\phi, \theta, \chi) = e^{i m \phi} d^\ell_{m, -s}(\theta) e^{-i s \chi}$. -/
def wignerDConj (ℓ m negS : SpinHalfInt) (φ θ χ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m negS θ : ℂ) *
    Complex.exp (Complex.I * (negS : ℝ) * χ)

lemma wignerDConj_def (ℓ m negS : SpinHalfInt) (φ θ χ : ℝ) :
    wignerDConj ℓ m negS φ θ χ =
      Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m negS θ : ℂ) *
        Complex.exp (Complex.I * (negS : ℝ) * χ) := by rfl

-- ## Spin-weighted spherical harmonics (Definition 1)

/-- Spin-weighted spherical harmonic ${}_s Y_\ell^m(\theta, \phi)$ defined in terms of the
Wigner $D$-matrices by
${}_s Y_\ell^m(\theta, \phi) = (-1)^s \sqrt{\frac{2\ell + 1}{4\pi}}
D^{\ell *}_{m, -s}(\phi, \theta, 0)$. -/
def swsh (s ℓ m : SpinHalfInt) (θ φ : ℝ) : ℂ :=
  negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
    wignerDConj ℓ m (-s) φ θ 0

lemma swsh_def (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    swsh s ℓ m θ φ =
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        wignerDConj ℓ m (-s) φ θ 0 := by rfl

lemma swsh_eq_mul_wignerSmallD (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    swsh s ℓ m θ φ =
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m (-s) θ : ℂ) := by
  rw [swsh_def, wignerDConj_def]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  ring

lemma swsh_of_not_admissible {s ℓ m : SpinHalfInt}
    (h : ¬(SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ (-s))) (θ φ : ℝ) :
    swsh s ℓ m θ φ = 0 := by
  rw [swsh_eq_mul_wignerSmallD, wignerSmallD_of_not_admissible h]
  simp

/-- North-pole coincidence value of a spin-weighted spherical harmonic at $(\theta, \phi) = (0, 0)$:
${}_s Y_\ell^m(0, 0) = (-1)^s \delta_{s, -m} \sqrt{\frac{2\ell + 1}{4\pi}}$. -/
theorem swsh_zero_zero {s ℓ m : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hm : SpinHalfInt.Admissible ℓ m) :
    swsh s ℓ m 0 0 =
      if s = -m then
        negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ)
      else 0 := by
  rw [swsh_eq_mul_wignerSmallD, wignerSmallD_zero hm hs.neg]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have heq : (m = -s) ↔ (s = -m) := ⟨fun h ↦ by rw [h, neg_neg], fun h ↦ by rw [h, neg_neg]⟩
  by_cases h : s = -m
  · have hm' : m = -s := heq.mpr h
    rw [ite_eq_left h, ite_eq_left hm']; simp
  · have hm' : m ≠ -s := fun h' ↦ h (heq.mp h')
    rw [ite_eq_right h, ite_eq_right hm']; simp

-- ## Rodrigues derivative formula on (0, π) (eq. (3.3))

/-- Rodrigues iterated-derivative expression for $d^\ell_{m, -s}(\theta)$ on $\theta \in (0, \pi)$
with respect to $\cos \theta$. -/
def wignerSmallDRodrigues (ℓ m s : SpinHalfInt) (θ : ℝ) : ℝ :=
  if SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ s then
    let lm := (ℓ - m).natPart
    let lp := (ℓ + m).natPart
    let ls := (ℓ + s).natPart
    let lms := (ℓ - s).natPart
    let pre := ((-1 : ℝ) ^ lp) / ((Real.sqrt 2) ^ ℓ.twice.toNat) *
      Real.sqrt ((lm.factorial : ℝ) /
        ((lp.factorial : ℝ) * (ls.factorial : ℝ) * (lms.factorial : ℝ)))
    let halfPow := (Real.sqrt (1 - Real.cos θ)) ^ (m + s).intPart *
      (Real.sqrt (1 + Real.cos θ)) ^ (m - s).intPart
    let rod := iteratedDeriv lp (fun x : ℝ ↦ (1 - x) ^ lms * (1 + x) ^ ls) (Real.cos θ)
    pre * halfPow * rod
  else 0

lemma wignerSmallDRodrigues_def (ℓ m s : SpinHalfInt) (θ : ℝ) :
    wignerSmallDRodrigues ℓ m s θ =
      if SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ s then
        let lm := (ℓ - m).natPart
        let lp := (ℓ + m).natPart
        let ls := (ℓ + s).natPart
        let lms := (ℓ - s).natPart
        let pre := ((-1 : ℝ) ^ lp) / ((Real.sqrt 2) ^ ℓ.twice.toNat) *
          Real.sqrt ((lm.factorial : ℝ) /
            ((lp.factorial : ℝ) * (ls.factorial : ℝ) * (lms.factorial : ℝ)))
        let halfPow := (Real.sqrt (1 - Real.cos θ)) ^ (m + s).intPart *
          (Real.sqrt (1 + Real.cos θ)) ^ (m - s).intPart
        let rod := iteratedDeriv lp (fun x : ℝ ↦ (1 - x) ^ lms * (1 + x) ^ ls) (Real.cos θ)
        pre * halfPow * rod
      else 0 := by rfl

private lemma iteratedDeriv_one_sub_pow (a k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ a) x =
      if k ≤ a then (-1 : ℝ) ^ k * ((a.factorial : ℝ) / ((a - k).factorial : ℝ)) *
        (1 - x) ^ (a - k) else 0 := by
  induction k generalizing x with
  | zero =>
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv k (fun t : ℝ ↦ (1 - t) ^ a) = fun t : ℝ ↦
        if k ≤ a then (-1 : ℝ) ^ k * ((a.factorial : ℝ) / ((a - k).factorial : ℝ)) *
          (1 - t) ^ (a - k) else 0 := funext ih
    rw [hfn]
    by_cases hka : k < a
    · have hle1 : k ≤ a := hka.le
      have hle2 : k + 1 ≤ a := hka
      simp only [hle1, hle2, ↓reduceIte]
      have hd : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k *
          ((a.factorial : ℝ) / ((a - k).factorial : ℝ)) * (1 - t) ^ (a - k))
          ((-1 : ℝ) ^ (k + 1) * ((a.factorial : ℝ) / ((a - (k + 1)).factorial : ℝ)) *
            (1 - x) ^ (a - (k + 1))) x := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (a - k))
            (((a - k : ℕ) : ℝ) * (1 - x) ^ (a - k - 1) * (-1)) x := by
          have hsub1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
          exact (hasDerivAt_pow (a - k) (1 - x)).comp x hsub1
        refine (hd0.const_mul ((-1 : ℝ) ^ k *
          ((a.factorial : ℝ) / ((a - k).factorial : ℝ)))).congr_deriv ?_
        have hsub : a - k = (a - (k + 1)) + 1 := by omega
        have hfac : ((a - k).factorial : ℝ) =
            ((a - k : ℕ) : ℝ) * ((a - (k + 1)).factorial : ℝ) := by
          conv_lhs => rw [hsub, Nat.factorial_succ]
          push_cast
          rw [show ((a - (k + 1) : ℕ) : ℝ) + 1 = ((a - k : ℕ) : ℝ) by
            exact_mod_cast hsub.symm]
        have hfac_ne : ((a - (k + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hak_ne : ((a - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show a - k - 1 = a - (k + 1) by omega, hfac, pow_succ]
        field_simp [hfac_ne, hak_ne]
      exact hd.deriv
    · by_cases heq : k = a
      · subst heq; simp [deriv_const]
      · have h1' : ¬(k ≤ a) := by omega
        have h2' : ¬(k + 1 ≤ a) := by omega
        simp [h1', h2']

private lemma iteratedDeriv_one_add_pow (b j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ (1 + t) ^ b) x =
      if j ≤ b then ((b.factorial : ℝ) / ((b - j).factorial : ℝ)) * (1 + x) ^ (b - j) else 0 := by
  induction j generalizing x with
  | zero => simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv j (fun t : ℝ ↦ (1 + t) ^ b) = fun t : ℝ ↦
        if j ≤ b then ((b.factorial : ℝ) / ((b - j).factorial : ℝ)) * (1 + t) ^ (b - j) else 0 :=
      funext ih
    rw [hfn]
    by_cases hjb : j < b
    · have hle1 : j ≤ b := hjb.le
      have hle2 : j + 1 ≤ b := hjb
      simp only [hle1, hle2, ↓reduceIte]
      have hd : HasDerivAt (fun t : ℝ ↦ ((b.factorial : ℝ) / ((b - j).factorial : ℝ)) *
          (1 + t) ^ (b - j))
          (((b.factorial : ℝ) / ((b - (j + 1)).factorial : ℝ)) * (1 + x) ^ (b - (j + 1))) x := by
        have hd0 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (b - j))
            (((b - j : ℕ) : ℝ) * (1 + x) ^ (b - j - 1) * 1) x := by
          have hadd1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) 1 x := by
            simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
          exact (hasDerivAt_pow (b - j) (1 + x)).comp x hadd1
        refine (hd0.const_mul ((b.factorial : ℝ) / ((b - j).factorial : ℝ))).congr_deriv ?_
        have hsub : b - j = (b - (j + 1)) + 1 := by omega
        have hfac : ((b - j).factorial : ℝ) =
            ((b - j : ℕ) : ℝ) * ((b - (j + 1)).factorial : ℝ) := by
          conv_lhs => rw [hsub, Nat.factorial_succ]
          push_cast
          rw [show ((b - (j + 1) : ℕ) : ℝ) + 1 = ((b - j : ℕ) : ℝ) by
            exact_mod_cast hsub.symm]
        have hfac_ne : ((b - (j + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hbj_ne : ((b - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show b - j - 1 = b - (j + 1) by omega, hfac]
        field_simp [hfac_ne, hbj_ne]
      exact hd.deriv
    · by_cases heq : j = b
      · subst heq; simp [deriv_const]
      · have h1' : ¬(j ≤ b) := by omega
        have h2' : ¬(j + 1 ≤ b) := by omega
        simp [h1', h2']

private lemma iteratedDeriv_one_sub_mul_one_add (n a b : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) x =
      ∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          (n.choose k : ℝ) * ((-1 : ℝ) ^ k * ((a.factorial : ℝ) / ((a - k).factorial : ℝ)) *
            (1 - x) ^ (a - k)) *
            (((b.factorial : ℝ) / ((b - (n - k)).factorial : ℝ)) * (1 + x) ^ (b - (n - k)))
        else 0 := by
  have hm := iteratedDeriv_fun_mul (f := fun t : ℝ ↦ (1 - t) ^ a)
    (g := fun t : ℝ ↦ (1 + t) ^ b) (x := x) (n := n)
    ((contDiff_const.sub contDiff_id).pow a).contDiffAt
    ((contDiff_const.add contDiff_id).pow b).contDiffAt
  rw [hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_one_sub_pow a k x, iteratedDeriv_one_add_pow b (n - k) x]
  by_cases hk1 : k ≤ a <;> by_cases hk2 : n - k ≤ b <;> simp [hk1, hk2]

/-- On $\theta \in (0, \pi)$, the smooth sum expansion `wignerSmallD ℓ m (-s) θ` coincides with the
Rodrigues iterated-derivative formula `wignerSmallDRodrigues ℓ m s θ`. -/
theorem wignerSmallD_eq_rodrigues {ℓ m s : SpinHalfInt} {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    wignerSmallD ℓ m (-s) θ = wignerSmallDRodrigues ℓ m s θ := by
  by_cases hadm : SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ s
  · have hadm' : SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ (-s) :=
      ⟨hadm.1, hadm.2.neg⟩
    rw [wignerSmallD_def, ite_eq_left hadm', wignerSmallDRodrigues_def, ite_eq_left hadm]
    dsimp only
    rw [show ℓ + -s = ℓ - s by rw [← sub_eq_add_neg],
      show ℓ - -s = ℓ + s by rw [sub_neg_eq_add],
      iteratedDeriv_one_sub_mul_one_add]
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos_pos : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h1mc : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have h1pc : 1 + Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith
    have hsq1 : Real.sqrt (1 - Real.cos θ) = Real.sqrt 2 * Real.sin (θ / 2) := by
      rw [h1mc, Real.sqrt_mul (by norm_num), Real.sqrt_sq hsin_pos.le]
    have hsq2 : Real.sqrt (1 + Real.cos θ) = Real.sqrt 2 * Real.cos (θ / 2) := by
      rw [h1pc, Real.sqrt_mul (by norm_num), Real.sqrt_sq hcos_pos.le]
    rw [hsq1, hsq2]
    have hms_int : (m + s).IsInt := SpinHalfInt.isInt_add_of_admissible hadm.1 hadm.2
    have hmd_int : (m - s).IsInt := SpinHalfInt.isInt_sub_of_admissible hadm.1 hadm.2
    have h2ms : 2 * (m + s).intPart = m.twice + s.twice := SpinHalfInt.two_mul_intPart hms_int
    have h2md : 2 * (m - s).intPart = m.twice - s.twice := SpinHalfInt.two_mul_intPart hmd_int
    have h2lp : 2 * ((ℓ + m).natPart : ℤ) = ℓ.twice + m.twice := by
      rw [SpinHalfInt.natPart_cast_int hadm.1.add_nonneg]
      exact SpinHalfInt.two_mul_intPart hadm.1.isInt_add
    have h2lm : 2 * ((ℓ - m).natPart : ℤ) = ℓ.twice - m.twice := by
      rw [SpinHalfInt.natPart_cast_int hadm.1.sub_nonneg]
      exact SpinHalfInt.two_mul_intPart hadm.1.isInt_sub
    have h2ls : 2 * ((ℓ + s).natPart : ℤ) = ℓ.twice + s.twice := by
      rw [SpinHalfInt.natPart_cast_int hadm.2.add_nonneg]
      exact SpinHalfInt.two_mul_intPart hadm.2.isInt_add
    have h2lms : 2 * ((ℓ - s).natPart : ℤ) = ℓ.twice - s.twice := by
      rw [SpinHalfInt.natPart_cast_int hadm.2.sub_nonneg]
      exact SpinHalfInt.two_mul_intPart hadm.2.isInt_sub
    have hℓ0 : 0 ≤ ℓ.twice := hadm.1.nonneg
    set n := (ℓ + m).natPart
    set nm := (ℓ - m).natPart
    set a := (ℓ - s).natPart
    set b := (ℓ + s).natPart
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hcond : k ≤ a ∧ n - k ≤ b
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have h1mc_pow : (1 - Real.cos θ) ^ (a - k) =
          (2 : ℝ) ^ (a - k) * (Real.sin (θ / 2)) ^ (2 * (a - k)) := by
        rw [h1mc, mul_pow, ← pow_mul]
      have h1pc_pow : (1 + Real.cos θ) ^ (b - (n - k)) =
          (2 : ℝ) ^ (b - (n - k)) * (Real.cos (θ / 2)) ^ (2 * (b - (n - k))) := by
        rw [h1pc, mul_pow, ← pow_mul]
      rw [h1mc_pow, h1pc_pow, mul_zpow, mul_zpow]
      have he1 : (((a - k) + (n - k) : ℕ) : ℤ) =
          (m + s).intPart + 2 * ((a - k : ℕ) : ℤ) := by omega
      have he2 : ((k + (b - (n - k)) : ℕ) : ℤ) =
          (m - s).intPart + 2 * ((b - (n - k) : ℕ) : ℤ) := by omega
      have hsin_pow : (Real.sin (θ / 2)) ^ ((a - k) + (n - k)) =
          (Real.sin (θ / 2)) ^ (m + s).intPart * (Real.sin (θ / 2)) ^ (2 * (a - k)) := by
        rw [← zpow_natCast, he1, zpow_add₀ hsin_pos.ne']
        congr 1
      have hcos_pow : (Real.cos (θ / 2)) ^ (k + (b - (n - k))) =
          (Real.cos (θ / 2)) ^ (m - s).intPart * (Real.cos (θ / 2)) ^ (2 * (b - (n - k))) := by
        rw [← zpow_natCast, he2, zpow_add₀ hcos_pos.ne']
        congr 1
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hpow_eq : (Real.sqrt 2) ^ ℓ.twice.toNat =
          ((Real.sqrt 2) ^ (m + s).intPart * (Real.sqrt 2) ^ (m - s).intPart) *
            ((2 : ℝ) ^ (a - k) * (2 : ℝ) ^ (b - (n - k))) := by
        have hsq2_pow : (Real.sqrt 2) ^ (m + s).intPart * (Real.sqrt 2) ^ (m - s).intPart =
            (Real.sqrt 2) ^ m.twice := by
          rw [← zpow_add₀ hsqrt2_ne,
            show (m + s).intPart + (m - s).intPart = m.twice by omega]
        have h2_eq : (2 : ℝ) = (Real.sqrt 2) ^ (2 : ℕ) := (Real.sq_sqrt (by norm_num)).symm
        have h2_pow : (2 : ℝ) ^ (a - k) * (2 : ℝ) ^ (b - (n - k)) =
            (Real.sqrt 2) ^ (2 * ((a - k) + (b - (n - k)))) := by
          rw [← pow_add]; conv_lhs => rw [h2_eq]
          rw [← pow_mul]
        rw [hsq2_pow, h2_pow, ← zpow_natCast (Real.sqrt 2) ℓ.twice.toNat,
          ← zpow_natCast (Real.sqrt 2) (2 * ((a - k) + (b - (n - k)))),
          ← zpow_add₀ hsqrt2_ne,
          show (ℓ.twice.toNat : ℤ) =
            m.twice + ((2 * ((a - k) + (b - (n - k))) : ℕ) : ℤ) by omega]
      have hchoose : ((n.choose k : ℕ) : ℝ) =
          (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        have hc := Nat.choose_mul_factorial_mul_factorial hk_le
        have hcR : ((n.choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
            (n.factorial : ℝ) := by exact_mod_cast hc
        have hne : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hne]; linarith
      have hsqrt_eq : Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
            (a.factorial : ℝ) * (b.factorial : ℝ)) =
          Real.sqrt ((nm.factorial : ℝ) /
            ((n.factorial : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ))) *
            ((n.factorial : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ)) := by
        have hpos : 0 < (n.factorial : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ) := by
          positivity
        have hsub_eq : (n.factorial : ℝ) * (nm.factorial : ℝ) *
              (a.factorial : ℝ) * (b.factorial : ℝ) =
            ((nm.factorial : ℝ) /
              ((n.factorial : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ))) *
              ((n.factorial : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ)) ^ 2 := by
          field_simp [hpos.ne']
        rw [hsub_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
      have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) *
          ((a - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ) ≠ 0 := by positivity
      have hzp1 : (Real.sqrt 2) ^ (m + s).intPart ≠ 0 := zpow_ne_zero _ hsqrt2_ne
      have hzp2 : (Real.sqrt 2) ^ (m - s).intPart ≠ 0 := zpow_ne_zero _ hsqrt2_ne
      rw [hsin_pow, hcos_pow, hchoose, hsqrt_eq, hpow_eq]
      simp only [pow_add]
      field_simp [hden, hzp1, hzp2]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, mul_zero]
  · have hadm' : ¬(SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ (-s)) := by
      rintro ⟨h1, h2⟩; exact hadm ⟨h1, by simpa using h2.neg⟩
    rw [wignerSmallD_def, ite_eq_right hadm', wignerSmallDRodrigues_def, ite_eq_right hadm]

-- ## Bridge to PaperLib `SphericalHarmonic.sphericalHarmonic` for `s = 0`

private lemma polynomial_iterate_derivative_comp_linear (p q : ℝ[X]) (c : ℝ)
    (hq : Polynomial.derivative q = Polynomial.C c) (k : ℕ) :
    Polynomial.derivative^[k] (p.comp q) =
      Polynomial.C (c ^ k) * (Polynomial.derivative^[k] p).comp q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative k, ih,
      Polynomial.derivative_C_mul, Polynomial.derivative_comp, hq,
      Function.iterate_succ_apply' Polynomial.derivative k, pow_succ]
    simp only [Polynomial.C_mul]; ring

private lemma polynomial_eval_iterate_derivative (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    (Polynomial.derivative^[k] p).eval x = iteratedDeriv k (fun t ↦ p.eval t) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply' Polynomial.derivative k]
    have hfn : iteratedDeriv k (fun t ↦ p.eval t) =
        fun t ↦ (Polynomial.derivative^[k] p).eval t := funext fun t ↦ (ih t).symm
    rw [hfn]
    exact ((Polynomial.derivative^[k] p).hasDerivAt x).deriv.symm

private lemma legendre_eq_rodrigues_poly (n : ℕ) :
    Polynomial.legendre n =
      Polynomial.C ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        Polynomial.derivative^[n] ((1 - Polynomial.X) ^ n * (1 + Polynomial.X) ^ n) := by
  set q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hq : Polynomial.derivative q = Polynomial.C (-1 / 2 : ℝ) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X]
    simp [neg_div]
  have hmap := congr_arg (Polynomial.map (algebraMap ℤ ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  simp only [Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.iterate_derivative_map,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hmap
  have hcomp := congr_arg (fun r : ℝ[X] ↦ r.comp q) hmap
  rw [Polynomial.mul_comp, Polynomial.natCast_comp, ← Polynomial.legendre_def] at hcomp
  have hcomp_deriv := polynomial_iterate_derivative_comp_linear
    (Polynomial.X ^ n * (1 - Polynomial.X) ^ n) q (-1 / 2) hq n
  have hq_prod : ((Polynomial.X : ℝ[X]) ^ n * (1 - Polynomial.X) ^ n).comp q =
      Polynomial.C ((1 / 4 : ℝ) ^ n) * ((1 - Polynomial.X) ^ n * (1 + Polynomial.X) ^ n) := by
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sub_comp, Polynomial.one_comp]
    have h1 : (1 : ℝ[X]) - q = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
      apply Polynomial.funext; intro t
      simp only [q, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_add]
      ring
    rw [h1, mul_pow, mul_pow, ← Polynomial.C_pow]
    have h4 : Polynomial.C ((1 / 2 : ℝ) ^ n) * Polynomial.C ((1 / 2 : ℝ) ^ n) =
        Polynomial.C ((1 / 4 : ℝ) ^ n) := by
      rw [← Polynomial.C_mul, ← mul_pow]; congr 1; norm_num
    calc Polynomial.C ((1 / 2 : ℝ) ^ n) * (1 - Polynomial.X) ^ n *
          (Polynomial.C ((1 / 2 : ℝ) ^ n) * (1 + Polynomial.X) ^ n)
        = (Polynomial.C ((1 / 2 : ℝ) ^ n) * Polynomial.C ((1 / 2 : ℝ) ^ n)) *
            ((1 - Polynomial.X) ^ n * (1 + Polynomial.X) ^ n) := by ring
      _ = _ := by rw [h4]
  rw [hq_prod, Polynomial.iterate_derivative_C_mul] at hcomp_deriv
  have hmul : Polynomial.C (n.factorial : ℝ) * Polynomial.legendre n =
      Polynomial.C ((-1 : ℝ) ^ n / (2 : ℝ) ^ n) *
        Polynomial.derivative^[n] ((1 - Polynomial.X) ^ n * (1 + Polynomial.X) ^ n) := by
    have h1 : Polynomial.C (n.factorial : ℝ) * Polynomial.legendre n =
        (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).comp q := by
      simpa using hcomp
    have h2 := congr_arg (fun r : ℝ[X] ↦ Polynomial.C ((-2 : ℝ) ^ n) * r) hcomp_deriv
    have hc : Polynomial.C ((-2 : ℝ) ^ n) * Polynomial.C ((-1 / 2 : ℝ) ^ n) = 1 := by
      rw [← Polynomial.C_mul, ← mul_pow]; norm_num
    rw [← mul_assoc (Polynomial.C ((-2 : ℝ) ^ n)) (Polynomial.C ((-1 / 2 : ℝ) ^ n)),
      hc, one_mul] at h2
    rw [h1, ← h2]
    have hc2 : Polynomial.C ((-2 : ℝ) ^ n) * Polynomial.C ((1 / 4 : ℝ) ^ n) =
        Polynomial.C ((-1 : ℝ) ^ n / (2 : ℝ) ^ n) := by
      rw [← Polynomial.C_mul, ← mul_pow]; congr 1
      rw [show (-2 : ℝ) * (1 / 4) = (-1) / 2 by norm_num, div_pow]
    rw [← mul_assoc, hc2]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h3 := congr_arg (fun r : ℝ[X] ↦ Polynomial.C ((n.factorial : ℝ)⁻¹) * r) hmul
  rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hfac_ne, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul] at h3
  rw [h3]; congr 2; field_simp [hfac_ne]

private lemma swsh_zero_eq_sphericalHarmonic_nonneg {n k : ℕ} (hk : k ≤ n)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    swsh 0 (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) θ φ =
      SphericalHarmonic.sphericalHarmonic n (k : ℤ) φ θ := by
  have hdense : Set.Icc (0 : ℝ) Real.pi = closure (Set.Ioo 0 Real.pi) :=
    (closure_Ioo Real.pi_pos.ne).symm
  have hc1 : Continuous (fun t ↦ swsh 0 (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) t φ) := by
    have hfun : (fun t ↦ swsh 0 (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) t φ) = fun t ↦
        negOnePow 0 * (Real.sqrt ((2 * ((SpinHalfInt.ofInt n : SpinHalfInt) : ℝ) + 1) /
          (4 * Real.pi)) : ℂ) *
          Complex.exp (Complex.I * ((SpinHalfInt.ofInt k : SpinHalfInt) : ℝ) * φ) *
          (wignerSmallD (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) 0 t : ℂ) := by
      ext t
      simpa using swsh_eq_mul_wignerSmallD 0 (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) t φ
    rw [hfun]
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (contDiff_wignerSmallD _ _ _).continuous)
  have hc2 : Continuous (fun t ↦ SphericalHarmonic.sphericalHarmonic n (k : ℤ) φ t) :=
    SphericalHarmonic.continuous_sphericalHarmonic_phi n k φ
  refine (Set.EqOn.closure (fun t ht ↦ ?_) hc1 hc2) (hdense ▸ hθ)
  have hadm1 : SpinHalfInt.Admissible (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) := by
    rw [SpinHalfInt.admissible_iff]
    refine ⟨by simp [SpinHalfInt.le_iff_twice], ?_, ?_, ?_⟩
    · exact ⟨(n : ℤ) - k, by simp [SpinHalfInt.sub_twice]; ring⟩
    · simp [SpinHalfInt.le_iff_twice]; omega
    · simp [SpinHalfInt.le_iff_twice]; omega
  have hadm0 : SpinHalfInt.Admissible (SpinHalfInt.ofInt n) 0 := by
    rw [SpinHalfInt.admissible_iff]
    refine ⟨by simp [SpinHalfInt.le_iff_twice], ?_, ?_, ?_⟩
    · simp
    · simp [SpinHalfInt.le_iff_twice]
    · simp [SpinHalfInt.le_iff_twice]
  rw [swsh_eq_mul_wignerSmallD, wignerSmallD_eq_rodrigues ht.1 ht.2,
    wignerSmallDRodrigues_def, ite_eq_left ⟨hadm1, hadm0⟩]
  dsimp only
  have hlp : (SpinHalfInt.ofInt n + SpinHalfInt.ofInt k).natPart = n + k := by
    rw [show SpinHalfInt.ofInt n + SpinHalfInt.ofInt k = SpinHalfInt.ofInt ((n + k : ℕ) : ℤ) by
      ext; simp [SpinHalfInt.add_twice]; ring, SpinHalfInt.natPart_ofInt_natCast]
  have hlm : (SpinHalfInt.ofInt n - SpinHalfInt.ofInt k).natPart = n - k := by
    rw [show SpinHalfInt.ofInt n - SpinHalfInt.ofInt k = SpinHalfInt.ofInt ((n - k : ℕ) : ℤ) by
      ext; simp [SpinHalfInt.sub_twice]; omega, SpinHalfInt.natPart_ofInt_natCast]
  have hls : (SpinHalfInt.ofInt n + 0).natPart = n := by simp
  have hlms : (SpinHalfInt.ofInt n - 0).natPart = n := by simp
  have h2n : (SpinHalfInt.ofInt n).twice.toNat = 2 * n := by simp; omega
  have hk_add : (SpinHalfInt.ofInt k + 0).intPart = (k : ℤ) := by simp
  have hk_sub : (SpinHalfInt.ofInt k - 0).intPart = (k : ℤ) := by simp
  rw [hlp, hlm, hls, hlms, h2n, hk_add, hk_sub]
  have hrod : iteratedDeriv (n + k) (fun x : ℝ ↦ (1 - x) ^ n * (1 + x) ^ n) (Real.cos t) =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t) := by
    have hp := congr_arg (fun r : ℝ[X] ↦ (Polynomial.derivative^[k] r).eval (Real.cos t))
      (legendre_eq_rodrigues_poly n)
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      ← Function.iterate_add_apply Polynomial.derivative k n, Nat.add_comm k n] at hp
    conv_rhs at hp => rw [polynomial_eval_iterate_derivative]
    have heval : (fun x : ℝ ↦ Polynomial.eval x ((1 - Polynomial.X) ^ n * (1 + Polynomial.X) ^ n)) =
        fun x : ℝ ↦ (1 - x) ^ n * (1 + x) ^ n := by ext x; simp
    rw [heval] at hp
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hprod_ne : (2 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 := mul_ne_zero h2_ne hfac_ne
    have hsq1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc iteratedDeriv (n + k) (fun x ↦ (1 - x) ^ n * (1 + x) ^ n) (Real.cos t)
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
            (((2 : ℝ) ^ n * (n.factorial : ℝ)) / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            iteratedDeriv (n + k) (fun x ↦ (1 - x) ^ n * (1 + x) ^ n) (Real.cos t) := by
          rw [hsq1, div_self hprod_ne, one_mul, one_mul]
      _ = ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ)) *
            ((-1 : ℝ) ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ)) *
              iteratedDeriv (n + k) (fun x ↦ (1 - x) ^ n * (1 + x) ^ n) (Real.cos t)) := by
          ring
      _ = (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) *
            ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t) := by
          rw [← hp]
  have hhalfPow : (Real.sqrt (1 - Real.cos t)) ^ (k : ℤ) *
      (Real.sqrt (1 + Real.cos t)) ^ (k : ℤ) = Real.sin t ^ k := by
    rw [zpow_natCast, zpow_natCast, ← mul_pow,
      ← Real.sqrt_mul (by linarith [Real.cos_le_one t]),
      show (1 - Real.cos t) * (1 + Real.cos t) = (Real.sin t) ^ 2 by
        linarith [Real.sin_sq_add_cos_sq t],
      Real.sqrt_sq (Real.sin_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self ht))]
  have hsq2n : (Real.sqrt 2) ^ (2 * n) = (2 : ℝ) ^ n := by
    rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [hrod, hhalfPow, hsq2n, SphericalHarmonic.sphericalHarmonic_def,
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega),
    Real.assocLegendre_cos n (k : ℤ) (Set.Ioo_subset_Icc_self ht),
    ite_eq_left (Int.natCast_nonneg k)]
  simp only [negOnePow_zero, one_mul, SpinHalfInt.coe_ofInt, Int.natAbs_natCast,
    show ((n : ℤ) - k).toNat = n - k by omega, show ((n : ℤ) + k).toNat = n + k by omega]
  set sqL := Real.sqrt ((2 * (n : ℝ) + 1) / (4 * Real.pi))
  set sqM := Real.sqrt (((n - k).factorial : ℝ) /
    (((n + k).factorial : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ)))
  set sqR := Real.sqrt (((2 * (n : ℝ) + 1) * ((n - k).factorial : ℝ)) /
    (4 * Real.pi * ((n + k).factorial : ℝ)))
  set poly := ((Polynomial.derivative^[k]) (Polynomial.legendre n)).eval (Real.cos t)
  have hreal_eq : sqL * (((-1 : ℝ) ^ (n + k) / (2 : ℝ) ^ n * sqM) * Real.sin t ^ k *
        ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) * poly)) =
      sqR * ((-1 : ℝ) ^ k * Real.sin t ^ k * poly) := by
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hsign : (-1 : ℝ) ^ (n + k) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ k := by
      rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hsqrt_comb : sqL * sqM * (n.factorial : ℝ) = sqR := by
      dsimp only [sqL, sqM, sqR]
      rw [← Real.sqrt_mul (by positivity)]
      conv_lhs => rhs; rw [← Real.sqrt_sq hfac_pos.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [hfac_pos.ne']
    calc sqL * (((-1 : ℝ) ^ (n + k) / (2 : ℝ) ^ n * sqM) * Real.sin t ^ k *
          ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) * poly))
        = (sqL * sqM * (n.factorial : ℝ)) * (((-1 : ℝ) ^ (n + k) * (-1 : ℝ) ^ n) *
            ((2 : ℝ) ^ n / (2 : ℝ) ^ n) * Real.sin t ^ k * poly) := by ring
      _ = sqR * ((-1 : ℝ) ^ k * Real.sin t ^ k * poly) := by
          rw [hsqrt_comb, hsign, div_self h2_ne, mul_one]
  have hreal_c : ((sqL * (((-1 : ℝ) ^ (n + k) / (2 : ℝ) ^ n * sqM) * Real.sin t ^ k *
      ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) * poly)) : ℝ) : ℂ) =
      ((sqR * ((-1 : ℝ) ^ k * Real.sin t ^ k * poly) : ℝ) : ℂ) :=
    congrArg (fun r : ℝ ↦ (r : ℂ)) hreal_eq
  calc (sqL : ℂ) * Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (φ : ℂ)) *
        (((((-1 : ℝ) ^ (n + k) / (2 : ℝ) ^ n * sqM) * Real.sin t ^ k *
          ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) * poly)) : ℝ) : ℂ)
      = ((sqL * (((-1 : ℝ) ^ (n + k) / (2 : ℝ) ^ n * sqM) * Real.sin t ^ k *
          ((-1 : ℝ) ^ n * (2 : ℝ) ^ n * (n.factorial : ℝ) * poly)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((k : ℝ) : ℂ) * (φ : ℂ)) := by push_cast; ring
    _ = ((sqR * ((-1 : ℝ) ^ k * Real.sin t ^ k * poly) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((k : ℤ) : ℝ) : ℂ) * (φ : ℂ)) := by
          rw [hreal_c]; simp
    _ = _ := by push_cast; ring

/-- Spin-0 spin-weighted spherical harmonics agree with `SphericalHarmonic.sphericalHarmonic`
under polar-azimuthal argument swap `swsh 0 (ofInt n) (ofInt m) θ φ = sphericalHarmonic n m φ θ`
for all `θ ∈ Set.Icc 0 Real.pi` and `m : ℤ`. -/
theorem swsh_zero_eq_sphericalHarmonic (n : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    swsh 0 (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt m) θ φ =
      SphericalHarmonic.sphericalHarmonic n m φ θ := by
  by_cases hm_abs : |m| ≤ (n : ℤ)
  · rcases le_or_gt 0 m with hm0 | hm0
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      exact swsh_zero_eq_sphericalHarmonic_nonneg (Int.ofNat_le.mp (abs_le.mp hm_abs).2) hθ φ
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      subst hk
      have hk_le : k ≤ n := by rw [abs_neg, abs_of_nonneg (by omega)] at hm_abs; omega
      have hadm_n : SpinHalfInt.Admissible (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) := by
        rw [SpinHalfInt.admissible_iff]
        refine ⟨by simp [SpinHalfInt.le_iff_twice], ?_, ?_, ?_⟩
        · exact ⟨(n : ℤ) - k, by simp [SpinHalfInt.sub_twice]; ring⟩
        · simp [SpinHalfInt.le_iff_twice]; omega
        · simp [SpinHalfInt.le_iff_twice]; omega
      have hadm0 : SpinHalfInt.Admissible (SpinHalfInt.ofInt n) 0 := by
        rw [SpinHalfInt.admissible_iff]
        refine ⟨by simp [SpinHalfInt.le_iff_twice], ?_, ?_, ?_⟩
        · simp
        · simp [SpinHalfInt.le_iff_twice]
        · simp [SpinHalfInt.le_iff_twice]
      have hpos := swsh_zero_eq_sphericalHarmonic_nonneg hk_le hθ φ
      have hstar := congrArg star (SphericalHarmonic.star_sphericalHarmonic_neg n (k : ℤ) φ θ)
      rw [star_star, star_mul', zpow_natCast,
        show star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k by
          rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
            Complex.star_def, Complex.conj_ofReal],
        ← hpos] at hstar
      rw [mul_comm _ (star (swsh 0 (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt k) θ φ))] at hstar
      rw [hstar, swsh_eq_mul_wignerSmallD, swsh_eq_mul_wignerSmallD,
        show SpinHalfInt.ofInt (-(k : ℤ)) = -SpinHalfInt.ofInt k by
          ext; simp [SpinHalfInt.ofInt_twice, SpinHalfInt.neg_twice],
        wignerSmallD_neg hadm_n hadm0 θ, neg_zero]
      simp only [negOnePow_zero, one_mul, SpinHalfInt.coe_neg, SpinHalfInt.coe_ofInt,
        Int.cast_natCast, sub_zero, SpinHalfInt.intPart_ofInt, zpow_natCast]
      rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      rw [show -Complex.I * (k : ℂ) * (φ : ℂ) = Complex.I * -(k : ℂ) * (φ : ℂ) by ring]
      ring
  · have hnot : ¬(SpinHalfInt.Admissible (SpinHalfInt.ofInt n) (SpinHalfInt.ofInt m) ∧
        SpinHalfInt.Admissible (SpinHalfInt.ofInt n) 0) := by
      rintro ⟨h1, _⟩
      have := (SpinHalfInt.admissible_iff.mp h1).2.2
      simp only [SpinHalfInt.le_iff_twice, SpinHalfInt.neg_twice, SpinHalfInt.ofInt_twice] at this
      rw [abs_le] at hm_abs
      omega
    rw [swsh_eq_mul_wignerSmallD, neg_zero, wignerSmallD_of_not_admissible hnot,
      Complex.ofReal_zero, mul_zero]
    rw [abs_le] at hm_abs
    rcases (by omega : m < -(n : ℤ) ∨ (n : ℤ) < m) with hm | hm
    · exact (SphericalHarmonic.sphericalHarmonic_eq_zero_of_lt hm φ θ).symm
    · exact (SphericalHarmonic.sphericalHarmonic_eq_zero_of_gt hm φ θ).symm

end

end Papers.arxiv_2410_23201
