module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.AmConstructions

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Example `\label{Ex4.7}`, Erratum 3d, and Remark 4.8

This module formalizes Example `\label{Ex4.7}` (exact eight-value Walsh–Hadamard spectrum and
bivariate `ℤ₈`-bentness), Erratum 3d (no roots of `a^6 + a^4 + a^3 + a + 1` in `𝔽₈`), and
Remark 4.8(1)–(2) (subfield-chain and flat-into-flat inverse-sum constructions) from
Section 4.1 (lines 1170–1199) of Anbar, Kudin, Meidl, Pasalic, and Polujan
(`arXiv:2402.05677v1`).

## Main declarations

* `not_exists_root_deg6_poly_gf8`: Erratum 3d proving `a^6 + a^4 + a^3 + a + 1 ≠ 0` on
  `GaloisField 2 3` (line 1172).
* `example47_spectrum`, `example47_z8_bent`: Example `\label{Ex4.7}` (lines 1170–1188).
* `remark_subfield_chain_hi`, `exists_remark_subfield_chain_hi_galoisField_two_six`,
  `remark_flat_hi`: Remark 4.8(1)–(2) and concrete tower witness on `GaloisField 2 6`
  (lines 1194–1199).

## Source correspondence

* Section 4.1, Example `\label{Ex4.7}` & Remark 4.8 (lines 1170–1199):
  `not_exists_root_deg6_poly_gf8`, `example47_spectrum`, `example47_z8_bent`,
  `remark_subfield_chain_hi`, `exists_remark_subfield_chain_hi_galoisField_two_six`,
  `remark_flat_hi`.

## Formalization Notes

* **Erratum 3d** (`Example \label{Ex4.7}`, line 1172): the defining polynomial
  `a⁶ + a⁴ + a³ + a + 1 = 0` has no roots in `𝔽₈` (`not_exists_root_deg6_poly_gf8`); the
  intended cubic is `a³ + a + 1 = 0`.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

private lemma zmod2_cases_ex47 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma charP_two_ex47 {E : Type*} [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

/-! ### 1. Erratum 3d and Example `\label{Ex4.7}` -/

/-- **Erratum 3d (`Example \label{Ex4.7}`, line 1172)**: the defining polynomial
`a ^ 6 + a ^ 4 + a ^ 3 + a + 1 = 0` has no roots in `𝔽₈ = GaloisField 2 3`. -/
theorem not_exists_root_deg6_poly_gf8 :
    ∀ a : GaloisField 2 3, a ^ 6 + a ^ 4 + a ^ 3 + a + 1 ≠ 0 := by
  intro a ha
  have : CharP (GaloisField 2 3) 2 := charP_two_ex47
  have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  have ha8 : a ^ 8 = a := hcard ▸ FiniteField.pow_card a
  rcases eq_or_ne a 0 with rfl | ha0
  · simp at ha
  · have ha7 : a ^ 7 = 1 := mul_right_cancel₀ ha0 (by rw [one_mul, ← pow_succ, ha8])
    have hfac : (a + 1) * ((a ^ 3 + a + 1) * (a ^ 3 + a ^ 2 + 1)) = 0 := by
      linear_combination ha7 + (a ^ 6 + a ^ 5 + 2 * a ^ 4 + 2 * a ^ 3 + a ^ 2 + a + 1) * h2
    rcases mul_eq_zero.mp hfac with ha1 | hcub
    · have ha_eq : a = 1 := CharTwo.add_eq_zero.mp ha1
      subst ha_eq
      rw [one_pow, one_pow, one_pow] at ha
      have h5 : (1 : GaloisField 2 3) + 1 + 1 + 1 + 1 = 1 := by linear_combination 2 * h2
      rw [h5] at ha
      exact one_ne_zero ha
    · rcases mul_eq_zero.mp hcub with hc1 | hc2
      · obtain ⟨ha3, ha4, _, ha6, _⟩ := gf8_cubic_powers hc1
        rw [ha6, ha4, ha3] at ha
        have hred : a ^ 2 + 1 + (a ^ 2 + a) + (a + 1) + a + 1 = a + 1 := by
          linear_combination (a ^ 2 + a + 1) * h2
        rw [hred] at ha
        have ha_eq : a = 1 := CharTwo.add_eq_zero.mp ha
        subst ha_eq; simp only [one_pow] at hc1
        have : (1 : GaloisField 2 3) + 1 + 1 = 1 := by linear_combination h2
        rw [this] at hc1; exact one_ne_zero hc1
      · have ha3 : a ^ 3 = a ^ 2 + 1 := CharTwo.add_eq_zero.mp (by rwa [add_assoc] at hc2)
        have ha4 : a ^ 4 = a ^ 2 + a + 1 := by
          calc a ^ 4 = a * a ^ 3 := by ring
            _ = a * (a ^ 2 + 1) := by rw [ha3]
            _ = a ^ 3 + a := by ring
            _ = a ^ 2 + a + 1 := by rw [ha3]; ring
        have ha5 : a ^ 5 = a + 1 := by
          calc a ^ 5 = a * a ^ 4 := by ring
            _ = a * (a ^ 2 + a + 1) := by rw [ha4]
            _ = a ^ 3 + a ^ 2 + a := by ring
            _ = (a ^ 2 + 1) + a ^ 2 + a := by rw [ha3]
            _ = a + 1 := by linear_combination a ^ 2 * h2
        have ha6 : a ^ 6 = a ^ 2 + a := by
          calc a ^ 6 = a * a ^ 5 := by ring
            _ = a * (a + 1) := by rw [ha5]
            _ = a ^ 2 + a := by ring
        rw [ha6, ha4, ha3] at ha
        have hred : a ^ 2 + a + (a ^ 2 + a + 1) + (a ^ 2 + 1) + a + 1 = a ^ 2 + a + 1 := by
          linear_combination (a ^ 2 + a + 1) * h2
        rw [hred] at ha
        have ha1' : a = 1 := by linear_combination a * ha - hc2
        subst ha1'
        simp only [one_pow] at ha
        have : (1 : GaloisField 2 3) + 1 + 1 = 1 := by linear_combination h2
        rw [this] at ha; exact one_ne_zero ha

private lemma zetaTwoPow_three_eq :
    zetaTwoPow 3 = (1 + Complex.I) * (Real.sqrt 2 : ℂ) / 2 := by
  rw [zetaTwoPow_def]
  have harg : (2 * (Real.pi : ℂ) * Complex.I / (2 ^ 3 : ℂ)) =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
  rw [hcos, hsin]; push_cast; ring

private lemma eight_mul_zetaTwoPow_three_pow_mem (k : ℕ) :
    (8 : ℂ) * zetaTwoPow 3 ^ k ∈
      ({8, -8, 8 * Complex.I, -8 * Complex.I,
        (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
        (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ) := by
  have hk8 : zetaTwoPow 3 ^ k = zetaTwoPow 3 ^ (k % 8) := by
    conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul,
      show (zetaTwoPow 3) ^ 8 = 1 from (isPrimitiveRoot_zetaTwoPow 3).pow_eq_one,
      one_pow, one_mul]
  rw [hk8]
  have hlt : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hζ : zetaTwoPow 3 = (1 + Complex.I) * (Real.sqrt 2 : ℂ) / 2 := zetaTwoPow_three_eq
  have hz2 : zetaTwoPow 3 ^ 2 = Complex.I := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, zetaTwoPow_pow_two_pow (by decide : 1 ≤ 3), zetaTwoPow_two]
  have hz4 : zetaTwoPow 3 ^ 4 = -1 := zetaTwoPow_pow_half (k := 3) (by decide)
  interval_cases h : k % 8
  · simp
  · rw [pow_one, hζ]; right; right; right; right; left; ring
  · rw [hz2]; right; right; left; ring
  · rw [show zetaTwoPow 3 ^ 3 = zetaTwoPow 3 ^ 2 * zetaTwoPow 3 by ring, hz2, hζ]
    right; right; right; right; right; right; right
    rw [Set.mem_singleton_iff]; ring_nf; rw [Complex.I_sq]; ring
  · rw [hz4]; right; left; ring
  · rw [show zetaTwoPow 3 ^ 5 = zetaTwoPow 3 ^ 4 * zetaTwoPow 3 by ring, hz4, hζ]
    right; right; right; right; right; left; ring
  · rw [show zetaTwoPow 3 ^ 6 = zetaTwoPow 3 ^ 4 * zetaTwoPow 3 ^ 2 by ring, hz4, hz2]
    right; right; right; left; ring
  · rw [show zetaTwoPow 3 ^ 7 = zetaTwoPow 3 ^ 4 * zetaTwoPow 3 ^ 2 * zetaTwoPow 3 by ring,
      hz4, hz2, hζ]
    right; right; right; right; right; right; left; ring_nf; rw [Complex.I_sq]; ring

private lemma example47_bit2_expansion (w : ℂ) (a b : ZMod 2) :
    w ^ (a.val + 2 * b.val) =
      ∑ s₀ : ZMod 2, ∑ s₁ : ZMod 2,
        ((if s₀ = 0 then (1 + w) / 2 else (1 - w) / 2) *
          (if s₁ = 0 then (1 + w ^ 2) / 2 else (1 - w ^ 2) / 2)) *
          (-1 : ℂ) ^ (s₀ * a + s₁ * b).val := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hadd : (1 + 1 : ZMod 2) = 0 := by decide
  simp only [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_cases_ex47 a with rfl | rfl <;> rcases zmod2_cases_ex47 b with rfl | rfl <;>
    simp [hadd, ZMod.val_zero, ZMod.val_one] <;> ring

private lemma example47_neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_ex47 a with rfl | rfl <;> rcases zmod2_cases_ex47 b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma example47_even26_in_set (s₀ : ℂ) (hs₀ : s₀ = Complex.I ∨ s₀ = -Complex.I)
    (a b : ZMod 2) :
    (1 + s₀) / 2 * ((8 : ℂ) * (-1 : ℂ) ^ a.val) +
        (1 - s₀) / 2 * ((8 : ℂ) * (-1 : ℂ) ^ b.val) ∈
      ({8, -8, 8 * Complex.I, -8 * Complex.I,
        (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
        (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ) := by
  rcases hs₀ with rfl | rfl <;> rcases zmod2_cases_ex47 a with rfl | rfl <;>
    rcases zmod2_cases_ex47 b with rfl | rfl <;> simp only [ZMod.val_zero, ZMod.val_one]
  · left; ring
  · right; right; left; ring
  · right; right; right; left; ring
  · right; left; ring
  · left; ring
  · right; right; right; left; ring
  · right; right; left; ring
  · right; left; ring

private lemma example47_odd_eval (b₀ b₁ b₂ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2)
    (hb2 : IsBivariateBent b₂) (hb20 : IsBivariateBent (b₂ + b₀))
    (hb21 : IsBivariateBent (b₂ + b₁)) (hb201 : IsBivariateBent (b₂ + b₀ + b₁))
    (hdual : ∀ u, bivariateBentDual (b₂ + b₀ + b₁) u =
      bivariateBentDual b₂ u + bivariateBentDual (b₂ + b₀) u + bivariateBentDual (b₂ + b₁) u)
    {c : ZMod 8} (hcodd : c.val % 2 = 1) (u : GaloisField 2 3 × GaloisField 2 3) :
    bivariateGenHadamard (genBoolBitsEquiv ![b₀, b₁, b₂]) c u ∈
      ({8, -8, 8 * Complex.I, -8 * Complex.I,
        (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
        (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ) := by
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hm_eq : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hwalsh_mul : ∀ w, IsBivariateBent w →
      bivariateWalsh w u = (8 : ℂ) * (-1 : ℂ) ^ (bivariateBentDual w u).val := fun w hw ↦ by
    simpa [hm_eq, show (2 : ℂ) ^ 3 = 8 by norm_num] using hw.bivariateWalsh_eq_dual u
  set ζ : ℂ := zetaTwoPow 3 ^ c.val
  have hζ4 : ζ ^ 4 = -1 := by
    rw [show ζ ^ 4 = (zetaTwoPow 3 ^ 4) ^ c.val by
        dsimp only [ζ]; rw [← pow_mul, mul_comm, pow_mul],
      show (4 : ℕ) = 2 ^ (3 - 1) by rfl, zetaTwoPow_pow_half (by decide)]
    exact (Nat.odd_iff.mpr hcodd).neg_one_pow
  let K : ZMod 2 → ZMod 2 → ℂ := fun s₀ s₁ ↦
    (if s₀ = 0 then (1 + ζ) / 2 else (1 - ζ) / 2) *
      (if s₁ = 0 then (1 + ζ ^ 2) / 2 else (1 - ζ ^ 2) / 2)
  have hterm : ∀ x : GaloisField 2 3 × GaloisField 2 3,
      (zetaTwoPow 3) ^ (c.val * (genBoolBitsEquiv ![b₀, b₁, b₂] x).val) *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 3) (u.1 * x.1 + u.2 * x.2)).val =
        ∑ s₀ : ZMod 2, ∑ s₁ : ZMod 2,
          K s₀ s₁ *
            (-1 : ℂ) ^ ((b₂ x + s₀ * b₀ x + s₁ * b₁ x) +
              Algebra.trace (ZMod 2) (GaloisField 2 3) (u.1 * x.1 + u.2 * x.2)).val := by
    intro x
    have hval : (genBoolBitsEquiv ![b₀, b₁, b₂] x).val =
        (b₀ x).val + 2 * (b₁ x).val + 4 * (b₂ x).val := by
      rw [genBoolBitsEquiv_apply, val_zmodTwoPowFromBits, Fin.sum_univ_three]; norm_num
    have hzpow : (zetaTwoPow 3) ^ (c.val * (genBoolBitsEquiv ![b₀, b₁, b₂] x).val) =
        (-1 : ℂ) ^ (b₂ x).val * ζ ^ ((b₀ x).val + 2 * (b₁ x).val) := by
      rw [hval, pow_mul]
      change ζ ^ ((b₀ x).val + 2 * (b₁ x).val + 4 * (b₂ x).val) = _
      rw [pow_add, pow_mul, hζ4]; ring
    rw [hzpow, example47_bit2_expansion ζ (b₀ x) (b₁ x), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₀ _ ↦ by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      dsimp only [K]
      rw [show b₂ x + s₀ * b₀ x + s₁ * b₁ x +
            Algebra.trace (ZMod 2) (GaloisField 2 3) (u.1 * x.1 + u.2 * x.2) =
          b₂ x + ((s₀ * b₀ x + s₁ * b₁ x) +
            Algebra.trace (ZMod 2) (GaloisField 2 3) (u.1 * x.1 + u.2 * x.2)) by ring]
      simp_rw [example47_neg_one_pow_add]
      ring
  have hsum_eq : bivariateGenHadamard (genBoolBitsEquiv ![b₀, b₁, b₂]) c u =
      ∑ s₀ : ZMod 2, ∑ s₁ : ZMod 2,
        K s₀ s₁ * bivariateWalsh (fun x ↦ b₂ x + s₀ * b₀ x + s₁ * b₁ x) u := by
    rw [bivariateGenHadamard_eq_sum]; simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [bivariateWalsh_eq_sum, Finset.mul_sum]
  have hwalsh_s : ∀ s₀ s₁ : ZMod 2,
      bivariateWalsh (fun x ↦ b₂ x + s₀ * b₀ x + s₁ * b₁ x) u =
        (8 : ℂ) * (-1 : ℂ) ^ (bivariateBentDual b₂ u +
          s₀ * (bivariateBentDual (b₂ + b₀) u + bivariateBentDual b₂ u) +
          s₁ * (bivariateBentDual (b₂ + b₁) u + bivariateBentDual b₂ u)).val := by
    intro s₀ s₁
    rcases zmod2_cases_ex47 s₀ with rfl | rfl <;> rcases zmod2_cases_ex47 s₁ with rfl | rfl
    · have hw : (fun x ↦ b₂ x + 0 * b₀ x + 0 * b₁ x) = b₂ := by ext x; simp
      rw [hw, hwalsh_mul b₂ hb2]; simp
    · have hw : (fun x ↦ b₂ x + 0 * b₀ x + 1 * b₁ x) = b₂ + b₁ := by ext x; simp
      rw [hw, hwalsh_mul (b₂ + b₁) hb21]
      simp only [zero_mul, one_mul, add_zero]
      congr 2; have : ∀ x y : ZMod 2, x + (y + x) = y := by decide
      exact congrArg ZMod.val (this _ _).symm
    · have hw : (fun x ↦ b₂ x + 1 * b₀ x + 0 * b₁ x) = b₂ + b₀ := by ext x; simp
      rw [hw, hwalsh_mul (b₂ + b₀) hb20]
      simp only [zero_mul, one_mul, add_zero]
      congr 2; have : ∀ x y : ZMod 2, x + (y + x) = y := by decide
      exact congrArg ZMod.val (this _ _).symm
    · have hw : (fun x ↦ b₂ x + 1 * b₀ x + 1 * b₁ x) = b₂ + b₀ + b₁ := by ext x; simp
      rw [hw, hwalsh_mul (b₂ + b₀ + b₁) hb201, hdual u]
      simp only [one_mul]
      congr 2; have : ∀ x y z : ZMod 2, x + (y + x) + (z + x) = x + y + z := by decide
      exact congrArg ZMod.val (this _ _ _).symm
  rw [hsum_eq]; simp_rw [hwalsh_s]
  have hback : (∑ s₀ : ZMod 2, ∑ s₁ : ZMod 2, K s₀ s₁ * ((8 : ℂ) *
      (-1 : ℂ) ^ (bivariateBentDual b₂ u +
        s₀ * (bivariateBentDual (b₂ + b₀) u + bivariateBentDual b₂ u) +
        s₁ * (bivariateBentDual (b₂ + b₁) u + bivariateBentDual b₂ u)).val)) =
      (8 : ℂ) * ((-1 : ℂ) ^ (bivariateBentDual b₂ u).val *
        ζ ^ ((bivariateBentDual (b₂ + b₀) u + bivariateBentDual b₂ u).val +
          2 * (bivariateBentDual (b₂ + b₁) u + bivariateBentDual b₂ u).val)) := by
    rw [example47_bit2_expansion ζ (bivariateBentDual (b₂ + b₀) u + bivariateBentDual b₂ u)
        (bivariateBentDual (b₂ + b₁) u + bivariateBentDual b₂ u), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₀ _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [add_assoc, example47_neg_one_pow_add]; ring
  rw [hback, show (-1 : ℂ) = zetaTwoPow 3 ^ 4 from (zetaTwoPow_pow_half (k := 3) (by decide)).symm,
    ← pow_mul, ← pow_mul, ← pow_add]
  exact eight_mul_zetaTwoPow_three_pow_mem _

/-- **Example `\label{Ex4.7}` (lines 1170–1188, exact generalized Walsh–Hadamard spectrum)**:
with `a : GaloisField 2 3` satisfying `a^3 + a + 1 = 0`, `α₁ = a`, `α₂ = a^4`, `α₃ = a^6`, and
`f(x, y) = f₁(x, y) + 2(f₂(x, y) + f₁(x, y)) + 4(f₃(x, y) + f₁(x, y))` where
`fᵢ(x, y) = Tr((x + 1) αᵢ y^6)`, every nonzero spectral value `ℋ_f(c, u)` belongs to
`{±8, ±8i, ±(4 + 4i)√2, ±(4 - 4i)√2}`. -/
theorem example47_spectrum {a : GaloisField 2 3} (ha : a ^ 3 + a + 1 = 0) :
    let E := GaloisField 2 3
    let f₁ : E × E → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a * q.2 ^ 6)
    let f₂ : E × E → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 4 * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a ^ 4 * q.2 ^ 6)
    let f₃ : E × E → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 6 * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a ^ 6 * q.2 ^ 6)
    let f : E × E → ZMod (2 ^ 3) := genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]
    (f = fun q ↦
      ((Algebra.trace (ZMod 2) E (q.1 * a * q.2 ^ 6 + a * q.2 ^ 6)).val : ZMod 8) +
      2 * ((Algebra.trace (ZMod 2) E (q.1 * a ^ 2 * q.2 ^ 6 + a ^ 2 * q.2 ^ 6)).val : ZMod 8) +
      4 * ((Algebra.trace (ZMod 2) E (q.1 * a ^ 5 * q.2 ^ 6 + a ^ 5 * q.2 ^ 6)).val : ZMod 8)) ∧
    ∀ c : ZMod (2 ^ 3), c ≠ 0 → ∀ u : E × E,
      bivariateGenHadamard f c u ∈
        ({8, -8, 8 * Complex.I, -8 * Complex.I,
          (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
          (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ) := by
  let E := GaloisField 2 3
  have : CharP E 2 := charP_two_ex47
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  obtain ⟨ha0, _, ha7, hsum1, h24, h56, h36⟩ := gf8_cubic_identities ha
  obtain ⟨ha3, ha4, ha5, ha6, _⟩ := gf8_cubic_powers ha
  have hm : 3 ≤ Module.finrank (ZMod 2) E := by rw [GaloisField.finrank 2 (by decide)]
  have hm_eq : Module.finrank (ZMod 2) E = 3 := GaloisField.finrank 2 (by decide)
  have hd : 6 ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)] := by rw [hm_eq]; decide
  have hpow7 : ∀ {x : E}, x ≠ 0 → x ^ (6 + 1) = 1 := fun {x} hx ↦ by
    let _ := Fintype.ofFinite E
    have hc : Fintype.card E - 1 = 7 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
      norm_num
    simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
  let f₁ : E × E → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a * q.2 ^ 6)
  let f₂ : E × E → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 4 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a ^ 4 * q.2 ^ 6)
  let f₃ : E × E → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 6 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a ^ 6 * q.2 ^ 6)
  let b₀ := f₁; let b₁ := f₂ + f₁; let b₂ := f₃ + f₁
  let f : E × E → ZMod (2 ^ 3) := genBoolBitsEquiv ![b₀, b₁, b₂]
  have hf_exp : f = fun q ↦
      ((Algebra.trace (ZMod 2) E (q.1 * a * q.2 ^ 6 + a * q.2 ^ 6)).val : ZMod 8) +
      2 * ((Algebra.trace (ZMod 2) E (q.1 * a ^ 2 * q.2 ^ 6 + a ^ 2 * q.2 ^ 6)).val : ZMod 8) +
      4 * ((Algebra.trace (ZMod 2) E (q.1 * a ^ 5 * q.2 ^ 6 + a ^ 5 * q.2 ^ 6)).val : ZMod 8) := by
    funext q; dsimp only [f]
    rw [genBoolBitsEquiv_three_apply]
    have h0' : b₀ q = Algebra.trace (ZMod 2) E (q.1 * a * q.2 ^ 6 + a * q.2 ^ 6) := by
      dsimp only [b₀, f₁]; rw [← map_add]; congr 1; ring
    have h1' : b₁ q = Algebra.trace (ZMod 2) E (q.1 * a ^ 2 * q.2 ^ 6 + a ^ 2 * q.2 ^ 6) := by
      dsimp only [b₁, f₁, f₂, Pi.add_apply]; simp only [← map_add]; congr 1
      linear_combination q.1 * q.2 ^ 6 * h24 + q.2 ^ 6 * h24
    have h2' : b₂ q = Algebra.trace (ZMod 2) E (q.1 * a ^ 5 * q.2 ^ 6 + a ^ 5 * q.2 ^ 6) := by
      dsimp only [b₂, f₁, f₃, Pi.add_apply]; simp only [← map_add]; congr 1
      linear_combination q.1 * q.2 ^ 6 * h56 + q.2 ^ 6 * h56
    rw [h0', h1', h2']
  refine ⟨hf_exp, ?_⟩
  have hmk_bent : ∀ (β : E) (hβ : β ≠ 0),
      let g : E × E → ZMod 2 := fun q ↦
        Algebra.trace (ZMod 2) E (q.1 * (β * q.2 ^ 6)) +
          Algebra.trace (ZMod 2) E (β * q.2 ^ 6)
      IsBivariateBent g ∧ ∀ p : E × E,
        bivariateBentDual g p =
          Algebra.trace (ZMod 2) E (p.2 * (β * p.1 ^ 6)) + Algebra.trace (ZMod 2) E p.1 := by
    intro β hβ
    let π := monomialInvolutionPerm hm hd (hpow7 hβ)
    have hb : IsBivariateBent (fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π q.2) +
        (fun y ↦ Algebra.trace (ZMod 2) E (β * y ^ 6)) q.2) :=
      isBivariateBent_maioranaMcFarland π (fun y ↦ Algebra.trace (ZMod 2) E (β * y ^ 6))
    refine ⟨by simpa only [π, monomialInvolutionPerm_apply] using hb, fun p ↦ ?_⟩
    have hd_eq := bivariateBentDual_maioranaMcFarland π
      (fun y ↦ Algebra.trace (ZMod 2) E (β * y ^ 6)) p
    simp only [π, monomialInvolutionPerm_apply, monomialInvolutionPerm_symm_apply] at hd_eq
    rw [hd_eq]; congr 1
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · simp [hp0]
    · have h7p : p.1 ^ 7 = 1 := hpow7 hp0
      have h7b : β ^ 7 = 1 := hpow7 hβ
      have h36p : (β * (β * p.1 ^ 6) ^ 6) = p.1 := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', h7b, one_mul, ← pow_mul,
          show 6 * 6 = 1 + 7 * 5 by decide, pow_add, pow_one, pow_mul, h7p, one_pow, mul_one]
      rw [h36p]
  have hb₀ : IsBivariateBent b₀ := (hmk_bent a ha0).1
  have hb₁ : IsBivariateBent b₁ := by
    have hrew : b₁ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 2 * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a ^ 2 * q.2 ^ 6) := by
      funext q; dsimp only [b₁, f₁, f₂, Pi.add_apply]; simp only [← map_add]; congr 1
      linear_combination q.1 * q.2 ^ 6 * h24 + q.2 ^ 6 * h24
    rw [hrew]; exact (hmk_bent (a ^ 2) (pow_ne_zero 2 ha0)).1
  have hb₀₁ : IsBivariateBent (b₁ + b₀) := by
    have hrew : b₁ + b₀ = f₂ := funext fun q ↦ by
      simp only [b₁, b₀, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hrew]; exact (hmk_bent (a ^ 4) (pow_ne_zero 4 ha0)).1
  let g₀ := b₂; let g₁ := b₂ + b₀; let g₂ := b₂ + b₁; let g₃ := b₂ + b₀ + b₁
  have hg₀_eq : g₀ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 5 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a ^ 5 * q.2 ^ 6) := by
    funext q; dsimp only [g₀, b₂, f₁, f₃, Pi.add_apply]; simp only [← map_add]; congr 1
    linear_combination q.1 * q.2 ^ 6 * h56 + q.2 ^ 6 * h56
  have hg₁_eq : g₁ = f₃ := funext fun q ↦ by
    simp only [g₁, b₂, b₀, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hg₂_eq : g₂ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 3 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a ^ 3 * q.2 ^ 6) := by
    funext q; dsimp only [g₂, b₂, b₁, f₁, f₂, f₃, Pi.add_apply]; simp only [← map_add]; congr 1
    have hsum : a ^ 6 + a + (a ^ 4 + a) = a ^ 3 := by
      linear_combination ha6 + ha4 - ha3 + (a ^ 2 + a) * h2
    linear_combination q.1 * q.2 ^ 6 * hsum + q.2 ^ 6 * hsum
  have hg₃_eq : g₃ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (1 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (1 * q.2 ^ 6) := by
    funext q; dsimp only [g₃, b₂, b₀, b₁, f₁, f₂, f₃, Pi.add_apply]; simp only [← map_add]; congr 1
    have hsum : a ^ 6 + a + a + (a ^ 4 + a) = 1 := by
      linear_combination ha6 + ha4 + (a ^ 2 + 2 * a) * h2
    linear_combination q.1 * q.2 ^ 6 * hsum + q.2 ^ 6 * hsum
  have hgb₀ : IsBivariateBent g₀ := by rw [hg₀_eq]; exact (hmk_bent (a ^ 5) (pow_ne_zero 5 ha0)).1
  have hgb₁ : IsBivariateBent g₁ := by rw [hg₁_eq]; exact (hmk_bent (a ^ 6) (pow_ne_zero 6 ha0)).1
  have hgb₂ : IsBivariateBent g₂ := by rw [hg₂_eq]; exact (hmk_bent (a ^ 3) (pow_ne_zero 3 ha0)).1
  have hgb₃ : IsBivariateBent g₃ := by rw [hg₃_eq]; exact (hmk_bent 1 one_ne_zero).1
  have hdual_g3 : ∀ u : E × E,
      bivariateBentDual g₃ u =
        bivariateBentDual g₀ u + bivariateBentDual g₁ u + bivariateBentDual g₂ u := by
    intro u
    rw [hg₀_eq, hg₁_eq, hg₂_eq, hg₃_eq,
      (hmk_bent (a ^ 5) (pow_ne_zero 5 ha0)).2 u, (hmk_bent (a ^ 6) (pow_ne_zero 6 ha0)).2 u,
      (hmk_bent (a ^ 3) (pow_ne_zero 3 ha0)).2 u, (hmk_bent 1 one_ne_zero).2 u]
    have htr : Algebra.trace (ZMod 2) E (u.2 * (1 * u.1 ^ 6)) =
        Algebra.trace (ZMod 2) E (u.2 * (a ^ 5 * u.1 ^ 6)) +
        Algebra.trace (ZMod 2) E (u.2 * (a ^ 6 * u.1 ^ 6)) +
        Algebra.trace (ZMod 2) E (u.2 * (a ^ 3 * u.1 ^ 6)) := by
      rw [← map_add, ← map_add]; congr 1
      have hcoef : a ^ 5 + a ^ 6 + a ^ 3 = 1 := by
        linear_combination ha5 + ha6 + ha3 + (a ^ 2 + a + 1) * h2
      linear_combination -u.2 * u.1 ^ 6 * hcoef
    have hz2 : ∀ x y z w : ZMod 2,
        x + y + z + w = (x + w) + (y + w) + (z + w) := by decide
    rw [htr]
    exact hz2 _ _ _ _
  intro c hc u
  let _ := Fintype.ofFinite E
  have hwalsh_mul : ∀ (w : E × E → ZMod 2), IsBivariateBent w →
      bivariateWalsh w u = (8 : ℂ) * (-1 : ℂ) ^ (bivariateBentDual w u).val := fun w hw ↦ by
    simpa [hm_eq, show (2 : ℂ) ^ 3 = 8 by norm_num] using hw.bivariateWalsh_eq_dual u
  have h_even26 : ∀ (s₀ : ℂ), (s₀ = Complex.I ∨ s₀ = -Complex.I) →
      (∀ x : E × E,
        (zetaTwoPow 3) ^ (c.val * (f x).val) = s₀ ^ (b₀ x).val * (-1 : ℂ) ^ (b₁ x).val) →
      bivariateGenHadamard f c u ∈
        ({8, -8, 8 * Complex.I, -8 * Complex.I,
          (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
          (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ) := by
    intro s₀ hs₀ hpow_x
    have hsplit : ∀ z : ZMod 2,
        s₀ ^ z.val = (1 + s₀) / 2 + (1 - s₀) / 2 * (-1 : ℂ) ^ z.val := fun z ↦ by
      rcases zmod2_cases_ex47 z with rfl | rfl <;> simp [ZMod.val_zero, ZMod.val_one] <;> ring
    have hH : bivariateGenHadamard f c u =
        (1 + s₀) / 2 * bivariateWalsh b₁ u + (1 - s₀) / 2 * bivariateWalsh (b₁ + b₀) u := by
      rw [bivariateGenHadamard_eq_sum, bivariateWalsh_eq_sum, bivariateWalsh_eq_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hpow_x x, hsplit (b₀ x), add_mul, add_mul, example47_neg_one_pow_add (b₁ x)]
      simp only [Pi.add_apply]
      rw [example47_neg_one_pow_add (b₁ x + b₀ x), example47_neg_one_pow_add (b₁ x) (b₀ x)]
      ring
    rw [hH, hwalsh_mul b₁ hb₁, hwalsh_mul (b₁ + b₀) hb₀₁]
    exact example47_even26_in_set s₀ hs₀ (bivariateBentDual b₁ u) (bivariateBentDual (b₁ + b₀) u)
  have h4 : c = 4 →
      bivariateGenHadamard f c u ∈
        ({8, -8, 8 * Complex.I, -8 * Complex.I,
          (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
          (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ) := by
    rintro rfl
    have hH : bivariateGenHadamard f 4 u = bivariateWalsh b₀ u := by
      rw [bivariateGenHadamard_eq_sum, bivariateWalsh_eq_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hval : (f x).val = (b₀ x).val + 2 * (b₁ x).val + 4 * (b₂ x).val := by
        dsimp only [f]; rw [genBoolBitsEquiv_apply, val_zmodTwoPowFromBits, Fin.sum_univ_three]
        norm_num
      have hz4 : (zetaTwoPow 3) ^ ((4 : ZMod 8).val * (f x).val) = (-1 : ℂ) ^ (b₀ x).val := by
        rw [show (4 : ZMod 8).val = 4 by decide, hval]
        have hhalf : zetaTwoPow 3 ^ 4 = -1 := zetaTwoPow_pow_half (k := 3) (by decide)
        rw [mul_add, mul_add, pow_add, pow_add, pow_mul, hhalf]
        have h8 : zetaTwoPow 3 ^ 8 = 1 := (isPrimitiveRoot_zetaTwoPow 3).pow_eq_one
        rw [show 4 * (2 * (b₁ x).val) = 8 * (b₁ x).val by ring, pow_mul, h8, one_pow,
          show 4 * (4 * (b₂ x).val) = 8 * (2 * (b₂ x).val) by ring, pow_mul, h8, one_pow]
        simp
      rw [hz4, ← example47_neg_one_pow_add]
    rw [hH, hwalsh_mul b₀ hb₀]
    rcases zmod2_cases_ex47 (bivariateBentDual b₀ u) with hs | hs
    · left; simp only [hs, ZMod.val_zero, pow_zero, mul_one]
    · right; left; simp only [hs, ZMod.val_one, pow_one, mul_neg, mul_one]
  have hz2 : zetaTwoPow 3 ^ 2 = Complex.I := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, zetaTwoPow_pow_two_pow (by decide : 1 ≤ 3), zetaTwoPow_two]
  have hz6 : zetaTwoPow 3 ^ 6 = -Complex.I := by
    rw [show zetaTwoPow 3 ^ 6 = zetaTwoPow 3 ^ (2 ^ (3 - 1)) * zetaTwoPow 3 ^ 2 by ring,
      zetaTwoPow_pow_half (k := 3) (by decide), hz2]; ring
  have hval_f : ∀ x, (f x).val = (b₀ x).val + 2 * (b₁ x).val + 4 * (b₂ x).val := fun x ↦ by
    dsimp only [f]
    rw [genBoolBitsEquiv_apply, val_zmodTwoPowFromBits, Fin.sum_univ_three]
    norm_num
  have hc_cases : ∀ x : ZMod (2 ^ 3),
      x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by decide
  rcases hc_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hc
  · exact example47_odd_eval b₀ b₁ b₂ hgb₀ hgb₁ hgb₂ hgb₃ hdual_g3 (by decide) u
  · refine h_even26 Complex.I (Or.inl rfl) fun x ↦ ?_
    rw [show ((2 : ZMod (2 ^ 3)).val) = 2 by decide, hval_f x, pow_mul, hz2, pow_add, pow_add,
      pow_mul, pow_mul, Complex.I_sq,
      show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num,
      one_pow, mul_one]
  · exact example47_odd_eval b₀ b₁ b₂ hgb₀ hgb₁ hgb₂ hgb₃ hdual_g3 (by decide) u
  · exact h4 rfl
  · exact example47_odd_eval b₀ b₁ b₂ hgb₀ hgb₁ hgb₂ hgb₃ hdual_g3 (by decide) u
  · refine h_even26 (-Complex.I) (Or.inr rfl) fun x ↦ ?_
    rw [show ((6 : ZMod (2 ^ 3)).val) = 6 by decide, hval_f x, pow_mul, hz6, pow_add, pow_add,
      pow_mul, pow_mul, show (-Complex.I) ^ 2 = -1 by simp only [neg_sq, Complex.I_sq],
      show (-Complex.I) ^ 4 = 1 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num,
      one_pow, mul_one]
  · exact example47_odd_eval b₀ b₁ b₂ hgb₀ hgb₁ hgb₂ hgb₃ hdual_g3 (by decide) u

/-- **Example `\label{Ex4.7}` (lines 1170–1188)**: the function `f : 𝔽₈ × 𝔽₈ → ℤ₈` in
Example 4.7 is bivariate `ℤ₈`-bent (and bivariate gbent). -/
theorem example47_z8_bent {a : GaloisField 2 3} (ha : a ^ 3 + a + 1 = 0) :
    let E := GaloisField 2 3
    let f₁ : E × E → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a * q.2 ^ 6)
    let f₂ : E × E → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 4 * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a ^ 4 * q.2 ^ 6)
    let f₃ : E × E → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 6 * q.2 ^ 6)) +
        Algebra.trace (ZMod 2) E (a ^ 6 * q.2 ^ 6)
    IsBivariateGbent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
  dsimp only
  have hspec := (example47_spectrum ha).2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hnorm : ∀ z ∈ ({8, -8, 8 * Complex.I, -8 * Complex.I,
      (4 + 4 * Complex.I) * Real.sqrt 2, -((4 + 4 * Complex.I) * Real.sqrt 2),
      (4 - 4 * Complex.I) * Real.sqrt 2, -((4 - 4 * Complex.I) * Real.sqrt 2)} : Set ℂ),
      ‖z‖ = (2 : ℝ) ^ (3 : ℕ) := by
    intro z hz
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h8 : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
    rw [h8]
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hn : ‖(4 + 4 * Complex.I : ℂ)‖ ^ 2 = 32 := by
        rw [← Complex.normSq_eq_norm_sq,
          show (4 + 4 * Complex.I : ℂ) = (4 : ℝ) + (4 : ℝ) * Complex.I by push_cast; ring,
          Complex.normSq_add_mul_I]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [mul_pow, hn, hsq2]; norm_num)
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hn : ‖(4 + 4 * Complex.I : ℂ)‖ ^ 2 = 32 := by
        rw [← Complex.normSq_eq_norm_sq,
          show (4 + 4 * Complex.I : ℂ) = (4 : ℝ) + (4 : ℝ) * Complex.I by push_cast; ring,
          Complex.normSq_add_mul_I]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [mul_pow, hn, hsq2]; norm_num)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hn : ‖(4 - 4 * Complex.I : ℂ)‖ ^ 2 = 32 := by
        rw [← Complex.normSq_eq_norm_sq,
          show (4 - 4 * Complex.I : ℂ) = (4 : ℝ) + (-4 : ℝ) * Complex.I by push_cast; ring,
          Complex.normSq_add_mul_I]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [mul_pow, hn, hsq2]; norm_num)
    · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hn : ‖(4 - 4 * Complex.I : ℂ)‖ ^ 2 = 32 := by
        rw [← Complex.normSq_eq_norm_sq,
          show (4 - 4 * Complex.I : ℂ) = (4 : ℝ) + (-4 : ℝ) * Complex.I by push_cast; ring,
          Complex.normSq_add_mul_I]; norm_num
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (by rw [mul_pow, hn, hsq2]; norm_num)
  let E := GaloisField 2 3
  let f₁ : E × E → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a * q.2 ^ 6)) + Algebra.trace (ZMod 2) E (a * q.2 ^ 6)
  let f₂ : E × E → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 4 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a ^ 4 * q.2 ^ 6)
  let f₃ : E × E → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (a ^ 6 * q.2 ^ 6)) +
      Algebra.trace (ZMod 2) E (a ^ 6 * q.2 ^ 6)
  have hz8 : IsBivariateZ2kBent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
    rw [isBivariateZ2kBent_iff]; intro c hc u; rw [hm]; exact hnorm _ (hspec c hc u)
  refine ⟨?_, hz8⟩
  rw [isBivariateGbent_iff]; intro u; exact (isBivariateZ2kBent_iff.mp hz8) 1 (by decide) u

/-! ### 2. Remark 4.8 Subfield-Chain and Flat-into-Flat Constructions -/

/-- **Remark 4.8(1) (lines 1194–1197)**: given a monotone chain of intermediate fields
`L₀ ≤ L₁ ≤ ... ≤ L_{s-1}` of `E / 𝔽₂` with `[L₀ : 𝔽₂] ≥ 3`, exponents
`k j = 2 ^ [L j : 𝔽₂] - 2`, pairwise distinct nonzero `α₁, α₂, α₃ ∈ L₀` with `α₁ + α₂ + α₃ ≠ 0`,
and arbitrary `b : Fin s → ZMod 2`, setting `hᵢ(y) = Tr(αᵢ * ∑ j, (b j).val • y ^ k j)` and
`πᵢ(y) = αᵢ * y ^ (2 ^ [E : 𝔽₂] - 2)` yields four-way inverse-sum cancellation and a
bivariate `ℤ₈`-bent (and gbent) function `(f₂ + f₁) + 2(f₃ + f₁) + 4f₁`. -/
theorem remark_subfield_chain_hi {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {s : ℕ} (hs : 0 < s) (L : Fin s → IntermediateField (ZMod 2) E) (hmono : Monotone L)
    (hl0 : 3 ≤ Module.finrank (ZMod 2) (L ⟨0, hs⟩))
    {α₁ α₂ α₃ : E} (hmem₁ : α₁ ∈ L ⟨0, hs⟩) (hmem₂ : α₂ ∈ L ⟨0, hs⟩)
    (hmem₃ : α₃ ∈ L ⟨0, hs⟩)
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα₃0 : α₃ ≠ 0) (hα₄0 : α₁ + α₂ + α₃ ≠ 0)
    (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃) (b : Fin s → ZMod 2) :
    let m := Module.finrank (ZMod 2) E
    let d := 2 ^ m - 2
    let k : Fin s → ℕ := fun j ↦ 2 ^ Module.finrank (ZMod 2) (L j) - 2
    let h₁ : E → ZMod 2 := fun y ↦
      Algebra.trace (ZMod 2) E (α₁ * ∑ j : Fin s, (b j).val • y ^ k j)
    let h₂ : E → ZMod 2 := fun y ↦
      Algebra.trace (ZMod 2) E (α₂ * ∑ j : Fin s, (b j).val • y ^ k j)
    let h₃ : E → ZMod 2 := fun y ↦
      Algebra.trace (ZMod 2) E (α₃ * ∑ j : Fin s, (b j).val • y ^ k j)
    let h₄ : E → ZMod 2 := fun y ↦
      Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * ∑ j : Fin s, (b j).val • y ^ k j)
    have hm : 3 ≤ m := le_trans hl0 (Submodule.finrank_le (L ⟨0, hs⟩).toSubmodule)
    have hd : d ^ 2 ≡ 1 [MOD (2 ^ m - 1)] := by
      have hp8 : 8 ≤ 2 ^ m :=
        Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
      have hsq : (2 ^ m - 2) ^ 2 = 1 + (2 ^ m - 1) * (2 ^ m - 3) := by
        zify [show 1 ≤ 2 ^ m by omega, show 2 ≤ 2 ^ m by omega, show 3 ≤ 2 ^ m by omega]; ring
      change (2 ^ m - 2) ^ 2 % (2 ^ m - 1) = 1 % (2 ^ m - 1)
      rw [hsq, Nat.add_mul_mod_self_left]
    have hpowM : ∀ {x : E}, x ≠ 0 → x ^ (d + 1) = 1 := fun {x} hx ↦ by
      have hp8 : 8 ≤ 2 ^ m :=
        Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
      rw [show d + 1 = 2 ^ m - 1 by omega]
      let _ := Fintype.ofFinite E
      rw [← card_eq_two_pow_finrank (E := E)]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    let π₁ := monomialInvolutionPerm hm hd (hpowM hα₁0)
    let π₂ := monomialInvolutionPerm hm hd (hpowM hα₂0)
    let π₃ := monomialInvolutionPerm hm hd (hpowM hα₃0)
    let π₄ := monomialInvolutionPerm hm hd (hpowM hα₄0)
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    (∀ y : E, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 0) ∧
      IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  dsimp only
  have : CharP E 2 := charP_two_ex47
  set m := Module.finrank (ZMod 2) E
  set d := 2 ^ m - 2
  set k : Fin s → ℕ := fun j ↦ 2 ^ Module.finrank (ZMod 2) (L j) - 2
  have hm : 3 ≤ m := le_trans hl0 (Submodule.finrank_le (L ⟨0, hs⟩).toSubmodule)
  have hd : d ^ 2 ≡ 1 [MOD (2 ^ m - 1)] := by
    have hp8 : 8 ≤ 2 ^ m :=
      Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
    have hsq : (2 ^ m - 2) ^ 2 = 1 + (2 ^ m - 1) * (2 ^ m - 3) := by
      zify [show 1 ≤ 2 ^ m by omega, show 2 ≤ 2 ^ m by omega, show 3 ≤ 2 ^ m by omega]; ring
    change (2 ^ m - 2) ^ 2 % (2 ^ m - 1) = 1 % (2 ^ m - 1)
    rw [hsq, Nat.add_mul_mod_self_left]
  have hpowM : ∀ {x : E}, x ≠ 0 → x ^ (d + 1) = 1 := fun {x} hx ↦ by
    have hp8 : 8 ≤ 2 ^ m :=
      Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
    rw [show d + 1 = 2 ^ m - 1 by omega]
    let _ := Fintype.ofFinite E
    rw [← card_eq_two_pow_finrank (E := E)]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hmem₄ : α₁ + α₂ + α₃ ∈ L ⟨0, hs⟩ :=
    (L ⟨0, hs⟩).add_mem ((L ⟨0, hs⟩).add_mem hmem₁ hmem₂) hmem₃
  have hpow_sub : ∀ {x : E} (j : Fin s), x ∈ L ⟨0, hs⟩ → x ≠ 0 → x ^ (k j + 1) = 1 := by
    intro x j hx_mem hx0
    have hle_sub : (L ⟨0, hs⟩).toSubmodule ≤ (L j).toSubmodule :=
      hmono (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
    have hlj : 3 ≤ Module.finrank (ZMod 2) (L j) :=
      le_trans hl0 (Submodule.finrank_mono hle_sub)
    have hp8 : 8 ≤ 2 ^ Module.finrank (ZMod 2) (L j) :=
      Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hlj)
    have hkj : k j + 1 = 2 ^ Module.finrank (ZMod 2) (L j) - 1 := by dsimp only [k]; omega
    rw [hkj]
    let _ := Fintype.ofFinite (L j)
    have hcard : Fintype.card (L j) = 2 ^ Module.finrank (ZMod 2) (L j) := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    let xj : L j := ⟨x, hmono (Fin.mk_le_mk.mpr (Nat.zero_le j.val)) hx_mem⟩
    have hxj0 : xj ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
    have h1 := FiniteField.pow_card_sub_one_eq_one xj hxj0
    rw [hcard] at h1
    exact congrArg Subtype.val h1
  let h₁ : E → ZMod 2 := fun y ↦
    Algebra.trace (ZMod 2) E (α₁ * ∑ j : Fin s, (b j).val • y ^ k j)
  let h₂ : E → ZMod 2 := fun y ↦
    Algebra.trace (ZMod 2) E (α₂ * ∑ j : Fin s, (b j).val • y ^ k j)
  let h₃ : E → ZMod 2 := fun y ↦
    Algebra.trace (ZMod 2) E (α₃ * ∑ j : Fin s, (b j).val • y ^ k j)
  let h₄ : E → ZMod 2 := fun y ↦
    Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * ∑ j : Fin s, (b j).val • y ^ k j)
  have hh_sum : ∀ y, h₁ y + h₂ y + h₃ y + h₄ y = 0 := fun y ↦ by
    simp only [h₁, h₂, h₃, h₄, ← map_add, ← add_mul]
    rw [CharTwo.add_self_eq_zero, zero_mul, map_zero]
  have hh_inv : ∀ y,
      h₁ ((monomialInvolutionPerm hm hd (hpowM hα₁0)).symm y) +
        h₂ ((monomialInvolutionPerm hm hd (hpowM hα₂0)).symm y) +
        h₃ ((monomialInvolutionPerm hm hd (hpowM hα₃0)).symm y) +
        h₄ ((monomialInvolutionPerm hm hd (hpowM hα₄0)).symm y) = 0 := by
    intro y
    have hexp : ∀ (α : E) (z : E),
        Algebra.trace (ZMod 2) E (α * ∑ j : Fin s, (b j).val • z ^ k j) =
          ∑ j : Fin s, (b j).val • Algebra.trace (ZMod 2) E (α * z ^ k j) := by
      intro α z
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, map_nsmul]
    simp only [h₁, h₂, h₃, h₄, hexp, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_eq_one hm hd
      (hpowM hα₁0) (hpowM hα₂0) (hpowM hα₃0) (hpowM hα₄0)
      (hpow_sub j hmem₁ hα₁0) (hpow_sub j hmem₂ hα₂0)
      (hpow_sub j hmem₃ hα₃0) (hpow_sub j hmem₄ hα₄0) y
    rw [hj, smul_zero]
  exact ⟨hh_inv, isBivariateGbent_and_z2k_of_monomial_hi hm hd h12 h13 h23
    (hpowM hα₁0) (hpowM hα₂0) (hpowM hα₃0) (hpowM hα₄0) h₁ h₂ h₃ h₄ hh_sum hh_inv⟩

/-- **Concrete witness for Remark 4.8(1)**: on `GaloisField 2 6` with the strict subfield chain
`L₀ = 𝔽₈ < L₁ = 𝔽₆₄` (`[L₀ : 𝔽₂] = 3`), there exist `α₁, α₂, α₃ ∈ L₀` yielding bivariate
`ℤ₈`-bent (and gbent) functions for every selector `b : Fin 2 → ZMod 2`. -/
theorem exists_remark_subfield_chain_hi_galoisField_two_six :
    ∃ (L : Fin 2 → IntermediateField (ZMod 2) (GaloisField 2 6)),
      Monotone L ∧ L 0 < L 1 ∧ 3 ≤ Module.finrank (ZMod 2) (L 0) ∧
      ∃ (α₁ α₂ α₃ : GaloisField 2 6),
        α₁ ∈ L 0 ∧ α₂ ∈ L 0 ∧ α₃ ∈ L 0 ∧
        ∀ (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα₃0 : α₃ ≠ 0),
          α₁ + α₂ + α₃ ≠ 0 ∧ α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
          ∀ b : Fin 2 → ZMod 2,
            let m := Module.finrank (ZMod 2) (GaloisField 2 6)
            let d := 2 ^ m - 2
            let k : Fin 2 → ℕ := fun j ↦ 2 ^ Module.finrank (ZMod 2) (L j) - 2
            let h₁ : GaloisField 2 6 → ZMod 2 := fun y ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (α₁ * ∑ j : Fin 2, (b j).val • y ^ k j)
            let h₂ : GaloisField 2 6 → ZMod 2 := fun y ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (α₂ * ∑ j : Fin 2, (b j).val • y ^ k j)
            let h₃ : GaloisField 2 6 → ZMod 2 := fun y ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (α₃ * ∑ j : Fin 2, (b j).val • y ^ k j)
            have hm : 3 ≤ m := by dsimp only [m]; rw [GaloisField.finrank 2 (by decide)]; decide
            have hd : d ^ 2 ≡ 1 [MOD (2 ^ m - 1)] := by
              dsimp only [d, m]; rw [GaloisField.finrank 2 (by decide)]; decide
            have hpowM : ∀ {x : GaloisField 2 6}, x ≠ 0 → x ^ (d + 1) = 1 := fun {x} hx ↦ by
              dsimp only [d, m]; rw [GaloisField.finrank 2 (by decide)]
              let _ := Fintype.ofFinite (GaloisField 2 6)
              have hcard : Fintype.card (GaloisField 2 6) - 1 = 2 ^ 6 - 1 := by
                rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
              simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
            let π₁ := monomialInvolutionPerm hm hd (hpowM hα₁0)
            let π₂ := monomialInvolutionPerm hm hd (hpowM hα₂0)
            let π₃ := monomialInvolutionPerm hm hd (hpowM hα₃0)
            let f₁ : GaloisField 2 6 × GaloisField 2 6 → ZMod 2 := fun q ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (q.1 * π₁ q.2) + h₁ q.2
            let f₂ : GaloisField 2 6 × GaloisField 2 6 → ZMod 2 := fun q ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (q.1 * π₂ q.2) + h₂ q.2
            let f₃ : GaloisField 2 6 × GaloisField 2 6 → ZMod 2 := fun q ↦
              Algebra.trace (ZMod 2) (GaloisField 2 6) (q.1 * π₃ q.2) + h₃ q.2
            IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
              IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  let L₀ : IntermediateField (ZMod 2) (GaloisField 2 6) :=
    IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3
  let L : Fin 2 → IntermediateField (ZMod 2) (GaloisField 2 6) := ![L₀, ⊤]
  have hfin3 : Module.finrank (ZMod 2) L₀ = 3 :=
    IntermediateField.finrank_frobeniusPow_of_dvd
      (by rw [GaloisField.finrank 2 (by decide : 6 ≠ 0)]; decide)
  have hfin6 : Module.finrank (ZMod 2) (⊤ : IntermediateField (ZMod 2) (GaloisField 2 6)) = 6 := by
    rw [IntermediateField.finrank_top', GaloisField.finrank 2 (by decide : 6 ≠ 0)]
  have hmono : Monotone L := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact le_top
    · exact absurd hij (by decide)
    · exact le_rfl
  have hlt : L 0 < L 1 := by
    refine lt_of_le_of_ne le_top fun heq ↦ ?_
    have heq' : L₀ = (⊤ : IntermediateField (ZMod 2) (GaloisField 2 6)) := heq
    have hfr := congrArg (fun M : IntermediateField (ZMod 2) (GaloisField 2 6) ↦
      Module.finrank (ZMod 2) M) heq'
    rw [hfin3, hfin6] at hfr
    omega
  obtain ⟨d₀, _, β₁, β₂, β₃, hβ₁, hβ₂, hβ₃, hβ₄, h12', h13', h23', _, _⟩ :=
    exists_monomialInvolutionPerm_satisfiesPropertyAm (E := L₀) (by rw [hfin3])
  have hβ₄0 : β₁ + β₂ + β₃ ≠ 0 := ne_zero_of_pow_succ_eq_one hβ₄
  have hl0 : 3 ≤ Module.finrank (ZMod 2) (L 0) := by
    change 3 ≤ Module.finrank (ZMod 2) L₀
    omega
  refine ⟨L, hmono, hlt, hl0, (β₁ : GaloisField 2 6), (β₂ : GaloisField 2 6),
    (β₃ : GaloisField 2 6), β₁.2, β₂.2, β₃.2, fun hα₁0 hα₂0 hα₃0 ↦
      ⟨by simpa using Subtype.coe_ne_coe.mpr hβ₄0, Subtype.coe_ne_coe.mpr h12',
        Subtype.coe_ne_coe.mpr h13', Subtype.coe_ne_coe.mpr h23', fun b ↦ ?_⟩⟩
  have hrem := remark_subfield_chain_hi (by decide : 0 < 2) L hmono
    (by change 3 ≤ Module.finrank (ZMod 2) L₀; omega)
    β₁.2 β₂.2 β₃.2 hα₁0 hα₂0 hα₃0 (by simpa using Subtype.coe_ne_coe.mpr hβ₄0)
    (Subtype.coe_ne_coe.mpr h12') (Subtype.coe_ne_coe.mpr h13')
    (Subtype.coe_ne_coe.mpr h23') b
  dsimp only at hrem ⊢
  exact ⟨hrem.2.1, hrem.2.2⟩

/-- **Remark 4.8(2) (lines 1198–1199)**: more generally, for any exponent `k : ℕ` mapping the
flat `{α₁, α₂, α₃, α₁ + α₂ + α₃}` into a flat (`α₁^(k+1) + α₂^(k+1) + α₃^(k+1) + α₄^(k+1) = 0`),
setting `hᵢ(y) = Tr(αᵢ * y ^ k)` yields inverse-sum cancellation and both bivariate gbent and
bivariate `ℤ₈`-bent functions `(f₂ + f₁) + 2(f₃ + f₁) + 4f₁`. -/
theorem remark_flat_hi {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    {k : ℕ} (hk : α₁ ^ (k + 1) + α₂ ^ (k + 1) + α₃ ^ (k + 1) + (α₁ + α₂ + α₃) ^ (k + 1) = 0) :
    let π₁ := monomialInvolutionPerm hm hd hα₁
    let π₂ := monomialInvolutionPerm hm hd hα₂
    let π₃ := monomialInvolutionPerm hm hd hα₃
    let π₄ := monomialInvolutionPerm hm hd hα₄
    let h₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₁ * y ^ k)
    let h₂ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₂ * y ^ k)
    let h₃ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₃ * y ^ k)
    let h₄ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * y ^ k)
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + h₁ q.2
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + h₂ q.2
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + h₃ q.2
    (∀ y : E, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) + h₄ (π₄.symm y) = 0) ∧
      IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  have : CharP E 2 := charP_two_ex47
  let h₁ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₁ * y ^ k)
  let h₂ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₂ * y ^ k)
  let h₃ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E (α₃ * y ^ k)
  let h₄ : E → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * y ^ k)
  have hh_sum : ∀ y, h₁ y + h₂ y + h₃ y + h₄ y = 0 := fun y ↦ by
    simp only [h₁, h₂, h₃, h₄, ← map_add, ← add_mul]
    rw [CharTwo.add_self_eq_zero, zero_mul, map_zero]
  have hh_inv : ∀ y,
      h₁ ((monomialInvolutionPerm hm hd hα₁).symm y) +
        h₂ ((monomialInvolutionPerm hm hd hα₂).symm y) +
        h₃ ((monomialInvolutionPerm hm hd hα₃).symm y) +
        h₄ ((monomialInvolutionPerm hm hd hα₄).symm y) = 0 :=
    trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_sum_eq_zero
      hm hd hα₁ hα₂ hα₃ hα₄ hk
  exact ⟨hh_inv, isBivariateGbent_and_z2k_of_monomial_hi
    hm hd h12 h13 h23 hα₁ hα₂ hα₃ hα₄ h₁ h₂ h₃ h₄ hh_sum hh_inv⟩

end Papers.arxiv_2402_05677
