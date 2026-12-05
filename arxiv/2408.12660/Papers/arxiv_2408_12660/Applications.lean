module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Bruce Fang, Pico Gilman, Raul
   Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang, "A
   closed formula for linear recurrences with constant coefficients", arXiv:2408.12660v2,
   https://arxiv.org/abs/2408.12660v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12660.Defs
public import Papers.arxiv_2408_12660.KappaCombinatorics
public import Papers.arxiv_2408_12660.KappaRecurrence
public import Papers.arxiv_2408_12660.MainTheorem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Applications and Examples of the Closed-Form Recurrence Theorem

This module formalizes the Section 1 specializations and worked applications of the closed-form
recurrence theorem.

## Main declarations

* `Papers.«arxiv-2408.12660».main_theorem_simple_roots`: simple-root specialization of
  `main_theorem`.
* `Papers.«arxiv-2408.12660».jNacciRecurrence`, `Papers.«arxiv-2408.12660».jNacci`,
  `Papers.«arxiv-2408.12660».jNacciRecurrence_charPoly_separable`,
  `Papers.«arxiv-2408.12660».jNacci_closed_formula`: closed formula for the `j`-nacci numbers.
* `Papers.«arxiv-2408.12660».ahlgrenRecurrence`, `Papers.«arxiv-2408.12660».ahlgrenSeq`,
  `Papers.«arxiv-2408.12660».ahlgrenSeq_closed_formula`,
  `Papers.«arxiv-2408.12660».ahlgrenSeq_trig_formula`: Ramanujan/Ahlgren `F_6(q^2)` sequence.
* `Papers.«arxiv-2408.12660».pentagonalRecurrence`, `Papers.«arxiv-2408.12660».pentagonalSeq`,
  `Papers.«arxiv-2408.12660».pentagonalSeq_closed_formula`,
  `Papers.«arxiv-2408.12660».genPentagonalOrder`,
  `Papers.«arxiv-2408.12660».genPentagonalOrder_bijective`,
  `Papers.«arxiv-2408.12660».pentagonalSeq_eq_pentagonal`,
  `Papers.«arxiv-2408.12660».range_pentagonal_genPentagonalOrder`,
  `Papers.«arxiv-2408.12660».pentagonal_genPentagonalOrder_strictMono`: generalized pentagonal
  numbers via Mathlib's `pentagonal`.

## Source correspondence

* Section 1, lines 159–163: `main_theorem_simple_roots`.
* Section 1, lines 163–168 (eq. (4)): `jNacciRecurrence`, `jNacci`,
  `jNacciRecurrence_charPoly_separable`, `jNacci_closed_formula`.
* Section 1, lines 169–173 (eq. (5)): `ahlgrenRecurrence`, `ahlgrenSeq`,
  `ahlgrenSeq_closed_formula`, `ahlgrenSeq_trig_formula`.
* Section 1, lines 174–182 (eq. (7)): `pentagonalRecurrence`, `pentagonalSeq`,
  `pentagonalSeq_closed_formula`, `genPentagonalOrder_bijective`, `pentagonalSeq_eq_pentagonal`,
  `range_pentagonal_genPentagonalOrder`, `pentagonal_genPentagonalOrder_strictMono`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2408_12660

section SimpleRoots

/-- Simple-root specialization: when every characteristic root `r` of `E` has multiplicity `1` and
`E.charPoly.coeff 0 ≠ 0`, `c n` reduces to a single sum over characteristic roots using
`closedKappa_one`. -/
theorem main_theorem_simple_roots (E : LinearRecurrence ℂ) (h0 : E.charPoly.coeff 0 ≠ 0)
    (hsimple : ∀ r ∈ E.charPoly.roots, E.charPoly.rootMultiplicity r = 1)
    {c : ℕ → ℂ} (hc : E.IsSolution c) (n : ℕ) :
    c n = ∑ r ∈ E.charPoly.roots.toFinset,
      (normFactorN E r * ∑ k ∈ Finset.range E.order, c k * rootCoeffS E r k 0) * r ^ n := by
  rw [main_theorem E h0 hc n]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hm : E.charPoly.rootMultiplicity r = 1 := hsimple r (Multiset.mem_toFinset.mp hr)
  rw [hm, Finset.Icc_self, Finset.sum_singleton, closedKappa_one, hm]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]

end SimpleRoots

section JNacci

/-- The `j`-nacci linear recurrence of order `j` with all recurrence coefficients equal to `1`. -/
@[expose] def jNacciRecurrence (j : ℕ) : LinearRecurrence ℂ := ⟨j, fun _ ↦ 1⟩

/-- Defining formula for `jNacciRecurrence`. -/
theorem jNacciRecurrence_def (j : ℕ) : jNacciRecurrence j = ⟨j, fun _ ↦ 1⟩ := by rfl

/-- The order of `jNacciRecurrence j` is `j`. -/
@[simp] theorem jNacciRecurrence_order (j : ℕ) : (jNacciRecurrence j).order = j := by rfl

/-- Every recurrence coefficient of `jNacciRecurrence j` equals `1`. -/
@[simp] theorem jNacciRecurrence_coeffs (j : ℕ) (i : Fin (jNacciRecurrence j).order) :
    (jNacciRecurrence j).coeffs i = 1 := by rfl

/-- The `j`-nacci sequence `F(n, j)` defined as `nacciSeq (jNacciRecurrence j)`. -/
noncomputable def jNacci (j : ℕ) : ℕ → ℂ := nacciSeq (jNacciRecurrence j)

/-- Defining formula for `jNacci`. -/
theorem jNacci_def (j : ℕ) : jNacci j = nacciSeq (jNacciRecurrence j) := by rfl

/-- `jNacci j` is a solution of `jNacciRecurrence j`. -/
theorem jNacci_isSolution (j : ℕ) : (jNacciRecurrence j).IsSolution (jNacci j) := by
  rw [jNacci_def]; exact nacciSeq_isSolution (jNacciRecurrence j)

/-- For `1 ≤ ℓ ≤ j`, the 1-indexed coefficient `paperCoeff (jNacciRecurrence j) ℓ` is `1`. -/
theorem jNacciRecurrence_paperCoeff {j ℓ : ℕ} (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ j) :
    paperCoeff (jNacciRecurrence j) ℓ = 1 := by
  rw [paperCoeff_of_pos_le h₁ (by simpa using h₂), jNacciRecurrence_coeffs]

/-- For `2 ≤ j`, the constant term of `(jNacciRecurrence j).charPoly` is `-1`. -/
theorem jNacciRecurrence_charPoly_coeff_zero {j : ℕ} (hj : 2 ≤ j) :
    (jNacciRecurrence j).charPoly.coeff 0 = -1 := by
  have hpos : 0 < (jNacciRecurrence j).order := by rw [jNacciRecurrence_order]; omega
  rw [LinearRecurrence.charPoly_coeff_zero_of_order_pos hpos, jNacciRecurrence_coeffs]

/-- Characteristic polynomial of `jNacciRecurrence j`: `X ^ j - ∑ k ∈ range j, X ^ k`. -/
theorem jNacciRecurrence_charPoly_eq (j : ℕ) :
    (jNacciRecurrence j).charPoly =
      Polynomial.X ^ j - ∑ k ∈ Finset.range j, Polynomial.X ^ k := by
  rw [jNacciRecurrence_def, LinearRecurrence.charPoly, Polynomial.monomial_one_right_eq_X_pow]
  simp only [Fin.sum_univ_eq_sum_range, Polynomial.monomial_one_right_eq_X_pow]

/-- `(X - 1) * (jNacciRecurrence j).charPoly = X ^ (j + 1) - 2 * X ^ j + 1`. -/
theorem mul_jNacciRecurrence_charPoly (j : ℕ) :
    (Polynomial.X - 1) * (jNacciRecurrence j).charPoly =
      Polynomial.X ^ (j + 1) - 2 * Polynomial.X ^ j + 1 := by
  rw [jNacciRecurrence_charPoly_eq, mul_sub]
  have hgeom : (Polynomial.X - 1 : ℂ[X]) * ∑ k ∈ Finset.range j, Polynomial.X ^ k =
      Polynomial.X ^ j - 1 := by rw [mul_comm]; exact geom_sum_mul Polynomial.X j
  rw [hgeom]; ring

private lemma jNacci_nat_ineq_aux (j : ℕ) (hj : 2 ≤ j) : 3 ^ j * (j + 1) < 4 ^ j * 2 := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 3 ^ (k + 1) * (k + 1 + 1) ≤ 4 * (3 ^ k * (k + 1)) := by
      rw [pow_succ', show 3 * 3 ^ k * (k + 1 + 1) = 3 ^ k * (3 * (k + 1 + 1)) by ring,
        show 4 * (3 ^ k * (k + 1)) = 3 ^ k * (4 * (k + 1)) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have h2 : 4 * (3 ^ k * (k + 1)) < 4 ^ (k + 1) * 2 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_lt_mul_of_pos_left ih (by decide)
    omega

private lemma jNacci_nat_mul_ne {j : ℕ} (hj : 2 ≤ j) : (2 * j) ^ j * 2 ≠ (j + 1) ^ (j + 1) := by
  intro heq; have hpow : (4 * (j + 1)) ^ j ≤ (3 * (2 * j)) ^ j := Nat.pow_le_pow_left (by omega) j
  rw [mul_pow, mul_pow] at hpow
  have h1 : 4 ^ j * 2 * (j + 1) ^ j ≤ 3 ^ j * ((2 * j) ^ j * 2) := by nlinarith
  have h2 : 3 ^ j * (j + 1) * (j + 1) ^ j < 4 ^ j * 2 * (j + 1) ^ j :=
    Nat.mul_lt_mul_of_pos_right (jNacci_nat_ineq_aux j hj) (by positivity)
  rw [heq, pow_succ', ← mul_assoc] at h1; omega

/-- For `2 ≤ j`, every root of `(jNacciRecurrence j).charPoly` is simple (multiplicity `1`). -/
theorem jNacciRecurrence_charPoly_separable {j : ℕ} (hj : 2 ≤ j) :
    ∀ r ∈ (jNacciRecurrence j).charPoly.roots,
      (jNacciRecurrence j).charPoly.rootMultiplicity r = 1 := by
  intro r hr; set p := (jNacciRecurrence j).charPoly
  have hp_ne : p ≠ 0 := (jNacciRecurrence j).charPoly_monic.ne_zero
  have hm_pos : 0 < p.rootMultiplicity r :=
    (Polynomial.rootMultiplicity_pos hp_ne).mpr ((Polynomial.mem_roots hp_ne).mp hr)
  by_contra hne1; set q : ℂ[X] := Polynomial.X ^ (j + 1) - 2 * Polynomial.X ^ j + 1
  obtain ⟨s, hs⟩ : (Polynomial.X - Polynomial.C r) ^ 2 ∣ q :=
    (pow_dvd_pow _ (by omega : 2 ≤ p.rootMultiplicity r)).trans
      ((Polynomial.pow_rootMultiplicity_dvd p r).trans
        ⟨Polynomial.X - 1, by rw [mul_comm, mul_jNacciRecurrence_charPoly]⟩)
  have hq_eval : q.eval r = 0 := by simp [hs]
  have hq_deriv_eval : q.derivative.eval r = 0 := by
    have hd : q.derivative = 2 * (Polynomial.X - Polynomial.C r) * s +
        (Polynomial.X - Polynomial.C r) ^ 2 * s.derivative := by
      rw [hs, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp only [Nat.cast_ofNat, map_ofNat]; ring
    rw [hd]; simp
  have hr_ne0 : r ≠ 0 := by
    rintro rfl; simp [q, zero_pow (by omega : j + 1 ≠ 0), zero_pow (by omega : j ≠ 0)] at hq_eval
  have hq_deriv : q.derivative =
      (Polynomial.C ((j : ℂ) + 1) * Polynomial.X - Polynomial.C (2 * (j : ℂ))) *
        Polynomial.X ^ (j - 1) := by
    have hXj : (Polynomial.X : ℂ[X]) ^ j = Polynomial.X * Polynomial.X ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm, pow_succ']
    dsimp only [q]; rw [show (2 : ℂ[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
      Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one, add_zero,
      Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Nat.add_sub_cancel, hXj]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_mul, map_ofNat]; ring
  simp only [hq_deriv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow] at hq_deriv_eval
  have hlin : ((j : ℂ) + 1) * r = 2 * (j : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hq_deriv_eval).resolve_right (pow_ne_zero _ hr_ne0))
  have hq_eq : (2 - r) * r ^ j = 1 := by
    have hev : r ^ (j + 1) - 2 * r ^ j + 1 = 0 := by simpa [q] using hq_eval
    rw [pow_succ'] at hev; linear_combination -hev
  have hmul_pow : (((j : ℂ) + 1) * 2 - ((j : ℂ) + 1) * r) * (((j : ℂ) + 1) * r) ^ j =
      ((j : ℂ) + 1) ^ (j + 1) := by
    calc (((j : ℂ) + 1) * 2 - ((j : ℂ) + 1) * r) * (((j : ℂ) + 1) * r) ^ j
        = ((j : ℂ) + 1) ^ (j + 1) * ((2 - r) * r ^ j) := by rw [mul_pow, pow_succ']; ring
      _ = ((j : ℂ) + 1) ^ (j + 1) := by rw [hq_eq, mul_one]
  rw [hlin] at hmul_pow; exact jNacci_nat_mul_ne hj <| Nat.cast_injective
    (by push_cast; linear_combination hmul_pow :
      (((2 * j) ^ j * 2 : ℕ) : ℂ) = (((j + 1) ^ (j + 1) : ℕ) : ℂ))

/-- Every root of `(jNacciRecurrence j).charPoly` (`2 ≤ j`) is nonzero. -/
theorem jNacciRecurrence_root_ne_zero {j : ℕ} (hj : 2 ≤ j)
    {r : ℂ} (hr : r ∈ (jNacciRecurrence j).charPoly.roots) : r ≠ 0 := by
  rintro rfl; have hroot := (mem_roots (jNacciRecurrence j).charPoly_monic.ne_zero).mp hr
  rw [IsRoot.def, ← coeff_zero_eq_eval_zero, jNacciRecurrence_charPoly_coeff_zero hj] at hroot
  norm_num at hroot

/-- Every root of `(jNacciRecurrence j).charPoly` (`2 ≤ j`) differs from `1`. -/
theorem jNacciRecurrence_root_ne_one {j : ℕ} (hj : 2 ≤ j)
    {r : ℂ} (hr : r ∈ (jNacciRecurrence j).charPoly.roots) : r ≠ 1 := by
  rintro rfl; have hroot := (mem_roots (jNacciRecurrence j).charPoly_monic.ne_zero).mp hr
  rw [IsRoot.def, jNacciRecurrence_charPoly_eq] at hroot
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_finsetSum, sum_const, card_range,
    nsmul_eq_mul, mul_one] at hroot
  exact absurd (by exact_mod_cast (show (j : ℂ) = 1 by linear_combination -hroot) : j = 1)
    (by omega)

/-- Every root `r` of `(jNacciRecurrence j).charPoly` satisfies `r ^ j = ∑ k ∈ range j, r ^ k`. -/
theorem jNacciRecurrence_root_pow_eq_sum (j : ℕ) {r : ℂ}
    (hr : r ∈ (jNacciRecurrence j).charPoly.roots) : r ^ j = ∑ k ∈ Finset.range j, r ^ k := by
  have hroot := (Polynomial.mem_roots (jNacciRecurrence j).charPoly_monic.ne_zero).mp hr
  rw [Polynomial.IsRoot.def, jNacciRecurrence_charPoly_eq] at hroot
  simpa [Polynomial.IsRoot.def, sub_eq_zero] using hroot

/-- Every root `r` of `(jNacciRecurrence j).charPoly` (`2 ≤ j`) gives `r - 1 = 1 - r⁻¹ ^ j`. -/
theorem jNacciRecurrence_root_sub_one_eq {j : ℕ} (hj : 2 ≤ j) {r : ℂ}
    (hr : r ∈ (jNacciRecurrence j).charPoly.roots) : r - 1 = 1 - r⁻¹ ^ j := by
  have hr0 : r ≠ 0 := jNacciRecurrence_root_ne_zero hj hr
  have hmul : (r - 1) * r ^ j = r ^ j - 1 := by
    conv_lhs => rw [jNacciRecurrence_root_pow_eq_sum j hr, mul_comm]; exact geom_sum_mul r j
  calc r - 1 = ((r - 1) * r ^ j) * r⁻¹ ^ j := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, mul_one]
    _ = (r ^ j - 1) * r⁻¹ ^ j := by rw [hmul]
    _ = 1 - r⁻¹ ^ j := by rw [sub_mul, one_mul, ← mul_pow, mul_inv_cancel₀ hr0, one_pow]

private lemma sum_inv_pow_Icc_eq_one {j : ℕ} (hj : 2 ≤ j) {r : ℂ}
    (hr : r ∈ (jNacciRecurrence j).charPoly.roots) :
    ∑ ℓ ∈ Finset.Icc 1 j, (r⁻¹) ^ ℓ = 1 := by
  have hr0 : r ≠ 0 := jNacciRecurrence_root_ne_zero hj hr
  have hbij : ∑ ℓ ∈ Finset.Icc 1 j, r ^ (j - ℓ) = ∑ k ∈ Finset.range j, r ^ k :=
    Finset.sum_bij (fun ℓ _ ↦ j - ℓ)
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
      (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq ↦ by
        have h₁ := Finset.mem_Icc.mp hℓ₁; have h₂ := Finset.mem_Icc.mp hℓ₂; omega)
      (fun k hk ↦ ⟨j - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
        by omega⟩, by have := Finset.mem_range.mp hk; omega⟩) (fun _ _ ↦ rfl)
  have hmul : r ^ j * ∑ ℓ ∈ Finset.Icc 1 j, (r⁻¹) ^ ℓ = r ^ j := by
    rw [Finset.mul_sum]
    calc ∑ ℓ ∈ Finset.Icc 1 j, r ^ j * (r⁻¹) ^ ℓ
        = ∑ ℓ ∈ Finset.Icc 1 j, r ^ (j - ℓ) := Finset.sum_congr rfl fun ℓ hℓ ↦ by
          have hℓ' := Finset.mem_Icc.mp hℓ
          conv_lhs => rw [show j = (j - ℓ) + ℓ from (Nat.sub_add_cancel hℓ'.2).symm, pow_add]
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, mul_one]
      _ = ∑ k ∈ Finset.range j, r ^ k := hbij
      _ = r ^ j := (jNacciRecurrence_root_pow_eq_sum j hr).symm
  exact mul_left_cancel₀ (pow_ne_zero j hr0) (by rw [hmul, mul_one])

private lemma one_sub_mul_sum_Icc_mul_pow (x : ℂ) (j : ℕ) :
    (1 - x) * ∑ ℓ ∈ Finset.Icc 1 j, (ℓ : ℂ) * x ^ ℓ =
      (∑ ℓ ∈ Finset.Icc 1 j, x ^ ℓ) - (j : ℂ) * x ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsub : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add, ih]
    push_cast; rw [pow_succ x (j + 1)]; ring

private lemma jNacci_sum_Icc_data {j : ℕ} (hj : 2 ≤ j) {r : ℂ}
    (hr : r ∈ (jNacciRecurrence j).charPoly.roots) :
    let S : ℂ := ∑ ℓ ∈ Finset.Icc 1 j, (ℓ : ℂ) * (r⁻¹) ^ ℓ
    S ≠ 0 ∧ (1 - r⁻¹) * S = 1 - (j : ℂ) * (r⁻¹) ^ (j + 1) ∧
      normFactorN (jNacciRecurrence j) r = S⁻¹ := by
  intro S; have hr0 : r ≠ 0 := jNacciRecurrence_root_ne_zero hj hr
  have hroot : (jNacciRecurrence j).charPoly.IsRoot r :=
    (Polynomial.mem_roots (jNacciRecurrence j).charPoly_monic.ne_zero).mp hr
  have hS_eq : ∑ ℓ ∈ Finset.Icc 1 (jNacciRecurrence j).order,
      (Nat.choose ℓ 1 : ℂ) * paperCoeff (jNacciRecurrence j) ℓ * (r⁻¹) ^ ℓ = S :=
    Finset.sum_congr rfl fun ℓ hℓ ↦ by
      have hℓ' := Finset.mem_Icc.mp hℓ
      rw [Nat.choose_one_right, jNacciRecurrence_paperCoeff hℓ'.1 hℓ'.2, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · have h0 := sum_choose_paperCoeff_ne_zero (jNacciRecurrence j) hr0 hroot
    rwa [jNacciRecurrence_charPoly_separable hj r hr, hS_eq] at h0
  · rw [one_sub_mul_sum_Icc_mul_pow r⁻¹ j, sum_inv_pow_Icc_eq_one hj hr]
  · rw [normFactorN_def, jNacciRecurrence_charPoly_separable hj r hr, hS_eq]
    simp only [Nat.sub_self, pow_zero, one_mul]

/-- The denominator `r ^ (j + 1) - j` is nonzero for every characteristic root `r` of
`jNacciRecurrence j` (`2 ≤ j`). -/
theorem jNacciRecurrence_root_denom_ne_zero {j : ℕ} (hj : 2 ≤ j)
    {r : ℂ} (hr : r ∈ (jNacciRecurrence j).charPoly.roots) :
    r ^ (j + 1) - (j : ℂ) ≠ 0 := by
  have hr0 : r ≠ 0 := jNacciRecurrence_root_ne_zero hj hr
  obtain ⟨hS_ne, hid, _⟩ := jNacci_sum_Icc_data hj hr
  have h1r : 1 - r⁻¹ ≠ 0 :=
    fun h ↦ jNacciRecurrence_root_ne_one hj hr (inv_eq_one.mp (sub_eq_zero.mp h).symm)
  rw [← show r ^ (j + 1) * ((1 - r⁻¹) * ∑ ℓ ∈ Finset.Icc 1 j, (ℓ : ℂ) * (r⁻¹) ^ ℓ) =
      r ^ (j + 1) - (j : ℂ) by
    rw [hid, mul_sub, mul_one, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hr0, one_pow, mul_one]]
  exact mul_ne_zero (pow_ne_zero _ hr0) (mul_ne_zero h1r hS_ne)

/-- Closed formula for the `j`-nacci numbers (`2 ≤ j`):
`jNacci j n = ∑ r ∈ roots.toFinset, r^(n+1) * (1 - r⁻¹^j) / (r^(j+1) - j)`. -/
theorem jNacci_closed_formula {j : ℕ} (hj : 2 ≤ j) (n : ℕ) :
    jNacci j n = ∑ r ∈ (jNacciRecurrence j).charPoly.roots.toFinset,
      r ^ (n + 1) * (1 - r⁻¹ ^ j) / (r ^ (j + 1) - j) := by
  rw [main_theorem_simple_roots (jNacciRecurrence j)
    (by rw [jNacciRecurrence_charPoly_coeff_zero hj]; norm_num)
    (jNacciRecurrence_charPoly_separable hj) (jNacci_isSolution j) n]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_roots : r ∈ (jNacciRecurrence j).charPoly.roots := Multiset.mem_toFinset.mp hr
  have hr0 : r ≠ 0 := jNacciRecurrence_root_ne_zero hj hr_roots
  obtain ⟨hS_ne, hid, hN⟩ := jNacci_sum_Icc_data hj hr_roots
  set S : ℂ := ∑ ℓ ∈ Finset.Icc 1 j, (ℓ : ℂ) * (r⁻¹) ^ ℓ
  have hk_sum : ∑ k ∈ Finset.range (jNacciRecurrence j).order,
      jNacci j k * rootCoeffS (jNacciRecurrence j) r k 0 = (r⁻¹) ^ (j - 1) := by
    rw [jNacciRecurrence_order, Finset.sum_eq_single (j - 1)]
    · have hpred : nacciSeq (jNacciRecurrence j) (j - 1) = 1 :=
        nacciSeq_pred_order (by rw [jNacciRecurrence_order]; omega)
      rw [jNacci_def, hpred, one_mul,
        rootCoeffS_eq_sum_Icc r (by rw [jNacciRecurrence_order]; omega) 0,
        jNacciRecurrence_order, show j - (j - 1) = 1 by omega]
      rw [show (∑ ℓ ∈ Finset.Icc 1 j,
          (Nat.choose (j - 1 + ℓ) 0 : ℂ) * paperCoeff (jNacciRecurrence j) ℓ *
            (r⁻¹) ^ (j - 1 + ℓ)) =
          (r⁻¹) ^ (j - 1) * ∑ ℓ ∈ Finset.Icc 1 j, (r⁻¹) ^ ℓ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hℓ' := Finset.mem_Icc.mp hℓ
        rw [Nat.choose_zero_right, Nat.cast_one, one_mul,
          jNacciRecurrence_paperCoeff hℓ'.1 hℓ'.2, one_mul, pow_add],
        sum_inv_pow_Icc_eq_one hj hr_roots, mul_one]
    · intro k hk hne; have hk' := Finset.mem_range.mp hk
      rw [jNacci_def, nacciSeq_lt (by rw [jNacciRecurrence_order]; omega), zero_mul]
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
  have hpow2 : (r⁻¹) ^ (j - 1) * r ^ (j + 1) = r ^ 2 := by
    conv_lhs => rw [show j + 1 = 2 + (j - 1) by omega, pow_add]
    rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ hr0, one_pow, mul_one]
  have hrel : (r⁻¹) ^ (j - 1) * (r ^ (j + 1) - (j : ℂ)) = S * (r * (1 - (r⁻¹) ^ j)) := by
    calc (r⁻¹) ^ (j - 1) * (r ^ (j + 1) - (j : ℂ))
        = ((r⁻¹) ^ (j - 1) * r ^ (j + 1)) * (1 - (j : ℂ) * (r⁻¹) ^ (j + 1)) := by
          conv_rhs => rw [mul_assoc, mul_sub, mul_one, mul_left_comm, ← mul_pow,
            mul_inv_cancel₀ hr0, one_pow, mul_one]
      _ = r ^ 2 * ((1 - r⁻¹) * S) := by rw [hpow2, hid]
      _ = S * (r * (1 - (r⁻¹) ^ j)) := by
          rw [show 1 - (r⁻¹) ^ j = r * (1 - r⁻¹) by
            rw [← jNacciRecurrence_root_sub_one_eq hj hr_roots, mul_sub, mul_one,
              mul_inv_cancel₀ hr0]]; ring
  rw [hk_sum, hN, eq_div_iff (jNacciRecurrence_root_denom_ne_zero hj hr_roots),
    show (S⁻¹ * (r⁻¹) ^ (j - 1)) * r ^ n * (r ^ (j + 1) - (j : ℂ)) =
      S⁻¹ * (((r⁻¹) ^ (j - 1) * (r ^ (j + 1) - (j : ℂ))) * r ^ n) by ring,
    hrel, show S⁻¹ * (S * (r * (1 - (r⁻¹) ^ j)) * r ^ n) =
      (S⁻¹ * S) * (r ^ (n + 1) * (1 - (r⁻¹) ^ j)) by rw [pow_succ]; ring,
    inv_mul_cancel₀ hS_ne, one_mul]

end JNacci

section RootAndSumHelpers

private lemma roots_toFinset_X_sub_C_pow {K : Type*} [Field K] [DecidableEq K]
    (r : K) {m : ℕ} (hm : m ≠ 0) :
    ((Polynomial.X - Polynomial.C r) ^ m).roots.toFinset = {r} := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.toFinset_replicate, ite_eq_right hm]

private lemma rootMultiplicity_X_sub_C_pow_eq {K : Type*} [Field K] [DecidableEq K]
    (r a : K) (m : ℕ) :
    ((Polynomial.X - Polynomial.C r) ^ m).rootMultiplicity a = if a = r then m else 0 := by
  by_cases h : a = r
  · subst h; rw [ite_eq_left rfl, Polynomial.rootMultiplicity_X_sub_C_pow]
  · rw [ite_eq_right h]; exact Polynomial.rootMultiplicity_eq_zero
      (by simp [Polynomial.IsRoot, pow_ne_zero m (sub_ne_zero.mpr h)])

private lemma roots_toFinset_mul_X_sub_C_pow {K : Type*} [Field K] [DecidableEq K]
    {p : K[X]} (hp : p ≠ 0) (r : K) {m : ℕ} (hm : m ≠ 0) :
    (p * (Polynomial.X - Polynomial.C r) ^ m).roots.toFinset = insert r p.roots.toFinset := by
  rw [Polynomial.roots_mul (mul_ne_zero hp (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r))),
    Multiset.toFinset_add, roots_toFinset_X_sub_C_pow r hm, Finset.union_singleton]

private lemma rootMultiplicity_mul_X_sub_C_pow_eq {K : Type*} [Field K] [DecidableEq K]
    {p : K[X]} (hp : p ≠ 0) (r a : K) (m : ℕ) :
    (p * (Polynomial.X - Polynomial.C r) ^ m).rootMultiplicity a =
      p.rootMultiplicity a + if a = r then m else 0 := by
  rw [Polynomial.rootMultiplicity_mul
    (mul_ne_zero hp (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r))),
    rootMultiplicity_X_sub_C_pow_eq]

private lemma sum_Icc_succ_left {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a < b)
    (f : ℕ → M) : ∑ x ∈ Finset.Icc a b, f x = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  rw [show Finset.Icc a b = insert a (Finset.Icc (a + 1) b) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

private lemma sum_Ico_succ_left {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a < b)
    (f : ℕ → M) : ∑ x ∈ Finset.Ico a b, f x = f a + ∑ x ∈ Finset.Ico (a + 1) b, f x := by
  rw [show Finset.Ico a b = insert a (Finset.Ico (a + 1) b) by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

end RootAndSumHelpers

section AhlgrenExample

/-- The order-`4` linear recurrence for exponents of Ramanujan/Ahlgren's `F_6(q^2)` mod 12
(`c_n = 2c_{n-1} - 2c_{n-2} + 2c_{n-3} - c_{n-4}`). -/
@[expose] def ahlgrenRecurrence : LinearRecurrence ℂ := ⟨4, (![-1, 2, -2, 2] : Fin 4 → ℂ)⟩

/-- Defining formula for `ahlgrenRecurrence`. -/
theorem ahlgrenRecurrence_def : ahlgrenRecurrence = ⟨4, (![-1, 2, -2, 2] : Fin 4 → ℂ)⟩ := by rfl

/-- The order of `ahlgrenRecurrence` is `4`. -/
@[simp] theorem ahlgrenRecurrence_order : ahlgrenRecurrence.order = 4 := by rfl

/-- Recurrence coefficients of `ahlgrenRecurrence`. -/
@[simp] theorem ahlgrenRecurrence_coeffs (i : Fin ahlgrenRecurrence.order) :
    ahlgrenRecurrence.coeffs i = (![-1, 2, -2, 2] : Fin 4 → ℂ) i := by rfl

/-- The Ahlgren `F_6(q^2)` exponent sequence with initial conditions `(0, 5, 8, 9)`. -/
noncomputable def ahlgrenSeq : ℕ → ℂ := ahlgrenRecurrence.mkSol (![0, 5, 8, 9] : Fin 4 → ℂ)

/-- Defining formula for `ahlgrenSeq`. -/
theorem ahlgrenSeq_def : ahlgrenSeq = ahlgrenRecurrence.mkSol ![0, 5, 8, 9] := by rfl

/-- `ahlgrenSeq` is a solution of `ahlgrenRecurrence`. -/
theorem ahlgrenSeq_isSolution : ahlgrenRecurrence.IsSolution ahlgrenSeq := by
  rw [ahlgrenSeq_def]; exact ahlgrenRecurrence.is_sol_mkSol (![0, 5, 8, 9] : Fin 4 → ℂ)

private lemma ahlgren_init_and_paperCoeff :
    (ahlgrenSeq 0 = 0 ∧ ahlgrenSeq 1 = 5 ∧ ahlgrenSeq 2 = 8 ∧ ahlgrenSeq 3 = 9) ∧
    (paperCoeff ahlgrenRecurrence 1 = 2 ∧ paperCoeff ahlgrenRecurrence 2 = -2 ∧
      paperCoeff ahlgrenRecurrence 3 = 2 ∧ paperCoeff ahlgrenRecurrence 4 = -1) := by
  have hi (i : Fin 4) : ahlgrenSeq i = (![0, 5, 8, 9] : Fin 4 → ℂ) i := by
    rw [ahlgrenSeq_def]; exact ahlgrenRecurrence.mkSol_eq_init _ i
  refine ⟨⟨by simpa using hi 0, by simpa using hi 1, by simpa using hi 2, by simpa using hi 3⟩,
    ⟨?_, ?_, ?_, ?_⟩⟩
  all_goals
    rw [paperCoeff_of_pos_le (by omega) (by rw [ahlgrenRecurrence_order]; first | done | omega),
      ahlgrenRecurrence_coeffs]
    rfl

/-- Factorization of `ahlgrenRecurrence.charPoly`: `(X - 1)^2 * (X - C I) * (X + C I)`. -/
theorem ahlgrenRecurrence_charPoly_eq :
    ahlgrenRecurrence.charPoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C Complex.I) *
        (Polynomial.X + Polynomial.C Complex.I) := by
  obtain ⟨_, p1, p2, p3, p4⟩ := ahlgren_init_and_paperCoeff
  rw [charPoly_eq_X_pow_sub_sum_paperCoeff, ahlgrenRecurrence_order]
  repeat rw [sum_Icc_succ_left (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton, p1, p2, p3, p4]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, map_one, map_ofNat]
  rw [show (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C Complex.I) *
      (Polynomial.X + Polynomial.C Complex.I) =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X ^ 2 - (Polynomial.C Complex.I) ^ 2) by ring,
    ← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
  ring

/-- Constant coefficient of `ahlgrenRecurrence.charPoly` is `1`. -/
theorem ahlgrenRecurrence_charPoly_coeff_zero : ahlgrenRecurrence.charPoly.coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ahlgrenRecurrence_charPoly_eq]; simp

private lemma ahlgren_roots_and_mults :
    ahlgrenRecurrence.charPoly.roots.toFinset = {1, Complex.I, -Complex.I} ∧
    ahlgrenRecurrence.charPoly.rootMultiplicity 1 = 2 ∧
    ahlgrenRecurrence.charPoly.rootMultiplicity Complex.I = 1 ∧
    ahlgrenRecurrence.charPoly.rootMultiplicity (-Complex.I) = 1 := by
  have hfac : ahlgrenRecurrence.charPoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 * (Polynomial.X - Polynomial.C Complex.I) ^ 1 *
        (Polynomial.X - Polynomial.C (-Complex.I)) ^ 1 := by
    rw [ahlgrenRecurrence_charPoly_eq]; simp only [map_one, map_neg, pow_one, sub_neg_eq_add]
  have h1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have h12 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 *
      (Polynomial.X - Polynomial.C Complex.I) ^ 1 ≠ 0 :=
    mul_ne_zero h1 (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  have hneq : (1 : ℂ) ≠ Complex.I ∧ (1 : ℂ) ≠ -Complex.I ∧ Complex.I ≠ -Complex.I := by
    norm_num [Complex.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfac, roots_toFinset_mul_X_sub_C_pow h12 _ (by decide),
      roots_toFinset_mul_X_sub_C_pow h1 _ (by decide), roots_toFinset_X_sub_C_pow _ (by decide)]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  all_goals
    rw [hfac, rootMultiplicity_mul_X_sub_C_pow_eq h12,
      rootMultiplicity_mul_X_sub_C_pow_eq h1, rootMultiplicity_X_sub_C_pow_eq]
    simp [hneq.1, hneq.2.1, hneq.2.2, hneq.1.symm, hneq.2.1.symm, hneq.2.2.symm]

/-- The characteristic root set of `ahlgrenRecurrence` is `{1, Complex.I, -Complex.I}`. -/
theorem ahlgrenRecurrence_roots_toFinset :
    ahlgrenRecurrence.charPoly.roots.toFinset = {1, Complex.I, -Complex.I} :=
  ahlgren_roots_and_mults.1

/-- Explicit `closedKappa` values for `ahlgrenSeq`. -/
theorem ahlgrenSeq_closedKappa_vals :
    closedKappa ahlgrenRecurrence ahlgrenSeq 1 1 = 3 ∧
    closedKappa ahlgrenRecurrence ahlgrenSeq 1 2 = 1 ∧
    closedKappa ahlgrenRecurrence ahlgrenSeq Complex.I 1 = (-1 - Complex.I) / 2 ∧
    closedKappa ahlgrenRecurrence ahlgrenSeq (-Complex.I) 1 = (-1 + Complex.I) / 2 := by
  obtain ⟨⟨c0, c1, c2, c3⟩, p1, p2, p3, p4⟩ := ahlgren_init_and_paperCoeff
  obtain ⟨_, m1, mI, mnI⟩ := ahlgren_roots_and_mults
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hS (r : ℂ) (h : ℕ) :
      let t (m : ℕ) (a : ℂ) : ℂ := (Nat.choose m h : ℂ) * a * (r⁻¹) ^ m
      rootCoeffS ahlgrenRecurrence r 0 h = t 4 (-1) ∧
      rootCoeffS ahlgrenRecurrence r 1 h = t 4 2 + t 5 (-1) ∧
      rootCoeffS ahlgrenRecurrence r 2 h = t 4 (-2) + t 5 2 + t 6 (-1) ∧
      rootCoeffS ahlgrenRecurrence r 3 h = t 4 2 + t 5 (-2) + t 6 2 + t 7 (-1) := by
    intro t; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [t]; rw [rootCoeffS_eq_sum_Icc r (by decide) h, ahlgrenRecurrence_order]
        repeat rw [sum_Icc_succ_left (by omega)]
        simp only [Finset.Icc_self, Finset.sum_singleton, p1, p2, p3, p4]
        first | done | (norm_num; ring)
  have hsumk (f : ℕ → ℂ) : ∑ k ∈ Finset.range ahlgrenRecurrence.order, f k =
      f 0 + f 1 + f 2 + f 3 := by
    rw [ahlgrenRecurrence_order, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hN1 : normFactorN ahlgrenRecurrence 1 = 1 / 2 := by
    rw [normFactorN_def, m1, ahlgrenRecurrence_order, sum_Icc_succ_left (by omega),
      sum_Icc_succ_left (by omega), Finset.Icc_self, Finset.sum_singleton, p2, p3, p4, hc42]
    norm_num
  have hk11 : closedKappa ahlgrenRecurrence ahlgrenSeq 1 1 = 3 := by
    obtain ⟨s0, s1, s2, s3⟩ := hS 1 0
    rw [closedKappa_one, m1, hN1, hsumk, c0, c1, c2, c3, s0, s1, s2, s3]; norm_num
  refine ⟨hk11, ?_, ?_, ?_⟩
  · obtain ⟨s0, s1, s2, s3⟩ := hS 1 1; rw [closedKappa_succ, m1, hN1, hsumk]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, hk11]
    rw [c0, c1, c2, c3, s0, s1, s2, s3]; norm_num
  · obtain ⟨s0, s1, s2, s3⟩ := hS Complex.I 0
    rw [closedKappa_one, mI, hsumk, normFactorN_def, mI, ahlgrenRecurrence_order,
      sum_Icc_succ_left (by omega), sum_Icc_succ_left (by omega), sum_Icc_succ_left (by omega),
      Finset.Icc_self, Finset.sum_singleton, p1, p2, p3, p4, c0, c1, c2, c3, s0, s1, s2, s3]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Complex.inv_I, pow_succ, pow_zero,
      one_mul, neg_mul, mul_neg, neg_neg, Complex.I_mul_I]
    norm_num [Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  · obtain ⟨s0, s1, s2, s3⟩ := hS (-Complex.I) 0
    rw [closedKappa_one, mnI, hsumk, normFactorN_def, mnI, ahlgrenRecurrence_order,
      sum_Icc_succ_left (by omega), sum_Icc_succ_left (by omega), sum_Icc_succ_left (by omega),
      Finset.Icc_self, Finset.sum_singleton, p1, p2, p3, p4, c0, c1, c2, c3, s0, s1, s2, s3]
    simp only [Nat.choose_one_right, Nat.choose_zero_right, inv_neg, Complex.inv_I, neg_neg,
      pow_succ, pow_zero, one_mul, Complex.I_mul_I]
    norm_num [Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

/-- Closed-form formula for `ahlgrenSeq` in terms of `I ^ n` and `(-I) ^ n`. -/
theorem ahlgrenSeq_closed_formula (n : ℕ) :
    ahlgrenSeq n = 3 * (n : ℂ) + 1 + ((-1 - Complex.I) / 2) * Complex.I ^ n +
      ((-1 + Complex.I) / 2) * (-Complex.I) ^ n := by
  rw [main_theorem ahlgrenRecurrence
    (by rw [ahlgrenRecurrence_charPoly_coeff_zero]; norm_num) ahlgrenSeq_isSolution n,
    ahlgrenRecurrence_roots_toFinset, Finset.sum_insert (by norm_num [Complex.ext_iff]),
    Finset.sum_insert (by norm_num [Complex.ext_iff]), Finset.sum_singleton]
  obtain ⟨_, m1, mI, mnI⟩ := ahlgren_roots_and_mults
  obtain ⟨k11, k12, kI, knI⟩ := ahlgrenSeq_closedKappa_vals
  rw [m1, mI, mnI, sum_Icc_succ_left (by omega)]
  simp only [Finset.Icc_self, Finset.sum_singleton, k11, k12, kI, knI, one_pow, mul_one,
    Nat.sub_self, pow_zero]; ring

private lemma complex_I_pow_eq_cos_add_I_sin (n : ℕ) :
    Complex.I ^ n =
      (Real.cos (Real.pi * n / 2) : ℂ) + Complex.I * (Real.sin (Real.pi * n / 2) : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, show Real.pi * ((k + 1 : ℕ) : ℝ) / 2 =
      Real.pi * (k : ℝ) / 2 + Real.pi / 2 by push_cast; ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.ofReal_neg]
    ring_nf; rw [Complex.I_sq]; ring

/-- Trigonometric closed formula for `ahlgrenSeq`. -/
theorem ahlgrenSeq_trig_formula (n : ℕ) :
    ahlgrenSeq n =
      3 * (n : ℂ) + 1 + (Real.sin (Real.pi * n / 2) : ℂ) - (Real.cos (Real.pi * n / 2) : ℂ) := by
  rw [ahlgrenSeq_closed_formula, show (-Complex.I) ^ n =
      (Real.cos (Real.pi * n / 2) : ℂ) - Complex.I * (Real.sin (Real.pi * n / 2) : ℂ) by
      simpa only [map_pow, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
        ← sub_eq_add_neg] using congrArg (starRingEnd ℂ) (complex_I_pow_eq_cos_add_I_sin n),
    complex_I_pow_eq_cos_add_I_sin]
  ring_nf; rw [Complex.I_sq]; ring

end AhlgrenExample

section PentagonalExample

/-- The order-`5` linear recurrence for the generalized pentagonal numbers in increasing order
(`c_n = c_{n-1} + 2c_{n-2} - 2c_{n-3} - c_{n-4} + c_{n-5}`). -/
@[expose] def pentagonalRecurrence : LinearRecurrence ℂ := ⟨5, (![1, -1, -2, 2, 1] : Fin 5 → ℂ)⟩

/-- Defining formula for `pentagonalRecurrence`. -/
theorem pentagonalRecurrence_def :
    pentagonalRecurrence = ⟨5, (![1, -1, -2, 2, 1] : Fin 5 → ℂ)⟩ := by rfl

/-- The order of `pentagonalRecurrence` is `5`. -/
@[simp] theorem pentagonalRecurrence_order : pentagonalRecurrence.order = 5 := by rfl

/-- Recurrence coefficients of `pentagonalRecurrence`. -/
@[simp] theorem pentagonalRecurrence_coeffs (i : Fin pentagonalRecurrence.order) :
    pentagonalRecurrence.coeffs i = (![1, -1, -2, 2, 1] : Fin 5 → ℂ) i := by rfl

/-- The generalized pentagonal number sequence with initial conditions `(0, 1, 2, 5, 7)`. -/
noncomputable def pentagonalSeq : ℕ → ℂ := pentagonalRecurrence.mkSol ![0, 1, 2, 5, 7]

/-- Defining formula for `pentagonalSeq`. -/
theorem pentagonalSeq_def : pentagonalSeq = pentagonalRecurrence.mkSol ![0, 1, 2, 5, 7] := by rfl

/-- `pentagonalSeq` is a solution of `pentagonalRecurrence`. -/
theorem pentagonalSeq_isSolution : pentagonalRecurrence.IsSolution pentagonalSeq := by
  rw [pentagonalSeq_def]; exact pentagonalRecurrence.is_sol_mkSol (![0, 1, 2, 5, 7] : Fin 5 → ℂ)

private lemma pentagonal_init_and_paperCoeff :
    (pentagonalSeq 0 = 0 ∧ pentagonalSeq 1 = 1 ∧ pentagonalSeq 2 = 2 ∧
      pentagonalSeq 3 = 5 ∧ pentagonalSeq 4 = 7) ∧
    (paperCoeff pentagonalRecurrence 1 = 1 ∧ paperCoeff pentagonalRecurrence 2 = 2 ∧
      paperCoeff pentagonalRecurrence 3 = -2 ∧ paperCoeff pentagonalRecurrence 4 = -1 ∧
      paperCoeff pentagonalRecurrence 5 = 1) := by
  have hi (i : Fin 5) : pentagonalSeq i = (![0, 1, 2, 5, 7] : Fin 5 → ℂ) i := by
    rw [pentagonalSeq_def]; exact pentagonalRecurrence.mkSol_eq_init _ i
  refine ⟨⟨by simpa using hi 0, by simpa using hi 1, by simpa using hi 2,
    by simpa using hi 3, by simpa using hi 4⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    rw [paperCoeff_of_pos_le (by omega) (by rw [pentagonalRecurrence_order]; first | done | omega),
      pentagonalRecurrence_coeffs]; rfl

/-- Factorization of `pentagonalRecurrence.charPoly`: `(X - 1)^3 * (X + 1)^2`. -/
theorem pentagonalRecurrence_charPoly_eq :
    pentagonalRecurrence.charPoly = (Polynomial.X - 1) ^ 3 * (Polynomial.X + 1) ^ 2 := by
  obtain ⟨_, p1, p2, p3, p4, p5⟩ := pentagonal_init_and_paperCoeff
  rw [charPoly_eq_X_pow_sub_sum_paperCoeff, pentagonalRecurrence_order]
  repeat rw [sum_Icc_succ_left (by omega)]
  rw [Finset.Icc_self, Finset.sum_singleton, p1, p2, p3, p4, p5]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, map_one, map_ofNat]; ring

/-- Constant coefficient of `pentagonalRecurrence.charPoly` is `-1`. -/
theorem pentagonalRecurrence_charPoly_coeff_zero :
    pentagonalRecurrence.charPoly.coeff 0 = -1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, pentagonalRecurrence_charPoly_eq]; norm_num

private lemma pentagonal_roots_and_mults :
    pentagonalRecurrence.charPoly.roots.toFinset = {1, -1} ∧
    pentagonalRecurrence.charPoly.rootMultiplicity 1 = 3 ∧
    pentagonalRecurrence.charPoly.rootMultiplicity (-1) = 2 := by
  have hfac : pentagonalRecurrence.charPoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 3 * (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ 2 := by
    rw [pentagonalRecurrence_charPoly_eq]; simp only [map_one, map_neg, sub_neg_eq_add]
  have h1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 3 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac, roots_toFinset_mul_X_sub_C_pow h1 _ (by decide),
      roots_toFinset_X_sub_C_pow _ (by decide)]; ext z; simp [or_comm]
  all_goals
    rw [hfac, rootMultiplicity_mul_X_sub_C_pow_eq h1, rootMultiplicity_X_sub_C_pow_eq]
    simp [show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num]

/-- The characteristic root set of `pentagonalRecurrence` is `{1, -1}`. -/
theorem pentagonalRecurrence_roots_toFinset :
    pentagonalRecurrence.charPoly.roots.toFinset = {1, -1} := pentagonal_roots_and_mults.1

/-- Explicit `closedKappa` values for `pentagonalSeq`. -/
theorem pentagonalSeq_closedKappa_vals :
    closedKappa pentagonalRecurrence pentagonalSeq 1 1 = 3 / 8 ∧
    closedKappa pentagonalRecurrence pentagonalSeq 1 2 = 3 / 8 ∧
    closedKappa pentagonalRecurrence pentagonalSeq 1 3 = 1 / 16 ∧
    closedKappa pentagonalRecurrence pentagonalSeq (-1) 1 = -1 / 8 ∧
    closedKappa pentagonalRecurrence pentagonalSeq (-1) 2 = -1 / 16 := by
  obtain ⟨⟨c0, c1, c2, c3, c4⟩, p1, p2, p3, p4, p5⟩ := pentagonal_init_and_paperCoeff
  obtain ⟨_, m1, mn1⟩ := pentagonal_roots_and_mults
  have hc : Nat.choose 4 2 = 6 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 4 3 = 4 ∧
      Nat.choose 5 3 = 10 ∧ Nat.choose 6 2 = 15 ∧ Nat.choose 7 2 = 21 ∧
      Nat.choose 8 2 = 28 ∧ Nat.choose 9 2 = 36 := by decide
  have hS (r : ℂ) (h : ℕ) :
      let t (m : ℕ) (a : ℂ) : ℂ := (Nat.choose m h : ℂ) * a * (r⁻¹) ^ m
      rootCoeffS pentagonalRecurrence r 0 h = t 5 1 ∧
      rootCoeffS pentagonalRecurrence r 1 h = t 5 (-1) + t 6 1 ∧
      rootCoeffS pentagonalRecurrence r 2 h = t 5 (-2) + t 6 (-1) + t 7 1 ∧
      rootCoeffS pentagonalRecurrence r 3 h = t 5 2 + t 6 (-2) + t 7 (-1) + t 8 1 ∧
      rootCoeffS pentagonalRecurrence r 4 h = t 5 1 + t 6 2 + t 7 (-2) + t 8 (-1) + t 9 1 := by
    intro t; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · dsimp only [t]; rw [rootCoeffS_eq_sum_Icc r (by decide) h, pentagonalRecurrence_order]
        repeat rw [sum_Icc_succ_left (by omega)]
        simp only [Finset.Icc_self, Finset.sum_singleton, p1, p2, p3, p4, p5]
        first | done | (norm_num; ring)
  have hsumk (f : ℕ → ℂ) : ∑ k ∈ Finset.range pentagonalRecurrence.order, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 := by
    rw [pentagonalRecurrence_order, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hN1 : normFactorN pentagonalRecurrence 1 = 1 / 4 := by
    rw [normFactorN_def, m1, pentagonalRecurrence_order, sum_Icc_succ_left (by omega),
      sum_Icc_succ_left (by omega), Finset.Icc_self, Finset.sum_singleton, p3, p4, p5]
    norm_num [hc.2.2.1, hc.2.2.2.1]
  have hNn1 : normFactorN pentagonalRecurrence (-1) = 1 / 8 := by
    rw [normFactorN_def, mn1, pentagonalRecurrence_order, sum_Icc_succ_left (by omega),
      sum_Icc_succ_left (by omega), sum_Icc_succ_left (by omega), Finset.Icc_self,
      Finset.sum_singleton, p2, p3, p4, p5]; norm_num [hc.1, hc.2.1]
  have hk11 : closedKappa pentagonalRecurrence pentagonalSeq 1 1 = 3 / 8 := by
    obtain ⟨s0, s1, s2, s3, s4⟩ := hS 1 0
    rw [closedKappa_one, m1, hN1, hsumk, c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]; norm_num
  have hk12 : closedKappa pentagonalRecurrence pentagonalSeq 1 2 = 3 / 8 := by
    obtain ⟨s0, s1, s2, s3, s4⟩ := hS 1 1; rw [closedKappa_succ, m1, hN1, hsumk]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, hk11]
    rw [c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]; norm_num
  have hkn11 : closedKappa pentagonalRecurrence pentagonalSeq (-1) 1 = -1 / 8 := by
    obtain ⟨s0, s1, s2, s3, s4⟩ := hS (-1) 0
    rw [closedKappa_one, mn1, hNn1, hsumk, c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]; norm_num
  refine ⟨hk11, hk12, ?_, hkn11, ?_⟩
  · obtain ⟨s0, s1, s2, s3, s4⟩ := hS 1 2; rw [closedKappa_succ, m1, hN1, hsumk]
    simp_rw [sum_Ico_succ_left (by omega : 1 < 3), Nat.Ico_succ_singleton, Finset.sum_singleton,
      hk11, hk12]
    rw [c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]; dsimp only
    rw [hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]; norm_num
  · obtain ⟨s0, s1, s2, s3, s4⟩ := hS (-1) 1; rw [closedKappa_succ, mn1, hNn1, hsumk]
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, hkn11]
    rw [c0, c1, c2, c3, c4, s0, s1, s2, s3, s4]; norm_num

/-- Closed-form formula for `pentagonalSeq`. -/
theorem pentagonalSeq_closed_formula (n : ℕ) :
    pentagonalSeq n = 3 * (n : ℂ) ^ 2 / 8 + 3 * (n : ℂ) / 8 + 1 / 16 +
      (-(n : ℂ) / 8 - 1 / 16) * (-1 : ℂ) ^ n := by
  rw [main_theorem pentagonalRecurrence
    (by rw [pentagonalRecurrence_charPoly_coeff_zero]; norm_num) pentagonalSeq_isSolution n,
    pentagonalRecurrence_roots_toFinset, Finset.sum_insert (by norm_num : (1 : ℂ) ∉ _),
    Finset.sum_singleton]
  obtain ⟨_, m1, mn1⟩ := pentagonal_roots_and_mults
  obtain ⟨k11, k12, k13, kn11, kn12⟩ := pentagonalSeq_closedKappa_vals
  rw [m1, mn1, sum_Icc_succ_left (by omega : 1 < 3), sum_Icc_succ_left (by omega : 2 < 3),
    sum_Icc_succ_left (by omega : 1 < 2)]
  simp only [Finset.Icc_self, Finset.sum_singleton, k11, k12, k13, kn11, kn12,
    one_pow, mul_one, Nat.sub_self, pow_zero]; ring

/-- Enumeration order `0, 1, -1, 2, -2, ...` indexing generalized pentagonal numbers in strictly
increasing order. -/
def genPentagonalOrder (n : ℕ) : ℤ :=
  if Even n then -((n / 2 : ℕ) : ℤ) else (((n + 1) / 2 : ℕ) : ℤ)

/-- Defining formula for `genPentagonalOrder`. -/
theorem genPentagonalOrder_def (n : ℕ) :
    genPentagonalOrder n =
      if Even n then -((n / 2 : ℕ) : ℤ) else (((n + 1) / 2 : ℕ) : ℤ) := by rfl

private lemma genPentagonalOrder_cases (m : ℕ) :
    genPentagonalOrder (m + m) = -(m : ℤ) ∧ genPentagonalOrder (m + m + 1) = (m + 1 : ℤ) := by
  have hodd : ¬ Even (m + m + 1) := fun ⟨k, hk⟩ ↦ by omega
  rw [genPentagonalOrder_def, genPentagonalOrder_def, ite_eq_left ⟨m, rfl⟩,
    ite_eq_right hodd, show (m + m) / 2 = m by omega, show (m + m + 1 + 1) / 2 = m + 1 by omega]
  exact ⟨rfl, by push_cast; ring⟩

/-- `genPentagonalOrder` is a bijection from `ℕ` onto `ℤ`. -/
theorem genPentagonalOrder_bijective : Function.Bijective genPentagonalOrder := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun k : ℤ ↦ if k ≤ 0 then (-k).toNat + (-k).toNat else (k - 1).toNat + (k - 1).toNat + 1,
      fun n ↦ ?_, fun k ↦ ?_⟩
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [(genPentagonalOrder_cases m).1]; dsimp only
      rw [ite_eq_left (by omega), neg_neg, Int.toNat_natCast]
    · rw [show 2 * m + 1 = m + m + 1 by omega, (genPentagonalOrder_cases m).2]; dsimp only
      rw [ite_eq_right (by omega), add_sub_cancel_right, Int.toNat_natCast]
  · dsimp only; by_cases hk : k ≤ 0
    · rw [ite_eq_left hk, (genPentagonalOrder_cases (-k).toNat).1,
        Int.toNat_of_nonneg (by omega), neg_neg]
    · rw [ite_eq_right hk, (genPentagonalOrder_cases (k - 1).toNat).2,
        Int.toNat_of_nonneg (by omega)]; omega

/-- `pentagonalSeq n` equals the `n`-th generalized pentagonal number `pentagonal` in increasing
order. -/
theorem pentagonalSeq_eq_pentagonal (n : ℕ) :
    pentagonalSeq n = (pentagonal (genPentagonalOrder n) : ℂ) := by
  have h2c (k : ℤ) : 2 * (pentagonal k : ℂ) = (k : ℂ) * (3 * (k : ℂ) - 1) := by
    exact_mod_cast two_mul_natCast_pentagonal k
  refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_; rw [h2c, pentagonalSeq_closed_formula]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [(genPentagonalOrder_cases m).1,
      show (-1 : ℂ) ^ (m + m) = 1 by rw [show m + m = 2 * m by omega, pow_mul]; norm_num]
    push_cast; ring
  · rw [show 2 * m + 1 = m + m + 1 by omega, (genPentagonalOrder_cases m).2,
      show (-1 : ℂ) ^ (m + m + 1) = -1 by
        rw [pow_succ, show m + m = 2 * m by omega, pow_mul]; norm_num]; push_cast; ring

/-- `n ↦ pentagonal (genPentagonalOrder n)` enumerates the full set of generalized pentagonal
numbers `Set.range pentagonal`. -/
theorem range_pentagonal_genPentagonalOrder :
    Set.range (fun n ↦ pentagonal (genPentagonalOrder n)) = Set.range pentagonal :=
  genPentagonalOrder_bijective.surjective.range_comp pentagonal

/-- The sequence `n ↦ pentagonal (genPentagonalOrder n)` is strictly increasing. -/
theorem pentagonal_genPentagonalOrder_strictMono :
    StrictMono (fun n ↦ pentagonal (genPentagonalOrder n)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [(genPentagonalOrder_cases m).1, (genPentagonalOrder_cases m).2]
    simpa [Nat.cast_add, Nat.cast_one] using
      pentagonal_neg_lt_pentagonal_add_one (Nat.cast_nonneg m)
  · rw [show 2 * m + 1 = m + m + 1 by omega, show m + m + 1 + 1 = (m + 1) + (m + 1) by omega,
      (genPentagonalOrder_cases m).2, (genPentagonalOrder_cases (m + 1)).1]
    exact pentagonal_lt_pentagonal_neg (by exact_mod_cast Nat.succ_pos m)

end PentagonalExample

end Papers.arxiv_2408_12660
