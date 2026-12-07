module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bouwknegt, Shane Chern, Bolin Han,
   "q-Identities for parafermion theories", arXiv:2403.03464 (v2),
   https://arxiv.org/abs/2403.03464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03464.A3RootSystem
public import Papers.arxiv_2403_03464.A3ThetaReduction
public import Papers.arxiv_2403_03464.Defs

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Papers.arxiv_2403_03464.A3ThetaKernels
import Papers.arxiv_2403_03464.QSeriesPrereqs
import Papers.arxiv_2403_03464.Sl4Modular

/-!
# Explicit $(\widehat{\mathfrak{sl}}_4)_2$ String Functions and $\mathrm{PF}_2$ Characters

This module proves Theorem `\ref{th:sl4strfun}` of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`, Section 2.4), identifying the
canonical level-$2$ string functions `AffineKacMoody.stringFunction a3Base 2 Λ lam τ` of
$(\widehat{\mathfrak{sl}}_4)_2$ with the Dedekind $\eta$-quotient expressions
$\eta(\tau)^{-3} b^\Lambda_\lambda(\tau)$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.theta12_one_sub_five`, `theta12_one_add_five`, `theta12_three`,
  `theta12_zero_add_six`, `theta12_zero_sub_six`, `theta12_two_add_four`, `theta12_two_sub_four`:
  closed-form Dedekind $\eta$-quotient formulas for the level-$12$ theta constants.
* `Papers.arxiv_2403_03464.theta12_zero_sq_sub_six_sq`, `theta12_two_sq_sub_four_sq`,
  `theta12_quad_A`, `theta12_quad_B`, `theta12_omega0_sum`, `theta12_omega0_diff`: quadratic
  level-$12$ theta identities.
* `Papers.arxiv_2403_03464.stringFunction_a3_*` and `Papers.arxiv_2403_03464.theorem_sl4strfun`:
  explicit $(\widehat{\mathfrak{sl}}_4)_2$ string function formulas (Theorem `\ref{th:sl4strfun}`).
* `Papers.arxiv_2403_03464.stringFunction_a3_0101_0002_eq_zero`,
  `stringFunction_a3_0101_0002_ne_printed`, `stringFunction_a3_0101_0002_ne_printed_I`:
  printed-discrepancy counterexample for the printed label $b^{0101}_{0002}$.
* `Papers.arxiv_2403_03464.pf2Sl4Char`, `pf2Sl4Char_eq_bSl4_*`, and `pf2Sl4Char_*_S_transform`:
  parafermionic characters $\eta(\tau)^3 c^\Lambda_\lambda(\tau)$ and their seven modular
  $S$-transformations.

## Source correspondence

* Section 2.4, Theorem `\ref{th:sl4strfun}`: `theorem_sl4strfun`, `stringFunction_a3_*`.
* Section 2.4, proof of Theorem `\ref{th:sl4strfun}` (seven modular $S$-transformations):
  `pf2Sl4Char_2000_diff_S_transform`, `pf2Sl4Char_2000_sum_S_transform`,
  `pf2Sl4Char_0101_2000_S_transform`, `pf2Sl4Char_2000_0101_S_transform`,
  `pf2Sl4Char_0101_0101_S_transform`, `pf2Sl4Char_1100_1100_S_transform`,
  `pf2Sl4Char_1100_0011_S_transform`.

## Formalization notes

* In Section 2.4, Theorem `\ref{th:sl4strfun}` and the third $S$-transformation equation of its
  proof (`arXiv:2403.03464v2`), the paper prints $b^{0101}_{0002}(\tau) = b^{0101}_{2000}(\tau)$.
  However, $(0, 1, 0, 1) - (0, 0, 0, 2)$ does not lie in the $A_3$ root lattice (in $D_3$
  coordinates, `a3Weight0101.finitePart = ![1, 1, 0]` lies in $D_3$ whereas
  `a3Weight0002.finitePart = ![1, 1, 1]` does not), so $c^{0101}_{0002}(\tau) = 0$ identically
  while $\eta(\tau)^{-3} b^{0101}_{2000}(\tau) \ne 0$ for all $\tau \in \mathbb{H}$. The intended
  weight is $(0, 0, 2, 0)$, which satisfies
  $c^{0101}_{0020}(\tau) = c^{0101}_{2000}(\tau) = \eta(\tau)^{-3} b^{0101}_{2000}(\tau)$. Both
  the counterexample and the repaired identity are proved here.
-/

public section

namespace Papers.arxiv_2403_03464

open PaperLib

/-! ### Private Algebraic, $q$-Series, and Dedekind $\eta$ Helpers -/

section Helpers

private lemma im_half_pos (τ : UpperHalfPlane) : 0 < ((τ : ℂ) / 2).im := by
  rw [show (τ : ℂ) / 2 = (τ : ℂ) / ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im,
    UpperHalfPlane.coe_im]
  exact div_pos τ.coe_im_pos two_pos

private lemma eta_div_two_eq (τ : UpperHalfPlane) :
    ModularForm.eta ((τ : ℂ) / 2) = qPow (1 / 48) τ * eulerE (qPow (1 / 2) τ) := by
  have h := eta_mul_eq_qPow_mul_eulerE (c := 1 / 2) (by norm_num) τ.coe_im_pos
  rwa [show ((1 / 2 : ℚ) : ℂ) * (τ : ℂ) = (τ : ℂ) / 2 by push_cast; ring,
    show (1 / 2 : ℚ) / 24 = 1 / 48 by norm_num] at h

private lemma eta_three_halves_eq (τ : UpperHalfPlane) :
    ModularForm.eta (3 * (τ : ℂ) / 2) = qPow (1 / 16) τ * eulerE (qPow (3 / 2) τ) := by
  have h := eta_mul_eq_qPow_mul_eulerE (c := 3 / 2) (by norm_num) τ.coe_im_pos
  rwa [show ((3 / 2 : ℚ) : ℂ) * (τ : ℂ) = 3 * (τ : ℂ) / 2 by push_cast; ring,
    show (3 / 2 : ℚ) / 24 = 1 / 16 by norm_num] at h

private lemma eta_two_eq (τ : UpperHalfPlane) :
    ModularForm.eta (2 * (τ : ℂ)) = qPow (1 / 12) τ * eulerE (qPow 2 τ) := by
  have h := eta_mul_eq_qPow_mul_eulerE (c := 2) (by norm_num) τ.coe_im_pos
  rwa [show ((2 : ℚ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ) by norm_num,
    show (2 : ℚ) / 24 = 1 / 12 by norm_num] at h

private lemma eta_three_eq (τ : UpperHalfPlane) :
    ModularForm.eta (3 * (τ : ℂ)) = qPow (1 / 8) τ * eulerE (qPow 3 τ) := by
  have h := eta_mul_eq_qPow_mul_eulerE (c := 3) (by norm_num) τ.coe_im_pos
  rwa [show ((3 : ℚ) : ℂ) * (τ : ℂ) = 3 * (τ : ℂ) by norm_num,
    show (3 : ℚ) / 24 = 1 / 8 by norm_num] at h

private lemma eta_six_eq (τ : UpperHalfPlane) :
    ModularForm.eta (6 * (τ : ℂ)) = qPow (1 / 4) τ * eulerE (qPow 6 τ) := by
  have h := eta_mul_eq_qPow_mul_eulerE (c := 6) (by norm_num) τ.coe_im_pos
  rwa [show ((6 : ℚ) : ℂ) * (τ : ℂ) = 6 * (τ : ℂ) by norm_num,
    show (6 : ℚ) / 24 = 1 / 4 by norm_num] at h

private lemma eta_half_ne_zero (τ : UpperHalfPlane) : ModularForm.eta ((τ : ℂ) / 2) ≠ 0 :=
  eta_ne_zero_of_im_pos (im_half_pos τ)

private lemma eta_one_ne_zero (τ : UpperHalfPlane) : ModularForm.eta (τ : ℂ) ≠ 0 :=
  eta_ne_zero_of_im_pos τ.coe_im_pos

private lemma eta_three_halves_ne_zero (τ : UpperHalfPlane) :
    ModularForm.eta (3 * (τ : ℂ) / 2) ≠ 0 := by
  have h := eta_mul_ne_zero_of_im_pos (c := 3 / 2) (by norm_num) τ.coe_im_pos
  rwa [show ((3 / 2 : ℚ) : ℂ) * (τ : ℂ) = 3 * (τ : ℂ) / 2 by push_cast; ring] at h

private lemma eta_two_ne_zero (τ : UpperHalfPlane) : ModularForm.eta (2 * (τ : ℂ)) ≠ 0 := by
  simpa using eta_mul_ne_zero_of_im_pos (c := 2) (by norm_num) τ.coe_im_pos

private lemma eta_three_ne_zero (τ : UpperHalfPlane) : ModularForm.eta (3 * (τ : ℂ)) ≠ 0 := by
  simpa using eta_mul_ne_zero_of_im_pos (c := 3) (by norm_num) τ.coe_im_pos

private lemma eta_six_ne_zero (τ : UpperHalfPlane) : ModularForm.eta (6 * (τ : ℂ)) ≠ 0 := by
  simpa using eta_mul_ne_zero_of_im_pos (c := 6) (by norm_num) τ.coe_im_pos

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma qPochhammerInf_neg_self_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = eulerE (q ^ 2) / eulerE q := by
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hE : eulerE q ≠ 0 := eulerE_ne_zero hq
  simp only [eulerE_def] at hE ⊢
  exact eq_div_of_mul_eq hE (by rw [mul_comm]; exact hsq.symm)

private lemma qPochhammerInf_self_sq_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q (q ^ 2) = eulerE q / eulerE (q ^ 2) := by
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd q hq
  rw [← sq] at hev
  have hE2 : eulerE (q ^ 2) ≠ 0 := eulerE_pow_ne_zero hq two_pos
  simp only [eulerE_def] at hE2 ⊢
  exact eq_div_of_mul_eq hE2 hev.symm

private lemma qPochhammerInf_neg_self_sq_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) (q ^ 2) = eulerE (q ^ 2) ^ 2 / (eulerE q * eulerE (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one hq two_ne_zero
  have hev := QCalculus.qPochhammerInf_eq_mul_even_odd (-q) hq
  rw [show -q * q = -(q ^ 2) by ring] at hev
  have h2 := qPochhammerInf_neg_self_eq hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h2
  have hne : TauCeti.qPochhammerInf (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa only [norm_neg] using hq2)
  rw [eq_div_of_mul_eq hne hev.symm, qPochhammerInf_neg_self_eq hq, h2]
  field_simp [eulerE_ne_zero hq, eulerE_ne_zero hq2, eulerE_pow_ne_zero hq (k := 4) (by norm_num)]

private def intNegEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun | Sum.inl n => -2 * n | Sum.inr n => 2 * n + 1
  invFun k := if k % 2 = 0 then Sum.inl (-(k / 2)) else Sum.inr (k / 2)
  left_inv x := by
    cases x with
    | inl n => simp only [show (-2 * n) % 2 = 0 by omega, ↓reduceIte, Sum.inl.injEq]; omega
    | inr n => simp only [show (2 * n + 1) % 2 ≠ 0 by omega, ↓reduceIte, Sum.inr.injEq]; omega
  right_inv k := by by_cases h : k % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun | Sum.inl n => 2 * n | Sum.inr n => 2 * n + 1
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr (k / 2)
  left_inv x := by
    cases x with
    | inl n => simp only [show (2 * n) % 2 = 0 by omega, ↓reduceIte, Sum.inl.injEq]; omega
    | inr n => simp only [show (2 * n + 1) % 2 ≠ 0 by omega, ↓reduceIte, Sum.inr.injEq]; omega
  right_inv k := by by_cases h : k % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

private def natIntFoldEquiv : ℕ ≃ ℤ where
  toFun m := if m % 2 = 0 then (m / 2 : ℕ) else -((m / 2 : ℕ) : ℤ) - 1
  invFun n := if 0 ≤ n then (2 * n).toNat else (-2 * n - 1).toNat
  left_inv m := by
    by_cases h : m % 2 = 0
    · simp only [h, ↓reduceIte, Nat.cast_nonneg]; omega
    · simp only [h, ↓reduceIte, show ¬ (0 : ℤ) ≤ -((m / 2 : ℕ) : ℤ) - 1 by omega]; omega
  right_inv n := by
    by_cases h : 0 ≤ n
    · simp only [h, ↓reduceIte, show (2 * n).toNat % 2 = 0 by omega]; omega
    · simp only [h, ↓reduceIte, show (-2 * n - 1).toNat % 2 ≠ 0 by omega]; omega

private lemma tsum_int_split_negEven_odd {f : ℤ → ℂ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℤ, f (-2 * n)) + (∑' n : ℤ, f (2 * n + 1)) := by
  rw [← intNegEvenOddEquiv.tsum_eq]
  exact Summable.tsum_sum (f := f ∘ intNegEvenOddEquiv)
    (hf.comp_injective (intNegEvenOddEquiv.injective.comp Sum.inl_injective))
    (hf.comp_injective (intNegEvenOddEquiv.injective.comp Sum.inr_injective))

private lemma tsum_int_split_even_odd {f : ℤ → ℂ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℤ, f (2 * n)) + (∑' n : ℤ, f (2 * n + 1)) := by
  rw [← intEvenOddEquiv.tsum_eq]
  exact Summable.tsum_sum (f := f ∘ intEvenOddEquiv)
    (hf.comp_injective (intEvenOddEquiv.injective.comp Sum.inl_injective))
    (hf.comp_injective (intEvenOddEquiv.injective.comp Sum.inr_injective))

private lemma natAbs_sq_cast_rat (k : ℤ) : ((k.natAbs ^ 2 : ℕ) : ℚ) = (k : ℚ) ^ 2 := by
  rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]

private lemma theta12_jtp_pair (r : ℚ) (s : ℂ) (hs : s = 1 ∨ s = -1) (τ : UpperHalfPlane) :
    theta12 (3 - 2 * r) τ - s * theta12 (3 + 2 * r) τ =
      qPow ((3 - 2 * r) ^ 2 / 24) τ *
        (TauCeti.qPochhammerInf (qPow 3 τ) (qPow 3 τ) *
          TauCeti.qPochhammerInf (s * qPow r τ) (qPow 3 τ) *
          TauCeti.qPochhammerInf (s * qPow (3 - r) τ) (qPow 3 τ)) := by
  have hq3 : ‖qPow 3 τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_inv : s⁻¹ = s := by rcases hs with rfl | rfl <;> norm_num
  have hsz : s * qPow r τ ≠ 0 := mul_ne_zero hs_ne (qPow_ne_zero r τ)
  have hjtp := jacobi_triple_product hq3 hsz
  rw [show qPow 3 τ / (s * qPow r τ) = s * qPow (3 - r) τ by
    rw [mul_comm s, div_mul_eq_div_div, ← qPow_sub, div_eq_mul_inv, hs_inv, mul_comm]] at hjtp
  have hsumm : Summable fun k : ℤ ↦
      (-1 : ℂ) ^ k * (s * qPow r τ) ^ k * (qPow 3 τ) ^ (k * (k - 1) / 2) :=
    ((QCalculus.summable_norm_jacobi_triple_product hq3 hsz).congr fun k ↦ by
      congr 1; ring).of_norm
  have hsum := tsum_int_split_negEven_odd hsumm
  have heven : (∑' n : ℤ, (-1 : ℂ) ^ (-2 * n) * (s * qPow r τ) ^ (-2 * n) *
      (qPow 3 τ) ^ ((-2 * n) * (-2 * n - 1) / 2)) =
      qPow (-((3 - 2 * r) ^ 2 / 24)) τ * theta12 (3 - 2 * r) τ := by
    rw [theta12_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hdiv2 : (-2 * n) * (-2 * n - 1) / 2 = 2 * n ^ 2 + n := by
      have : (-2 * n) * (-2 * n - 1) = 2 * (2 * n ^ 2 + n) := by ring
      omega
    have hns : (-1 : ℂ) ^ (-2 * n) * s ^ (-2 * n) = 1 := by
      rw [← mul_zpow, show (-2 : ℤ) * n = 2 * (-n) by ring, zpow_mul, zpow_two,
        show (-1 * s) * (-1 * s) = s ^ 2 by ring, hs_sq, one_zpow]
    rw [mul_zpow, ← mul_assoc, hns, one_mul, hdiv2, qPow_zpow, qPow_zpow, ← qPow_add, ← qPow_add]
    congr 1; push_cast; ring
  have hodd : (∑' n : ℤ, (-1 : ℂ) ^ (2 * n + 1) * (s * qPow r τ) ^ (2 * n + 1) *
      (qPow 3 τ) ^ ((2 * n + 1) * (2 * n + 1 - 1) / 2)) =
      -(s * (qPow (-((3 - 2 * r) ^ 2 / 24)) τ * theta12 (3 + 2 * r) τ)) := by
    rw [theta12_def, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have hdiv2 : (2 * n + 1) * (2 * n + 1 - 1) / 2 = 2 * n ^ 2 + n := by
      have : (2 * n + 1) * (2 * n + 1 - 1) = 2 * (2 * n ^ 2 + n) := by ring
      omega
    have hns : (-1 : ℂ) ^ (2 * n + 1) * s ^ (2 * n + 1) = -s := by
      rw [← mul_zpow, zpow_add_one₀ (mul_ne_zero (by norm_num) hs_ne), zpow_mul, zpow_two,
        show (-1 * s) * (-1 * s) = s ^ 2 by ring, hs_sq, one_zpow, one_mul]; ring
    rw [mul_zpow, ← mul_assoc, hns, hdiv2, qPow_zpow, qPow_zpow, mul_assoc (-s), ← qPow_add,
      ← qPow_add, ← neg_mul]
    congr 2; push_cast; ring
  rw [heven, hodd] at hsum
  rw [hjtp, hsum]
  have hcancel : qPow ((3 - 2 * r) ^ 2 / 24) τ * qPow (-((3 - 2 * r) ^ 2 / 24)) τ = 1 := by
    rw [← qPow_add]; simp
  calc theta12 (3 - 2 * r) τ - s * theta12 (3 + 2 * r) τ
      = (qPow ((3 - 2 * r) ^ 2 / 24) τ * qPow (-((3 - 2 * r) ^ 2 / 24)) τ) *
          (theta12 (3 - 2 * r) τ - s * theta12 (3 + 2 * r) τ) := by rw [hcancel, one_mul]
    _ = _ := by ring

end Helpers

/-! ### Part 1: Dedekind $\eta$-Quotient Formulas for `theta12 0..6` -/

section Theta12EtaFormulas

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(1; \tau) - \theta_{12}(5; \tau) =
\eta(\tau)$. -/
theorem theta12_one_sub_five (τ : UpperHalfPlane) :
    theta12 1 τ - theta12 5 τ = ModularForm.eta (τ : ℂ) := by
  have hjtp := theta12_jtp_pair 1 1 (Or.inl rfl) τ
  norm_num at hjtp
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube (qPow 1 τ) (norm_qPow_one_lt_one τ.coe_im_pos)
  rw [show qPow 1 τ ^ 3 = qPow 3 τ by rw [qPow_pow]; norm_num,
    show qPow 1 τ * qPow 1 τ = qPow 2 τ by rw [← qPow_add]; norm_num,
    show qPow 1 τ * qPow 1 τ ^ 2 = qPow 3 τ by rw [← pow_succ', qPow_pow]; norm_num] at hcube
  rw [hjtp, eta_eq_qPow_mul_eulerE τ.coe_im_pos, eulerE_def, hcube]; ring

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(1; \tau) + \theta_{12}(5; \tau) =
\eta(2\tau) \eta(3\tau)^2 / (\eta(\tau) \eta(6\tau))$. -/
theorem theta12_one_add_five (τ : UpperHalfPlane) :
    theta12 1 τ + theta12 5 τ =
      ModularForm.eta (2 * (τ : ℂ)) * (ModularForm.eta (3 * (τ : ℂ))) ^ 2 /
        (ModularForm.eta (τ : ℂ) * ModularForm.eta (6 * (τ : ℂ))) := by
  have hq1 : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one τ.coe_im_pos
  have hq3 : ‖qPow 3 τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hjtp := theta12_jtp_pair 1 (-1) (Or.inr rfl) τ
  norm_num at hjtp
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube (-(qPow 1 τ)) hq1
  rw [show qPow 1 τ ^ 3 = qPow 3 τ by rw [qPow_pow]; norm_num,
    show -(qPow 1 τ) * qPow 1 τ = -(qPow 2 τ) by rw [neg_mul, ← qPow_add]; norm_num,
    show -(qPow 1 τ) * qPow 1 τ ^ 2 = -(qPow 3 τ) by
      rw [neg_mul, ← pow_succ', qPow_pow]; norm_num] at hcube
  have hneg1 := qPochhammerInf_neg_self_eq hq1
  rw [show qPow 1 τ ^ 2 = qPow 2 τ by rw [qPow_pow]; norm_num] at hneg1
  have hneg3 := qPochhammerInf_neg_self_eq hq3
  rw [show qPow 3 τ ^ 2 = qPow 6 τ by rw [qPow_pow]; norm_num] at hneg3
  have hne3 : TauCeti.qPochhammerInf (-(qPow 3 τ)) (qPow 3 τ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 (by simpa only [norm_neg] using hq3)
  have hE1 := eulerE_ne_zero hq1
  have hE3 := eulerE_ne_zero hq3
  have hE6 := eulerE_qPow_ne_zero (by norm_num : (0 : ℚ) < 6) τ.coe_im_pos
  have hprod : TauCeti.qPochhammerInf (qPow 3 τ) (qPow 3 τ) *
      TauCeti.qPochhammerInf (-(qPow 1 τ)) (qPow 3 τ) *
      TauCeti.qPochhammerInf (-(qPow 2 τ)) (qPow 3 τ) =
      eulerE (qPow 2 τ) * eulerE (qPow 3 τ) ^ 2 / (eulerE (qPow 1 τ) * eulerE (qPow 6 τ)) := by
    rw [mul_assoc, eq_div_of_mul_eq hne3 hcube.symm, hneg1, hneg3, ← eulerE_def]
    field_simp [hE1, hE3, hE6]
  have hqfac : qPow (1 / 12) τ * qPow (1 / 8) τ ^ 2 / (qPow (1 / 24) τ * qPow (1 / 4) τ) =
      qPow (1 / 24) τ := by rw [qPow_pow, ← qPow_add, ← qPow_add, ← qPow_sub]; norm_num
  rw [hjtp, hprod, eta_two_eq, eta_three_eq, eta_eq_qPow_mul_eulerE τ.coe_im_pos, eta_six_eq,
    show (qPow (1 / 12) τ * eulerE (qPow 2 τ)) * (qPow (1 / 8) τ * eulerE (qPow 3 τ)) ^ 2 /
        ((qPow (1 / 24) τ * eulerE (qPow 1 τ)) * (qPow (1 / 4) τ * eulerE (qPow 6 τ))) =
      (qPow (1 / 12) τ * qPow (1 / 8) τ ^ 2 / (qPow (1 / 24) τ * qPow (1 / 4) τ)) *
        (eulerE (qPow 2 τ) * eulerE (qPow 3 τ) ^ 2 / (eulerE (qPow 1 τ) * eulerE (qPow 6 τ))) by
      field_simp [hE1, hE6, qPow_ne_zero (1 / 24) τ, qPow_ne_zero (1 / 4) τ], hqfac]

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(3; \tau) = \eta(6\tau)^2 / \eta(3\tau)$. -/
theorem theta12_three (τ : UpperHalfPlane) :
    theta12 3 τ = (ModularForm.eta (6 * (τ : ℂ))) ^ 2 / ModularForm.eta (3 * (τ : ℂ)) := by
  have hq3 : ‖qPow 3 τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hpsi := ramanujanPsi_eq_prod hq3
  rw [show qPow 3 τ ^ 2 = qPow 6 τ by rw [qPow_pow]; norm_num] at hpsi
  have hsum : theta12 3 τ = qPow (3 / 8) τ * ramanujanPsi (qPow 3 τ) := by
    rw [theta12_def, ramanujanPsi_def, ← tsum_mul_left, ← natIntFoldEquiv.tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [qPow_pow, ← qPow_add]; congr 1; simp only [natIntFoldEquiv, Equiv.coe_fn_mk]
    have h2 : (2 : ℚ) * ((m * (m + 1) / 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, Int.cast_natCast]
      have : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast (by omega : 2 * (m / 2) = m)
      nlinarith
    · simp only [hm, ↓reduceIte, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      have : (2 : ℚ) * ((m / 2 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast (by omega : 2 * (m / 2) + 1 = m)
      nlinarith
  have hqfac : qPow (1 / 4) τ ^ 2 / qPow (1 / 8) τ = qPow (3 / 8) τ := by
    rw [qPow_pow, ← qPow_sub]; norm_num
  rw [hsum, hpsi, eta_six_eq, eta_three_eq,
    show (qPow (1 / 4) τ * eulerE (qPow 6 τ)) ^ 2 / (qPow (1 / 8) τ * eulerE (qPow 3 τ)) =
      (qPow (1 / 4) τ ^ 2 / qPow (1 / 8) τ) * (eulerE (qPow 6 τ) ^ 2 / eulerE (qPow 3 τ)) by
      field_simp [qPow_ne_zero (1 / 8) τ, eulerE_ne_zero hq3], hqfac]

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(0; \tau) + \theta_{12}(6; \tau) =
\eta(3\tau)^5 / (\eta(3\tau/2)^2 \eta(6\tau)^2)$. -/
theorem theta12_zero_add_six (τ : UpperHalfPlane) :
    theta12 0 τ + theta12 6 τ =
      (ModularForm.eta (3 * (τ : ℂ))) ^ 5 /
        ((ModularForm.eta (3 * (τ : ℂ) / 2)) ^ 2 * (ModularForm.eta (6 * (τ : ℂ))) ^ 2) := by
  have hq3h : ‖qPow (3 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hphi := ramanujanPhi_eq_prod hq3h
  rw [show qPow (3 / 2) τ ^ 2 = qPow 3 τ by rw [qPow_pow]; norm_num,
    show qPow (3 / 2) τ ^ 4 = qPow 6 τ by rw [qPow_pow]; norm_num] at hphi
  have hsum : ramanujanPhi (qPow (3 / 2) τ) = theta12 0 τ + theta12 6 τ := by
    rw [ramanujanPhi_def, tsum_int_split_even_odd (summable_ramanujanPhi hq3h),
      theta12_def, theta12_def]
    congr 1 <;> refine tsum_congr fun n ↦ ?_ <;>
      rw [qPow_pow, natAbs_sq_cast_rat] <;> congr 1 <;> push_cast <;> ring
  have hqfac : qPow (1 / 8) τ ^ 5 / (qPow (1 / 16) τ ^ 2 * qPow (1 / 4) τ ^ 2) = 1 := by
    rw [qPow_pow, qPow_pow, qPow_pow, ← qPow_add, ← qPow_sub]; norm_num
  rw [← hsum, hphi, eta_three_eq, eta_three_halves_eq, eta_six_eq,
    show (qPow (1 / 8) τ * eulerE (qPow 3 τ)) ^ 5 /
        ((qPow (1 / 16) τ * eulerE (qPow (3 / 2) τ)) ^ 2 *
          (qPow (1 / 4) τ * eulerE (qPow 6 τ)) ^ 2) =
      (qPow (1 / 8) τ ^ 5 / (qPow (1 / 16) τ ^ 2 * qPow (1 / 4) τ ^ 2)) *
        (eulerE (qPow 3 τ) ^ 5 / (eulerE (qPow (3 / 2) τ) ^ 2 * eulerE (qPow 6 τ) ^ 2)) by
      field_simp [qPow_ne_zero (1 / 16) τ, qPow_ne_zero (1 / 4) τ, eulerE_ne_zero hq3h,
        eulerE_qPow_ne_zero (by norm_num : (0 : ℚ) < 6) τ.coe_im_pos], hqfac, one_mul]

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(0; \tau) - \theta_{12}(6; \tau) =
\eta(3\tau/2)^2 / \eta(3\tau)$. -/
theorem theta12_zero_sub_six (τ : UpperHalfPlane) :
    theta12 0 τ - theta12 6 τ =
      (ModularForm.eta (3 * (τ : ℂ) / 2)) ^ 2 / ModularForm.eta (3 * (τ : ℂ)) := by
  have hq3h : ‖qPow (3 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hphi := ramanujanPhi_neg_eq_prod hq3h
  rw [show qPow (3 / 2) τ ^ 2 = qPow 3 τ by rw [qPow_pow]; norm_num] at hphi
  have hsum : ramanujanPhi (-(qPow (3 / 2) τ)) = theta12 0 τ - theta12 6 τ := by
    rw [ramanujanPhi_def,
      tsum_int_split_even_odd (summable_ramanujanPhi (by simpa only [norm_neg] using hq3h)),
      theta12_def, theta12_def, sub_eq_add_neg, ← tsum_neg]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      have hev : Even ((2 * n).natAbs ^ 2) := (Nat.even_pow.mpr
        ⟨⟨n.natAbs, by rw [Int.natAbs_mul]; norm_num; ring⟩, two_ne_zero⟩)
      rw [neg_eq_neg_one_mul, mul_pow, hev.neg_one_pow, one_mul, qPow_pow, natAbs_sq_cast_rat]
      congr 1; push_cast; ring
    · refine tsum_congr fun n ↦ ?_
      have hodd : Odd ((2 * n + 1).natAbs ^ 2) :=
        Odd.pow ⟨(2 * n + 1).natAbs / 2, by omega⟩
      rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow, neg_one_mul, qPow_pow, natAbs_sq_cast_rat]
      congr 2; push_cast; ring
  have hqfac : qPow (1 / 16) τ ^ 2 / qPow (1 / 8) τ = 1 := by
    rw [qPow_pow, ← qPow_sub]; norm_num
  rw [← hsum, hphi, eta_three_halves_eq, eta_three_eq,
    show (qPow (1 / 16) τ * eulerE (qPow (3 / 2) τ)) ^ 2 / (qPow (1 / 8) τ * eulerE (qPow 3 τ)) =
      (qPow (1 / 16) τ ^ 2 / qPow (1 / 8) τ) * (eulerE (qPow (3 / 2) τ) ^ 2 / eulerE (qPow 3 τ)) by
      field_simp [qPow_ne_zero (1 / 8) τ,
        eulerE_qPow_ne_zero (by norm_num : (0 : ℚ) < 3) τ.coe_im_pos], hqfac, one_mul]

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(2; \tau) + \theta_{12}(4; \tau) =
\eta(\tau)^2 \eta(3\tau/2) \eta(6\tau) / (\eta(\tau/2) \eta(2\tau) \eta(3\tau))$. -/
theorem theta12_two_add_four (τ : UpperHalfPlane) :
    theta12 2 τ + theta12 4 τ =
      (ModularForm.eta (τ : ℂ)) ^ 2 * ModularForm.eta (3 * (τ : ℂ) / 2) *
          ModularForm.eta (6 * (τ : ℂ)) /
        (ModularForm.eta ((τ : ℂ) / 2) * ModularForm.eta (2 * (τ : ℂ)) *
          ModularForm.eta (3 * (τ : ℂ))) := by
  have hq1 : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one τ.coe_im_pos
  have hq3 : ‖qPow 3 τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hqh : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hq3h : ‖qPow (3 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hjtp := theta12_jtp_pair (1 / 2) (-1) (Or.inr rfl) τ
  norm_num at hjtp
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube (-(qPow (1 / 2) τ)) hq1
  rw [show qPow 1 τ ^ 3 = qPow 3 τ by rw [qPow_pow]; norm_num,
    show -(qPow (1 / 2) τ) * qPow 1 τ = -(qPow (3 / 2) τ) by rw [neg_mul, ← qPow_add]; norm_num,
    show -(qPow (1 / 2) τ) * qPow 1 τ ^ 2 = -(qPow (5 / 2) τ) by
      rw [qPow_pow, neg_mul, ← qPow_add]; norm_num] at hcube
  have hneg_h := qPochhammerInf_neg_self_sq_eq hqh
  rw [show qPow (1 / 2) τ ^ 2 = qPow 1 τ by rw [qPow_pow]; norm_num,
    show qPow (1 / 2) τ ^ 4 = qPow 2 τ by rw [qPow_pow]; norm_num] at hneg_h
  have hneg_3h := qPochhammerInf_neg_self_sq_eq hq3h
  rw [show qPow (3 / 2) τ ^ 2 = qPow 3 τ by rw [qPow_pow]; norm_num,
    show qPow (3 / 2) τ ^ 4 = qPow 6 τ by rw [qPow_pow]; norm_num] at hneg_3h
  have hne3h : TauCeti.qPochhammerInf (-(qPow (3 / 2) τ)) (qPow 3 τ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 (by simpa only [norm_neg] using hq3h)
  have hEh := eulerE_ne_zero hqh
  have hE2 := eulerE_qPow_ne_zero (by norm_num : (0 : ℚ) < 2) τ.coe_im_pos
  have hE3 := eulerE_ne_zero hq3
  have hprod : TauCeti.qPochhammerInf (qPow 3 τ) (qPow 3 τ) *
      TauCeti.qPochhammerInf (-(qPow (1 / 2) τ)) (qPow 3 τ) *
      TauCeti.qPochhammerInf (-(qPow (5 / 2) τ)) (qPow 3 τ) =
      eulerE (qPow 1 τ) ^ 2 * eulerE (qPow (3 / 2) τ) * eulerE (qPow 6 τ) /
        (eulerE (qPow (1 / 2) τ) * eulerE (qPow 2 τ) * eulerE (qPow 3 τ)) := by
    have hsplit : TauCeti.qPochhammerInf (-(qPow (1 / 2) τ)) (qPow 3 τ) *
        TauCeti.qPochhammerInf (-(qPow (5 / 2) τ)) (qPow 3 τ) =
        TauCeti.qPochhammerInf (-(qPow (1 / 2) τ)) (qPow 1 τ) /
          TauCeti.qPochhammerInf (-(qPow (3 / 2) τ)) (qPow 3 τ) :=
      eq_div_of_mul_eq hne3h (by rw [hcube]; ring)
    rw [mul_assoc, hsplit, hneg_h, hneg_3h, ← eulerE_def]
    field_simp [hEh, hE2, eulerE_ne_zero hq3h, hE3,
      eulerE_qPow_ne_zero (by norm_num : (0 : ℚ) < 6) τ.coe_im_pos]
  have hqfac : qPow (1 / 24) τ ^ 2 * qPow (1 / 16) τ * qPow (1 / 4) τ /
      (qPow (1 / 48) τ * qPow (1 / 12) τ * qPow (1 / 8) τ) = qPow (1 / 6) τ := by
    rw [qPow_pow, ← qPow_add, ← qPow_add, ← qPow_add, ← qPow_add, ← qPow_sub]; norm_num
  rw [hjtp, hprod, eta_eq_qPow_mul_eulerE τ.coe_im_pos, eta_three_halves_eq, eta_six_eq,
    eta_div_two_eq, eta_two_eq, eta_three_eq,
    show (qPow (1 / 24) τ * eulerE (qPow 1 τ)) ^ 2 *
        (qPow (1 / 16) τ * eulerE (qPow (3 / 2) τ)) * (qPow (1 / 4) τ * eulerE (qPow 6 τ)) /
        ((qPow (1 / 48) τ * eulerE (qPow (1 / 2) τ)) * (qPow (1 / 12) τ * eulerE (qPow 2 τ)) *
          (qPow (1 / 8) τ * eulerE (qPow 3 τ))) =
      (qPow (1 / 24) τ ^ 2 * qPow (1 / 16) τ * qPow (1 / 4) τ /
          (qPow (1 / 48) τ * qPow (1 / 12) τ * qPow (1 / 8) τ)) *
        (eulerE (qPow 1 τ) ^ 2 * eulerE (qPow (3 / 2) τ) * eulerE (qPow 6 τ) /
          (eulerE (qPow (1 / 2) τ) * eulerE (qPow 2 τ) * eulerE (qPow 3 τ))) by
      field_simp [qPow_ne_zero (1 / 48) τ, qPow_ne_zero (1 / 12) τ, qPow_ne_zero (1 / 8) τ,
        hEh, hE2, hE3], hqfac]

/-- Closed-form Dedekind $\eta$ formula for $\theta_{12}(2; \tau) - \theta_{12}(4; \tau) =
\eta(\tau/2) \eta(3\tau)^2 / (\eta(\tau) \eta(3\tau/2))$. -/
theorem theta12_two_sub_four (τ : UpperHalfPlane) :
    theta12 2 τ - theta12 4 τ =
      ModularForm.eta ((τ : ℂ) / 2) * (ModularForm.eta (3 * (τ : ℂ))) ^ 2 /
        (ModularForm.eta (τ : ℂ) * ModularForm.eta (3 * (τ : ℂ) / 2)) := by
  have hq1 : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one τ.coe_im_pos
  have hq3 : ‖qPow 3 τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hqh : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hq3h : ‖qPow (3 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) τ.coe_im_pos
  have hjtp := theta12_jtp_pair (1 / 2) 1 (Or.inl rfl) τ
  norm_num at hjtp
  have hcube := QCalculus.qPochhammerInf_eq_mul_cube (qPow (1 / 2) τ) hq1
  rw [show qPow 1 τ ^ 3 = qPow 3 τ by rw [qPow_pow]; norm_num,
    show qPow (1 / 2) τ * qPow 1 τ = qPow (3 / 2) τ by rw [← qPow_add]; norm_num,
    show qPow (1 / 2) τ * qPow 1 τ ^ 2 = qPow (5 / 2) τ by
      rw [qPow_pow, ← qPow_add]; norm_num] at hcube
  have hpos_h := qPochhammerInf_self_sq_eq hqh
  rw [show qPow (1 / 2) τ ^ 2 = qPow 1 τ by rw [qPow_pow]; norm_num] at hpos_h
  have hpos_3h := qPochhammerInf_self_sq_eq hq3h
  rw [show qPow (3 / 2) τ ^ 2 = qPow 3 τ by rw [qPow_pow]; norm_num] at hpos_3h
  have hne3h : TauCeti.qPochhammerInf (qPow (3 / 2) τ) (qPow 3 τ) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3h
  have hE1 := eulerE_ne_zero hq1
  have hE3h := eulerE_ne_zero hq3h
  have hprod : TauCeti.qPochhammerInf (qPow 3 τ) (qPow 3 τ) *
      TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow 3 τ) *
      TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow 3 τ) =
      eulerE (qPow (1 / 2) τ) * eulerE (qPow 3 τ) ^ 2 /
        (eulerE (qPow 1 τ) * eulerE (qPow (3 / 2) τ)) := by
    have hsplit : TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow 3 τ) *
        TauCeti.qPochhammerInf (qPow (5 / 2) τ) (qPow 3 τ) =
        TauCeti.qPochhammerInf (qPow (1 / 2) τ) (qPow 1 τ) /
          TauCeti.qPochhammerInf (qPow (3 / 2) τ) (qPow 3 τ) :=
      eq_div_of_mul_eq hne3h (by rw [hcube]; ring)
    rw [mul_assoc, hsplit, hpos_h, hpos_3h, ← eulerE_def]
    field_simp [hE1, hE3h, eulerE_ne_zero hq3]
  have hqfac : qPow (1 / 48) τ * qPow (1 / 8) τ ^ 2 / (qPow (1 / 24) τ * qPow (1 / 16) τ) =
      qPow (1 / 6) τ := by rw [qPow_pow, ← qPow_add, ← qPow_add, ← qPow_sub]; norm_num
  rw [hjtp, hprod, eta_div_two_eq, eta_three_eq, eta_eq_qPow_mul_eulerE τ.coe_im_pos,
    eta_three_halves_eq,
    show (qPow (1 / 48) τ * eulerE (qPow (1 / 2) τ)) * (qPow (1 / 8) τ * eulerE (qPow 3 τ)) ^ 2 /
        ((qPow (1 / 24) τ * eulerE (qPow 1 τ)) * (qPow (1 / 16) τ * eulerE (qPow (3 / 2) τ))) =
      (qPow (1 / 48) τ * qPow (1 / 8) τ ^ 2 / (qPow (1 / 24) τ * qPow (1 / 16) τ)) *
        (eulerE (qPow (1 / 2) τ) * eulerE (qPow 3 τ) ^ 2 /
          (eulerE (qPow 1 τ) * eulerE (qPow (3 / 2) τ))) by
      field_simp [qPow_ne_zero (1 / 24) τ, qPow_ne_zero (1 / 16) τ, hE1, hE3h], hqfac]

end Theta12EtaFormulas

/-! ### Part 2: Quadratic Level-12 Theta Identities -/

section QuadraticThetaIdentities

private lemma cubic_eta_AB_at_half (τ : UpperHalfPlane) :
    let e1 := ModularForm.eta ((τ : ℂ) / 2)
    let e2 := ModularForm.eta (τ : ℂ)
    let e3 := ModularForm.eta (3 * (τ : ℂ) / 2)
    let e4 := ModularForm.eta (2 * (τ : ℂ))
    let e6 := ModularForm.eta (3 * (τ : ℂ))
    let e12 := ModularForm.eta (6 * (τ : ℂ))
    let A := e4 ^ 3 / e12
    let B := e2 ^ 2 * e12 ^ 3 / (e4 * e6 ^ 2)
    let p := e1 ^ 3 / e3
    let r := e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)
    A - 3 * B = p ∧ A + B = r ∧ e2 ^ 9 / e6 ^ 3 = A * p * (A + 3 * B) := by
  have h := cubic_eta_AB_relations (im_half_pos τ)
  simpa only [show 2 * ((τ : ℂ) / 2) = (τ : ℂ) by ring,
    show 3 * ((τ : ℂ) / 2) = 3 * (τ : ℂ) / 2 by ring,
    show 4 * ((τ : ℂ) / 2) = 2 * (τ : ℂ) by ring,
    show 6 * ((τ : ℂ) / 2) = 3 * (τ : ℂ) by ring,
    show 12 * ((τ : ℂ) / 2) = 6 * (τ : ℂ) by ring] using h

/-- Quadratic theta identity $\theta_{12}(0; \tau)^2 - \theta_{12}(6; \tau)^2 =
\eta(3\tau)^4 / \eta(6\tau)^2$. -/
theorem theta12_zero_sq_sub_six_sq (τ : UpperHalfPlane) :
    theta12 0 τ ^ 2 - theta12 6 τ ^ 2 =
      (ModularForm.eta (3 * (τ : ℂ))) ^ 4 / (ModularForm.eta (6 * (τ : ℂ))) ^ 2 := by
  calc theta12 0 τ ^ 2 - theta12 6 τ ^ 2
      = (theta12 0 τ + theta12 6 τ) * (theta12 0 τ - theta12 6 τ) := by ring
    _ = _ := by
      rw [theta12_zero_add_six, theta12_zero_sub_six]
      field_simp [eta_three_halves_ne_zero τ, eta_three_ne_zero τ, eta_six_ne_zero τ]

/-- Quadratic theta identity $\theta_{12}(2; \tau)^2 - \theta_{12}(4; \tau)^2 =
\eta(\tau) \eta(3\tau) \eta(6\tau) / \eta(2\tau)$. -/
theorem theta12_two_sq_sub_four_sq (τ : UpperHalfPlane) :
    theta12 2 τ ^ 2 - theta12 4 τ ^ 2 =
      ModularForm.eta (τ : ℂ) * ModularForm.eta (3 * (τ : ℂ)) * ModularForm.eta (6 * (τ : ℂ)) /
        ModularForm.eta (2 * (τ : ℂ)) := by
  calc theta12 2 τ ^ 2 - theta12 4 τ ^ 2
      = (theta12 2 τ + theta12 4 τ) * (theta12 2 τ - theta12 4 τ) := by ring
    _ = _ := by
      rw [theta12_two_add_four, theta12_two_sub_four]
      field_simp [eta_half_ne_zero τ, eta_one_ne_zero τ, eta_three_halves_ne_zero τ,
        eta_two_ne_zero τ, eta_three_ne_zero τ]

private lemma theta12_zero_sub_six_mul_two_add_four (τ : UpperHalfPlane) :
    (theta12 0 τ - theta12 6 τ) * (theta12 2 τ + theta12 4 τ) =
      (ModularForm.eta (2 * (τ : ℂ))) ^ 2 +
        (ModularForm.eta (τ : ℂ)) ^ 2 * (ModularForm.eta (6 * (τ : ℂ))) ^ 4 /
          ((ModularForm.eta (2 * (τ : ℂ))) ^ 2 * (ModularForm.eta (3 * (τ : ℂ))) ^ 2) := by
  obtain ⟨_, hAB2, _⟩ := cubic_eta_AB_at_half τ
  rw [theta12_zero_sub_six, theta12_two_add_four]
  have he1 := eta_half_ne_zero τ; have he4 := eta_two_ne_zero τ
  have he6 := eta_three_ne_zero τ; have he12 := eta_six_ne_zero τ
  set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
  set e3 := ModularForm.eta (3 * (τ : ℂ) / 2); set e4 := ModularForm.eta (2 * (τ : ℂ))
  set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
  rw [show e3 ^ 2 / e6 * (e2 ^ 2 * e3 * e12 / (e1 * e4 * e6)) =
      (e12 / e4) * (e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)) by field_simp [he1, he4, he6], ← hAB2]
  field_simp [he4, he6, he12]

private lemma theta12_zero_add_six_mul_two_sub_four (τ : UpperHalfPlane) :
    (theta12 0 τ + theta12 6 τ) * (theta12 2 τ - theta12 4 τ) =
      (ModularForm.eta (2 * (τ : ℂ))) ^ 2 -
        (ModularForm.eta (τ : ℂ)) ^ 2 * (ModularForm.eta (6 * (τ : ℂ))) ^ 4 /
          ((ModularForm.eta (2 * (τ : ℂ))) ^ 2 * (ModularForm.eta (3 * (τ : ℂ))) ^ 2) := by
  have h1 := theta12_zero_sub_six_mul_two_add_four τ
  have hv := cubic_eta_v_relation τ.coe_im_pos
  have he1 := eta_half_ne_zero τ; have he2 := eta_one_ne_zero τ
  have he3 := eta_three_halves_ne_zero τ; have he4 := eta_two_ne_zero τ
  have he6 := eta_three_ne_zero τ; have he12 := eta_six_ne_zero τ
  have hne : (theta12 0 τ - theta12 6 τ) * (theta12 2 τ + theta12 4 τ) ≠ 0 := by
    rw [theta12_zero_sub_six, theta12_two_add_four]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 he3) he6)
      (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 he2) he3) he12)
        (mul_ne_zero (mul_ne_zero he1 he4) he6))
  apply mul_left_cancel₀ hne
  rw [show (theta12 0 τ - theta12 6 τ) * (theta12 2 τ + theta12 4 τ) *
      ((theta12 0 τ + theta12 6 τ) * (theta12 2 τ - theta12 4 τ)) =
      (theta12 0 τ ^ 2 - theta12 6 τ ^ 2) * (theta12 2 τ ^ 2 - theta12 4 τ ^ 2) by ring,
    theta12_zero_sq_sub_six_sq, theta12_two_sq_sub_four_sq, h1]
  set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
  set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
  rw [show (e4 ^ 2 + e2 ^ 2 * e12 ^ 4 / (e4 ^ 2 * e6 ^ 2)) *
      (e4 ^ 2 - e2 ^ 2 * e12 ^ 4 / (e4 ^ 2 * e6 ^ 2)) =
      e4 ^ 4 - (e2 ^ 2 * e12 ^ 4 / (e4 ^ 2 * e6 ^ 2)) ^ 2 by ring,
    show e4 ^ 4 - (e2 ^ 2 * e12 ^ 4 / (e4 ^ 2 * e6 ^ 2)) ^ 2 = e2 * e6 ^ 5 / (e4 * e12) by
      linear_combination hv]
  field_simp [he4, he12]

/-- Quadratic theta identity $\theta_{12}(0; \tau)\theta_{12}(2; \tau) -
\theta_{12}(4; \tau)\theta_{12}(6; \tau) = \eta(2\tau)^2$. -/
theorem theta12_quad_A (τ : UpperHalfPlane) :
    theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ =
      (ModularForm.eta (2 * (τ : ℂ))) ^ 2 := by
  linear_combination
    (theta12_zero_sub_six_mul_two_add_four τ + theta12_zero_add_six_mul_two_sub_four τ) / 2

/-- Quadratic theta identity $\theta_{12}(0; \tau)\theta_{12}(4; \tau) -
\theta_{12}(2; \tau)\theta_{12}(6; \tau) = \eta(\tau)^2 \eta(6\tau)^4 /
(\eta(2\tau)^2 \eta(3\tau)^2)$. -/
theorem theta12_quad_B (τ : UpperHalfPlane) :
    theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ =
      (ModularForm.eta (τ : ℂ)) ^ 2 * (ModularForm.eta (6 * (τ : ℂ))) ^ 4 /
        ((ModularForm.eta (2 * (τ : ℂ))) ^ 2 * (ModularForm.eta (3 * (τ : ℂ))) ^ 2) := by
  linear_combination
    (theta12_zero_sub_six_mul_two_add_four τ - theta12_zero_add_six_mul_two_sub_four τ) / 2

/-- Twisted-sector quadratic theta sum identity:
$(\theta_{12}(0; \tau) + \theta_{12}(6; \tau))(\theta_{12}(1; \tau) + \theta_{12}(5; \tau)) -
2 \theta_{12}(3; \tau)(\theta_{12}(2; \tau) + \theta_{12}(4; \tau)) = \eta(\tau/2)^2$. -/
theorem theta12_omega0_sum (τ : UpperHalfPlane) :
    (theta12 0 τ + theta12 6 τ) * (theta12 1 τ + theta12 5 τ) -
        2 * theta12 3 τ * (theta12 2 τ + theta12 4 τ) =
      (ModularForm.eta ((τ : ℂ) / 2)) ^ 2 := by
  obtain ⟨hAB1, hAB2, _⟩ := cubic_eta_AB_at_half τ
  have hv := cubic_eta_v_relation τ.coe_im_pos
  rw [theta12_zero_add_six, theta12_one_add_five, theta12_three, theta12_two_add_four]
  have he1 := eta_half_ne_zero τ; have he2 := eta_one_ne_zero τ
  have he3 := eta_three_halves_ne_zero τ; have he4 := eta_two_ne_zero τ
  have he6 := eta_three_ne_zero τ; have he12 := eta_six_ne_zero τ
  set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
  set e3 := ModularForm.eta (3 * (τ : ℂ) / 2); set e4 := ModularForm.eta (2 * (τ : ℂ))
  set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
  set A := e4 ^ 3 / e12; set B := e2 ^ 2 * e12 ^ 3 / (e4 * e6 ^ 2)
  set p := e1 ^ 3 / e3; set r := e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)
  have hterm1 : e6 ^ 5 / (e3 ^ 2 * e12 ^ 2) * (e4 * e6 ^ 2 / (e2 * e12)) =
      (e6 ^ 2 / (e2 ^ 2 * e3 ^ 2)) * (A ^ 2 - B ^ 2) := by
    have hABsq : A ^ 2 - B ^ 2 = (e4 ^ 2 / e12 ^ 2) *
        (e4 ^ 4 - (e2 ^ 2 * e12 ^ 4 / (e4 ^ 2 * e6 ^ 2)) ^ 2) := by
      simp only [A, B]; field_simp [he4, he6, he12]
    rw [hABsq, show e4 ^ 4 - (e2 ^ 2 * e12 ^ 4 / (e4 ^ 2 * e6 ^ 2)) ^ 2 =
        e2 * e6 ^ 5 / (e4 * e12) by linear_combination hv]
    field_simp [he2, he3, he4, he6, he12]
  have hterm2 : 2 * (e12 ^ 2 / e6) * (e2 ^ 2 * e3 * e12 / (e1 * e4 * e6)) =
      2 * (e6 ^ 2 / (e2 ^ 2 * e3 ^ 2)) * r * B := by
    simp only [r, B]; field_simp [he1, he2, he3, he4, he6]
  rw [hterm1, hterm2]
  calc (e6 ^ 2 / (e2 ^ 2 * e3 ^ 2)) * (A ^ 2 - B ^ 2) -
          2 * (e6 ^ 2 / (e2 ^ 2 * e3 ^ 2)) * r * B
      = (e6 ^ 2 / (e2 ^ 2 * e3 ^ 2)) * (p * r) := by rw [← hAB2, ← hAB1]; ring
    _ = e1 ^ 2 := by simp only [p, r]; field_simp [he1, he2, he3, he6]

/-- Twisted-sector quadratic theta difference identity:
$(\theta_{12}(0; \tau) - \theta_{12}(6; \tau))(\theta_{12}(1; \tau) + \theta_{12}(5; \tau)) +
2 \theta_{12}(3; \tau)(\theta_{12}(2; \tau) - \theta_{12}(4; \tau)) =
\eta(\tau)^6 / (\eta(\tau/2)^2 \eta(2\tau)^2)$. -/
theorem theta12_omega0_diff (τ : UpperHalfPlane) :
    (theta12 0 τ - theta12 6 τ) * (theta12 1 τ + theta12 5 τ) +
        2 * theta12 3 τ * (theta12 2 τ - theta12 4 τ) =
      (ModularForm.eta (τ : ℂ)) ^ 6 /
        ((ModularForm.eta ((τ : ℂ) / 2)) ^ 2 * (ModularForm.eta (2 * (τ : ℂ))) ^ 2) := by
  obtain ⟨_, hAB2, hAB3⟩ := cubic_eta_AB_at_half τ
  rw [theta12_zero_sub_six, theta12_one_add_five, theta12_three, theta12_two_sub_four]
  have he1 := eta_half_ne_zero τ; have he2 := eta_one_ne_zero τ
  have he3 := eta_three_halves_ne_zero τ; have he4 := eta_two_ne_zero τ
  have he6 := eta_three_ne_zero τ; have he12 := eta_six_ne_zero τ
  set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
  set e3 := ModularForm.eta (3 * (τ : ℂ) / 2); set e4 := ModularForm.eta (2 * (τ : ℂ))
  set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
  set A := e4 ^ 3 / e12; set B := e2 ^ 2 * e12 ^ 3 / (e4 * e6 ^ 2)
  set p := e1 ^ 3 / e3; set r := e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)
  have hterm1 : e3 ^ 2 / e6 * (e4 * e6 ^ 2 / (e2 * e12)) =
      (e1 * e4 * e6 ^ 3 / (e2 ^ 3 * e3 * e12)) * r := by
    simp only [r]; field_simp [he1, he2, he3, he6, he12]
  have hterm2 : 2 * (e12 ^ 2 / e6) * (e1 * e6 ^ 2 / (e2 * e3)) =
      (e1 * e4 * e6 ^ 3 / (e2 ^ 3 * e3 * e12)) * (2 * B) := by
    simp only [B]; field_simp [he1, he2, he3, he4, he6, he12]
  have hAp_ne : A * p ≠ 0 :=
    mul_ne_zero (div_ne_zero (pow_ne_zero 3 he4) he12) (div_ne_zero (pow_ne_zero 3 he1) he3)
  have hA3B : A + 3 * B = e2 ^ 9 * e3 * e12 / (e1 ^ 3 * e4 ^ 3 * e6 ^ 3) := by
    have hdiv : A + 3 * B = (e2 ^ 9 / e6 ^ 3) / (A * p) :=
      eq_div_of_mul_eq hAp_ne (by rw [mul_comm]; exact hAB3.symm)
    rw [hdiv]; simp only [A, p]; field_simp [he1, he3, he4, he6, he12]
  rw [hterm1, hterm2]
  calc (e1 * e4 * e6 ^ 3 / (e2 ^ 3 * e3 * e12)) * r +
          (e1 * e4 * e6 ^ 3 / (e2 ^ 3 * e3 * e12)) * (2 * B)
      = (e1 * e4 * e6 ^ 3 / (e2 ^ 3 * e3 * e12)) * (A + 3 * B) := by rw [← hAB2]; ring
    _ = e2 ^ 6 / (e1 ^ 2 * e4 ^ 2) := by rw [hA3B]; field_simp [he1, he2, he3, he4, he6, he12]

end QuadraticThetaIdentities

/-! ### Part 3: `IsStringFunctionFamily` Verification for Level-$2$ Dominant Weights -/

section StringFunctionFamilies

private noncomputable def liftA3Level2Family
    (f : UpperHalfPlane → (Fin 3 → ℚ) → ℂ)
    (lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ)) (τ : UpperHalfPlane) : ℂ :=
  let _ := Classical.propDecidable
  if lam.level = 2 ∧ lam.finitePart ∈ AffineKacMoody.finiteWeightLattice a3Base then
    f τ lam.finitePart
  else 0

private lemma liftA3Level2Family_apply_zero
    (f : UpperHalfPlane → (Fin 3 → ℚ) → ℂ)
    {lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ)}
    (hlev : lam.level = 2)
    (hwt : lam.finitePart ∈ AffineKacMoody.finiteWeightLattice a3Base)
    (τ : UpperHalfPlane) :
    liftA3Level2Family f lam τ = f τ lam.finitePart := by
  have hcond : lam.level = 2 ∧ lam.finitePart ∈ AffineKacMoody.finiteWeightLattice a3Base :=
    ⟨hlev, hwt⟩
  simp only [liftA3Level2Family, hcond, and_self, ↓reduceIte]

private lemma liftA3Level2Family_core
    (f : UpperHalfPlane → (Fin 3 → ℚ) → ℂ)
    (hper : ∀ τ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base →
      f τ (v + (2 : ℤ) • γ) = f τ v) :
    (∀ lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ),
      (lam.level ≠ 2 ∨ lam.finitePart ∉ AffineKacMoody.finiteWeightLattice a3Base) →
        ∀ τ : UpperHalfPlane, liftA3Level2Family f lam τ = 0) ∧
    (∀ (lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ)) (a : ℚ) (τ : UpperHalfPlane),
      liftA3Level2Family f ⟨lam.finitePart, lam.level, a⟩ τ =
        liftA3Level2Family f lam τ) ∧
    (∀ (lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ)) (γ : Fin 3 → ℚ),
      γ ∈ AffineKacMoody.longRootSublattice a3Base → ∀ τ : UpperHalfPlane,
        liftA3Level2Family f ⟨lam.finitePart + (2 : ℤ) • γ, lam.level, lam.nullCoord⟩ τ =
          liftA3Level2Family f lam τ) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro lam hor τ
    have hnot : ¬ (lam.level = 2 ∧ lam.finitePart ∈ AffineKacMoody.finiteWeightLattice a3Base) := by
      rintro ⟨h1, h2⟩; rcases hor with h | h <;> [exact h h1; exact h h2]
    simp only [liftA3Level2Family, hnot, ↓reduceIte]
  · intro lam a τ
    rfl
  · intro lam γ hγ τ
    have hγ_wt : (2 : ℤ) • γ ∈ AffineKacMoody.finiteWeightLattice a3Base :=
      zsmul_mem (AffineKacMoody.finiteRootLattice_le_finiteWeightLattice a3Base
        (AffineKacMoody.longRootSublattice_le_finiteRootLattice a3Base hγ)) 2
    have hiff : lam.finitePart + (2 : ℤ) • γ ∈ AffineKacMoody.finiteWeightLattice a3Base ↔
        lam.finitePart ∈ AffineKacMoody.finiteWeightLattice a3Base :=
      ⟨fun h ↦ by simpa using sub_mem h hγ_wt, fun h ↦ add_mem h hγ_wt⟩
    simp only [liftA3Level2Family, hiff, hper τ lam.finitePart γ hγ]
    split_ifs <;> rfl

private lemma isStringFunctionFamily_liftEvenCoset
    (c₀ c₁ c₂ : UpperHalfPlane → ℂ) (Λ : AffineKacMoody.AffineWeight (Fin 3 → ℚ))
    (hK : ∀ (τ : UpperHalfPlane) (η : a3Base.support → ℂ),
      a3ThetaKernel (a3EvenCosetCoeff (c₀ τ) (c₁ τ) (c₂ τ)) ![2, 1, 0] τ *
          AffineKacMoody.weylKacNumerator a3Base 2 a3Weight2000 τ η +
        a3ThetaKernel (a3EvenCosetCoeff (c₀ τ) (c₁ τ) (c₂ τ)) ![4, 1, 0] τ *
          AffineKacMoody.weylKacNumerator a3Base 2 a3Weight0020 τ η +
        a3ThetaKernel (a3EvenCosetCoeff (c₀ τ) (c₁ τ) (c₂ τ)) ![3, 2, 0] τ *
          AffineKacMoody.weylKacNumerator a3Base 2 a3Weight0101 τ η =
        AffineKacMoody.weylKacNumerator a3Base 2 Λ τ η) :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) Λ
      (liftA3Level2Family fun τ ↦ a3EvenCosetCoeff (c₀ τ) (c₁ τ) (c₂ τ)) := by
  have hcore := liftA3Level2Family_core (fun τ ↦ a3EvenCosetCoeff (c₀ τ) (c₁ τ) (c₂ τ))
    (fun τ v γ hγ ↦ a3EvenCosetCoeff_periodic _ _ _ v hγ)
  rw [AffineKacMoody.isStringFunctionFamily_def]
  refine ⟨hcore.1, hcore.2.1, hcore.2.2, fun τ η ↦ ?_⟩
  rw [Finset.sum_congr rfl fun q _ ↦ by
      rw [liftA3Level2Family_apply_zero _ rfl (Quotient.out q).2],
    weylKacDenominator_mul_sum_even_coset τ η (a3EvenCosetCoeff (c₀ τ) (c₁ τ) (c₂ τ))
      (fun v γ hγ ↦ a3EvenCosetCoeff_periodic _ _ _ v hγ)
      (fun w v ↦ a3EvenCosetCoeff_weyl _ _ _ w v)
      (fun v _ hv ↦ a3EvenCosetCoeff_support _ _ _ hv)]
  exact hK τ η

private lemma isStringFunctionFamily_liftOmega0Coset
    (d₀ d₁ : UpperHalfPlane → ℂ) (Λ : AffineKacMoody.AffineWeight (Fin 3 → ℚ))
    (hK : ∀ (τ : UpperHalfPlane) (η : a3Base.support → ℂ),
      a3ThetaKernel (a3Omega0CosetCoeff (d₀ τ) (d₁ τ)) ![5 / 2, 3 / 2, -1 / 2] τ *
          AffineKacMoody.weylKacNumerator a3Base 2 a3Weight1100 τ η +
        a3ThetaKernel (a3Omega0CosetCoeff (d₀ τ) (d₁ τ)) ![7 / 2, 3 / 2, 1 / 2] τ *
          AffineKacMoody.weylKacNumerator a3Base 2 a3Weight0011 τ η =
        AffineKacMoody.weylKacNumerator a3Base 2 Λ τ η) :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) Λ
      (liftA3Level2Family fun τ ↦ a3Omega0CosetCoeff (d₀ τ) (d₁ τ)) := by
  have hcore := liftA3Level2Family_core (fun τ ↦ a3Omega0CosetCoeff (d₀ τ) (d₁ τ))
    (fun τ v γ hγ ↦ a3Omega0CosetCoeff_periodic _ _ v hγ)
  rw [AffineKacMoody.isStringFunctionFamily_def]
  refine ⟨hcore.1, hcore.2.1, hcore.2.2, fun τ η ↦ ?_⟩
  rw [Finset.sum_congr rfl fun q _ ↦ by
      rw [liftA3Level2Family_apply_zero _ rfl (Quotient.out q).2],
    weylKacDenominator_mul_sum_omega0_coset τ η (a3Omega0CosetCoeff (d₀ τ) (d₁ τ))
      (fun v γ hγ ↦ a3Omega0CosetCoeff_periodic _ _ v hγ)
      (fun w v ↦ a3Omega0CosetCoeff_weyl _ _ w v)
      (fun v _ hv ↦ a3Omega0CosetCoeff_support _ _ hv)]
  exact hK τ η

private lemma even_kernels_linear_eval (c₀ c₁ c₂ : ℂ) (τ : UpperHalfPlane) :
    let c := a3EvenCosetCoeff c₀ c₁ c₂
    let e2 := ModularForm.eta (τ : ℂ)
    let e4 := ModularForm.eta (2 * (τ : ℂ))
    a3ThetaKernel c ![2, 1, 0] τ - a3ThetaKernel c ![4, 1, 0] τ =
      (c₀ - c₁) * (e2 * e4 ^ 2) ∧
    a3ThetaKernel c ![2, 1, 0] τ + a3ThetaKernel c ![4, 1, 0] τ =
      e2 ^ 3 * ((c₀ + c₁) * bSl4_0101_0101 τ - 2 * c₂ * bSl4_0101_2000 τ) ∧
    a3ThetaKernel c ![3, 2, 0] τ =
      e2 ^ 3 * (-(c₀ + c₁) * bSl4_2000_0101 τ + c₂ * bSl4_2000_sum τ) := by
  have hper : ∀ v γ, γ ∈ AffineKacMoody.longRootSublattice a3Base →
      a3EvenCosetCoeff c₀ c₁ c₂ (v + (2 : ℤ) • γ) = a3EvenCosetCoeff c₀ c₁ c₂ v :=
    fun v γ hγ ↦ a3EvenCosetCoeff_periodic c₀ c₁ c₂ v hγ
  have hweyl : ∀ (w : a3RootPairing.weylGroup) v,
      a3EvenCosetCoeff c₀ c₁ c₂ (w • v) = a3EvenCosetCoeff c₀ c₁ c₂ v :=
    fun w v ↦ a3EvenCosetCoeff_weyl c₀ c₁ c₂ w v
  have hK1 := a3ThetaKernel_2000 hper hweyl τ
  have hK2 := a3ThetaKernel_0020 hper hweyl τ
  have hK3 := a3ThetaKernel_0101 hper hweyl τ
  simp only [a3EvenCosetCoeff_zero, a3EvenCosetCoeff_two_zero_zero,
    a3EvenCosetCoeff_one_one_zero] at hK1 hK2 hK3
  have he2 := eta_one_ne_zero τ; have he4 := eta_two_ne_zero τ
  have he6 := eta_three_ne_zero τ; have he12 := eta_six_ne_zero τ
  have hA := theta12_quad_A τ; have hB := theta12_quad_B τ
  have hC := theta12_zero_sq_sub_six_sq τ; have hD := theta12_two_sq_sub_four_sq τ
  have h1p5 := theta12_one_add_five τ; have h3 := theta12_three τ
  have hM11 : (theta12 1 τ + theta12 5 τ) *
      (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) =
      (ModularForm.eta (τ : ℂ)) ^ 3 * bSl4_0101_0101 τ := by
    rw [h1p5, hA, bSl4_0101_0101_def]
    set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
    set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
    field_simp [he2, he12]
  have hM12 : (theta12 1 τ + theta12 5 τ) *
        (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ) +
      2 * theta12 3 τ * (theta12 2 τ ^ 2 - theta12 4 τ ^ 2) =
      (ModularForm.eta (τ : ℂ)) ^ 3 * bSl4_0101_2000 τ := by
    rw [h1p5, hB, h3, hD, bSl4_0101_2000_def]
    set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
    set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
    field_simp [he2, he4, he6, he12]; ring
  have hM21 : theta12 3 τ * (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ) =
      (ModularForm.eta (τ : ℂ)) ^ 3 * bSl4_2000_0101 τ := by
    rw [h3, hA, bSl4_2000_0101_def]
    set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
    set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
    field_simp [he2, he6]
  have hM22 : (theta12 1 τ + theta12 5 τ) * (theta12 0 τ ^ 2 - theta12 6 τ ^ 2) -
      2 * theta12 3 τ * (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ) =
      (ModularForm.eta (τ : ℂ)) ^ 3 * bSl4_2000_sum τ := by
    rw [h1p5, hC, h3, hB, bSl4_2000_sum_alt τ.coe_im_pos]
    set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
    set e6 := ModularForm.eta (3 * (τ : ℂ)); set e12 := ModularForm.eta (6 * (τ : ℂ))
    field_simp [he2, he4, he6, he12]
  refine ⟨?_, ?_, ?_⟩
  · rw [hK1, hK2]
    calc _ = (c₀ - c₁) * ((theta12 1 τ - theta12 5 τ) *
              (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ)) := by ring
      _ = _ := by rw [theta12_one_sub_five, hA]
  · rw [hK1, hK2]
    calc _ = (c₀ + c₁) * ((theta12 1 τ + theta12 5 τ) *
              (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ)) -
            2 * c₂ * ((theta12 1 τ + theta12 5 τ) *
              (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ) +
              2 * theta12 3 τ * (theta12 2 τ ^ 2 - theta12 4 τ ^ 2)) := by ring
      _ = _ := by rw [hM11, hM12]; ring
  · rw [hK3]
    calc _ = -(c₀ + c₁) * (theta12 3 τ *
              (theta12 0 τ * theta12 2 τ - theta12 4 τ * theta12 6 τ)) +
            c₂ * ((theta12 1 τ + theta12 5 τ) * (theta12 0 τ ^ 2 - theta12 6 τ ^ 2) -
              2 * theta12 3 τ * (theta12 0 τ * theta12 4 τ - theta12 2 τ * theta12 6 τ)) := by ring
      _ = _ := by rw [hM21, hM22]; ring

private lemma omega0_kernels_linear_eval (d₀ d₁ : ℂ) (τ : UpperHalfPlane) :
    let c := a3Omega0CosetCoeff d₀ d₁
    let e1 := ModularForm.eta ((τ : ℂ) / 2)
    let e2 := ModularForm.eta (τ : ℂ)
    let e4 := ModularForm.eta (2 * (τ : ℂ))
    a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ + a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ =
      e2 * (d₀ + d₁) * e1 ^ 2 ∧
    a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ - a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ =
      e2 * (d₀ - d₁) * (e2 ^ 6 / (e1 ^ 2 * e4 ^ 2)) := by
  have hK1 := a3ThetaKernel_1100 (fun v γ hγ ↦ a3Omega0CosetCoeff_periodic d₀ d₁ v hγ)
    (fun w v ↦ a3Omega0CosetCoeff_weyl d₀ d₁ w v) τ
  have hK2 := a3ThetaKernel_0011 (fun v γ hγ ↦ a3Omega0CosetCoeff_periodic d₀ d₁ v hγ)
    (fun w v ↦ a3Omega0CosetCoeff_weyl d₀ d₁ w v) τ
  simp only [a3Omega0CosetCoeff_omega0, a3Omega0CosetCoeff_three_half] at hK1 hK2
  refine ⟨?_, ?_⟩
  · rw [hK1, hK2]
    calc _ = (theta12 1 τ - theta12 5 τ) * (d₀ + d₁) *
              ((theta12 0 τ + theta12 6 τ) * (theta12 1 τ + theta12 5 τ) -
                2 * theta12 3 τ * (theta12 2 τ + theta12 4 τ)) := by ring
      _ = _ := by rw [theta12_one_sub_five, theta12_omega0_sum]
  · rw [hK1, hK2]
    calc _ = (theta12 1 τ - theta12 5 τ) * (d₀ - d₁) *
              ((theta12 0 τ - theta12 6 τ) * (theta12 1 τ + theta12 5 τ) +
                2 * theta12 3 τ * (theta12 2 τ - theta12 4 τ)) := by ring
      _ = _ := by rw [theta12_one_sub_five, theta12_omega0_diff]

private lemma isStringFunctionFamily_a3Weight2000 :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) a3Weight2000
      (liftA3Level2Family fun τ ↦ a3EvenCosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0020 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0101 τ)) := by
  refine isStringFunctionFamily_liftEvenCoset _ _ _ a3Weight2000 fun τ η ↦ ?_
  set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
  set c := a3EvenCosetCoeff (e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ)
    (e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ) (e2 ^ (-3 : ℤ) * bSl4_2000_0101 τ)
  obtain ⟨hdiff, hsum, h0101⟩ := even_kernels_linear_eval
    (e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ) (e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ)
    (e2 ^ (-3 : ℤ) * bSl4_2000_0101 τ) τ
  have he2 : e2 ≠ 0 := eta_one_ne_zero τ; have he4 : e4 ≠ 0 := eta_two_ne_zero τ
  have hinv3 : e2 ^ 3 * e2 ^ (-3 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ he2]; simp
  have hdiff1 : a3ThetaKernel c ![2, 1, 0] τ - a3ThetaKernel c ![4, 1, 0] τ = 1 := by
    rw [hdiff, ← mul_sub, bSl4_2000_2000_sub_0020, bSl4_2000_diff_def]
    calc e2 ^ (-3 : ℤ) * (e2 ^ 2 / e4 ^ 2) * (e2 * e4 ^ 2)
        = (e2 ^ 3 * e2 ^ (-3 : ℤ)) * (e4 ^ 2 / e4 ^ 2) := by ring
      _ = 1 := by rw [hinv3, div_self (pow_ne_zero 2 he4), mul_one]
  have hsum1 : a3ThetaKernel c ![2, 1, 0] τ + a3ThetaKernel c ![4, 1, 0] τ = 1 := by
    rw [hsum, ← mul_add, bSl4_2000_2000_add_0020]
    calc _ = (e2 ^ 3 * e2 ^ (-3 : ℤ)) * (bSl4_2000_sum τ * bSl4_0101_0101 τ -
                2 * bSl4_2000_0101 τ * bSl4_0101_2000 τ) := by ring
      _ = 1 := by rw [hinv3, bSl4_even_det_eq_one τ.coe_im_pos, one_mul]
  have hK1 : a3ThetaKernel c ![2, 1, 0] τ = 1 := by linear_combination (hsum1 + hdiff1) / 2
  have hK2 : a3ThetaKernel c ![4, 1, 0] τ = 0 := by linear_combination (hsum1 - hdiff1) / 2
  have hK3 : a3ThetaKernel c ![3, 2, 0] τ = 0 := by
    rw [h0101, ← mul_add, bSl4_2000_2000_add_0020]; ring
  rw [hK1, hK2, hK3]; simp

private lemma isStringFunctionFamily_a3Weight0020 :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) a3Weight0020
      (liftA3Level2Family fun τ ↦ a3EvenCosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0020 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0101 τ)) := by
  refine isStringFunctionFamily_liftEvenCoset _ _ _ a3Weight0020 fun τ η ↦ ?_
  set e2 := ModularForm.eta (τ : ℂ); set e4 := ModularForm.eta (2 * (τ : ℂ))
  set c := a3EvenCosetCoeff (e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ)
    (e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ) (e2 ^ (-3 : ℤ) * bSl4_2000_0101 τ)
  obtain ⟨hdiff, hsum, h0101⟩ := even_kernels_linear_eval
    (e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ) (e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ)
    (e2 ^ (-3 : ℤ) * bSl4_2000_0101 τ) τ
  have he2 : e2 ≠ 0 := eta_one_ne_zero τ; have he4 : e4 ≠ 0 := eta_two_ne_zero τ
  have hinv3 : e2 ^ 3 * e2 ^ (-3 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ he2]; simp
  have hdiff1 : a3ThetaKernel c ![2, 1, 0] τ - a3ThetaKernel c ![4, 1, 0] τ = -1 := by
    rw [hdiff, show e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ - e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ =
        -(e2 ^ (-3 : ℤ) * (bSl4_2000_2000 τ - bSl4_2000_0020 τ)) by ring,
      bSl4_2000_2000_sub_0020, bSl4_2000_diff_def]
    calc -(e2 ^ (-3 : ℤ) * (e2 ^ 2 / e4 ^ 2)) * (e2 * e4 ^ 2)
        = -((e2 ^ 3 * e2 ^ (-3 : ℤ)) * (e4 ^ 2 / e4 ^ 2)) := by ring
      _ = -1 := by rw [hinv3, div_self (pow_ne_zero 2 he4), mul_one]
  have hsum1 : a3ThetaKernel c ![2, 1, 0] τ + a3ThetaKernel c ![4, 1, 0] τ = 1 := by
    rw [hsum, show e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ + e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ =
        e2 ^ (-3 : ℤ) * (bSl4_2000_2000 τ + bSl4_2000_0020 τ) by ring,
      bSl4_2000_2000_add_0020]
    calc _ = (e2 ^ 3 * e2 ^ (-3 : ℤ)) * (bSl4_2000_sum τ * bSl4_0101_0101 τ -
                2 * bSl4_2000_0101 τ * bSl4_0101_2000 τ) := by ring
      _ = 1 := by rw [hinv3, bSl4_even_det_eq_one τ.coe_im_pos, one_mul]
  have hK1 : a3ThetaKernel c ![2, 1, 0] τ = 0 := by linear_combination (hsum1 + hdiff1) / 2
  have hK2 : a3ThetaKernel c ![4, 1, 0] τ = 1 := by linear_combination (hsum1 - hdiff1) / 2
  have hK3 : a3ThetaKernel c ![3, 2, 0] τ = 0 := by
    rw [h0101, show e2 ^ (-3 : ℤ) * bSl4_2000_0020 τ + e2 ^ (-3 : ℤ) * bSl4_2000_2000 τ =
        e2 ^ (-3 : ℤ) * (bSl4_2000_2000 τ + bSl4_2000_0020 τ) by ring,
      bSl4_2000_2000_add_0020]; ring
  rw [hK1, hK2, hK3]; simp

private lemma isStringFunctionFamily_a3Weight0101 :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) a3Weight0101
      (liftA3Level2Family fun τ ↦ a3EvenCosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_0101 τ)) := by
  refine isStringFunctionFamily_liftEvenCoset _ _ _ a3Weight0101 fun τ η ↦ ?_
  set e2 := ModularForm.eta (τ : ℂ)
  set c := a3EvenCosetCoeff (e2 ^ (-3 : ℤ) * bSl4_0101_2000 τ)
    (e2 ^ (-3 : ℤ) * bSl4_0101_2000 τ) (e2 ^ (-3 : ℤ) * bSl4_0101_0101 τ)
  obtain ⟨hdiff, hsum, h0101⟩ := even_kernels_linear_eval
    (e2 ^ (-3 : ℤ) * bSl4_0101_2000 τ) (e2 ^ (-3 : ℤ) * bSl4_0101_2000 τ)
    (e2 ^ (-3 : ℤ) * bSl4_0101_0101 τ) τ
  have he2 : e2 ≠ 0 := eta_one_ne_zero τ
  have hinv3 : e2 ^ 3 * e2 ^ (-3 : ℤ) = 1 := by rw [← zpow_natCast, ← zpow_add₀ he2]; simp
  have hdiff0 : a3ThetaKernel c ![2, 1, 0] τ - a3ThetaKernel c ![4, 1, 0] τ = 0 := by
    rw [hdiff]; ring
  have hsum0 : a3ThetaKernel c ![2, 1, 0] τ + a3ThetaKernel c ![4, 1, 0] τ = 0 := by
    rw [hsum]; ring
  have hK1 : a3ThetaKernel c ![2, 1, 0] τ = 0 := by linear_combination (hsum0 + hdiff0) / 2
  have hK2 : a3ThetaKernel c ![4, 1, 0] τ = 0 := by linear_combination (hsum0 - hdiff0) / 2
  have hK3 : a3ThetaKernel c ![3, 2, 0] τ = 1 := by
    rw [h0101]
    calc _ = (e2 ^ 3 * e2 ^ (-3 : ℤ)) * (bSl4_2000_sum τ * bSl4_0101_0101 τ -
                2 * bSl4_2000_0101 τ * bSl4_0101_2000 τ) := by ring
      _ = 1 := by rw [hinv3, bSl4_even_det_eq_one τ.coe_im_pos, one_mul]
  rw [hK1, hK2, hK3]; simp

private lemma isStringFunctionFamily_a3Weight1100 :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) a3Weight1100
      (liftA3Level2Family fun τ ↦ a3Omega0CosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ)) := by
  refine isStringFunctionFamily_liftOmega0Coset _ _ a3Weight1100 fun τ η ↦ ?_
  set c := a3Omega0CosetCoeff ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ)
    ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ)
  obtain ⟨hsum, hdiff⟩ := omega0_kernels_linear_eval
    ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ)
    ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ) τ
  have he1 := eta_half_ne_zero τ; have he2 := eta_one_ne_zero τ; have he4 := eta_two_ne_zero τ
  have hinv3 : (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) = ((ModularForm.eta (τ : ℂ)) ^ 3)⁻¹ := by
    simp [zpow_neg]
  have hsum1 : a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ +
      a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ = 1 := by
    rw [hsum, ← mul_add, bSl4_1100_sum_eq τ.coe_im_pos, hinv3]
    set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
    field_simp [he1, he2]
  have hdiff1 : a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ -
      a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ = 1 := by
    rw [hdiff, ← mul_sub, bSl4_1100_diff_eq τ.coe_im_pos, hinv3]
    set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
    set e4 := ModularForm.eta (2 * (τ : ℂ))
    field_simp [he1, he2, he4]
  have hK1 : a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ = 1 := by
    linear_combination (hsum1 + hdiff1) / 2
  have hK2 : a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ = 0 := by
    linear_combination (hsum1 - hdiff1) / 2
  rw [hK1, hK2]; simp

private lemma isStringFunctionFamily_a3Weight0011 :
    AffineKacMoody.IsStringFunctionFamily a3Base 2 (by omega) a3Weight0011
      (liftA3Level2Family fun τ ↦ a3Omega0CosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ)) := by
  refine isStringFunctionFamily_liftOmega0Coset _ _ a3Weight0011 fun τ η ↦ ?_
  set c := a3Omega0CosetCoeff ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ)
    ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ)
  obtain ⟨hsum, hdiff⟩ := omega0_kernels_linear_eval
    ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ)
    ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ) τ
  have he1 := eta_half_ne_zero τ; have he2 := eta_one_ne_zero τ; have he4 := eta_two_ne_zero τ
  have hinv3 : (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) = ((ModularForm.eta (τ : ℂ)) ^ 3)⁻¹ := by
    simp [zpow_neg]
  have hsum1 : a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ +
      a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ = 1 := by
    rw [hsum, show (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ +
        (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ =
        (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * (bSl4_1100_1100 τ + bSl4_1100_0011 τ) by ring,
      bSl4_1100_sum_eq τ.coe_im_pos, hinv3]
    set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
    field_simp [he1, he2]
  have hdiff1 : a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ -
      a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ = -1 := by
    rw [hdiff, show (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ -
        (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ =
        -((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * (bSl4_1100_1100 τ - bSl4_1100_0011 τ)) by ring,
      bSl4_1100_diff_eq τ.coe_im_pos, hinv3]
    set e1 := ModularForm.eta ((τ : ℂ) / 2); set e2 := ModularForm.eta (τ : ℂ)
    set e4 := ModularForm.eta (2 * (τ : ℂ))
    field_simp [he1, he2, he4]
  have hK1 : a3ThetaKernel c ![5 / 2, 3 / 2, -1 / 2] τ = 0 := by
    linear_combination (hsum1 + hdiff1) / 2
  have hK2 : a3ThetaKernel c ![7 / 2, 3 / 2, 1 / 2] τ = 1 := by
    linear_combination (hsum1 - hdiff1) / 2
  rw [hK1, hK2]; simp

end StringFunctionFamilies

/-! ### Part 4: Theorem `\ref{th:sl4strfun}`, Counterexample, and $S$-Transformations -/

section MainTheorems

private lemma stringFunction_a3Weight2000_eq :
    AffineKacMoody.stringFunction a3Base 2 a3Weight2000 =
      liftA3Level2Family fun τ ↦ a3EvenCosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0020 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0101 τ) :=
  AffineKacMoody.stringFunction_eq_of_isStringFunctionFamily a3Base
    isStringFunctionFamily_a3Weight2000

private lemma stringFunction_a3Weight0101_eq :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 =
      liftA3Level2Family fun τ ↦ a3EvenCosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_0101 τ) :=
  AffineKacMoody.stringFunction_eq_of_isStringFunctionFamily a3Base
    isStringFunctionFamily_a3Weight0101

private lemma stringFunction_a3Weight1100_eq :
    AffineKacMoody.stringFunction a3Base 2 a3Weight1100 =
      liftA3Level2Family fun τ ↦ a3Omega0CosetCoeff
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ)
        ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ) :=
  AffineKacMoody.stringFunction_eq_of_isStringFunctionFamily a3Base
    isStringFunctionFamily_a3Weight1100

/-- Explicit string function $c^{2000}_{2000}(\tau) = \eta(\tau)^{-3} b^{2000}_{2000}(\tau)$. -/
theorem stringFunction_a3_2000_2000 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight2000 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_2000 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight2000
  rw [stringFunction_a3Weight2000_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight2000_finitePart, a3EvenCosetCoeff_zero]

/-- Explicit string function $c^{2000}_{0020}(\tau) = \eta(\tau)^{-3} b^{2000}_{0020}(\tau)$. -/
theorem stringFunction_a3_2000_0020 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0020 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight0020
  rw [stringFunction_a3Weight2000_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight0020_finitePart, a3EvenCosetCoeff_two_zero_zero]

/-- Explicit string function sum $c^{2000}_{2000}(\tau) + c^{2000}_{0020}(\tau) =
\eta(\tau)^{-3} (b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau))$ (Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_2000_sum (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight2000 τ +
        AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_sum τ := by
  rw [stringFunction_a3_2000_2000, stringFunction_a3_2000_0020, ← mul_add, bSl4_2000_2000_add_0020]

/-- Explicit string function difference $c^{2000}_{2000}(\tau) - c^{2000}_{0020}(\tau) =
\eta(\tau)^{-3} (b^{2000}_{2000}(\tau) - b^{2000}_{0020}(\tau))$ (Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_2000_diff (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight2000 τ -
        AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_diff τ := by
  rw [stringFunction_a3_2000_2000, stringFunction_a3_2000_0020, ← mul_sub, bSl4_2000_2000_sub_0020]

/-- Explicit string function $c^{2000}_{0101}(\tau) = \eta(\tau)^{-3} b^{2000}_{0101}(\tau)$
(Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_2000_0101 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0101 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0101 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight0101
  rw [stringFunction_a3Weight2000_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight0101_finitePart, a3EvenCosetCoeff_one_one_zero]

/-- Explicit string function $c^{0101}_{2000}(\tau) = \eta(\tau)^{-3} b^{0101}_{2000}(\tau)$
(Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_0101_2000 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight2000 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight2000
  rw [stringFunction_a3Weight0101_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight2000_finitePart, a3EvenCosetCoeff_zero]

/-- Repaired string function $c^{0101}_{0020}(\tau) = \eta(\tau)^{-3} b^{0101}_{2000}(\tau)$
(Theorem `\ref{th:sl4strfun}`, repairing the printed typo $b^{0101}_{0002}$). -/
theorem stringFunction_a3_0101_0020 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight0020
  rw [stringFunction_a3Weight0101_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight0020_finitePart, a3EvenCosetCoeff_two_zero_zero]

/-- Symmetry $c^{0101}_{2000}(\tau) = c^{0101}_{0020}(\tau)$. -/
theorem stringFunction_a3_0101_2000_eq_0020 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight2000 τ =
      AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0020 τ := by
  rw [stringFunction_a3_0101_2000, stringFunction_a3_0101_0020]

/-- Vanishing of the misprinted string function $c^{0101}_{0002}(\tau) = 0$: the weight
`a3Weight0002` has finite part `(1, 1, 1)`, which does not belong to the $D_3$ root lattice. -/
theorem stringFunction_a3_0101_0002_eq_zero (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0002 τ = 0 := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight0002
  rw [stringFunction_a3Weight0101_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight0002_finitePart]
  refine a3EvenCosetCoeff_support _ _ _ ?_
  rw [mem_longRootSublattice_a3_iff]
  rintro ⟨n, hn, ⟨t, ht⟩⟩
  have h0 : n 0 = 1 := by have h := hn 0; simp at h; exact_mod_cast h.symm
  have h1 : n 1 = 1 := by have h := hn 1; simp at h; exact_mod_cast h.symm
  have h2 : n 2 = 1 := by have h := hn 2; simp at h; exact_mod_cast h.symm
  omega

/-- Universal counterexample to the printed typo $c^{0101}_{0002}(\tau) =
\eta(\tau)^{-3} b^{0101}_{2000}(\tau)$ in Section 2.4 (`Theorem \ref{th:sl4strfun}`). -/
theorem stringFunction_a3_0101_0002_ne_printed (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0002 τ ≠
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ := by
  rw [stringFunction_a3_0101_0002_eq_zero, bSl4_0101_2000_def]
  exact Ne.symm (mul_ne_zero (zpow_ne_zero (-3) (eta_one_ne_zero τ))
    (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (eta_six_ne_zero τ)))
      (mul_ne_zero (pow_ne_zero 2 (eta_one_ne_zero τ)) (eta_two_ne_zero τ))))

/-- Concrete counterexample at $\tau = i \in \mathbb{H}$ to the printed typo
$c^{0101}_{0002}(\tau) = \eta(\tau)^{-3} b^{0101}_{2000}(\tau)$ in Section 2.4. -/
theorem stringFunction_a3_0101_0002_ne_printed_I :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0002 UpperHalfPlane.I ≠
      (ModularForm.eta (UpperHalfPlane.I : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 UpperHalfPlane.I :=
  stringFunction_a3_0101_0002_ne_printed UpperHalfPlane.I

/-- Explicit string function $c^{0101}_{0101}(\tau) = \eta(\tau)^{-3} b^{0101}_{0101}(\tau)$
(Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_0101_0101 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0101 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_0101 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight0101
  rw [stringFunction_a3Weight0101_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight0101_finitePart, a3EvenCosetCoeff_one_one_zero]

/-- Explicit string function $c^{1100}_{1100}(\tau) = \eta(\tau)^{-3} b^{1100}_{1100}(\tau)$
(Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_1100_1100 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight1100 a3Weight1100 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight1100
  rw [stringFunction_a3Weight1100_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight1100_finitePart, a3Omega0CosetCoeff_omega0]

/-- Explicit string function $c^{1100}_{0011}(\tau) = \eta(\tau)^{-3} b^{1100}_{0011}(\tau)$
(Theorem `\ref{th:sl4strfun}`). -/
theorem stringFunction_a3_1100_0011 (τ : UpperHalfPlane) :
    AffineKacMoody.stringFunction a3Base 2 a3Weight1100 a3Weight0011 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ := by
  have h := (AffineKacMoody.isIntegrableDominantWeight_def _ _ _).mp
    isIntegrableDominantWeight_a3Weight0011
  rw [stringFunction_a3Weight1100_eq, liftA3Level2Family_apply_zero _ h.2.1 h.2.2.2.1,
    a3Weight0011_finitePart, a3Omega0CosetCoeff_three_half]

/-- **Theorem `\ref{th:sl4strfun}`** (Bouwknegt–Chern–Han, Section 2.4): all seven explicit
Dedekind $\eta$-quotient expressions for the $(\widehat{\mathfrak{sl}}_4)_2$ string functions
$c^\Lambda_\lambda(\tau) = \eta(\tau)^{-3} b^\Lambda_\lambda(\tau)$, with the repaired weight
`a3Weight0020` in place of the printed typo $b^{0101}_{0002}$. -/
theorem theorem_sl4strfun (τ : UpperHalfPlane) :
    (AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight2000 τ +
        AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_sum τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight2000 τ -
        AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_diff τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight2000 a3Weight0101 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_2000_0101 τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight2000 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0020 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_2000 τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight0101 a3Weight0101 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_0101_0101 τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight1100 a3Weight1100 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_1100 τ) ∧
    (AffineKacMoody.stringFunction a3Base 2 a3Weight1100 a3Weight0011 τ =
      (ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * bSl4_1100_0011 τ) :=
  ⟨stringFunction_a3_2000_sum τ, stringFunction_a3_2000_diff τ, stringFunction_a3_2000_0101 τ,
   stringFunction_a3_0101_2000 τ, stringFunction_a3_0101_0020 τ, stringFunction_a3_0101_0101 τ,
   stringFunction_a3_1100_1100 τ, stringFunction_a3_1100_0011 τ⟩

/-! ### Parafermionic Characters `pf2Sl4Char` and Modular $S$-Transformations -/

/-- The $\mathrm{PF}_2(\mathfrak{sl}_4)$ parafermionic character
$b^\Lambda_\lambda(\tau) := \eta(\tau)^3 c^\Lambda_\lambda(\tau)$ defined directly from the
canonical $(\widehat{\mathfrak{sl}}_4)_2$ string function. -/
noncomputable def pf2Sl4Char (Λ lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ))
    (τ : UpperHalfPlane) : ℂ :=
  (ModularForm.eta (τ : ℂ)) ^ 3 * AffineKacMoody.stringFunction a3Base 2 Λ lam τ

/-- Unfolding lemma for `pf2Sl4Char`. -/
lemma pf2Sl4Char_def (Λ lam : AffineKacMoody.AffineWeight (Fin 3 → ℚ)) (τ : UpperHalfPlane) :
    pf2Sl4Char Λ lam τ =
      (ModularForm.eta (τ : ℂ)) ^ 3 * AffineKacMoody.stringFunction a3Base 2 Λ lam τ := by rfl

private lemma eta_cube_mul_zpow_neg_three (τ : UpperHalfPlane) (z : ℂ) :
    (ModularForm.eta (τ : ℂ)) ^ 3 * ((ModularForm.eta (τ : ℂ)) ^ (-3 : ℤ) * z) = z := by
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (eta_one_ne_zero τ)]; simp

/-- Identification `pf2Sl4Char a3Weight2000 a3Weight2000 τ = bSl4_2000_2000 τ`. -/
theorem pf2Sl4Char_eq_bSl4_2000_2000 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight2000 a3Weight2000 τ = bSl4_2000_2000 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_2000_2000, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight2000 a3Weight0020 τ = bSl4_2000_0020 τ`. -/
theorem pf2Sl4Char_eq_bSl4_2000_0020 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight2000 a3Weight0020 τ = bSl4_2000_0020 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_2000_0020, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight2000 a3Weight0101 τ = bSl4_2000_0101 τ`. -/
theorem pf2Sl4Char_eq_bSl4_2000_0101 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight2000 a3Weight0101 τ = bSl4_2000_0101 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_2000_0101, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight0101 a3Weight2000 τ = bSl4_0101_2000 τ`. -/
theorem pf2Sl4Char_eq_bSl4_0101_2000 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight0101 a3Weight2000 τ = bSl4_0101_2000 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_0101_2000, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight0101 a3Weight0020 τ = bSl4_0101_2000 τ`. -/
theorem pf2Sl4Char_eq_bSl4_0101_0020 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight0101 a3Weight0020 τ = bSl4_0101_2000 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_0101_0020, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight0101 a3Weight0101 τ = bSl4_0101_0101 τ`. -/
theorem pf2Sl4Char_eq_bSl4_0101_0101 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight0101 a3Weight0101 τ = bSl4_0101_0101 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_0101_0101, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight1100 a3Weight1100 τ = bSl4_1100_1100 τ`. -/
theorem pf2Sl4Char_eq_bSl4_1100_1100 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight1100 a3Weight1100 τ = bSl4_1100_1100 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_1100_1100, eta_cube_mul_zpow_neg_three]

/-- Identification `pf2Sl4Char a3Weight1100 a3Weight0011 τ = bSl4_1100_0011 τ`. -/
theorem pf2Sl4Char_eq_bSl4_1100_0011 (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight1100 a3Weight0011 τ = bSl4_1100_0011 τ := by
  rw [pf2Sl4Char_def, stringFunction_a3_1100_0011, eta_cube_mul_zpow_neg_three]

/-- Modular $S$-transformation (1 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_2000_diff_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight2000 a3Weight2000 τ' - pf2Sl4Char a3Weight2000 a3Weight0020 τ' =
      2 * (pf2Sl4Char a3Weight1100 a3Weight1100 τ + pf2Sl4Char a3Weight1100 a3Weight0011 τ) := by
  rw [pf2Sl4Char_eq_bSl4_2000_2000, pf2Sl4Char_eq_bSl4_2000_0020,
    pf2Sl4Char_eq_bSl4_1100_1100, pf2Sl4Char_eq_bSl4_1100_0011, hτ']
  exact bSl4_2000_diff_S_transform τ.coe_im_pos

/-- Modular $S$-transformation (2 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_2000_sum_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight2000 a3Weight2000 τ' + pf2Sl4Char a3Weight2000 a3Weight0020 τ' =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ +
          6 * pf2Sl4Char a3Weight2000 a3Weight0101 τ + 6 * pf2Sl4Char a3Weight0101 a3Weight0101 τ +
          2 * pf2Sl4Char a3Weight0101 a3Weight2000 τ) := by
  rw [pf2Sl4Char_eq_bSl4_2000_2000, pf2Sl4Char_eq_bSl4_2000_0020,
    pf2Sl4Char_eq_bSl4_2000_2000, pf2Sl4Char_eq_bSl4_2000_0020,
    pf2Sl4Char_eq_bSl4_2000_0101, pf2Sl4Char_eq_bSl4_0101_0101,
    pf2Sl4Char_eq_bSl4_0101_2000, hτ']
  exact bSl4_2000_sum_S_transform τ.coe_im_pos

/-- Modular $S$-transformation (3 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_0101_2000_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight0101 a3Weight2000 τ' =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ +
          6 * pf2Sl4Char a3Weight2000 a3Weight0101 τ - 3 * pf2Sl4Char a3Weight0101 a3Weight0101 τ -
          pf2Sl4Char a3Weight0101 a3Weight2000 τ) := by
  rw [pf2Sl4Char_eq_bSl4_0101_2000, pf2Sl4Char_eq_bSl4_2000_2000,
    pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_2000_0101,
    pf2Sl4Char_eq_bSl4_0101_0101, pf2Sl4Char_eq_bSl4_0101_2000, hτ']
  exact bSl4_0101_2000_S_transform τ.coe_im_pos

/-- Repaired companion to modular $S$-transformation (3 of 7) for `pf2Sl4Char` at weight
`a3Weight0020`. -/
theorem pf2Sl4Char_0101_0020_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight0101 a3Weight0020 τ' =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ +
          6 * pf2Sl4Char a3Weight2000 a3Weight0101 τ - 3 * pf2Sl4Char a3Weight0101 a3Weight0101 τ -
          pf2Sl4Char a3Weight0101 a3Weight2000 τ) := by
  rw [pf2Sl4Char_eq_bSl4_0101_0020, ← pf2Sl4Char_eq_bSl4_0101_2000]
  exact pf2Sl4Char_0101_2000_S_transform hτ'

/-- Vanishing of the misprinted parafermionic character $b^{0101}_{0002}(\tau) = 0$. -/
theorem pf2Sl4Char_0101_0002_eq_zero (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight0101 a3Weight0002 τ = 0 := by
  rw [pf2Sl4Char_def, stringFunction_a3_0101_0002_eq_zero, mul_zero]

/-- Universal counterexample to the printed equality $b^{0101}_{0002}(\tau) = b^{0101}_{2000}(\tau)$
in Section 2.4 (Theorem `\ref{th:sl4strfun}`). -/
theorem pf2Sl4Char_0101_0002_ne_printed (τ : UpperHalfPlane) :
    pf2Sl4Char a3Weight0101 a3Weight0002 τ ≠ bSl4_0101_2000 τ := by
  rw [pf2Sl4Char_0101_0002_eq_zero, bSl4_0101_2000_def]
  exact Ne.symm (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (eta_six_ne_zero τ)))
    (mul_ne_zero (pow_ne_zero 2 (eta_one_ne_zero τ)) (eta_two_ne_zero τ)))

/-- Concrete counterexample at $\tau = i \in \mathbb{H}$ to the printed equality
$b^{0101}_{0002}(\tau) = b^{0101}_{2000}(\tau)$ in Section 2.4. -/
theorem pf2Sl4Char_0101_0002_ne_printed_I :
    pf2Sl4Char a3Weight0101 a3Weight0002 UpperHalfPlane.I ≠ bSl4_0101_2000 UpperHalfPlane.I :=
  pf2Sl4Char_0101_0002_ne_printed UpperHalfPlane.I

/-- Universal counterexample to the printed modular $S$-transformation for
$b^{0101}_{0002}(-1/\tau)$ in Section 2.4 (proof of Theorem `\ref{th:sl4strfun}`). -/
theorem pf2Sl4Char_0101_0002_S_transform_ne_printed {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight0101 a3Weight0002 τ' ≠
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ +
          6 * pf2Sl4Char a3Weight2000 a3Weight0101 τ - 3 * pf2Sl4Char a3Weight0101 a3Weight0101 τ -
          pf2Sl4Char a3Weight0101 a3Weight2000 τ) := by
  rw [pf2Sl4Char_0101_0002_eq_zero, ← pf2Sl4Char_0101_2000_S_transform hτ',
    pf2Sl4Char_eq_bSl4_0101_2000, bSl4_0101_2000_def]
  exact Ne.symm (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 (eta_six_ne_zero τ')))
    (mul_ne_zero (pow_ne_zero 2 (eta_one_ne_zero τ')) (eta_two_ne_zero τ')))

/-- Concrete counterexample at $\tau = \tau' = i \in \mathbb{H}$ to the printed modular
$S$-transformation for $b^{0101}_{0002}(-1/\tau)$ in Section 2.4. -/
theorem pf2Sl4Char_0101_0002_S_transform_ne_printed_I :
    pf2Sl4Char a3Weight0101 a3Weight0002 UpperHalfPlane.I ≠
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 UpperHalfPlane.I +
          pf2Sl4Char a3Weight2000 a3Weight0020 UpperHalfPlane.I +
          6 * pf2Sl4Char a3Weight2000 a3Weight0101 UpperHalfPlane.I -
          3 * pf2Sl4Char a3Weight0101 a3Weight0101 UpperHalfPlane.I -
          pf2Sl4Char a3Weight0101 a3Weight2000 UpperHalfPlane.I) :=
  pf2Sl4Char_0101_0002_S_transform_ne_printed (by simp [UpperHalfPlane.I])

/-- Modular $S$-transformation (4 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_2000_0101_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight2000 a3Weight0101 τ' =
      (4 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ -
          2 * pf2Sl4Char a3Weight2000 a3Weight0101 τ - 2 * pf2Sl4Char a3Weight0101 a3Weight0101 τ +
          2 * pf2Sl4Char a3Weight0101 a3Weight2000 τ) := by
  rw [pf2Sl4Char_eq_bSl4_2000_0101, pf2Sl4Char_eq_bSl4_2000_2000,
    pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_2000_0101,
    pf2Sl4Char_eq_bSl4_0101_0101, pf2Sl4Char_eq_bSl4_0101_2000, hτ']
  exact bSl4_2000_0101_S_transform τ.coe_im_pos

/-- Modular $S$-transformation (5 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_0101_0101_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight0101 a3Weight0101 τ' =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ + pf2Sl4Char a3Weight2000 a3Weight0020 τ -
          2 * pf2Sl4Char a3Weight2000 a3Weight0101 τ + pf2Sl4Char a3Weight0101 a3Weight0101 τ -
          pf2Sl4Char a3Weight0101 a3Weight2000 τ) := by
  rw [pf2Sl4Char_eq_bSl4_0101_0101, pf2Sl4Char_eq_bSl4_2000_2000,
    pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_2000_0101,
    pf2Sl4Char_eq_bSl4_0101_0101, pf2Sl4Char_eq_bSl4_0101_2000, hτ']
  exact bSl4_0101_0101_S_transform τ.coe_im_pos

/-- Modular $S$-transformation (6 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_1100_1100_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight1100 a3Weight1100 τ' =
      (4 : ℂ)⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ - pf2Sl4Char a3Weight2000 a3Weight0020 τ +
          2 * pf2Sl4Char a3Weight1100 a3Weight1100 τ -
          2 * pf2Sl4Char a3Weight1100 a3Weight0011 τ) := by
  rw [pf2Sl4Char_eq_bSl4_1100_1100, pf2Sl4Char_eq_bSl4_2000_2000,
    pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_1100_1100,
    pf2Sl4Char_eq_bSl4_1100_0011, hτ']
  exact bSl4_1100_1100_S_transform τ.coe_im_pos

/-- Modular $S$-transformation (7 of 7) for `pf2Sl4Char`. -/
theorem pf2Sl4Char_1100_0011_S_transform {τ τ' : UpperHalfPlane}
    (hτ' : (τ' : ℂ) = -1 / (τ : ℂ)) :
    pf2Sl4Char a3Weight1100 a3Weight0011 τ' =
      (4 : ℂ)⁻¹ *
        (pf2Sl4Char a3Weight2000 a3Weight2000 τ - pf2Sl4Char a3Weight2000 a3Weight0020 τ -
          2 * pf2Sl4Char a3Weight1100 a3Weight1100 τ +
          2 * pf2Sl4Char a3Weight1100 a3Weight0011 τ) := by
  rw [pf2Sl4Char_eq_bSl4_1100_0011, pf2Sl4Char_eq_bSl4_2000_2000,
    pf2Sl4Char_eq_bSl4_2000_0020, pf2Sl4Char_eq_bSl4_1100_1100,
    pf2Sl4Char_eq_bSl4_1100_0011, hτ']
  exact bSl4_1100_0011_S_transform τ.coe_im_pos

end MainTheorems

end Papers.arxiv_2403_03464
