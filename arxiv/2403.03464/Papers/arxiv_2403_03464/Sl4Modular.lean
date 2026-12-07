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

public import Papers.arxiv_2403_03464.Defs

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2403_03464.EtaDissections
import Papers.arxiv_2403_03464.QSeriesPrereqs
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Cubic Eta Identities and Modular $S$-Transformations for $\mathrm{PF}_2(\mathfrak{sl}_4)$

This module establishes the Dedekind eta $S$-ratio formulas, cubic eta-quotient relations,
3-dissections of $\phi(-q)$ and $\psi(q)$, and all seven modular $S$-transformations
($\tau \mapsto -1/\tau$) of the $\mathrm{PF}_2(\mathfrak{sl}_4)$ parafermionic character
expressions from Section 2.4 of Bouwknegt, Chern, and Han,
*"q-Identities for parafermion theories"* (`arXiv:2403.03464v2`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_03464.eta_mul_neg_one_div_div`,
  `Papers.arxiv_2403_03464.eta_neg_one_div_mul_div`: Dedekind $\eta$-ratio transformation laws
  under $\tau \mapsto -1/\tau$.
* `Papers.arxiv_2403_03464.cubic_eta_u_relation`,
  `Papers.arxiv_2403_03464.cubic_eta_v_relation`,
  `Papers.arxiv_2403_03464.bSl4_2000_sum_alt`,
  `Papers.arxiv_2403_03464.bSl4_even_det_eq_one`: cubic eta relations and determinant identity
  for the even-sector $\mathrm{PF}_2(\mathfrak{sl}_4)$ characters.
* `Papers.arxiv_2403_03464.bSl4_1100_sum_eq`, `Papers.arxiv_2403_03464.bSl4_1100_diff_eq`,
  `Papers.arxiv_2403_03464.bSl4_2000_sum_sub_two_0101_eq`,
  `Papers.arxiv_2403_03464.bSl4_0101_2000_sub_0101_eq`: eta-quotient linear combinations of
  the $\mathrm{PF}_2(\mathfrak{sl}_4)$ characters.
* `Papers.arxiv_2403_03464.eta_three_dissection_phi_neg`,
  `Papers.arxiv_2403_03464.eta_three_dissection_psi`: 3-dissections of $\eta(\tau)^2/\eta(2\tau)$
  and $\eta(2\tau)^2/\eta(\tau)$.
* `Papers.arxiv_2403_03464.bSl4_2000_diff_S_transform`,
  `Papers.arxiv_2403_03464.bSl4_2000_sum_S_transform`,
  `Papers.arxiv_2403_03464.bSl4_0101_2000_S_transform`,
  `Papers.arxiv_2403_03464.bSl4_2000_0101_S_transform`,
  `Papers.arxiv_2403_03464.bSl4_0101_0101_S_transform`,
  `Papers.arxiv_2403_03464.bSl4_1100_1100_S_transform`,
  `Papers.arxiv_2403_03464.bSl4_1100_0011_S_transform`: all seven modular $S$-transformations
  from the proof of Theorem `\ref{th:sl4strfun}`.

## Source correspondence

* Section 2.4, proof of Theorem `\ref{th:sl4strfun}` (seven modular $S$-transformations under
  $\tau \mapsto -1/\tau$): `bSl4_2000_diff_S_transform`, `bSl4_2000_sum_S_transform`,
  `bSl4_0101_2000_S_transform`, `bSl4_2000_0101_S_transform`, `bSl4_0101_0101_S_transform`,
  `bSl4_1100_1100_S_transform`, `bSl4_1100_0011_S_transform`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_03464

/-! ### Private Upper Half-Plane and $q$-Pochhammer Helpers -/

section Helpers

private lemma complex_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ 0 := by
  intro h; rw [h, Complex.zero_im] at hτ; exact lt_irrefl 0 hτ

private lemma im_neg_one_div_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hτ (Complex.normSq_pos.mpr (complex_ne_zero_of_im_pos hτ))

private lemma im_mul_ofReal_pos {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((c : ℂ) * τ).im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos hc hτ

private lemma im_div_ofReal_pos {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (c : ℂ)).im := by
  rw [div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv]
  exact im_mul_ofReal_pos (inv_pos.mpr hc) hτ

private lemma eta_nat_eq (k : ℕ) (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((k : ℂ) * τ) = qPow (1 / 24) τ ^ k * eulerE (qPow 1 τ ^ k) := by
  have h := eta_mul_eq_qPow_mul_eulerE (Nat.cast_pos.mpr hk : (0 : ℚ) < k) hτ
  rw [Rat.cast_natCast] at h
  rw [h, qPow_pow, qPow_pow]
  congr 1
  · congr 1; ring
  · congr 1; congr 1; ring

private lemma eta_half_nat_eq (k : ℕ) (hk : 0 < k) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((k : ℂ) / 2 * τ) =
      qPow (1 / 48) τ ^ k * eulerE (qPow (1 / 2) τ ^ k) := by
  have hkQ : (0 : ℚ) < (k : ℚ) / 2 := div_pos (Nat.cast_pos.mpr hk) two_pos
  have h := eta_mul_eq_qPow_mul_eulerE hkQ hτ
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at h
  rw [h, qPow_pow, qPow_pow]
  congr 1
  · congr 1; ring
  · congr 1; congr 1; ring

private lemma eta_div_two_eq {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (τ / 2) = qPow (1 / 48) τ * eulerE (qPow (1 / 2) τ) := by
  have h := eta_half_nat_eq 1 one_pos hτ
  rw [show ((1 : ℕ) : ℂ) / 2 * τ = τ / 2 by push_cast; ring, pow_one, pow_one] at h
  exact h

private lemma eta_three_halves_eq {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (3 * τ / 2) = qPow (1 / 48) τ ^ 3 * eulerE (qPow (1 / 2) τ ^ 3) := by
  have h := eta_half_nat_eq 3 (by norm_num) hτ
  rw [show ((3 : ℕ) : ℂ) / 2 * τ = 3 * τ / 2 by push_cast; ring] at h
  exact h

private lemma eta_mul_half_base (m : ℕ) (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((m : ℂ) * τ) =
      qPow (1 / 48) τ ^ (2 * m) * eulerE (qPow (1 / 2) τ ^ (2 * m)) := by
  have h := eta_half_nat_eq (2 * m) (by omega) hτ
  rw [show ((2 * m : ℕ) : ℂ) / 2 * τ = (m : ℂ) * τ by push_cast; ring] at h
  exact h

private lemma eta_rat_ne_zero {c : ℚ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((c : ℂ) * τ) ≠ 0 :=
  eta_mul_ne_zero_of_im_pos hc hτ

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hk

private lemma qPochhammer_eq_mul_mod_three (a r : ℂ) (N : ℕ) :
    TauCeti.qPochhammer a r (3 * N) =
      TauCeti.qPochhammer a (r ^ 3) N *
        TauCeti.qPochhammer (a * r) (r ^ 3) N *
        TauCeti.qPochhammer (a * r ^ 2) (r ^ 3) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 3 by omega,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih]
    have hr3 : (r ^ 3) ^ N = r ^ (3 * N) := by rw [← pow_mul]
    rw [hr3, show r ^ (3 * N + 1) = r * r ^ (3 * N) by rw [pow_succ]; ring,
      show r ^ (3 * N + 2) = r ^ 2 * r ^ (3 * N) by rw [pow_succ, pow_succ]; ring]
    ring

private lemma qPochhammerInf_eq_mul_mod_three {a r : ℂ} (hr : ‖r‖ < 1) :
    TauCeti.qPochhammerInf a r =
      TauCeti.qPochhammerInf a (r ^ 3) *
        TauCeti.qPochhammerInf (a * r) (r ^ 3) *
        TauCeti.qPochhammerInf (a * r ^ 2) (r ^ 3) := by
  have hr3 : ‖r ^ 3‖ < 1 := norm_pow_lt_one hr (by norm_num)
  have hlimL : Filter.Tendsto (fun N ↦ TauCeti.qPochhammer a r (3 * N)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf a r)) :=
    (TauCeti.tendsto_qPochhammer hr a).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hlimR : Filter.Tendsto
      (fun N ↦ TauCeti.qPochhammer a (r ^ 3) N * TauCeti.qPochhammer (a * r) (r ^ 3) N *
        TauCeti.qPochhammer (a * r ^ 2) (r ^ 3) N)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf a (r ^ 3) * TauCeti.qPochhammerInf (a * r) (r ^ 3) *
        TauCeti.qPochhammerInf (a * r ^ 2) (r ^ 3))) :=
    ((TauCeti.tendsto_qPochhammer hr3 a).mul (TauCeti.tendsto_qPochhammer hr3 (a * r))).mul
      (TauCeti.tendsto_qPochhammer hr3 (a * r ^ 2))
  exact tendsto_nhds_unique (by simpa only [qPochhammer_eq_mul_mod_three] using hlimL) hlimR

private lemma qPochhammerInf_neg_self_eq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (-q) q = eulerE (q ^ 2) / eulerE q := by
  have hsq := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hE : eulerE q ≠ 0 := eulerE_ne_zero hq
  simp only [eulerE_def] at hE ⊢
  exact eq_div_of_mul_eq hE (by rw [mul_comm]; exact hsq.symm)

private lemma sqrt_ofReal_ne_zero {c : ℝ} (hc : 0 < c) : (Real.sqrt c : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hc)

private lemma sqrt_ofReal_sq {c : ℝ} (hc : 0 ≤ c) : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by
  exact_mod_cast Real.sq_sqrt hc

end Helpers

/-! ### Part 1: Universal $S$-Ratio Helpers and Algebraic Eta Identities -/

section EtaIdentities

/-- Reciprocal Dedekind $\eta$-ratio transformation under $\tau \mapsto -1/\tau$:
$\eta(-1/(c\tau)) / \eta(-1/\tau) = \sqrt{c} \cdot \eta(c\tau) / \eta(\tau)$ for $c > 0$ and
$\mathrm{Im}\,\tau > 0$. -/
theorem eta_neg_one_div_mul_div {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / ((c : ℂ) * τ)) / ModularForm.eta (-1 / τ) =
      (Real.sqrt c : ℂ) * (ModularForm.eta ((c : ℂ) * τ) / ModularForm.eta τ) := by
  have h := TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul hc hτ
  have h1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have h2 : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos (im_neg_one_div_pos hτ)
  set a := ModularForm.eta (-1 / ((c : ℂ) * τ))
  set b := ModularForm.eta (-1 / τ)
  set d := ModularForm.eta ((c : ℂ) * τ)
  set e := ModularForm.eta τ
  field_simp [h1, h2]
  linear_combination h

/-- Universal Dedekind $\eta$-ratio transformation under $\tau \mapsto -1/\tau$:
$\eta(c(-1/\tau)) / \eta(-1/\tau) = (\sqrt{c})^{-1} \cdot \eta(\tau/c) / \eta(\tau)$ for
$c > 0$ and $\mathrm{Im}\,\tau > 0$. -/
theorem eta_mul_neg_one_div_div {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta ((c : ℂ) * (-1 / τ)) / ModularForm.eta (-1 / τ) =
      (Real.sqrt c : ℂ)⁻¹ * (ModularForm.eta (τ / (c : ℂ)) / ModularForm.eta τ) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have hw : 0 < (τ / (c : ℂ)).im := im_div_ofReal_pos hc hτ
  have h := TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul hc hw
  have hcw : (c : ℂ) * (τ / (c : ℂ)) = τ := mul_div_cancel₀ τ hc0
  have hnw : -1 / (τ / (c : ℂ)) = (c : ℂ) * (-1 / τ) := by field_simp [hc0, hτ0]
  rw [hcw, hnw] at h
  have h1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have h2 : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos (im_neg_one_div_pos hτ)
  have hsc : (Real.sqrt c : ℂ) ≠ 0 := sqrt_ofReal_ne_zero hc
  set a := ModularForm.eta ((c : ℂ) * (-1 / τ))
  set b := ModularForm.eta (-1 / τ)
  set d := ModularForm.eta (τ / (c : ℂ))
  set e := ModularForm.eta τ
  field_simp [h1, h2, hsc]
  linear_combination -h

private lemma eta_eq_1_2_3_6 {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta τ = qPow (1 / 24) τ * eulerE (qPow 1 τ) ∧
    ModularForm.eta (2 * τ) = qPow (1 / 24) τ ^ 2 * eulerE (qPow 1 τ ^ 2) ∧
    ModularForm.eta (3 * τ) = qPow (1 / 24) τ ^ 3 * eulerE (qPow 1 τ ^ 3) ∧
    ModularForm.eta (6 * τ) = qPow (1 / 24) τ ^ 6 * eulerE (qPow 1 τ ^ 6) :=
  ⟨eta_eq_qPow_mul_eulerE hτ,
   by simpa using eta_nat_eq 2 (by norm_num) hτ,
   by simpa using eta_nat_eq 3 (by norm_num) hτ,
   by simpa using eta_nat_eq 6 (by norm_num) hτ⟩

/-- Cubic Dedekind $\eta$-quotient relations linking $\eta(\tau), \eta(2\tau), \eta(3\tau),
\eta(4\tau), \eta(6\tau), \eta(12\tau)$ on the upper half-plane, derived from the 2-dissections
in Appendix A, Lemma 4. -/
theorem cubic_eta_AB_relations {τ : ℂ} (hτ : 0 < τ.im) :
    let e1 := ModularForm.eta τ
    let e2 := ModularForm.eta (2 * τ)
    let e3 := ModularForm.eta (3 * τ)
    let e4 := ModularForm.eta (4 * τ)
    let e6 := ModularForm.eta (6 * τ)
    let e12 := ModularForm.eta (12 * τ)
    let A := e4 ^ 3 / e12
    let B := e2 ^ 2 * e12 ^ 3 / (e4 * e6 ^ 2)
    let p := e1 ^ 3 / e3
    let r := e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)
    A - 3 * B = p ∧ A + B = r ∧ e2 ^ 9 / e6 ^ 3 = A * p * (A + 3 * B) := by
  have hq : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one hτ
  have h1 := two_dissection_eulerE_cube_div_cube hq
  have h2 := two_dissection_eulerE_cube_pow_three_div hq
  have h3 := two_dissection_eulerE_cube_div_cube_inv hq
  obtain ⟨he1, he2, he3, he6⟩ := eta_eq_1_2_3_6 hτ
  have he4 : ModularForm.eta (4 * τ) = qPow (1 / 24) τ ^ 4 * eulerE (qPow 1 τ ^ 4) := by
    simpa using eta_nat_eq 4 (by norm_num) hτ
  have he12 : ModularForm.eta (12 * τ) = qPow (1 / 24) τ ^ 12 * eulerE (qPow 1 τ ^ 12) := by
    simpa using eta_nat_eq 12 (by norm_num) hτ
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (qPow 1 τ ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE3 : eulerE (qPow 1 τ ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (qPow 1 τ ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (qPow 1 τ ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE12 : eulerE (qPow 1 τ ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hq24 : qPow (1 / 24) τ ≠ 0 := qPow_ne_zero _ τ
  have hq_24 : qPow 1 τ = qPow (1 / 24) τ ^ 24 := by rw [qPow_pow]; norm_num
  dsimp only
  rw [he1, he2, he3, he4, he6, he12]
  set E1 := eulerE (qPow 1 τ)
  set E2 := eulerE (qPow 1 τ ^ 2)
  set E3 := eulerE (qPow 1 τ ^ 3)
  set E4 := eulerE (qPow 1 τ ^ 4)
  set E6 := eulerE (qPow 1 τ ^ 6)
  set E12 := eulerE (qPow 1 τ ^ 12)
  set s := qPow (1 / 24) τ
  rw [hq_24] at h1 h2 h3
  have hA : (s ^ 4 * E4) ^ 3 / (s ^ 12 * E12) = E4 ^ 3 / E12 := by field_simp [hq24, hE12]
  have hB : (s ^ 2 * E2) ^ 2 * (s ^ 12 * E12) ^ 3 / ((s ^ 4 * E4) * (s ^ 6 * E6) ^ 2) =
      s ^ 24 * E2 ^ 2 * E12 ^ 3 / (E4 * E6 ^ 2) := by field_simp [hq24, hE4, hE6]
  have hp : (s * E1) ^ 3 / (s ^ 3 * E3) = E1 ^ 3 / E3 := by field_simp [hq24, hE3]
  have hr : (s ^ 2 * E2) ^ 2 * (s ^ 3 * E3) ^ 3 / ((s * E1) * (s ^ 6 * E6) ^ 2) =
      E2 ^ 2 * E3 ^ 3 / (E1 * E6 ^ 2) := by field_simp [hq24, hE1, hE6]
  have h29 : (s ^ 2 * E2) ^ 9 / (s ^ 6 * E6) ^ 3 = E2 ^ 9 / E6 ^ 3 := by field_simp [hq24, hE6]
  rw [hA, hB, hp, hr, h29]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; ring
  · have h2' : E2 ^ 2 * E3 ^ 3 / (E1 * E6 ^ 2) = (E3 ^ 3 / E1) * (E2 ^ 2 / E6 ^ 2) := by
      field_simp [hE1, hE6]
    rw [h2', h2]; field_simp [hE2, hE4, hE6, hE12]
  · have h3' : E3 / E1 ^ 3 * (E1 ^ 3 / E3) = 1 := by field_simp [hE1, hE3]
    have h3'' := congrArg (· * (E2 ^ 9 / E6 ^ 3)) h3'
    rw [one_mul, h3] at h3''
    rw [← h3'']
    field_simp [hE1, hE2, hE3, hE4, hE6, hE12]

/-- Cubic eta-quotient relation for $u = \eta(\tau)^4 \eta(6\tau)^2 /
(\eta(2\tau)^2 \eta(3\tau)^4)$ on the upper half-plane:
$8 \eta(2\tau)^5 \eta(6\tau) / (\eta(\tau) \eta(3\tau)^5) = 9 - u^2$. -/
theorem cubic_eta_u_relation {τ : ℂ} (hτ : 0 < τ.im) :
    8 * (ModularForm.eta (2 * τ)) ^ 5 * ModularForm.eta (6 * τ) /
        (ModularForm.eta τ * (ModularForm.eta (3 * τ)) ^ 5) =
      9 - ((ModularForm.eta τ) ^ 4 * (ModularForm.eta (6 * τ)) ^ 2 /
        ((ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (3 * τ)) ^ 4)) ^ 2 := by
  obtain ⟨hAB1, hAB2, hAB3⟩ := cubic_eta_AB_relations hτ
  set e1 := ModularForm.eta τ
  set e2 := ModularForm.eta (2 * τ)
  set e3 := ModularForm.eta (3 * τ)
  set e4 := ModularForm.eta (4 * τ)
  set e6 := ModularForm.eta (6 * τ)
  set e12 := ModularForm.eta (12 * τ)
  set A := e4 ^ 3 / e12
  set B := e2 ^ 2 * e12 ^ 3 / (e4 * e6 ^ 2)
  set p := e1 ^ 3 / e3
  set r := e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)
  set u := e1 ^ 4 * e6 ^ 2 / (e2 ^ 2 * e3 ^ 4)
  have he1 : e1 ≠ 0 := eta_ne_zero_of_im_pos hτ
  have he2 : e2 ≠ 0 := by simpa using eta_rat_ne_zero (c := 2) (by norm_num) hτ
  have he3 : e3 ≠ 0 := by simpa using eta_rat_ne_zero (c := 3) (by norm_num) hτ
  have he6 : e6 ≠ 0 := by simpa using eta_rat_ne_zero (c := 6) (by norm_num) hτ
  have hp_eq : p = u * r := by simp only [p, u, r]; field_simp [he1, he2, he3, he6]
  have hA_eq : A = r * (3 + u) / 4 := by
    have : 4 * A = 3 * r + p := by linear_combination hAB1 + 3 * hAB2
    rw [hp_eq] at this; linear_combination this / 4
  have hA3B : A + 3 * B = r * (3 - u) / 2 := by
    have : 2 * (A + 3 * B) = 3 * r - p := by linear_combination 3 * hAB2 - hAB1
    rw [hp_eq] at this; linear_combination this / 2
  rw [hA3B, hA_eq, hp_eq] at hAB3
  have hkey : 8 * e2 ^ 9 / e6 ^ 3 = r ^ 3 * u * (9 - u ^ 2) := by
    linear_combination 8 * hAB3
  have hru : r ^ 3 * u = e1 * e2 ^ 4 * e3 ^ 5 / e6 ^ 4 := by
    simp only [r, u]; field_simp [he1, he2, he3, he6]
  rw [hru] at hkey
  field_simp [he1, he2, he3, he6] at hkey ⊢
  linear_combination hkey

/-- Dual cubic eta-quotient relation obtained by applying $\tau \mapsto -1/(6\tau)$ to
`cubic_eta_u_relation`. -/
theorem cubic_eta_v_relation {τ : ℂ} (hτ : 0 < τ.im) :
    (ModularForm.eta (2 * τ)) ^ 4 -
        ModularForm.eta τ * (ModularForm.eta (3 * τ)) ^ 5 /
          (ModularForm.eta (2 * τ) * ModularForm.eta (6 * τ)) =
      ((ModularForm.eta τ) ^ 2 * (ModularForm.eta (6 * τ)) ^ 4 /
        ((ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (3 * τ)) ^ 2)) ^ 2 := by
  have h6τ : 0 < ((6 : ℝ) * τ).im := im_mul_ofReal_pos (by norm_num) hτ
  have hτ' : 0 < (-1 / (6 * τ)).im := by
    simpa [show ((6 : ℝ) : ℂ) = 6 by norm_num] using im_neg_one_div_pos h6τ
  have hu := cubic_eta_u_relation hτ'
  have hη1 := eta_neg_one_div_mul_div (c := 6) (by norm_num) hτ
  have hη2 := eta_neg_one_div_mul_div (c := 3) (by norm_num) hτ
  have hη3 := eta_neg_one_div_mul_div (c := 2) (by norm_num) hτ
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have harg2 : 2 * (-1 / (6 * τ)) = -1 / ((3 : ℝ) * τ) := by push_cast; field_simp [hτ0]; ring
  have harg3 : 3 * (-1 / (6 * τ)) = -1 / ((2 : ℝ) * τ) := by push_cast; field_simp [hτ0]; ring
  have harg6 : 6 * (-1 / (6 * τ)) = -1 / τ := by field_simp [hτ0]
  have hS : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos (im_neg_one_div_pos hτ)
  have h1' : ModularForm.eta (-1 / (6 * τ)) =
      (Real.sqrt 6 : ℂ) * (ModularForm.eta (6 * τ) / ModularForm.eta τ) *
        ModularForm.eta (-1 / τ) := by
    have := (div_eq_iff hS).mp hη1; norm_num at this; exact this
  have h2' : ModularForm.eta (2 * (-1 / (6 * τ))) =
      (Real.sqrt 3 : ℂ) * (ModularForm.eta (3 * τ) / ModularForm.eta τ) *
        ModularForm.eta (-1 / τ) := by
    rw [harg2]; have := (div_eq_iff hS).mp hη2; norm_num at this; exact this
  have h3' : ModularForm.eta (3 * (-1 / (6 * τ))) =
      (Real.sqrt 2 : ℂ) * (ModularForm.eta (2 * τ) / ModularForm.eta τ) *
        ModularForm.eta (-1 / τ) := by
    rw [harg3]; have := (div_eq_iff hS).mp hη3; norm_num at this; exact this
  rw [harg6, h1', h2', h3'] at hu
  set e1 := ModularForm.eta τ
  set e2 := ModularForm.eta (2 * τ)
  set e3 := ModularForm.eta (3 * τ)
  set e6 := ModularForm.eta (6 * τ)
  set eS := ModularForm.eta (-1 / τ)
  have he1 : e1 ≠ 0 := eta_ne_zero_of_im_pos hτ
  have he2 : e2 ≠ 0 := by simpa using eta_rat_ne_zero (c := 2) (by norm_num) hτ
  have he3 : e3 ≠ 0 := by simpa using eta_rat_ne_zero (c := 3) (by norm_num) hτ
  have he6 : e6 ≠ 0 := by simpa using eta_rat_ne_zero (c := 6) (by norm_num) hτ
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by simpa using sqrt_ofReal_sq (c := 2) (by norm_num)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by simpa using sqrt_ofReal_sq (c := 3) (by norm_num)
  have hs6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hpow3 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    calc (Real.sqrt 3 : ℂ) ^ 4 = ((Real.sqrt 3 : ℂ) ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hs3]; norm_num
  have hpow2 : (Real.sqrt 2 : ℂ) ^ 6 = 8 := by
    calc (Real.sqrt 2 : ℂ) ^ 6 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 3 := by ring
      _ = 8 := by rw [hs2]; norm_num
  have hpow24 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    calc (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  have hlhs : 8 * ((Real.sqrt 3 : ℂ) * (e3 / e1) * eS) ^ 5 * eS /
      (((Real.sqrt 6 : ℂ) * (e6 / e1) * eS) * ((Real.sqrt 2 : ℂ) * (e2 / e1) * eS) ^ 5) =
      9 * (e1 * e3 ^ 5 / (e2 ^ 5 * e6)) := by
    rw [hs6]
    have hcoeff : 8 * (Real.sqrt 3 : ℂ) ^ 5 /
        ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) ^ 5) = 9 := by
      field_simp [hs2_ne, hs3_ne]
      calc 8 * (Real.sqrt 3 : ℂ) ^ 4 = 8 * 9 := by rw [hpow3]
        _ = (Real.sqrt 2 : ℂ) ^ 6 * 9 := by rw [hpow2]
    calc
      8 * ((Real.sqrt 3 : ℂ) * (e3 / e1) * eS) ^ 5 * eS /
          (((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * (e6 / e1) * eS) *
            ((Real.sqrt 2 : ℂ) * (e2 / e1) * eS) ^ 5)
        = (8 * (Real.sqrt 3 : ℂ) ^ 5 /
              ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) ^ 5)) *
            (e1 * e3 ^ 5 / (e2 ^ 5 * e6)) := by
          field_simp [hS, he1, he2, he3, he6, hs2_ne, hs3_ne]
      _ = 9 * (e1 * e3 ^ 5 / (e2 ^ 5 * e6)) := by rw [hcoeff]
  have huval : ((Real.sqrt 6 : ℂ) * (e6 / e1) * eS) ^ 4 * eS ^ 2 /
      (((Real.sqrt 3 : ℂ) * (e3 / e1) * eS) ^ 2 * ((Real.sqrt 2 : ℂ) * (e2 / e1) * eS) ^ 4) =
      3 * (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) := by
    rw [hs6]
    have hcoeff : ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ)) ^ 4 /
        ((Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) ^ 4) = 3 := by
      field_simp [hs2_ne, hs3_ne]
      exact hs3
    calc
      ((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) * (e6 / e1) * eS) ^ 4 * eS ^ 2 /
          (((Real.sqrt 3 : ℂ) * (e3 / e1) * eS) ^ 2 *
            ((Real.sqrt 2 : ℂ) * (e2 / e1) * eS) ^ 4)
        = (((Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ)) ^ 4 /
              ((Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) ^ 4)) *
            (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) := by
          field_simp [hS, he1, he2, he3, he6, hs2_ne, hs3_ne]
      _ = 3 * (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) := by rw [hcoeff]
  rw [hlhs, huval] at hu
  field_simp [he1, he2, he3, he6] at hu ⊢
  linear_combination -hu / 9

/-- Alternate two-term expression for $\eta(\tau)^3 (b^{2000}_{2000}(\tau) +
b^{2000}_{0020}(\tau))$ in terms of $\eta(\tau), \eta(2\tau), \eta(3\tau), \eta(6\tau)$. -/
theorem bSl4_2000_sum_alt {τ : ℂ} (hτ : 0 < τ.im) :
    (ModularForm.eta τ) ^ 3 * bSl4_2000_sum τ =
      ModularForm.eta (2 * τ) * (ModularForm.eta (3 * τ)) ^ 6 /
          (ModularForm.eta τ * (ModularForm.eta (6 * τ)) ^ 3) -
        2 * (ModularForm.eta τ) ^ 2 * (ModularForm.eta (6 * τ)) ^ 6 /
          ((ModularForm.eta (2 * τ)) ^ 2 * (ModularForm.eta (3 * τ)) ^ 3) := by
  obtain ⟨hAB1, hAB2, _⟩ := cubic_eta_AB_relations hτ
  have hu_rel := cubic_eta_u_relation hτ
  have hv_rel := cubic_eta_v_relation hτ
  rw [bSl4_2000_sum_def]
  set e1 := ModularForm.eta τ
  set e2 := ModularForm.eta (2 * τ)
  set e3 := ModularForm.eta (3 * τ)
  set e4 := ModularForm.eta (4 * τ)
  set e6 := ModularForm.eta (6 * τ)
  set e12 := ModularForm.eta (12 * τ)
  set A := e4 ^ 3 / e12
  set B := e2 ^ 2 * e12 ^ 3 / (e4 * e6 ^ 2)
  set p := e1 ^ 3 / e3
  set r := e2 ^ 2 * e3 ^ 3 / (e1 * e6 ^ 2)
  set u := e1 ^ 4 * e6 ^ 2 / (e2 ^ 2 * e3 ^ 4)
  set v := e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)
  have he1 : e1 ≠ 0 := eta_ne_zero_of_im_pos hτ
  have he2 : e2 ≠ 0 := by simpa using eta_rat_ne_zero (c := 2) (by norm_num) hτ
  have he3 : e3 ≠ 0 := by simpa using eta_rat_ne_zero (c := 3) (by norm_num) hτ
  have he4 : e4 ≠ 0 := by simpa using eta_rat_ne_zero (c := 4) (by norm_num) hτ
  have he6 : e6 ≠ 0 := by simpa using eta_rat_ne_zero (c := 6) (by norm_num) hτ
  have he12 : e12 ≠ 0 := by simpa using eta_rat_ne_zero (c := 12) (by norm_num) hτ
  have hA_ne : A ≠ 0 := div_ne_zero (pow_ne_zero 3 he4) he12
  have hB_ne : B ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 he2) (pow_ne_zero 3 he12))
      (mul_ne_zero he4 (pow_ne_zero 2 he6))
  have hr_ne : r ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 he2) (pow_ne_zero 3 he3))
      (mul_ne_zero he1 (pow_ne_zero 2 he6))
  have hv_ne : v ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 he1) (pow_ne_zero 4 he6))
      (mul_ne_zero (pow_ne_zero 4 he2) (pow_ne_zero 2 he3))
  have hp_eq : p = u * r := by simp only [p, u, r]; field_simp [he1, he2, he3, he6]
  have hA_eq : A = r * (3 + u) / 4 := by
    have : 4 * A = 3 * r + p := by linear_combination hAB1 + 3 * hAB2
    rw [hp_eq] at this; linear_combination this / 4
  have hB_eq : B = r * (1 - u) / 4 := by
    have : 4 * B = r - p := by linear_combination hAB2 - hAB1
    rw [hp_eq] at this; linear_combination this / 4
  have h1mu : 1 - u ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div] at hB_eq; exact hB_ne hB_eq
  have h3pu : 3 + u ≠ 0 := by
    intro h; rw [h, mul_zero, zero_div] at hA_eq; exact hA_ne hA_eq
  have hAB_ratio : A / B = (3 + u) / (1 - u) := by
    rw [hA_eq, hB_eq]; field_simp [hr_ne, h1mu]
  have hv_sq : 1 - v ^ 2 = e1 * e3 ^ 5 / (e2 ^ 5 * e6) := by
    have hdiv := congrArg (· / e2 ^ 4) hv_rel
    simp only [v] at *
    field_simp [he1, he2, he3, he6] at hdiv ⊢
    linear_combination hdiv
  have hprod : (1 - v ^ 2) * (9 - u ^ 2) = 8 := by
    rw [hv_sq, ← hu_rel]; field_simp [he1, he2, he3, he6]
  have h1mu2 : 1 - u ^ 2 = v ^ 2 * (9 - u ^ 2) := by linear_combination hprod
  have h9mu2_ne : 9 - u ^ 2 ≠ 0 := by
    rw [← hu_rel]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 5 he2)) he6)
      (mul_ne_zero he1 (pow_ne_zero 5 he3))
  have h1mu2_ne : 1 - u ^ 2 ≠ 0 := by
    rw [h1mu2]; exact mul_ne_zero (pow_ne_zero 2 hv_ne) h9mu2_ne
  have h1pu : 1 + u ≠ 0 := by
    intro h; apply h1mu2_ne; linear_combination (1 - u) * h
  have h8_div : 8 / (1 - u ^ 2) = e2 ^ 3 * e3 ^ 9 / (e1 ^ 3 * e6 ^ 9) := by
    rw [h1mu2, ← hu_rel]
    simp only [v]
    field_simp [he1, he2, he3, he6]
  have hinv_v2 : 1 / v ^ 2 = (9 - u ^ 2) / (1 - u ^ 2) := by
    field_simp [hv_ne, h1mu2_ne]; linear_combination h1mu2
  have hsum_AB : e1 ^ 3 * (e4 ^ 4 * e6 ^ 8 / (e1 * e2 ^ 4 * e3 ^ 3 * e12 ^ 4) +
      e2 ^ 8 * e3 * e12 ^ 4 / (e1 ^ 5 * e4 ^ 4 * e6 ^ 4)) =
      (e1 ^ 2 * e6 ^ 6 / (e2 ^ 2 * e3 ^ 3)) * (A / B + (1 / v ^ 2) * (B / A)) := by
    simp only [A, B, v]
    field_simp [he1, he2, he3, he4, he6, he12]
  have hBA_ratio : B / A = (1 - u) / (3 + u) := by
    rw [← inv_div, hAB_ratio, inv_div]
  rw [hsum_AB, hAB_ratio, hinv_v2, hBA_ratio]
  have halg : (3 + u) / (1 - u) + (9 - u ^ 2) / (1 - u ^ 2) * ((1 - u) / (3 + u)) =
      8 / (1 - u ^ 2) - 2 := by
    field_simp [h1mu, h1pu, h3pu, h1mu2_ne]; ring
  rw [halg, h8_div]
  field_simp [he1, he2, he3, he6]

/-- Even-sector determinant identity for $\mathrm{PF}_2(\mathfrak{sl}_4)$:
$(b^{2000}_{2000} + b^{2000}_{0020}) b^{0101}_{0101} - 2 b^{2000}_{0101} b^{0101}_{2000} = 1$. -/
theorem bSl4_even_det_eq_one {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_2000_sum τ * bSl4_0101_0101 τ - 2 * bSl4_2000_0101 τ * bSl4_0101_2000 τ = 1 := by
  have halt := bSl4_2000_sum_alt hτ
  have hu_rel := cubic_eta_u_relation hτ
  have hv_rel := cubic_eta_v_relation hτ
  rw [bSl4_0101_0101_def, bSl4_2000_0101_def, bSl4_0101_2000_def]
  set e1 := ModularForm.eta τ
  set e2 := ModularForm.eta (2 * τ)
  set e3 := ModularForm.eta (3 * τ)
  set e6 := ModularForm.eta (6 * τ)
  have he1 : e1 ≠ 0 := eta_ne_zero_of_im_pos hτ
  have he2 : e2 ≠ 0 := by simpa using eta_rat_ne_zero (c := 2) (by norm_num) hτ
  have he3 : e3 ≠ 0 := by simpa using eta_rat_ne_zero (c := 3) (by norm_num) hτ
  have he6 : e6 ≠ 0 := by simpa using eta_rat_ne_zero (c := 6) (by norm_num) hτ
  have hsum : bSl4_2000_sum τ =
      (e2 * e3 ^ 6 / (e1 * e6 ^ 3) - 2 * e1 ^ 2 * e6 ^ 6 / (e2 ^ 2 * e3 ^ 3)) / e1 ^ 3 :=
    eq_div_of_mul_eq (pow_ne_zero 3 he1) (by rw [mul_comm]; exact halt)
  have hv' : 1 - e1 * e3 ^ 5 / (e2 ^ 5 * e6) = (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) ^ 2 := by
    have hdiv := congrArg (· / e2 ^ 4) hv_rel
    field_simp [he1, he2, he3, he6] at hdiv ⊢
    linear_combination hdiv
  have hprod : (1 - (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) ^ 2) *
      (9 - (e1 ^ 4 * e6 ^ 2 / (e2 ^ 2 * e3 ^ 4)) ^ 2) = 8 := by
    have h1 : 1 - (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) ^ 2 = e1 * e3 ^ 5 / (e2 ^ 5 * e6) := by
      linear_combination hv'
    rw [h1, ← hu_rel]; field_simp [he1, he2, he3, he6]
  have h1mu2 : 1 - (e1 ^ 4 * e6 ^ 2 / (e2 ^ 2 * e3 ^ 4)) ^ 2 =
      8 * e1 ^ 3 * e6 ^ 9 / (e2 ^ 3 * e3 ^ 9) := by
    have haux : 1 - (e1 ^ 4 * e6 ^ 2 / (e2 ^ 2 * e3 ^ 4)) ^ 2 =
        (e1 ^ 2 * e6 ^ 4 / (e2 ^ 4 * e3 ^ 2)) ^ 2 *
          (9 - (e1 ^ 4 * e6 ^ 2 / (e2 ^ 2 * e3 ^ 4)) ^ 2) := by
      linear_combination hprod
    rw [haux, ← hu_rel]; field_simp [he1, he2, he3, he6]
  rw [hsum]
  field_simp [he1, he2, he3, he6] at h1mu2 ⊢
  linear_combination h1mu2

/-- Sum of the twisted-sector $\mathrm{PF}_2(\mathfrak{sl}_4)$ characters:
$b^{1100}_{1100}(\tau) + b^{1100}_{0011}(\tau) = \eta(\tau)^2 / \eta(\tau/2)^2$. -/
theorem bSl4_1100_sum_eq {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_1100_1100 τ + bSl4_1100_0011 τ =
      (ModularForm.eta τ) ^ 2 / (ModularForm.eta (τ / 2)) ^ 2 := by
  have hq : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hdis := two_dissection_inv_eulerE_sq hq
  have he_half := eta_div_two_eq hτ
  have he1 : ModularForm.eta τ = qPow (1 / 48) τ ^ 2 * eulerE (qPow (1 / 2) τ ^ 2) := by
    simpa using eta_mul_half_base 1 one_pos hτ
  have he2 : ModularForm.eta (2 * τ) = qPow (1 / 48) τ ^ 4 * eulerE (qPow (1 / 2) τ ^ 4) := by
    simpa using eta_mul_half_base 2 (by norm_num) hτ
  have he4 : ModularForm.eta (4 * τ) = qPow (1 / 48) τ ^ 8 * eulerE (qPow (1 / 2) τ ^ 8) := by
    simpa using eta_mul_half_base 4 (by norm_num) hτ
  have he8 : ModularForm.eta (8 * τ) = qPow (1 / 48) τ ^ 16 * eulerE (qPow (1 / 2) τ ^ 16) := by
    simpa using eta_mul_half_base 8 (by norm_num) hτ
  have hq_half : qPow (1 / 2) τ = qPow (1 / 48) τ ^ 24 := by rw [qPow_pow]; norm_num
  have hq48 : qPow (1 / 48) τ ≠ 0 := qPow_ne_zero _ τ
  have hE1 : eulerE (qPow (1 / 2) τ) ≠ 0 := eulerE_ne_zero hq
  have hE2 : eulerE (qPow (1 / 2) τ ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (qPow (1 / 2) τ ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE16 : eulerE (qPow (1 / 2) τ ^ 16) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [bSl4_1100_1100_def, bSl4_1100_0011_def, he_half, he1, he2, he4, he8]
  set E1 := eulerE (qPow (1 / 2) τ)
  set E2 := eulerE (qPow (1 / 2) τ ^ 2)
  set E4 := eulerE (qPow (1 / 2) τ ^ 4)
  set E8 := eulerE (qPow (1 / 2) τ ^ 8)
  set E16 := eulerE (qPow (1 / 2) τ ^ 16)
  set s := qPow (1 / 48) τ
  rw [hq_half] at hdis
  field_simp [hq48, hE1, hE2, hE8, hE16] at hdis ⊢
  linear_combination -hdis

/-- Difference of the twisted-sector $\mathrm{PF}_2(\mathfrak{sl}_4)$ characters:
$b^{1100}_{1100}(\tau) - b^{1100}_{0011}(\tau) = \eta(\tau/2)^2 \eta(2\tau)^2 / \eta(\tau)^4$. -/
theorem bSl4_1100_diff_eq {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_1100_1100 τ - bSl4_1100_0011 τ =
      (ModularForm.eta (τ / 2)) ^ 2 * (ModularForm.eta (2 * τ)) ^ 2 / (ModularForm.eta τ) ^ 4 := by
  have hq : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hdis := two_dissection_eulerE_sq hq
  have he_half := eta_div_two_eq hτ
  have he1 : ModularForm.eta τ = qPow (1 / 48) τ ^ 2 * eulerE (qPow (1 / 2) τ ^ 2) := by
    simpa using eta_mul_half_base 1 one_pos hτ
  have he2 : ModularForm.eta (2 * τ) = qPow (1 / 48) τ ^ 4 * eulerE (qPow (1 / 2) τ ^ 4) := by
    simpa using eta_mul_half_base 2 (by norm_num) hτ
  have he4 : ModularForm.eta (4 * τ) = qPow (1 / 48) τ ^ 8 * eulerE (qPow (1 / 2) τ ^ 8) := by
    simpa using eta_mul_half_base 4 (by norm_num) hτ
  have he8 : ModularForm.eta (8 * τ) = qPow (1 / 48) τ ^ 16 * eulerE (qPow (1 / 2) τ ^ 16) := by
    simpa using eta_mul_half_base 8 (by norm_num) hτ
  have hq_half : qPow (1 / 2) τ = qPow (1 / 48) τ ^ 24 := by rw [qPow_pow]; norm_num
  have hq48 : qPow (1 / 48) τ ≠ 0 := qPow_ne_zero _ τ
  have hE2 : eulerE (qPow (1 / 2) τ ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (qPow (1 / 2) τ ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (qPow (1 / 2) τ ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE16 : eulerE (qPow (1 / 2) τ ^ 16) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [bSl4_1100_1100_def, bSl4_1100_0011_def, he_half, he1, he2, he4, he8]
  set E1 := eulerE (qPow (1 / 2) τ)
  set E2 := eulerE (qPow (1 / 2) τ ^ 2)
  set E4 := eulerE (qPow (1 / 2) τ ^ 4)
  set E8 := eulerE (qPow (1 / 2) τ ^ 8)
  set E16 := eulerE (qPow (1 / 2) τ ^ 16)
  set s := qPow (1 / 48) τ
  rw [hq_half] at hdis
  field_simp [hq48, hE2, hE4, hE8, hE16] at hdis ⊢
  linear_combination -hdis

/-- Eta-quotient identity for $b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) -
2 b^{2000}_{0101}(\tau)$ on the upper half-plane. -/
theorem bSl4_2000_sum_sub_two_0101_eq {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_2000_sum τ - 2 * bSl4_2000_0101 τ =
      (ModularForm.eta (τ / 2)) ^ 2 * (ModularForm.eta (3 * τ / 2)) ^ 2 /
        ((ModularForm.eta τ) ^ 3 * ModularForm.eta (3 * τ)) := by
  have hq : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hdis := two_dissection_eulerE_mul_cube hq
  have he_half := eta_div_two_eq hτ
  have he3h := eta_three_halves_eq hτ
  have he1 : ModularForm.eta τ = qPow (1 / 48) τ ^ 2 * eulerE (qPow (1 / 2) τ ^ 2) := by
    simpa using eta_mul_half_base 1 one_pos hτ
  have he2 : ModularForm.eta (2 * τ) = qPow (1 / 48) τ ^ 4 * eulerE (qPow (1 / 2) τ ^ 4) := by
    simpa using eta_mul_half_base 2 (by norm_num) hτ
  have he3 : ModularForm.eta (3 * τ) = qPow (1 / 48) τ ^ 6 * eulerE (qPow (1 / 2) τ ^ 6) := by
    simpa using eta_mul_half_base 3 (by norm_num) hτ
  have he4 : ModularForm.eta (4 * τ) = qPow (1 / 48) τ ^ 8 * eulerE (qPow (1 / 2) τ ^ 8) := by
    simpa using eta_mul_half_base 4 (by norm_num) hτ
  have he6 : ModularForm.eta (6 * τ) = qPow (1 / 48) τ ^ 12 * eulerE (qPow (1 / 2) τ ^ 12) := by
    simpa using eta_mul_half_base 6 (by norm_num) hτ
  have he12 : ModularForm.eta (12 * τ) = qPow (1 / 48) τ ^ 24 * eulerE (qPow (1 / 2) τ ^ 24) := by
    simpa using eta_mul_half_base 12 (by norm_num) hτ
  have hq_half : qPow (1 / 2) τ = qPow (1 / 48) τ ^ 24 := by rw [qPow_pow]; norm_num
  have hq48 : qPow (1 / 48) τ ≠ 0 := qPow_ne_zero _ τ
  have hE2 : eulerE (qPow (1 / 2) τ ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (qPow (1 / 2) τ ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (qPow (1 / 2) τ ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE8 : eulerE (qPow (1 / 2) τ ^ 8) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE12 : eulerE (qPow (1 / 2) τ ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE24 : eulerE (qPow (1 / 2) τ ^ 24) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [bSl4_2000_sum_def, bSl4_2000_0101_def, he_half, he1, he3h, he2, he3, he4, he6, he12]
  set E1 := eulerE (qPow (1 / 2) τ)
  set E2 := eulerE (qPow (1 / 2) τ ^ 2)
  set E3 := eulerE (qPow (1 / 2) τ ^ 3)
  set E4 := eulerE (qPow (1 / 2) τ ^ 4)
  set E6 := eulerE (qPow (1 / 2) τ ^ 6)
  set E8 := eulerE (qPow (1 / 2) τ ^ 8)
  set E12 := eulerE (qPow (1 / 2) τ ^ 12)
  set E24 := eulerE (qPow (1 / 2) τ ^ 24)
  set s := qPow (1 / 48) τ
  have hsq := congrArg (· ^ 2) hdis
  rw [hq_half] at hsq
  field_simp [hq48, hE2, hE4, hE6, hE8, hE12, hE24] at hsq ⊢
  linear_combination -hsq

/-- Eta-quotient identity for $b^{0101}_{2000}(\tau) - b^{0101}_{0101}(\tau)$ on the upper
half-plane. -/
theorem bSl4_0101_2000_sub_0101_eq {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_0101_2000 τ - bSl4_0101_0101 τ =
      -((ModularForm.eta (τ / 2)) ^ 3 * (ModularForm.eta (3 * τ)) ^ 2 /
        ((ModularForm.eta τ) ^ 4 * ModularForm.eta (3 * τ / 2))) := by
  have hq : ‖qPow (1 / 2) τ‖ < 1 := norm_qPow_lt_one (by norm_num) hτ
  have hdis := two_dissection_eulerE_cube_div_cube hq
  have he_half := eta_div_two_eq hτ
  have he3h := eta_three_halves_eq hτ
  have he1 : ModularForm.eta τ = qPow (1 / 48) τ ^ 2 * eulerE (qPow (1 / 2) τ ^ 2) := by
    simpa using eta_mul_half_base 1 one_pos hτ
  have he2 : ModularForm.eta (2 * τ) = qPow (1 / 48) τ ^ 4 * eulerE (qPow (1 / 2) τ ^ 4) := by
    simpa using eta_mul_half_base 2 (by norm_num) hτ
  have he3 : ModularForm.eta (3 * τ) = qPow (1 / 48) τ ^ 6 * eulerE (qPow (1 / 2) τ ^ 6) := by
    simpa using eta_mul_half_base 3 (by norm_num) hτ
  have he6 : ModularForm.eta (6 * τ) = qPow (1 / 48) τ ^ 12 * eulerE (qPow (1 / 2) τ ^ 12) := by
    simpa using eta_mul_half_base 6 (by norm_num) hτ
  have hq_half : qPow (1 / 2) τ = qPow (1 / 48) τ ^ 24 := by rw [qPow_pow]; norm_num
  have hq48 : qPow (1 / 48) τ ≠ 0 := qPow_ne_zero _ τ
  have hE2 : eulerE (qPow (1 / 2) τ ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE3 : eulerE (qPow (1 / 2) τ ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE4 : eulerE (qPow (1 / 2) τ ^ 4) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (qPow (1 / 2) τ ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE12 : eulerE (qPow (1 / 2) τ ^ 12) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [bSl4_0101_2000_def, bSl4_0101_0101_def, he_half, he1, he3h, he2, he3, he6]
  set E1 := eulerE (qPow (1 / 2) τ)
  set E2 := eulerE (qPow (1 / 2) τ ^ 2)
  set E3 := eulerE (qPow (1 / 2) τ ^ 3)
  set E4 := eulerE (qPow (1 / 2) τ ^ 4)
  set E6 := eulerE (qPow (1 / 2) τ ^ 6)
  set E12 := eulerE (qPow (1 / 2) τ ^ 12)
  set s := qPow (1 / 48) τ
  rw [hq_half] at hdis
  field_simp [hq48, hE2, hE3, hE4, hE6, hE12] at hdis ⊢
  linear_combination hdis

end EtaIdentities

/-! ### Part 2: 3-Dissections and All 7 Modular $S$-Transformations -/

section ThreeDissections

private def intMod3Equiv : ℤ ⊕ (ℤ ⊕ ℤ) ≃ ℤ where
  toFun
    | Sum.inl k => 3 * k
    | Sum.inr (Sum.inl k) => 3 * k + 1
    | Sum.inr (Sum.inr k) => 3 * k - 1
  invFun n :=
    if n % 3 = 0 then Sum.inl (n / 3)
    else if n % 3 = 1 then Sum.inr (Sum.inl (n / 3))
    else Sum.inr (Sum.inr (n / 3 + 1))
  left_inv := by
    rintro (k | k | k)
    · dsimp only; split_ifs with h1 h2 <;> [exact congrArg Sum.inl (by omega); omega; omega]
    · dsimp only; split_ifs with h1 h2 <;>
        [omega; exact congrArg (Sum.inr ∘ Sum.inl) (by omega); omega]
    · dsimp only; split_ifs with h1 h2 <;>
        [omega; omega; exact congrArg (Sum.inr ∘ Sum.inr) (by omega)]
  right_inv := by
    intro n; dsimp only; split_ifs with h1 h2 <;> dsimp only <;> omega

private def natMod3Equiv : ℕ ⊕ ℤ ≃ ℕ where
  toFun
    | Sum.inl m => 3 * m + 1
    | Sum.inr k => if 0 ≤ k then 3 * k.toNat else 3 * (-k - 1).toNat + 2
  invFun n :=
    if n % 3 = 1 then Sum.inl (n / 3)
    else if n % 3 = 0 then Sum.inr (n / 3 : ℤ)
    else Sum.inr (-((n / 3 : ℤ) + 1))
  left_inv := by
    rintro (m | k)
    · dsimp only; split_ifs with h1 h2 <;> [exact congrArg Sum.inl (by omega); omega; omega]
    · dsimp only; split_ifs <;> first | omega | (congr 1; omega)
  right_inv := by
    intro n; dsimp only; split_ifs with h1 h2
    · dsimp only; omega
    · dsimp only; split_ifs <;> omega
    · dsimp only; split_ifs <;> omega

private lemma neg_one_pow_natAbs_sq_loc (n : ℤ) : (-1 : ℂ) ^ (n.natAbs ^ 2) = (-1 : ℂ) ^ n := by
  have hpar : Even (n.natAbs ^ 2) ↔ Even n := by
    rw [Nat.even_pow, and_iff_left two_ne_zero, Int.even_iff, Nat.even_iff]; omega
  by_cases h : Even n
  · rw [(hpar.mpr h).neg_one_pow, h.neg_one_zpow]
  · rw [(Nat.not_even_iff_odd.mp (mt hpar.mp h)).neg_one_pow,
      (Int.not_even_iff_odd.mp h).neg_one_zpow]

private lemma ramanujanPhi_neg_three_dissection {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanPhi (-q) =
      ramanujanPhi (-(q ^ 9)) -
        2 * q * eulerE (q ^ 3) * eulerE (q ^ 18) ^ 2 / (eulerE (q ^ 6) * eulerE (q ^ 9)) := by
  have hnq : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  have hs := summable_ramanujanPhi hnq
  rw [ramanujanPhi_def, ← intMod3Equiv.tsum_eq]
  have hs0 : Summable fun k : ℤ ↦ (-q) ^ ((3 * k).natAbs ^ 2) :=
    hs.comp_injective fun a b h ↦ by omega
  have hs1 : Summable fun k : ℤ ↦ (-q) ^ ((3 * k + 1).natAbs ^ 2) :=
    hs.comp_injective fun a b h ↦ by omega
  have hs2 : Summable fun k : ℤ ↦ (-q) ^ ((3 * k - 1).natAbs ^ 2) :=
    hs.comp_injective fun a b h ↦ by omega
  have hs12 : HasSum (fun c : ℤ ⊕ ℤ ↦ (-q) ^ ((intMod3Equiv (Sum.inr c)).natAbs ^ 2))
      ((∑' k : ℤ, (-q) ^ ((3 * k + 1).natAbs ^ 2)) +
        ∑' k : ℤ, (-q) ^ ((3 * k - 1).natAbs ^ 2)) :=
    HasSum.sum (f := fun c : ℤ ⊕ ℤ ↦ (-q) ^ ((intMod3Equiv (Sum.inr c)).natAbs ^ 2))
      hs1.hasSum hs2.hasSum
  have htotal : HasSum (fun c : ℤ ⊕ (ℤ ⊕ ℤ) ↦ (-q) ^ ((intMod3Equiv c).natAbs ^ 2))
      ((∑' k : ℤ, (-q) ^ ((3 * k).natAbs ^ 2)) +
        ((∑' k : ℤ, (-q) ^ ((3 * k + 1).natAbs ^ 2)) +
          ∑' k : ℤ, (-q) ^ ((3 * k - 1).natAbs ^ 2))) :=
    HasSum.sum (f := fun c : ℤ ⊕ (ℤ ⊕ ℤ) ↦ (-q) ^ ((intMod3Equiv c).natAbs ^ 2))
      hs0.hasSum hs12
  rw [htotal.tsum_eq]
  have hsum0 : (∑' k : ℤ, (-q) ^ ((3 * k).natAbs ^ 2)) = ramanujanPhi (-(q ^ 9)) := by
    rw [ramanujanPhi_def]
    refine tsum_congr fun k ↦ ?_
    have hnat : (3 * k).natAbs ^ 2 = 9 * k.natAbs ^ 2 := by
      rw [Int.natAbs_mul]; norm_num; ring
    rw [hnat, pow_mul, show (-q) ^ 9 = -(q ^ 9) by ring]
  have hsum2 : (∑' k : ℤ, (-q) ^ ((3 * k - 1).natAbs ^ 2)) =
      ∑' k : ℤ, (-q) ^ ((3 * k + 1).natAbs ^ 2) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    dsimp [Equiv.neg]
    congr 2; omega
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq9 : ‖q ^ 9‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq18 : ‖q ^ 18‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hjtp := jacobi_triple_product (q := q ^ 18) (z := q ^ 15) hq18 (pow_ne_zero 15 hq0)
  rw [show q ^ 18 / q ^ 15 = q ^ 3 by field_simp [hq0]] at hjtp
  have hsum1 : (∑' k : ℤ, (-q) ^ ((3 * k + 1).natAbs ^ 2)) =
      -(q * (TauCeti.qPochhammerInf (q ^ 18) (q ^ 18) *
        TauCeti.qPochhammerInf (q ^ 15) (q ^ 18) *
        TauCeti.qPochhammerInf (q ^ 3) (q ^ 18))) := by
    rw [hjtp, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    rw [neg_eq_neg_one_mul q, mul_pow, neg_one_pow_natAbs_sq_loc,
      ← zpow_natCast q ((3 * k + 1).natAbs ^ 2), ← zpow_natCast q 15, ← zpow_natCast q 18,
      ← zpow_mul, ← zpow_mul]
    have hsign : (-1 : ℂ) ^ (3 * k + 1) = -((-1 : ℂ) ^ k) := by
      have h3k : (-1 : ℂ) ^ (3 * k) = (-1 : ℂ) ^ k := by
        rw [zpow_mul, show (-1 : ℂ) ^ (3 : ℤ) = -1 by norm_num]
      rw [zpow_add₀ (by norm_num), h3k, zpow_one]; ring
    have hexp : (((3 * k + 1).natAbs ^ 2 : ℕ) : ℤ) =
        1 + (15 * k + 18 * (k * (k - 1) / 2)) := by
      have hsq : (((3 * k + 1).natAbs ^ 2 : ℕ) : ℤ) = (3 * k + 1) ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
        Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
      rw [hsq]; linarith
    rw [hsign, hexp, zpow_add₀ hq0, zpow_one, zpow_add₀ hq0]
    norm_num; ring
  have hmod3 := qPochhammerInf_eq_mul_mod_three (a := q ^ 3) (r := q ^ 6) hq6
  rw [show (q ^ 6) ^ 3 = q ^ 18 by ring, show q ^ 3 * q ^ 6 = q ^ 9 by ring,
    show q ^ 3 * (q ^ 6) ^ 2 = q ^ 15 by ring] at hmod3
  have hev3 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 3) hq3
  rw [show q ^ 3 * q ^ 3 = q ^ 6 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring] at hev3
  have hev9 := QCalculus.qPochhammerInf_eq_mul_even_odd (q ^ 9) hq9
  rw [show q ^ 9 * q ^ 9 = q ^ 18 by ring, show (q ^ 9) ^ 2 = q ^ 18 by ring] at hev9
  have hE6 : eulerE (q ^ 6) ≠ 0 := eulerE_ne_zero hq6
  have hE9 : eulerE (q ^ 9) ≠ 0 := eulerE_ne_zero hq9
  have hE18 : eulerE (q ^ 18) ≠ 0 := eulerE_ne_zero hq18
  have hprod : TauCeti.qPochhammerInf (q ^ 18) (q ^ 18) *
      TauCeti.qPochhammerInf (q ^ 15) (q ^ 18) *
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 18) =
      eulerE (q ^ 3) * eulerE (q ^ 18) ^ 2 / (eulerE (q ^ 6) * eulerE (q ^ 9)) := by
    have hq9_18_ne : TauCeti.qPochhammerInf (q ^ 9) (q ^ 18) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq18 hq9
    simp only [eulerE_def] at hE6 hE9 hE18 ⊢
    rw [hev3, hev9, hmod3]
    field_simp [hE6, hE18, hq9_18_ne]
  rw [hsum0, hsum2, hsum1, hprod]; ring

/-- 3-dissection of $\eta(\tau)^2 / \eta(2\tau)$ (equivalently $\phi(-q)$) on the upper
half-plane. -/
theorem eta_three_dissection_phi_neg {τ : ℂ} (hτ : 0 < τ.im) :
    (ModularForm.eta τ) ^ 2 / ModularForm.eta (2 * τ) =
      (ModularForm.eta (9 * τ)) ^ 2 / ModularForm.eta (18 * τ) -
        2 * ModularForm.eta (3 * τ) * (ModularForm.eta (18 * τ)) ^ 2 /
          (ModularForm.eta (6 * τ) * ModularForm.eta (9 * τ)) := by
  have hq : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one hτ
  have hq9 : ‖qPow 1 τ ^ 9‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hdis := ramanujanPhi_neg_three_dissection (qPow_ne_zero 1 τ) hq
  rw [ramanujanPhi_neg_eq_prod hq, ramanujanPhi_neg_eq_prod hq9,
    show (qPow 1 τ ^ 9) ^ 2 = qPow 1 τ ^ 18 by ring] at hdis
  obtain ⟨he1, he2, he3, he6⟩ := eta_eq_1_2_3_6 hτ
  have he9 : ModularForm.eta (9 * τ) = qPow (1 / 24) τ ^ 9 * eulerE (qPow 1 τ ^ 9) := by
    simpa using eta_nat_eq 9 (by norm_num) hτ
  have he18 : ModularForm.eta (18 * τ) = qPow (1 / 24) τ ^ 18 * eulerE (qPow 1 τ ^ 18) := by
    simpa using eta_nat_eq 18 (by norm_num) hτ
  have hq_1 : qPow 1 τ = qPow (1 / 24) τ ^ 24 := by rw [qPow_pow]; norm_num
  have hq24 : qPow (1 / 24) τ ≠ 0 := qPow_ne_zero _ τ
  have hE2 : eulerE (qPow 1 τ ^ 2) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE6 : eulerE (qPow 1 τ ^ 6) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE9 : eulerE (qPow 1 τ ^ 9) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE18 : eulerE (qPow 1 τ ^ 18) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [he1, he2, he3, he6, he9, he18]
  set E1 := eulerE (qPow 1 τ)
  set E2 := eulerE (qPow 1 τ ^ 2)
  set E3 := eulerE (qPow 1 τ ^ 3)
  set E6 := eulerE (qPow 1 τ ^ 6)
  set E9 := eulerE (qPow 1 τ ^ 9)
  set E18 := eulerE (qPow 1 τ ^ 18)
  set s := qPow (1 / 24) τ
  rw [hq_1] at hdis
  field_simp [hq24, hE2, hE6, hE9, hE18] at hdis ⊢
  linear_combination hdis

private lemma ramanujanPsi_three_dissection {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ramanujanPsi q =
      eulerE (q ^ 6) * eulerE (q ^ 9) ^ 2 / (eulerE (q ^ 3) * eulerE (q ^ 18)) +
        q * ramanujanPsi (q ^ 9) := by
  have hs := summable_ramanujanPsi hq
  rw [ramanujanPsi_def, ← natMod3Equiv.tsum_eq]
  have hs1 : Summable fun m : ℕ ↦ q ^ ((3 * m + 1) * (3 * m + 1 + 1) / 2) :=
    hs.comp_injective fun a b h ↦ by omega
  have hs02 : Summable fun k : ℤ ↦
      q ^ ((natMod3Equiv (Sum.inr k)) * (natMod3Equiv (Sum.inr k) + 1) / 2) :=
    hs.comp_injective (natMod3Equiv.injective.comp Sum.inr_injective)
  have htotal := HasSum.sum
    (f := fun c : ℕ ⊕ ℤ ↦ q ^ (natMod3Equiv c * (natMod3Equiv c + 1) / 2))
    hs1.hasSum hs02.hasSum
  rw [htotal.tsum_eq]
  have hsum1 : (∑' m : ℕ, q ^ ((3 * m + 1) * (3 * m + 1 + 1) / 2)) =
      q * ramanujanPsi (q ^ 9) := by
    rw [ramanujanPsi_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have h2m : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    have hexp : (3 * m + 1) * (3 * m + 1 + 1) / 2 = 1 + 9 * (m * (m + 1) / 2) := by
      have : 2 * (1 + 9 * (m * (m + 1) / 2)) = (3 * m + 1) * (3 * m + 1 + 1) := by
        have h9 : 2 * (9 * (m * (m + 1) / 2)) = 9 * (m * (m + 1)) := by omega
        linarith
      omega
    rw [hexp, pow_add, pow_one, pow_mul]
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hq9 : ‖q ^ 9‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hjtp := jacobi_triple_product (q := q ^ 9) (z := -(q ^ 6)) hq9
    (neg_ne_zero.mpr (pow_ne_zero 6 hq0))
  rw [show q ^ 9 / -(q ^ 6) = -(q ^ 3) by field_simp [hq0]] at hjtp
  have hsum02 : (∑' k : ℤ,
      q ^ ((natMod3Equiv (Sum.inr k)) * (natMod3Equiv (Sum.inr k) + 1) / 2)) =
      TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) *
        TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 9) *
        TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 9) := by
    rw [hjtp]
    refine tsum_congr fun k ↦ ?_
    rw [neg_eq_neg_one_mul (q ^ 6), mul_zpow, ← mul_assoc, ← mul_zpow,
      show (-1 : ℂ) * -1 = 1 by ring, one_zpow, one_mul,
      ← zpow_natCast q, ← zpow_natCast q 6, ← zpow_natCast q 9, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hq0]
    congr 1
    have hdiv : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
    have heval : natMod3Equiv (Sum.inr k) =
        if 0 ≤ k then 3 * k.toNat else 3 * (-k - 1).toNat + 2 := rfl
    rw [heval]
    have hmul : 2 * (6 * k + 9 * (k * (k - 1) / 2)) = 3 * k * (3 * k + 1) := by
      have hring : 12 * k + 9 * (k * (k - 1)) = 3 * k * (3 * k + 1) := by ring
      linarith
    split_ifs with hk
    · have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      have hnat : 2 * (3 * k.toNat * (3 * k.toNat + 1) / 2) = 3 * k.toNat * (3 * k.toNat + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (3 * k.toNat)).two_dvd
      have hint : (2 : ℤ) * ((3 * k.toNat * (3 * k.toNat + 1) / 2 : ℕ) : ℤ) =
          3 * k * (3 * k + 1) := by
        calc (2 : ℤ) * ((3 * k.toNat * (3 * k.toNat + 1) / 2 : ℕ) : ℤ)
            = ((2 * (3 * k.toNat * (3 * k.toNat + 1) / 2) : ℕ) : ℤ) := by
              rw [Nat.cast_mul, Nat.cast_ofNat]
          _ = ((3 * k.toNat * (3 * k.toNat + 1) : ℕ) : ℤ) := congrArg Nat.cast hnat
          _ = 3 * k * (3 * k + 1) := by push_cast; rw [hk_eq]
      change ((3 * k.toNat * (3 * k.toNat + 1) / 2 : ℕ) : ℤ) = 6 * k + 9 * (k * (k - 1) / 2)
      linarith
    · have hk' : 0 ≤ -k - 1 := by omega
      have hk_eq : ((-k - 1).toNat : ℤ) = -k - 1 := Int.toNat_of_nonneg hk'
      set j := (-k - 1).toNat
      have hnat : 2 * ((3 * j + 2) * (3 * j + 2 + 1) / 2) = (3 * j + 2) * (3 * j + 2 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (3 * j + 2)).two_dvd
      have hint : (2 : ℤ) * (((3 * j + 2) * (3 * j + 2 + 1) / 2 : ℕ) : ℤ) =
          3 * k * (3 * k + 1) := by
        calc (2 : ℤ) * (((3 * j + 2) * (3 * j + 2 + 1) / 2 : ℕ) : ℤ)
            = ((2 * ((3 * j + 2) * (3 * j + 2 + 1) / 2) : ℕ) : ℤ) := by
              rw [Nat.cast_mul, Nat.cast_ofNat]
          _ = (((3 * j + 2) * (3 * j + 2 + 1) : ℕ) : ℤ) := congrArg Nat.cast hnat
          _ = 3 * k * (3 * k + 1) := by push_cast; rw [hk_eq]; ring
      change (((3 * j + 2) * (3 * j + 2 + 1) / 2 : ℕ) : ℤ) = 6 * k + 9 * (k * (k - 1) / 2)
      linarith
  have hmod3 := qPochhammerInf_eq_mul_mod_three (a := -(q ^ 3)) (r := q ^ 3) hq3
  rw [show (q ^ 3) ^ 3 = q ^ 9 by ring, show -(q ^ 3) * q ^ 3 = -(q ^ 6) by ring,
    show -(q ^ 3) * (q ^ 3) ^ 2 = -(q ^ 9) by ring] at hmod3
  have hneg3 := qPochhammerInf_neg_self_eq hq3
  rw [show (q ^ 3) ^ 2 = q ^ 6 by ring] at hneg3
  have hneg9 := qPochhammerInf_neg_self_eq hq9
  rw [show (q ^ 9) ^ 2 = q ^ 18 by ring] at hneg9
  have hE3 : eulerE (q ^ 3) ≠ 0 := eulerE_ne_zero hq3
  have hE9 : eulerE (q ^ 9) ≠ 0 := eulerE_ne_zero hq9
  have hE18 : eulerE (q ^ 18) ≠ 0 := eulerE_ne_zero (norm_pow_lt_one hq (by norm_num))
  have hprod : TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) *
      TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 9) *
      TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 9) =
      eulerE (q ^ 6) * eulerE (q ^ 9) ^ 2 / (eulerE (q ^ 3) * eulerE (q ^ 18)) := by
    have hq9_neg_ne : TauCeti.qPochhammerInf (-(q ^ 9)) (q ^ 9) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq9 (by simpa only [norm_neg] using hq9)
    have h1 : TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 9) *
        TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 9) =
        TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 3) /
          TauCeti.qPochhammerInf (-(q ^ 9)) (q ^ 9) :=
      eq_div_of_mul_eq hq9_neg_ne hmod3.symm
    have h2 : TauCeti.qPochhammerInf (q ^ 9) (q ^ 9) *
        TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 9) *
        TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 9) =
        eulerE (q ^ 9) * (TauCeti.qPochhammerInf (-(q ^ 3)) (q ^ 9) *
          TauCeti.qPochhammerInf (-(q ^ 6)) (q ^ 9)) := by
      simp only [eulerE_def]; ring
    rw [h2, h1, hneg3, hneg9]
    field_simp [hE3, hE9, hE18]
  rw [hsum1, hsum02, hprod, add_comm]

/-- 3-dissection of $\eta(2\tau)^2 / \eta(\tau)$ (equivalently $q^{1/8}\psi(q)$) on the upper
half-plane. -/
theorem eta_three_dissection_psi {τ : ℂ} (hτ : 0 < τ.im) :
    (ModularForm.eta (2 * τ)) ^ 2 / ModularForm.eta τ =
      ModularForm.eta (6 * τ) * (ModularForm.eta (9 * τ)) ^ 2 /
          (ModularForm.eta (3 * τ) * ModularForm.eta (18 * τ)) +
        (ModularForm.eta (18 * τ)) ^ 2 / ModularForm.eta (9 * τ) := by
  have hq : ‖qPow 1 τ‖ < 1 := norm_qPow_one_lt_one hτ
  have hq9 : ‖qPow 1 τ ^ 9‖ < 1 := norm_pow_lt_one hq (by norm_num)
  have hdis := ramanujanPsi_three_dissection (qPow_ne_zero 1 τ) hq
  rw [ramanujanPsi_eq_prod hq, ramanujanPsi_eq_prod hq9,
    show (qPow 1 τ ^ 9) ^ 2 = qPow 1 τ ^ 18 by ring] at hdis
  obtain ⟨he1, he2, he3, he6⟩ := eta_eq_1_2_3_6 hτ
  have he9 : ModularForm.eta (9 * τ) = qPow (1 / 24) τ ^ 9 * eulerE (qPow 1 τ ^ 9) := by
    simpa using eta_nat_eq 9 (by norm_num) hτ
  have he18 : ModularForm.eta (18 * τ) = qPow (1 / 24) τ ^ 18 * eulerE (qPow 1 τ ^ 18) := by
    simpa using eta_nat_eq 18 (by norm_num) hτ
  have hq_1 : qPow 1 τ = qPow (1 / 24) τ ^ 24 := by rw [qPow_pow]; norm_num
  have hq24 : qPow (1 / 24) τ ≠ 0 := qPow_ne_zero _ τ
  have hE1 : eulerE (qPow 1 τ) ≠ 0 := eulerE_ne_zero hq
  have hE3 : eulerE (qPow 1 τ ^ 3) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE9 : eulerE (qPow 1 τ ^ 9) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  have hE18 : eulerE (qPow 1 τ ^ 18) ≠ 0 := eulerE_pow_ne_zero hq (by norm_num)
  rw [he1, he2, he3, he6, he9, he18]
  set E1 := eulerE (qPow 1 τ)
  set E2 := eulerE (qPow 1 τ ^ 2)
  set E3 := eulerE (qPow 1 τ ^ 3)
  set E6 := eulerE (qPow 1 τ ^ 6)
  set E9 := eulerE (qPow 1 τ ^ 9)
  set E18 := eulerE (qPow 1 τ ^ 18)
  set s := qPow (1 / 24) τ
  rw [hq_1] at hdis
  field_simp [hq24, hE1, hE3, hE9, hE18] at hdis ⊢
  linear_combination hdis

end ThreeDissections

section ModularSTransforms

/-- Modular $S$-transformation (1 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{2000}_{2000}(-1/\tau) - b^{2000}_{0020}(-1/\tau) =
2 (b^{1100}_{1100}(\tau) + b^{1100}_{0011}(\tau))$. -/
theorem bSl4_2000_diff_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_2000_2000 (-1 / τ) - bSl4_2000_0020 (-1 / τ) =
      2 * (bSl4_1100_1100 τ + bSl4_1100_0011 τ) := by
  rw [bSl4_2000_2000_sub_0020, bSl4_2000_diff_def, bSl4_1100_sum_eq hτ]
  have h2 := eta_mul_neg_one_div_div (c := 2) (by norm_num) hτ
  norm_num at h2
  have hS : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos (im_neg_one_div_pos hτ)
  have hS2 : ModularForm.eta (2 * (-1 / τ)) ≠ 0 := by
    simpa using eta_rat_ne_zero (c := 2) (by norm_num) (im_neg_one_div_pos hτ)
  have he1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have heh : ModularForm.eta (τ / 2) ≠ 0 := by
    have := eta_rat_ne_zero (c := 1 / 2) (by norm_num) hτ
    simpa [div_eq_mul_inv, mul_comm] using this
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by simpa using sqrt_ofReal_sq (c := 2) (by norm_num)
  have h2sq : (ModularForm.eta (2 * (-1 / τ)) / ModularForm.eta (-1 / τ)) ^ 2 =
      2⁻¹ * (ModularForm.eta (τ / 2) / ModularForm.eta τ) ^ 2 := by
    rw [h2, mul_pow, inv_pow, hs2]
  set a := ModularForm.eta (-1 / τ)
  set b := ModularForm.eta (2 * (-1 / τ))
  set c := ModularForm.eta τ
  set d := ModularForm.eta (τ / 2)
  field_simp [hS, hS2, he1, heh] at h2sq ⊢
  linear_combination -h2sq

private lemma bSl4_1100_diff_S_invariant {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_1100_1100 (-1 / τ) - bSl4_1100_0011 (-1 / τ) =
      bSl4_1100_1100 τ - bSl4_1100_0011 τ := by
  have hτ' : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  rw [bSl4_1100_diff_eq hτ', bSl4_1100_diff_eq hτ]
  have h2m := eta_mul_neg_one_div_div (c := 2) (by norm_num) hτ
  have h2d := eta_neg_one_div_mul_div (c := 2) (by norm_num) hτ
  norm_num at h2m h2d
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have harg : -1 / τ / 2 = -1 / (2 * τ) := by field_simp [hτ0]
  rw [harg]
  have hS : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos hτ'
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  calc
    ModularForm.eta (-1 / (2 * τ)) ^ 2 * ModularForm.eta (2 * (-1 / τ)) ^ 2 /
        ModularForm.eta (-1 / τ) ^ 4
      = (ModularForm.eta (-1 / (2 * τ)) / ModularForm.eta (-1 / τ)) ^ 2 *
          (ModularForm.eta (2 * (-1 / τ)) / ModularForm.eta (-1 / τ)) ^ 2 := by
        field_simp [hS]
    _ = ((Real.sqrt 2 : ℂ) * (ModularForm.eta (2 * τ) / ModularForm.eta τ)) ^ 2 *
          ((Real.sqrt 2 : ℂ)⁻¹ * (ModularForm.eta (τ / 2) / ModularForm.eta τ)) ^ 2 := by
        rw [h2d, h2m]
    _ = ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (2 * τ) ^ 2 / ModularForm.eta τ ^ 4 := by
        field_simp [hs2_ne, eta_ne_zero_of_im_pos hτ]

/-- Modular $S$-transformation (6 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{1100}_{1100}(-1/\tau) = \frac{1}{4}(b^{2000}_{2000}(\tau) - b^{2000}_{0020}(\tau) +
2 b^{1100}_{1100}(\tau) - 2 b^{1100}_{0011}(\tau))$. -/
theorem bSl4_1100_1100_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_1100_1100 (-1 / τ) =
      (4 : ℂ)⁻¹ * (bSl4_2000_2000 τ - bSl4_2000_0020 τ +
        2 * bSl4_1100_1100 τ - 2 * bSl4_1100_0011 τ) := by
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have hinv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hsum := bSl4_2000_diff_S_transform (im_neg_one_div_pos hτ)
  rw [hinv] at hsum
  have hdiff := bSl4_1100_diff_S_invariant hτ
  linear_combination -hsum / 4 + hdiff / 2

/-- Modular $S$-transformation (7 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{1100}_{0011}(-1/\tau) = \frac{1}{4}(b^{2000}_{2000}(\tau) - b^{2000}_{0020}(\tau) -
2 b^{1100}_{1100}(\tau) + 2 b^{1100}_{0011}(\tau))$. -/
theorem bSl4_1100_0011_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_1100_0011 (-1 / τ) =
      (4 : ℂ)⁻¹ * (bSl4_2000_2000 τ - bSl4_2000_0020 τ -
        2 * bSl4_1100_1100 τ + 2 * bSl4_1100_0011 τ) := by
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have hinv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hsum := bSl4_2000_diff_S_transform (im_neg_one_div_pos hτ)
  rw [hinv] at hsum
  have hdiff := bSl4_1100_diff_S_invariant hτ
  linear_combination -hsum / 4 - hdiff / 2

/-- Modular $S$-transformation (4 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{2000}_{0101}(-1/\tau) = \frac{1}{4\sqrt{3}}(b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) -
2 b^{2000}_{0101}(\tau) - 2 b^{0101}_{0101}(\tau) + 2 b^{0101}_{2000}(\tau))$. -/
theorem bSl4_2000_0101_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_2000_0101 (-1 / τ) =
      (4 * (Real.sqrt 3 : ℂ))⁻¹ *
        (bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ -
          2 * bSl4_0101_0101 τ + 2 * bSl4_0101_2000 τ) := by
  have h2 := eta_mul_neg_one_div_div (c := 2) (by norm_num) hτ
  have h3 := eta_mul_neg_one_div_div (c := 3) (by norm_num) hτ
  have h6 := eta_mul_neg_one_div_div (c := 6) (by norm_num) hτ
  norm_num at h2 h3 h6
  have hS : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos (im_neg_one_div_pos hτ)
  have hS3 : ModularForm.eta (3 * (-1 / τ)) ≠ 0 := by
    simpa using eta_rat_ne_zero (c := 3) (by norm_num) (im_neg_one_div_pos hτ)
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by simpa using sqrt_ofReal_sq (c := 2) (by norm_num)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by simpa using sqrt_ofReal_sq (c := 3) (by norm_num)
  have hs6 : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by simpa using sqrt_ofReal_sq (c := 6) (by norm_num)
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have he1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have he_third : ModularForm.eta (τ / 3) ≠ 0 := by
    have := eta_rat_ne_zero (c := 1 / 3) (by norm_num) hτ
    simpa [div_eq_mul_inv, mul_comm] using this
  have hlhs : bSl4_2000_0101 (-1 / τ) =
      (4 * (Real.sqrt 3 : ℂ))⁻¹ *
        (ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (τ / 6) ^ 2 /
          (ModularForm.eta τ ^ 3 * ModularForm.eta (τ / 3))) := by
    rw [bSl4_2000_0101_def]
    have hrewrite : ModularForm.eta (2 * (-1 / τ)) ^ 2 * ModularForm.eta (6 * (-1 / τ)) ^ 2 /
        (ModularForm.eta (-1 / τ) ^ 3 * ModularForm.eta (3 * (-1 / τ))) =
        (ModularForm.eta (2 * (-1 / τ)) / ModularForm.eta (-1 / τ)) ^ 2 *
          (ModularForm.eta (6 * (-1 / τ)) / ModularForm.eta (-1 / τ)) ^ 2 /
          (ModularForm.eta (3 * (-1 / τ)) / ModularForm.eta (-1 / τ)) := by
      field_simp [hS, hS3]
    rw [hrewrite, h2, h3, h6]
    have hcoeff : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ((Real.sqrt 6 : ℂ)⁻¹) ^ 2 /
        (Real.sqrt 3 : ℂ)⁻¹ = (4 * (Real.sqrt 3 : ℂ))⁻¹ := by
      rw [inv_pow, inv_pow, hs2, hs6]
      field_simp [hs3_ne]
      linear_combination 4 * hs3
    calc
      ((Real.sqrt 2 : ℂ)⁻¹ * (ModularForm.eta (τ / 2) / ModularForm.eta τ)) ^ 2 *
          ((Real.sqrt 6 : ℂ)⁻¹ * (ModularForm.eta (τ / 6) / ModularForm.eta τ)) ^ 2 /
          ((Real.sqrt 3 : ℂ)⁻¹ * (ModularForm.eta (τ / 3) / ModularForm.eta τ))
        = (((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * ((Real.sqrt 6 : ℂ)⁻¹) ^ 2 / (Real.sqrt 3 : ℂ)⁻¹) *
            (ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (τ / 6) ^ 2 /
              (ModularForm.eta τ ^ 3 * ModularForm.eta (τ / 3))) := by
          field_simp [he1, he_third, hs2_ne, hs3_ne, hs6_ne]
      _ = (4 * (Real.sqrt 3 : ℂ))⁻¹ *
            (ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (τ / 6) ^ 2 /
              (ModularForm.eta τ ^ 3 * ModularForm.eta (τ / 3))) := by rw [hcoeff]
  have hrhs_comb : bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ -
      2 * bSl4_0101_0101 τ + 2 * bSl4_0101_2000 τ =
      (bSl4_2000_sum τ - 2 * bSl4_2000_0101 τ) +
        2 * (bSl4_0101_2000 τ - bSl4_0101_0101 τ) := by
    rw [bSl4_2000_2000_add_0020]; ring
  rw [hlhs, hrhs_comb, bSl4_2000_sum_sub_two_0101_eq hτ, bSl4_0101_2000_sub_0101_eq hτ]
  congr 1
  set w := τ / 6
  have hw : 0 < w.im := im_div_ofReal_pos (c := 6) (by norm_num) hτ
  have hdis := eta_three_dissection_phi_neg hw
  have h2w : 2 * w = τ / 3 := by simp only [w]; ring
  have h3w : 3 * w = τ / 2 := by simp only [w]; ring
  have h6w : 6 * w = τ := by simp only [w]; ring
  have h9w : 9 * w = 3 * τ / 2 := by simp only [w]; ring
  have h18w : 18 * w = 3 * τ := by simp only [w]; ring
  rw [h2w, h3w, h6w, h9w, h18w] at hdis
  have he3h : ModularForm.eta (3 * τ / 2) ≠ 0 := by
    have := eta_rat_ne_zero (c := 3 / 2) (by norm_num) hτ
    have harg : ((3 / 2 : ℚ) : ℂ) * τ = 3 * τ / 2 := by push_cast; ring
    rwa [harg] at this
  have he3 : ModularForm.eta (3 * τ) ≠ 0 := by
    simpa using eta_rat_ne_zero (c := 3) (by norm_num) hτ
  calc
    ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta w ^ 2 /
        (ModularForm.eta τ ^ 3 * ModularForm.eta (τ / 3))
      = ModularForm.eta (τ / 2) ^ 2 / ModularForm.eta τ ^ 3 *
          (ModularForm.eta w ^ 2 / ModularForm.eta (τ / 3)) := by field_simp [he1, he_third]
    _ = ModularForm.eta (τ / 2) ^ 2 / ModularForm.eta τ ^ 3 *
          (ModularForm.eta (3 * τ / 2) ^ 2 / ModularForm.eta (3 * τ) -
            2 * ModularForm.eta (τ / 2) * ModularForm.eta (3 * τ) ^ 2 /
              (ModularForm.eta τ * ModularForm.eta (3 * τ / 2))) := by rw [hdis]
    _ = ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (3 * τ / 2) ^ 2 /
          (ModularForm.eta τ ^ 3 * ModularForm.eta (3 * τ)) +
          2 * -(ModularForm.eta (τ / 2) ^ 3 * ModularForm.eta (3 * τ) ^ 2 /
            (ModularForm.eta τ ^ 4 * ModularForm.eta (3 * τ / 2))) := by
        field_simp [he1, he3h, he3]; ring

/-- Modular $S$-transformation (5 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{0101}_{0101}(-1/\tau) = \frac{1}{2\sqrt{3}}(b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) -
2 b^{2000}_{0101}(\tau) + b^{0101}_{0101}(\tau) - b^{0101}_{2000}(\tau))$. -/
theorem bSl4_0101_0101_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_0101_0101 (-1 / τ) =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ +
          bSl4_0101_0101 τ - bSl4_0101_2000 τ) := by
  have h2 := eta_mul_neg_one_div_div (c := 2) (by norm_num) hτ
  have h3 := eta_mul_neg_one_div_div (c := 3) (by norm_num) hτ
  have h6 := eta_mul_neg_one_div_div (c := 6) (by norm_num) hτ
  norm_num at h2 h3 h6
  have hS : ModularForm.eta (-1 / τ) ≠ 0 := eta_ne_zero_of_im_pos (im_neg_one_div_pos hτ)
  have hS6 : ModularForm.eta (6 * (-1 / τ)) ≠ 0 := by
    simpa using eta_rat_ne_zero (c := 6) (by norm_num) (im_neg_one_div_pos hτ)
  have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by simpa using sqrt_ofReal_sq (c := 2) (by norm_num)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by simpa using sqrt_ofReal_sq (c := 3) (by norm_num)
  have hs6_mul : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]; norm_num
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hs6_ne : (Real.sqrt 6 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have he1 : ModularForm.eta τ ≠ 0 := eta_ne_zero_of_im_pos hτ
  have he_sixth : ModularForm.eta (τ / 6) ≠ 0 := by
    have := eta_rat_ne_zero (c := 1 / 6) (by norm_num) hτ
    simpa [div_eq_mul_inv, mul_comm] using this
  have hlhs : bSl4_0101_0101 (-1 / τ) =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (ModularForm.eta (τ / 2) ^ 3 * ModularForm.eta (τ / 3) ^ 2 /
          (ModularForm.eta τ ^ 4 * ModularForm.eta (τ / 6))) := by
    rw [bSl4_0101_0101_def]
    have hrewrite : ModularForm.eta (2 * (-1 / τ)) ^ 3 * ModularForm.eta (3 * (-1 / τ)) ^ 2 /
        (ModularForm.eta (-1 / τ) ^ 4 * ModularForm.eta (6 * (-1 / τ))) =
        (ModularForm.eta (2 * (-1 / τ)) / ModularForm.eta (-1 / τ)) ^ 3 *
          (ModularForm.eta (3 * (-1 / τ)) / ModularForm.eta (-1 / τ)) ^ 2 /
          (ModularForm.eta (6 * (-1 / τ)) / ModularForm.eta (-1 / τ)) := by
      field_simp [hS, hS6]
    rw [hrewrite, h2, h3, h6]
    have hcoeff : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 /
        (Real.sqrt 6 : ℂ)⁻¹ = (2 * (Real.sqrt 3 : ℂ))⁻¹ := by
      rw [inv_pow, inv_pow, hs3, hs6_mul]
      field_simp [hs2_ne, hs3_ne]
      rw [hs2, hs3]; ring
    calc
      ((Real.sqrt 2 : ℂ)⁻¹ * (ModularForm.eta (τ / 2) / ModularForm.eta τ)) ^ 3 *
          ((Real.sqrt 3 : ℂ)⁻¹ * (ModularForm.eta (τ / 3) / ModularForm.eta τ)) ^ 2 /
          ((Real.sqrt 6 : ℂ)⁻¹ * (ModularForm.eta (τ / 6) / ModularForm.eta τ))
        = (((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 / (Real.sqrt 6 : ℂ)⁻¹) *
            (ModularForm.eta (τ / 2) ^ 3 * ModularForm.eta (τ / 3) ^ 2 /
              (ModularForm.eta τ ^ 4 * ModularForm.eta (τ / 6))) := by
          field_simp [he1, he_sixth, hs2_ne, hs3_ne, hs6_ne]
      _ = (2 * (Real.sqrt 3 : ℂ))⁻¹ *
            (ModularForm.eta (τ / 2) ^ 3 * ModularForm.eta (τ / 3) ^ 2 /
              (ModularForm.eta τ ^ 4 * ModularForm.eta (τ / 6))) := by rw [hcoeff]
  have hrhs_comb : bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ +
      bSl4_0101_0101 τ - bSl4_0101_2000 τ =
      (bSl4_2000_sum τ - 2 * bSl4_2000_0101 τ) -
        (bSl4_0101_2000 τ - bSl4_0101_0101 τ) := by
    rw [bSl4_2000_2000_add_0020]; ring
  rw [hlhs, hrhs_comb, bSl4_2000_sum_sub_two_0101_eq hτ, bSl4_0101_2000_sub_0101_eq hτ]
  congr 1
  set w := τ / 6
  have hw : 0 < w.im := im_div_ofReal_pos (c := 6) (by norm_num) hτ
  have hdis := eta_three_dissection_psi hw
  have h2w : 2 * w = τ / 3 := by simp only [w]; ring
  have h3w : 3 * w = τ / 2 := by simp only [w]; ring
  have h6w : 6 * w = τ := by simp only [w]; ring
  have h9w : 9 * w = 3 * τ / 2 := by simp only [w]; ring
  have h18w : 18 * w = 3 * τ := by simp only [w]; ring
  rw [h2w, h3w, h6w, h9w, h18w] at hdis
  have he_half : ModularForm.eta (τ / 2) ≠ 0 := by
    have := eta_rat_ne_zero (c := 1 / 2) (by norm_num) hτ
    simpa [div_eq_mul_inv, mul_comm] using this
  have he3h : ModularForm.eta (3 * τ / 2) ≠ 0 := by
    have := eta_rat_ne_zero (c := 3 / 2) (by norm_num) hτ
    have harg : ((3 / 2 : ℚ) : ℂ) * τ = 3 * τ / 2 := by push_cast; ring
    rwa [harg] at this
  have he3 : ModularForm.eta (3 * τ) ≠ 0 := by
    simpa using eta_rat_ne_zero (c := 3) (by norm_num) hτ
  calc
    ModularForm.eta (τ / 2) ^ 3 * ModularForm.eta (τ / 3) ^ 2 /
        (ModularForm.eta τ ^ 4 * ModularForm.eta w)
      = ModularForm.eta (τ / 2) ^ 3 / ModularForm.eta τ ^ 4 *
          (ModularForm.eta (τ / 3) ^ 2 / ModularForm.eta w) := by field_simp [he1, he_sixth]
    _ = ModularForm.eta (τ / 2) ^ 3 / ModularForm.eta τ ^ 4 *
          (ModularForm.eta τ * ModularForm.eta (3 * τ / 2) ^ 2 /
              (ModularForm.eta (τ / 2) * ModularForm.eta (3 * τ)) +
            ModularForm.eta (3 * τ) ^ 2 / ModularForm.eta (3 * τ / 2)) := by rw [hdis]
    _ = ModularForm.eta (τ / 2) ^ 2 * ModularForm.eta (3 * τ / 2) ^ 2 /
          (ModularForm.eta τ ^ 3 * ModularForm.eta (3 * τ)) -
          -(ModularForm.eta (τ / 2) ^ 3 * ModularForm.eta (3 * τ) ^ 2 /
            (ModularForm.eta τ ^ 4 * ModularForm.eta (3 * τ / 2))) := by
        field_simp [he1, he_half, he3h, he3]; ring

/-- Modular $S$-transformation (2 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{2000}_{2000}(-1/\tau) + b^{2000}_{0020}(-1/\tau) =
\frac{1}{2\sqrt{3}}(b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) + 6 b^{2000}_{0101}(\tau) +
6 b^{0101}_{0101}(\tau) + 2 b^{0101}_{2000}(\tau))$. -/
theorem bSl4_2000_sum_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_2000_2000 (-1 / τ) + bSl4_2000_0020 (-1 / τ) =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (bSl4_2000_2000 τ + bSl4_2000_0020 τ + 6 * bSl4_2000_0101 τ +
          6 * bSl4_0101_0101 τ + 2 * bSl4_0101_2000 τ) := by
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have hinv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hτ' : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hA := bSl4_2000_0101_S_transform hτ
  have hA' := bSl4_2000_0101_S_transform hτ'
  have hB' := bSl4_0101_0101_S_transform hτ'
  rw [hinv] at hA' hB'
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by simpa using sqrt_ofReal_sq (c := 3) (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hA_mul : 4 * (Real.sqrt 3 : ℂ) * bSl4_2000_0101 (-1 / τ) =
      bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ -
        2 * bSl4_0101_0101 τ + 2 * bSl4_0101_2000 τ := by
    rw [hA]; field_simp [hs3_ne]
  have hA'_mul : 4 * (Real.sqrt 3 : ℂ) * bSl4_2000_0101 τ =
      bSl4_2000_2000 (-1 / τ) + bSl4_2000_0020 (-1 / τ) - 2 * bSl4_2000_0101 (-1 / τ) -
        2 * bSl4_0101_0101 (-1 / τ) + 2 * bSl4_0101_2000 (-1 / τ) := by
    rw [hA']; field_simp [hs3_ne]
  have hB'_mul : 2 * (Real.sqrt 3 : ℂ) * bSl4_0101_0101 τ =
      bSl4_2000_2000 (-1 / τ) + bSl4_2000_0020 (-1 / τ) - 2 * bSl4_2000_0101 (-1 / τ) +
        bSl4_0101_0101 (-1 / τ) - bSl4_0101_2000 (-1 / τ) := by
    rw [hB']; field_simp [hs3_ne]
  have hkey : 2 * (Real.sqrt 3 : ℂ) * (bSl4_2000_2000 (-1 / τ) + bSl4_2000_0020 (-1 / τ)) =
      bSl4_2000_2000 τ + bSl4_2000_0020 τ + 6 * bSl4_2000_0101 τ +
        6 * bSl4_0101_0101 τ + 2 * bSl4_0101_2000 τ := by
    linear_combination
      (2 * (Real.sqrt 3 : ℂ) / 3) * (-hA'_mul - 2 * hB'_mul) + hA_mul +
        8 / 3 * (bSl4_2000_0101 τ + bSl4_0101_0101 τ) * hs3
  rw [← hkey]; field_simp [hs3_ne]

/-- Modular $S$-transformation (3 of 7, Theorem `\ref{th:sl4strfun}`):
$b^{0101}_{2000}(-1/\tau) = \frac{1}{2\sqrt{3}}(b^{2000}_{2000}(\tau) + b^{2000}_{0020}(\tau) +
6 b^{2000}_{0101}(\tau) - 3 b^{0101}_{0101}(\tau) - b^{0101}_{2000}(\tau))$. -/
theorem bSl4_0101_2000_S_transform {τ : ℂ} (hτ : 0 < τ.im) :
    bSl4_0101_2000 (-1 / τ) =
      (2 * (Real.sqrt 3 : ℂ))⁻¹ *
        (bSl4_2000_2000 τ + bSl4_2000_0020 τ + 6 * bSl4_2000_0101 τ -
          3 * bSl4_0101_0101 τ - bSl4_0101_2000 τ) := by
  have hτ0 : τ ≠ 0 := complex_ne_zero_of_im_pos hτ
  have hinv : -1 / (-1 / τ) = τ := by field_simp [hτ0]
  have hτ' : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hB := bSl4_0101_0101_S_transform hτ
  have hA' := bSl4_2000_0101_S_transform hτ'
  have hB' := bSl4_0101_0101_S_transform hτ'
  rw [hinv] at hA' hB'
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by simpa using sqrt_ofReal_sq (c := 3) (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt_ofReal_ne_zero (by norm_num)
  have hB_mul : 2 * (Real.sqrt 3 : ℂ) * bSl4_0101_0101 (-1 / τ) =
      bSl4_2000_2000 τ + bSl4_2000_0020 τ - 2 * bSl4_2000_0101 τ +
        bSl4_0101_0101 τ - bSl4_0101_2000 τ := by
    rw [hB]; field_simp [hs3_ne]
  have hA'_mul : 4 * (Real.sqrt 3 : ℂ) * bSl4_2000_0101 τ =
      bSl4_2000_2000 (-1 / τ) + bSl4_2000_0020 (-1 / τ) - 2 * bSl4_2000_0101 (-1 / τ) -
        2 * bSl4_0101_0101 (-1 / τ) + 2 * bSl4_0101_2000 (-1 / τ) := by
    rw [hA']; field_simp [hs3_ne]
  have hB'_mul : 2 * (Real.sqrt 3 : ℂ) * bSl4_0101_0101 τ =
      bSl4_2000_2000 (-1 / τ) + bSl4_2000_0020 (-1 / τ) - 2 * bSl4_2000_0101 (-1 / τ) +
        bSl4_0101_0101 (-1 / τ) - bSl4_0101_2000 (-1 / τ) := by
    rw [hB']; field_simp [hs3_ne]
  have hkey : 2 * (Real.sqrt 3 : ℂ) * bSl4_0101_2000 (-1 / τ) =
      bSl4_2000_2000 τ + bSl4_2000_0020 τ + 6 * bSl4_2000_0101 τ -
        3 * bSl4_0101_0101 τ - bSl4_0101_2000 τ := by
    linear_combination
      (2 * (Real.sqrt 3 : ℂ) / 3) * (-hA'_mul + hB'_mul) + hB_mul +
        (8 / 3 * bSl4_2000_0101 τ - 4 / 3 * bSl4_0101_0101 τ) * hs3
  rw [← hkey]; field_simp [hs3_ne]

end ModularSTransforms

end Papers.arxiv_2403_03464
