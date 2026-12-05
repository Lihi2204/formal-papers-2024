module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisheng Song, "Positive definiteness of a
   class of cyclic symmetric tensors", arXiv:2409.01747, https://arxiv.org/abs/2409.01747.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01747.BinaryQuarticDefs

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Binary Quartic (`a₄ = a₀ = 1`) Positivity Criteria

Algebraic real-polynomial characterization of positive semidefiniteness (`NormPsd`) and
positive definiteness (`NormPd`) for normalized quartics `X^4 + 4 p X^3 + 6 q X^2 + 4 r X + 1`
in Section 2 of `arXiv:2409.01747`.

## Main declarations

* `normEta`, `normChi`: normalized quartic invariants (`a₄ = a₀ = 1`).
* `NormPsd`, `NormPd`: algebraic conditions from `lem:21` in normalized coordinates.
* `normPsd_iff_isNonnegRealPoly`: `NormPsd p q r ↔ IsNonnegRealPoly (quarticPoly 1 (4*p) ...)`.
* `normPd_iff_isPosRealPoly`: `NormPd p q r ↔ IsPosRealPoly (X^4 + 4p X^3 + 6q X^2 + 4r X + 1)`.

## Source correspondence

* `main.tex` (`arXiv:2409.01747`), Section 2:
  - Normalized core for Lemma 2.1 (`\label{lem:21}`, `main.tex:65-82`).

## Formalization Notes

None in this normalized core module.
-/

public section

namespace Papers.arxiv_2409_01747

open Polynomial

/-! ### Normalized Binary Quartic Definitions & Resultant Identities -/

section NormalizedQuartic

/-- Normalized binary quartic invariant `\eta` (`a₄ = a₀ = 1`). -/
@[expose] def normEta (p q r : ℝ) : ℝ := 1 - 4 * p * r + 3 * q ^ 2

/-- Normalized binary quartic invariant `\chi` (`a₄ = a₀ = 1`). -/
@[expose] def normChi (p q r : ℝ) : ℝ := q + 2 * p * q * r - q ^ 3 - r ^ 2 - p ^ 2

/-- Normalized positive-semidefiniteness condition (`a₄ = a₀ = 1`). -/
@[expose] def NormPsd (p q r : ℝ) : Prop :=
  0 ≤ normEta p q r ^ 3 - 27 * normChi p q r ^ 2 ∧
  (p - r) ^ 2 ≤ 6 * q + 2 ∧
  ((-1 ≤ 3 * q ∧ 3 * q ≤ 3) ∨ (1 < q ∧ (p + r) ^ 2 ≤ 6 * q - 2))

/-- Normalized positive-definiteness condition (`a₄ = a₀ = 1`). -/
@[expose] def NormPd (p q r : ℝ) : Prop :=
  (normEta p q r ^ 3 - 27 * normChi p q r ^ 2 = 0 ∧
    p = r ∧ 2 * p ^ 2 + 1 = 3 * q ∧ 3 * q < 3) ∨
  (0 < normEta p q r ^ 3 - 27 * normChi p q r ^ 2 ∧
    (p - r) ^ 2 ≤ 6 * q + 2 ∧
    ((-1 < 3 * q ∧ 3 * q ≤ 3) ∨ (1 < q ∧ (p + r) ^ 2 ≤ 6 * q - 2)))

private lemma normPsd_neg_iff (p q r : ℝ) : NormPsd (-p) q (-r) ↔ NormPsd p q r := by
  have he : normEta (-p) q (-r) = normEta p q r := by simp [normEta]
  have hc : normChi (-p) q (-r) = normChi p q r := by simp [normChi]
  have h1 : (-p - -r) ^ 2 = (p - r) ^ 2 := by ring
  have h2 : (-p + -r) ^ 2 = (p + r) ^ 2 := by ring
  simp only [NormPsd, he, hc, h1, h2]

private lemma normPsd_of_normPd {p q r : ℝ} (h : NormPd p q r) : NormPsd p q r := by
  rcases h with ⟨hd, rfl, hpq, hlt⟩ | ⟨hd, hpr, hbr⟩
  · refine ⟨hd.symm.le, ?_, Or.inl ⟨?_, hlt.le⟩⟩
    · nlinarith only [hpq, sq_nonneg p]
    · nlinarith only [hpq, sq_nonneg p]
  · refine ⟨hd.le, hpr, ?_⟩
    rcases hbr with ⟨h1, h2⟩ | h2
    · exact Or.inl ⟨h1.le, h2⟩
    · exact Or.inr h2

private lemma norm_quartic_mul_quadratics (a b c d : ℝ) :
    (X ^ 2 + C a * X + C b) * (X ^ 2 + C c * X + C d) =
      quarticPoly 1 (a + c) (b + d + a * c) (a * d + b * c) (b * d) := by
  simp only [quarticPoly_def, C_add, C_mul, C_1]; ring

private lemma norm_disc_mul_quadratics {a b c d p q r : ℝ}
    (hp : a + c = 4 * p) (hq : b + d + a * c = 6 * q) (hr : a * d + b * c = 4 * r)
    (hbd : b * d = 1) :
    256 * (normEta p q r ^ 3 - 27 * normChi p q r ^ 2) =
      (a ^ 2 - 4 * b) * (c ^ 2 - 4 * d) * ((b - d) ^ 2 + (a - c) * (a * d - b * c)) ^ 2 := by
  have h256 : 256 * (normEta p q r ^ 3 - 27 * normChi p q r ^ 2) =
      quarticDisc 1 (4 * p) (6 * q) (4 * r) 1 := by
    rw [quarticDisc_tensor2]; simp [normEta, normChi]
  have hq1 : quarticDisc 1 (4 * p) (6 * q) (4 * r) 1 =
      quarticDisc 1 (a + c) (b + d + a * c) (a * d + b * c) (b * d) := by
    rw [hp, hq, hr, hbd]
  rw [h256, hq1, quarticDisc_def]; ring

private lemma resultant_quadratic_eval {r₁ r₂ c d : ℝ} :
    (X ^ 2 + C c * X + C d).eval r₁ * (X ^ 2 + C c * X + C d).eval r₂ =
      (r₁ * r₂ - d) ^ 2 + (-(r₁ + r₂) - c) * (-(r₁ + r₂) * d - r₁ * r₂ * c) := by
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

private lemma uv_identities {a b c d t u v p q r : ℝ} (ht : t ≠ 0)
    (hb : b = t ^ 2) (hd : d = 1 / t ^ 2) (ha : a = u * t) (hc : c = v / t)
    (hp : a + c = 4 * p) (hq : b + d + a * c = 6 * q) (hr : a * d + b * c = 4 * r) :
    16 * (6 * q + 2 - (p - r) ^ 2) = (t - 1 / t) ^ 2 * (16 - (u - v) ^ 2) + 16 * (4 + u * v) ∧
    16 * (6 * q - 2 - (p + r) ^ 2) = (t - 1 / t) ^ 2 * (16 - (u + v) ^ 2) - 4 * (u - v) ^ 2 ∧
    6 * q + 2 = (t - 1 / t) ^ 2 + (4 + u * v) ∧
    6 * q - 6 = (t - 1 / t) ^ 2 + (u * v - 4) ∧
    (b - d) ^ 2 + (a - c) * (a * d - b * c) =
      ((t - 1 / t) ^ 2) ^ 2 + (4 - u * v) * (t - 1 / t) ^ 2 + (u - v) ^ 2 := by
  have hp' : 4 * p = u * t + v / t := by rw [← ha, ← hc]; exact hp.symm
  have hq' : 6 * q = t ^ 2 + 1 / t ^ 2 + u * v := by
    calc 6 * q = b + d + a * c := hq.symm
      _ = t ^ 2 + 1 / t ^ 2 + (u * t) * (v / t) := by rw [hb, hd, ha, hc]
      _ = t ^ 2 + 1 / t ^ 2 + u * v := by field_simp [ht]
  have hr' : 4 * r = u / t + v * t := by
    calc 4 * r = a * d + b * c := hr.symm
      _ = (u * t) * (1 / t ^ 2) + t ^ 2 * (v / t) := by rw [ha, hb, hc, hd]
      _ = u / t + v * t := by field_simp [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show 16 * (6 * q + 2 - (p - r) ^ 2) = 16 * (6 * q) + 32 - (4 * p - 4 * r) ^ 2 by ring,
      hq', hp', hr']
    field_simp [ht]; ring
  · rw [show 16 * (6 * q - 2 - (p + r) ^ 2) = 16 * (6 * q) - 32 - (4 * p + 4 * r) ^ 2 by ring,
      hq', hp', hr']
    field_simp [ht]; ring
  · rw [hq']; field_simp [ht]; ring
  · rw [hq']; field_simp [ht]; ring
  · rw [hb, hd, ha, hc]; field_simp [ht]; ring

private lemma normPsd_of_uv {t u v a b c d p q r : ℝ} (ht : t ≠ 0)
    (hb : b = t ^ 2) (hd : d = 1 / t ^ 2) (ha : a = u * t) (hc : c = v / t)
    (hp : a + c = 4 * p) (hq : b + d + a * c = 6 * q) (hr : a * d + b * c = 4 * r)
    (hbd : b * d = 1) (ha_disc : a ^ 2 ≤ 4 * b) (hc_disc : c ^ 2 ≤ 4 * d)
    (hu2 : u ^ 2 ≤ 4) (hv2 : v ^ 2 ≤ 4) : NormPsd p q r := by
  have huv_ge : -4 ≤ u * v := by nlinarith only [hu2, hv2, sq_nonneg (u + v)]
  have huv_le : u * v ≤ 4 := by nlinarith only [hu2, hv2, sq_nonneg (u - v)]
  have huv_diff : (u - v) ^ 2 ≤ 16 := by nlinarith only [hu2, hv2, sq_nonneg (u + v)]
  have huv_sum : (u + v) ^ 2 ≤ 16 := by nlinarith only [hu2, hv2, sq_nonneg (u - v)]
  obtain ⟨id1, id2, id3, id4, _⟩ := uv_identities ht hb hd ha hc hp hq hr
  set w : ℝ := (t - 1 / t) ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  have hdisc_nn : 0 ≤ normEta p q r ^ 3 - 27 * normChi p q r ^ 2 := by
    have hd_eq2 := norm_disc_mul_quadratics hp hq hr hbd
    have hfac : 0 ≤ (a ^ 2 - 4 * b) * (c ^ 2 - 4 * d) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha_disc) (sub_nonpos.mpr hc_disc)
    have hR2 : 0 ≤ ((b - d) ^ 2 + (a - c) * (a * d - b * c)) ^ 2 := sq_nonneg _
    linarith only [hd_eq2, mul_nonneg hfac hR2]
  have hpr_le : (p - r) ^ 2 ≤ 6 * q + 2 := by
    have ht1 : 0 ≤ w * (16 - (u - v) ^ 2) := mul_nonneg hw (sub_nonneg.mpr huv_diff)
    linarith only [id1, ht1, huv_ge]
  have hq_lb : -1 ≤ 3 * q := by linarith only [id3, hw, huv_ge]
  refine ⟨hdisc_nn, hpr_le, ?_⟩
  rcases le_or_gt q 1 with hq1 | hq1
  · exact Or.inl ⟨hq_lb, by linarith only [hq1]⟩
  · refine Or.inr ⟨hq1, ?_⟩
    have hw_gt : 4 - u * v < w := by linarith only [id4, hq1]
    have hw_mul : (4 - u * v) * (16 - (u + v) ^ 2) ≤ w * (16 - (u + v) ^ 2) :=
      mul_le_mul_of_nonneg_right hw_gt.le (sub_nonneg.mpr huv_sum)
    have hid_alg : (4 - u * v) * (16 - (u + v) ^ 2) - 4 * (u - v) ^ 2 =
        4 * (4 - u ^ 2) * (4 - v ^ 2) + (8 + u * v) * (u - v) ^ 2 := by ring
    have h4u : 0 ≤ 4 * (4 - u ^ 2) * (4 - v ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu2)) (sub_nonneg.mpr hv2)
    have h8uv : 0 ≤ (8 + u * v) * (u - v) ^ 2 :=
      mul_nonneg (by linarith only [huv_ge]) (sq_nonneg _)
    linarith only [id2, hw_mul, hid_alg, h4u, h8uv]

private lemma normPsd_of_factor_quadratics {a b c d p q r : ℝ}
    (ha_disc : a ^ 2 ≤ 4 * b) (hc_disc : c ^ 2 ≤ 4 * d)
    (hp : a + c = 4 * p) (hq : b + d + a * c = 6 * q) (hr : a * d + b * c = 4 * r)
    (hbd : b * d = 1) : NormPsd p q r := by
  have hb_pos : 0 < b := lt_of_le_of_ne (by nlinarith only [ha_disc, sq_nonneg a]) fun h ↦ by
    rw [← h, zero_mul] at hbd; exact zero_ne_one hbd
  have hd_pos : 0 < d := lt_of_le_of_ne (by nlinarith only [hc_disc, sq_nonneg c]) fun h ↦ by
    rw [← h, mul_zero] at hbd; exact zero_ne_one hbd
  set t : ℝ := Real.sqrt b
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hb_pos
  have ht_sq : t ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hd_eq : d = 1 / t ^ 2 := by
    rw [ht_sq]; field_simp [hb_pos.ne']; linarith only [hbd, mul_comm b d]
  set u : ℝ := a / t
  set v : ℝ := c * t
  have ha_eq : a = u * t := by simp only [u]; field_simp [ht_pos.ne']
  have hc_eq : c = v / t := by simp only [v]; field_simp [ht_pos.ne']
  have hu2 : u ^ 2 ≤ 4 := (mul_le_mul_iff_left₀ hb_pos).mp (by
    calc u ^ 2 * b = (u * t) ^ 2 := by rw [← ht_sq]; ring
      _ = a ^ 2 := by rw [← ha_eq]
      _ ≤ 4 * b := ha_disc)
  have hv2 : v ^ 2 ≤ 4 := (mul_le_mul_iff_left₀ hd_pos).mp (by
    calc v ^ 2 * d = (v / t) ^ 2 * (t ^ 2 * d) := by field_simp [ht_pos.ne']
      _ = c ^ 2 * (b * d) := by rw [← hc_eq, ht_sq]
      _ = c ^ 2 := by rw [hbd, mul_one]
      _ ≤ 4 * d := hc_disc)
  exact normPsd_of_uv ht_pos.ne' ht_sq.symm hd_eq ha_eq hc_eq hp hq hr hbd ha_disc hc_disc hu2 hv2

private lemma natDegree_multiset_prod_const {M : Multiset ℝ[X]}
    (hM : ∀ q ∈ M, q.Monic ∧ q.natDegree = 2) : M.prod.Monic ∧ M.prod.natDegree = 2 * M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons q M ih =>
    have hq := hM q (Multiset.mem_cons_self q M)
    have hM' := ih fun r hr ↦ hM r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons, Multiset.card_cons]
    exact ⟨hq.1.mul hM'.1, by rw [hq.1.natDegree_mul hM'.1, hq.2, hM'.2]; ring⟩

private lemma natDegree_multiset_roots_prod (R : Multiset ℝ) :
    (R.map fun r : ℝ ↦ X - C r).prod.Monic ∧
      (R.map fun r : ℝ ↦ X - C r).prod.natDegree = R.card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons r R ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hm : (X - C r : ℝ[X]).Monic := monic_X_sub_C r
    exact ⟨hm.mul ih.1, by rw [hm.natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; ring⟩

private lemma four_pos_roots_uv_contradiction {t u v a b c d p q r r₁ r₂ r₃ r₄ : ℝ}
    (ht_pos : 0 < t) (ht_sq : t ^ 2 = b) (hd_eq : d = 1 / t ^ 2)
    (ha_t : a = u * t) (hc_t : c = v / t)
    (ha_def : a = -(r₁ + r₂)) (hb_def : b = r₁ * r₂) (hc_def : c = -(r₃ + r₄))
    (hd_def : d = r₃ * r₄)
    (hp_eq : a + c = 4 * p) (hq_eq : b + d + a * c = 6 * q) (hr_eq : a * d + b * c = 4 * r)
    (hbd : b * d = 1) (hu_le : u ≤ -2) (hv_le : v ≤ -2)
    (h_prod : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      quarticPoly 1 (4 * p) (6 * q) (4 * r) 1)
    (hnot : ¬ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsNonnegRealPoly)
    (hps : NormPsd p q r) : False := by
  obtain ⟨_, id2, _, id4, _⟩ :=
    uv_identities ht_pos.ne' ht_sq.symm hd_eq ha_t hc_t hp_eq hq_eq hr_eq
  set w : ℝ := (t - 1 / t) ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  have hsq_free : ¬ (a = c ∧ b = d) := by
    rintro ⟨hac, hbd_eq⟩
    apply hnot
    refine isNonnegRealPoly_iff.mpr fun x ↦ ?_
    have hfac : (X ^ 2 + C a * X + C b) ^ 2 = quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
      rw [sq_monic_quadratic_eq_quarticPoly, quarticPoly_eq_iff]
      refine ⟨rfl, by linarith only [hp_eq, hac], ?_, ?_, ?_⟩
      · rw [← hq_eq, ← hbd_eq, ← hac]; ring
      · rw [← hr_eq, ← hbd_eq, ← hac]; ring
      · rw [← hbd, ← hbd_eq]; ring
    rw [← hfac, eval_pow]
    exact sq_nonneg _
  have hq_gt : 1 < q := by
    have huv4 : 4 ≤ u * v := by nlinarith only [hu_le, hv_le]
    rcases eq_or_lt_of_le (show 6 * q - 6 ≥ 0 by linarith only [id4, hw, huv4]) with h0 | hpos
    · exfalso; apply hsq_free
      have hw0 : w = 0 := by linarith only [id4, h0, hw, huv4]
      have ht_eq1 : t - 1 / t = 0 := sq_eq_zero_iff.mp hw0
      have ht1 : t = 1 := by
        have h1 : t ^ 2 = 1 := by field_simp [ht_pos.ne'] at ht_eq1; linarith only [ht_eq1]
        nlinarith only [ht_pos, h1]
      have huv0 : u * v - 4 = 0 := by linarith only [id4, h0, hw0]
      have hu2 : u = -2 := by nlinarith only [hu_le, hv_le, huv0]
      have hv2 : v = -2 := by nlinarith only [hu_le, hv_le, huv0, hu2]
      exact ⟨by rw [ha_t, hc_t, ht1, hu2, hv2]; norm_num, by rw [← ht_sq, hd_eq, ht1]; norm_num⟩
    · linarith only [hpos]
  rcases hps with ⟨_, _, ⟨_, hq_le⟩ | ⟨_, hpr_le⟩⟩
  · linarith only [hq_gt, hq_le]
  · have huv_sum : u + v ≤ -4 := by linarith only [hu_le, hv_le]
    have h16 : 16 - (u + v) ^ 2 ≤ 0 := by nlinarith only [huv_sum]
    have hw_term : w * (16 - (u + v) ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw h16
    have hle0 : 16 * (6 * q - 2 - (p + r) ^ 2) ≤ 0 := by
      linarith only [id2, hw_term, sq_nonneg (u - v)]
    have hlt0 : 16 * (6 * q - 2 - (p + r) ^ 2) < 0 := by
      refine lt_of_le_of_ne hle0 fun heq0 ↦ hsq_free ?_
      have hdiff0 : (u - v) ^ 2 = 0 := by linarith only [id2, heq0, hw_term, sq_nonneg (u - v)]
      have huv_eq : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
      have hterm0 : w * (16 - (u + v) ^ 2) = 0 := by linarith only [id2, heq0, hdiff0]
      rcases mul_eq_zero.mp hterm0 with ht0 | h160
      · have ht_eq : t - 1 / t = 0 := sq_eq_zero_iff.mp ht0
        have ht1 : t = 1 := by
          have : t ^ 2 = 1 := by field_simp [ht_pos.ne'] at ht_eq; linarith only [ht_eq]
          nlinarith only [ht_pos, this]
        exact ⟨by rw [ha_t, hc_t, ht1, huv_eq]; norm_num, by rw [← ht_sq, hd_eq, ht1]; norm_num⟩
      · have hu2 : u = -2 := by nlinarith only [hu_le, hv_le, huv_eq, h160]
        have hv2 : v = -2 := by linarith only [hu2, huv_eq]
        exfalso; apply hnot
        refine isNonnegRealPoly_iff.mpr fun x ↦ ?_
        have hr12 : r₁ = r₂ := by
          have : a ^ 2 - 4 * b = 0 := by rw [ha_t, ← ht_sq, hu2]; ring
          rw [ha_def, hb_def] at this
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [this]))
        have hr34 : r₃ = r₄ := by
          have : c ^ 2 - 4 * d = 0 := by
            rw [hc_t, hd_eq, hv2]; field_simp [ht_pos.ne']; ring
          rw [hc_def, hd_def] at this
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [this]))
        have hf_sq : ((X - C r₁) * (X - C r₃)) ^ 2 = quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
          rw [← h_prod]
          have : ((X - C r₁) * (X - C r₃)) ^ 2 =
              (X - C r₁) * (X - C r₁) * (X - C r₃) * (X - C r₃) := by ring
          rw [this, hr12, hr34]
        rw [← hf_sq, eval_pow]
        exact sq_nonneg _
    linarith only [hle0, hlt0, hpr_le]

private lemma not_nonneg_four_pos_roots_contradiction {p q r r₁ r₂ r₃ r₄ : ℝ}
    (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hr3 : 0 < r₃) (hr4 : 0 < r₄)
    (h_prod : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      quarticPoly 1 (4 * p) (6 * q) (4 * r) 1)
    (hnot : ¬ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsNonnegRealPoly)
    (hps : NormPsd p q r) : False := by
  have hprod' := h_prod
  rw [prod_four_X_sub_C_eq, quarticPoly_eq_iff] at hprod'
  rcases hprod' with ⟨_, hp_eq, hq_eq, hr_eq, hbd⟩
  set b := r₁ * r₂
  set d := r₃ * r₄
  set a := -(r₁ + r₂)
  set c := -(r₃ + r₄)
  have hb_pos : 0 < b := mul_pos hr1 hr2
  have hd_pos : 0 < d := mul_pos hr3 hr4
  have hbd' : b * d = 1 := by linarith only [hbd]
  have hp_eq' : a + c = 4 * p := by linarith only [hp_eq]
  have hq_eq' : b + d + a * c = 6 * q := by linarith only [hq_eq]
  have hr_eq' : a * d + b * c = 4 * r := by linarith only [hr_eq]
  set t : ℝ := Real.sqrt b
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hb_pos
  have ht_sq : t ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hd_eq : d = 1 / t ^ 2 := by
    rw [ht_sq]; field_simp [hb_pos.ne']; linarith only [hbd', mul_comm b d]
  set u : ℝ := a / t
  set v : ℝ := c * t
  have ha_t : a = u * t := by simp only [u]; field_simp [ht_pos.ne']
  have hc_t : c = v / t := by simp only [v]; field_simp [ht_pos.ne']
  have hu_le : u ≤ -2 := by
    have hsq : 4 * b ≤ a ^ 2 := by nlinarith only [sq_nonneg (r₁ - r₂)]
    have ha_neg : a < 0 := by linarith only [hr1, hr2]
    have hu_neg : u < 0 := div_neg_of_neg_of_pos ha_neg ht_pos
    have hu2 : 4 ≤ u ^ 2 := (mul_le_mul_iff_left₀ hb_pos).mp (by
      calc 4 * b ≤ a ^ 2 := hsq
        _ = (u * t) ^ 2 := by rw [← ha_t]
        _ = u ^ 2 * b := by rw [← ht_sq]; ring)
    nlinarith only [hu_neg, hu2]
  have hv_le : v ≤ -2 := by
    have hsq : 4 * d ≤ c ^ 2 := by nlinarith only [sq_nonneg (r₃ - r₄)]
    have hc_neg : c < 0 := by linarith only [hr3, hr4]
    have hv_neg : v < 0 := mul_neg_of_neg_of_pos hc_neg ht_pos
    have hv2 : 4 ≤ v ^ 2 := (mul_le_mul_iff_left₀ hd_pos).mp (by
      have hvd : d * v ^ 2 = c ^ 2 := by
        calc d * v ^ 2 = (v / t) ^ 2 * (t ^ 2 * d) := by field_simp [ht_pos.ne']
          _ = c ^ 2 * (b * d) := by rw [← hc_t, ht_sq]
          _ = c ^ 2 := by rw [hbd', mul_one]
      linarith only [hsq, hvd])
    nlinarith only [hv_neg, hv2]
  exact four_pos_roots_uv_contradiction ht_pos ht_sq hd_eq ha_t hc_t rfl rfl rfl rfl
    hp_eq' hq_eq' hr_eq' hbd' hu_le hv_le h_prod hnot hps

private lemma two_pos_two_neg_uv_contradiction {t u v a b c d p q r r₁ r₂ r₃ r₄ : ℝ}
    (ht_pos : 0 < t) (ht_sq : t ^ 2 = b) (hd_eq : d = 1 / t ^ 2)
    (ha_t : a = u * t) (hc_t : c = v / t)
    (ha_def : a = -(r₁ + r₂)) (hb_def : b = r₁ * r₂) (hc_def : c = -(r₃ + r₄))
    (hd_def : d = r₃ * r₄)
    (hp_eq : a + c = 4 * p) (hq_eq : b + d + a * c = 6 * q) (hr_eq : a * d + b * c = 4 * r)
    (hu_le : u ≤ -2) (hv_ge : 2 ≤ v)
    (h_prod : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      quarticPoly 1 (4 * p) (6 * q) (4 * r) 1)
    (hnot : ¬ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsNonnegRealPoly)
    (hps : NormPsd p q r) : False := by
  obtain ⟨id1, _, _, _, _⟩ := uv_identities ht_pos.ne' ht_sq.symm hd_eq ha_t hc_t hp_eq hq_eq hr_eq
  set w : ℝ := (t - 1 / t) ^ 2
  have hw : 0 ≤ w := sq_nonneg _
  have huv_le : u * v ≤ -4 := by nlinarith only [hu_le, hv_ge]
  have h16 : 16 - (u - v) ^ 2 ≤ 0 := by nlinarith only [hu_le, hv_ge]
  have hw_term : w * (16 - (u - v) ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw h16
  have hle0 : 16 * (6 * q + 2 - (p - r) ^ 2) ≤ 0 := by linarith only [id1, hw_term, huv_le]
  have hlt0 : 16 * (6 * q + 2 - (p - r) ^ 2) < 0 := by
    refine lt_of_le_of_ne hle0 fun heq0 ↦ hnot ?_
    have huv4 : 4 + u * v = 0 := by linarith only [id1, heq0, hw_term, huv_le]
    have hu2 : u = -2 := by nlinarith only [hu_le, hv_ge, huv4]
    have hv2 : v = 2 := by nlinarith only [hu_le, hv_ge, huv4, hu2]
    have hr12 : r₁ = r₂ := by
      have : a ^ 2 - 4 * b = 0 := by rw [ha_t, ← ht_sq, hu2]; ring
      rw [ha_def, hb_def] at this
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [this]))
    have hr34 : r₃ = r₄ := by
      have : c ^ 2 - 4 * d = 0 := by rw [hc_t, hd_eq, hv2]; field_simp [ht_pos.ne']; ring
      rw [hc_def, hd_def] at this
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [this]))
    refine isNonnegRealPoly_iff.mpr fun x ↦ ?_
    have hf_sq : ((X - C r₁) * (X - C r₃)) ^ 2 = quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
      rw [← h_prod]
      have : ((X - C r₁) * (X - C r₃)) ^ 2 =
          (X - C r₁) * (X - C r₁) * (X - C r₃) * (X - C r₃) := by ring
      rw [this, hr12, hr34]
    rw [← hf_sq, eval_pow]
    exact sq_nonneg _
  linarith only [hlt0, hps.2.1]

private lemma not_nonneg_two_pos_two_neg_contradiction {p q r r₁ r₂ r₃ r₄ : ℝ}
    (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hr3 : r₃ < 0) (hr4 : r₄ < 0)
    (h_prod : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
      quarticPoly 1 (4 * p) (6 * q) (4 * r) 1)
    (hnot : ¬ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsNonnegRealPoly)
    (hps : NormPsd p q r) : False := by
  have hprod' := h_prod
  rw [prod_four_X_sub_C_eq, quarticPoly_eq_iff] at hprod'
  rcases hprod' with ⟨_, hp_eq, hq_eq, hr_eq, hbd⟩
  set b := r₁ * r₂
  set d := r₃ * r₄
  set a := -(r₁ + r₂)
  set c := -(r₃ + r₄)
  have hb_pos : 0 < b := mul_pos hr1 hr2
  have hd_pos : 0 < d := mul_pos_of_neg_of_neg hr3 hr4
  have hbd' : b * d = 1 := by linarith only [hbd]
  have hp_eq' : a + c = 4 * p := by linarith only [hp_eq]
  have hq_eq' : b + d + a * c = 6 * q := by linarith only [hq_eq]
  have hr_eq' : a * d + b * c = 4 * r := by linarith only [hr_eq]
  set t : ℝ := Real.sqrt b
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hb_pos
  have ht_sq : t ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hd_eq : d = 1 / t ^ 2 := by
    rw [ht_sq]; field_simp [hb_pos.ne']; linarith only [hbd', mul_comm b d]
  set u : ℝ := a / t
  set v : ℝ := c * t
  have ha_t : a = u * t := by simp only [u]; field_simp [ht_pos.ne']
  have hc_t : c = v / t := by simp only [v]; field_simp [ht_pos.ne']
  have hu_le : u ≤ -2 := by
    have hsq : 4 * b ≤ a ^ 2 := by nlinarith only [sq_nonneg (r₁ - r₂)]
    have ha_neg : a < 0 := by linarith only [hr1, hr2]
    have hu_neg : u < 0 := div_neg_of_neg_of_pos ha_neg ht_pos
    have hu2 : 4 ≤ u ^ 2 := (mul_le_mul_iff_left₀ hb_pos).mp (by
      calc 4 * b ≤ a ^ 2 := hsq
        _ = (u * t) ^ 2 := by rw [← ha_t]
        _ = u ^ 2 * b := by rw [← ht_sq]; ring)
    nlinarith only [hu_neg, hu2]
  have hv_ge : 2 ≤ v := by
    have hsq : 4 * d ≤ c ^ 2 := by nlinarith only [sq_nonneg (r₃ - r₄)]
    have hc_pos : 0 < c := by linarith only [hr3, hr4]
    have hv_pos : 0 < v := mul_pos hc_pos ht_pos
    have hv2 : 4 ≤ v ^ 2 := (mul_le_mul_iff_left₀ hd_pos).mp (by
      have hvd : d * v ^ 2 = c ^ 2 := by
        calc d * v ^ 2 = (v / t) ^ 2 * (t ^ 2 * d) := by field_simp [ht_pos.ne']
          _ = c ^ 2 * (b * d) := by rw [← hc_t, ht_sq]
          _ = c ^ 2 := by rw [hbd', mul_one]
      linarith only [hsq, hvd])
    nlinarith only [hv_pos, hv2]
  exact two_pos_two_neg_uv_contradiction ht_pos ht_sq hd_eq ha_t hc_t rfl rfl rfl rfl
    hp_eq' hq_eq' hr_eq' hu_le hv_ge h_prod hnot hps

/-- Equivalence between `NormPsd p q r` and nonnegativity of the normalized quartic
`X^4 + 4 p X^3 + 6 q X^2 + 4 r X + 1`. -/
theorem normPsd_iff_isNonnegRealPoly (p q r : ℝ) :
    NormPsd p q r ↔ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsNonnegRealPoly := by
  set f : ℝ[X] := quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 with hf_def
  have hf_mon : f.Monic := monic_quarticPoly_one _ _ _ _
  have hf_deg : f.natDegree = 4 := natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  constructor
  · intro hps
    by_contra hnot
    obtain ⟨Q, hQ_mem, hQ_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hf_mon.ne_zero
    rw [hf_mon.leadingCoeff, C_1, one_mul] at hQ_eq
    have hR := natDegree_multiset_roots_prod f.roots
    have hQ := natDegree_multiset_prod_const fun q hq ↦ ⟨(hQ_mem q hq).1, (hQ_mem q hq).2.2⟩
    have hdeg_sum : f.roots.card + 2 * Q.card = 4 := by
      have := hR.1.natDegree_mul hQ.1
      rw [← hQ_eq, hf_deg, hR.2, hQ.2] at this
      exact this.symm
    have hQc : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 := by omega
    rcases hQc with hQ0 | hQ1 | hQ2
    · rw [hQ0, mul_zero, add_zero] at hdeg_sum
      rw [Multiset.card_eq_zero.mp hQ0, Multiset.prod_zero, mul_one] at hQ_eq
      obtain ⟨r₁, r₂, r₃, r₄, hr_eq⟩ := Multiset.card_eq_four.mp hdeg_sum
      have hf4 : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) = f := by
        rw [hQ_eq, hr_eq]; simp [Multiset.insert_eq_cons, mul_assoc]
      have hf4' : (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) =
          quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := hf4.trans hf_def
      have hprod_one : r₁ * r₂ * r₃ * r₄ = 1 := by
        have h4 := hf4'
        rw [prod_four_X_sub_C_eq, quarticPoly_eq_iff] at h4
        exact h4.2.2.2.2
      have hr1_ne : r₁ ≠ 0 := fun h ↦ by simp [h] at hprod_one
      have hr2_ne : r₂ ≠ 0 := fun h ↦ by simp [h] at hprod_one
      have hr3_ne : r₃ ≠ 0 := fun h ↦ by simp [h] at hprod_one
      have hr4_ne : r₄ ≠ 0 := fun h ↦ by simp [h] at hprod_one
      have neg_case : ∀ s₁ s₂ s₃ s₄ : ℝ, s₁ < 0 → s₂ < 0 → s₃ < 0 → s₄ < 0 →
          (X - C s₁) * (X - C s₂) * (X - C s₃) * (X - C s₄) =
            quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 → False := by
        intro s₁ s₂ s₃ s₄ hs1 hs2 hs3 hs4 hsf
        have hs' : (X - C (-s₁)) * (X - C (-s₂)) * (X - C (-s₃)) * (X - C (-s₄)) =
            quarticPoly 1 (4 * (-p)) (6 * q) (4 * (-r)) 1 := by
          rw [prod_four_X_sub_C_eq, quarticPoly_eq_iff]
          rw [prod_four_X_sub_C_eq, quarticPoly_eq_iff] at hsf
          refine ⟨rfl, by linarith only [hsf.2.1], by linarith only [hsf.2.2.1],
            by linarith only [hsf.2.2.2.1], by linarith only [hsf.2.2.2.2]⟩
        have hnot' : ¬ (quarticPoly 1 (4 * (-p)) (6 * q) (4 * (-r)) 1).IsNonnegRealPoly := by
          intro hnn
          apply hnot
          refine isNonnegRealPoly_iff.mpr fun x ↦ ?_
          have hev : (quarticPoly 1 (4 * (-p)) (6 * q) (4 * (-r)) 1).eval (-x) =
              (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).eval x := by
            simp only [quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring
          rw [hf_def, ← hev]
          exact isNonnegRealPoly_iff.mp hnn (-x)
        exact not_nonneg_four_pos_roots_contradiction (neg_pos.mpr hs1) (neg_pos.mpr hs2)
          (neg_pos.mpr hs3) (neg_pos.mpr hs4) hs' hnot' ((normPsd_neg_iff p q r).mpr hps)
      rcases lt_or_gt_of_ne hr1_ne with h1 | h1 <;>
        rcases lt_or_gt_of_ne hr2_ne with h2 | h2 <;>
        rcases lt_or_gt_of_ne hr3_ne with h3 | h3 <;>
        rcases lt_or_gt_of_ne hr4_ne with h4 | h4
      · exact neg_case r₁ r₂ r₃ r₄ h1 h2 h3 h4 hf4'
      · nlinarith only [hprod_one, mul_pos_of_neg_of_neg h1 h2, mul_neg_of_neg_of_pos h3 h4]
      · nlinarith only [hprod_one, mul_pos_of_neg_of_neg h1 h2, mul_neg_of_pos_of_neg h3 h4]
      · exact not_nonneg_two_pos_two_neg_contradiction h3 h4 h1 h2
          (by rw [← hf4']; ring) hnot hps
      · nlinarith only [hprod_one, mul_neg_of_neg_of_pos h1 h2, mul_pos_of_neg_of_neg h3 h4]
      · exact not_nonneg_two_pos_two_neg_contradiction h2 h4 h1 h3
          (by rw [← hf4']; ring) hnot hps
      · exact not_nonneg_two_pos_two_neg_contradiction h2 h3 h1 h4
          (by rw [← hf4']; ring) hnot hps
      · nlinarith only [hprod_one, mul_neg_of_neg_of_pos h1 h2, mul_pos h3 h4]
      · nlinarith only [hprod_one, mul_neg_of_pos_of_neg h1 h2, mul_pos_of_neg_of_neg h3 h4]
      · exact not_nonneg_two_pos_two_neg_contradiction h1 h4 h2 h3
          (by rw [← hf4']; ring) hnot hps
      · exact not_nonneg_two_pos_two_neg_contradiction h1 h3 h2 h4
          (by rw [← hf4']; ring) hnot hps
      · nlinarith only [hprod_one, mul_neg_of_pos_of_neg h1 h2, mul_pos h3 h4]
      · exact not_nonneg_two_pos_two_neg_contradiction h1 h2 h3 h4 hf4' hnot hps
      · nlinarith only [hprod_one, mul_pos h1 h2, mul_neg_of_neg_of_pos h3 h4]
      · nlinarith only [hprod_one, mul_pos h1 h2, mul_neg_of_pos_of_neg h3 h4]
      · exact not_nonneg_four_pos_roots_contradiction h1 h2 h3 h4 hf4' hnot hps
    · rw [hQ1, mul_one] at hdeg_sum
      have hrc : f.roots.card = 2 := by omega
      obtain ⟨q₂, hq₂⟩ := Multiset.card_eq_one.mp hQ1
      have hq₂_mem := hQ_mem q₂ (by rw [hq₂]; exact Multiset.mem_singleton_self q₂)
      have hq₂_irr : q₂.IsMonicIrreducibleQuadratic := ⟨hq₂_mem.1, hq₂_mem.2.2, hq₂_mem.2.1⟩
      obtain ⟨r₁, r₂, hr_eq⟩ := Multiset.card_eq_two.mp hrc
      have hf3 : (X - C r₁) * (X - C r₂) * q₂ = f := by
        rw [hQ_eq, hr_eq, hq₂]; simp [Multiset.insert_eq_cons, mul_assoc]
      rcases eq_or_ne r₁ r₂ with rfl | hrne
      · apply hnot
        have hf_nonneg : ((X - C r₁) ^ 2 * q₂).IsNonnegRealPoly :=
          (isNonnegRealPoly_X_sub_C_sq r₁).mul hq₂_irr.isPosRealPoly.isNonnegRealPoly
        have heq_f : (X - C r₁) ^ 2 * q₂ = f := by rw [sq, hf3]
        rw [heq_f] at hf_nonneg
        exact hf_nonneg
      · have hq2_eq : q₂ = X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0) :=
          monic_natDegree_eq_two_eq hq₂_mem.1 hq₂_mem.2.2
        have hdisc2 : q₂.coeff 1 ^ 2 - 4 * q₂.coeff 0 < 0 := by
          have := (isMonicIrreducibleQuadratic_iff_discrim_lt_zero.mp hq₂_irr).2.2
          simpa [discrim] using this
        have hlin : (X - C r₁) * (X - C r₂) = X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂) := by
          simp only [C_neg, C_add, C_mul]; ring
        have hf_mul : (X ^ 2 + C (-(r₁ + r₂)) * X + C (r₁ * r₂)) *
            (X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0)) =
            quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
          rw [← hlin, ← hq2_eq, hf3, hf_def]
        rw [norm_quartic_mul_quadratics, quarticPoly_eq_iff] at hf_mul
        rcases hf_mul with ⟨_, hp_eq, hq_eq, hr_eq', hbd⟩
        have hdisc_neg : normEta p q r ^ 3 - 27 * normChi p q r ^ 2 < 0 := by
          have hd := norm_disc_mul_quadratics hp_eq hq_eq hr_eq' hbd
          have h1 : 0 < (-(r₁ + r₂)) ^ 2 - 4 * (r₁ * r₂) := by
            nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hrne)]
          have hres : 0 < (q₂.eval r₁ * q₂.eval r₂) ^ 2 := by
            have hq2p := isPosRealPoly_iff.mp hq₂_irr.isPosRealPoly
            exact sq_pos_of_ne_zero (mul_pos (hq2p r₁) (hq2p r₂)).ne'
          have hres_eq : (r₁ * r₂ - q₂.coeff 0) ^ 2 +
              (-(r₁ + r₂) - q₂.coeff 1) * (-(r₁ + r₂) * q₂.coeff 0 - r₁ * r₂ * q₂.coeff 1) =
              q₂.eval r₁ * q₂.eval r₂ := by
            conv_rhs => rw [hq2_eq, resultant_quadratic_eval]
          rw [hres_eq] at hd
          have hprod_neg : ((-(r₁ + r₂)) ^ 2 - 4 * (r₁ * r₂)) * (q₂.coeff 1 ^ 2 - 4 * q₂.coeff 0) *
              (q₂.eval r₁ * q₂.eval r₂) ^ 2 < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hdisc2) hres
          linarith only [hd, hprod_neg]
        linarith only [hdisc_neg, hps.1]
    · rw [hQ2] at hdeg_sum
      have hrc : f.roots.card = 0 := by omega
      rw [Multiset.card_eq_zero.mp hrc, Multiset.map_zero, Multiset.prod_zero, one_mul] at hQ_eq
      apply hnot
      rw [hQ_eq]
      exact isNonnegRealPoly_multisetProd fun q hq ↦
        (IsMonicIrreducibleQuadratic.isPosRealPoly
          ⟨(hQ_mem q hq).1, (hQ_mem q hq).2.2, (hQ_mem q hq).2.1⟩).isNonnegRealPoly
  · intro hnn
    obtain ⟨Q, hQ_mem, hQ_prod⟩ := exists_multiset_monic_nonneg_quadratic hf_mon hnn
    have hQc : Q.card = 2 := by
      have := two_mul_card_monicNonnegQuadraticFactors hf_mon hnn
      rw [← eq_monicNonnegQuadraticFactors_of_prod_eq hQ_mem hQ_prod, hf_deg] at this
      omega
    obtain ⟨q₁, q₂, hQ_eq⟩ := Multiset.card_eq_two.mp hQc
    have hq₁ := hQ_mem q₁ (by rw [hQ_eq]; exact Multiset.mem_cons_self _ _)
    have hq₂ := hQ_mem q₂
      (by rw [hQ_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
    have hq1_eq := monic_natDegree_eq_two_eq hq₁.1 hq₁.2.1
    have hq2_eq := monic_natDegree_eq_two_eq hq₂.1 hq₂.2.1
    have hdisc1 : q₁.coeff 1 ^ 2 ≤ 4 * q₁.coeff 0 :=
      sub_nonpos.mp
        (by simpa [discrim] using (isMonicNonnegQuadratic_iff_discrim_le_zero.mp hq₁).2.2)
    have hdisc2 : q₂.coeff 1 ^ 2 ≤ 4 * q₂.coeff 0 :=
      sub_nonpos.mp
        (by simpa [discrim] using (isMonicNonnegQuadratic_iff_discrim_le_zero.mp hq₂).2.2)
    have hmul : (X ^ 2 + C (q₁.coeff 1) * X + C (q₁.coeff 0)) *
        (X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0)) =
        quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
      rw [← hq1_eq, ← hq2_eq, ← Multiset.prod_pair, ← hQ_eq, hQ_prod, hf_def]
    rw [norm_quartic_mul_quadratics, quarticPoly_eq_iff] at hmul
    rcases hmul with ⟨_, hp_eq, hq_eq, hr_eq, hbd⟩
    exact normPsd_of_factor_quadratics hdisc1 hdisc2 hp_eq hq_eq hr_eq hbd

/-- Equivalence between `NormPd p q r` and strict positivity of the normalized quartic
`X^4 + 4 p X^3 + 6 q X^2 + 4 r X + 1`. -/
theorem normPd_iff_isPosRealPoly (p q r : ℝ) :
    NormPd p q r ↔ (quarticPoly 1 (4 * p) (6 * q) (4 * r) 1).IsPosRealPoly := by
  set f : ℝ[X] := quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 with hf_def
  have hf_mon : f.Monic := monic_quarticPoly_one _ _ _ _
  have hf_deg : f.natDegree = 4 := natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _
  constructor
  · rintro (⟨_, rfl, hpq, hlt⟩ | ⟨hdisc_pos, hpr, hbr⟩)
    · refine isPosRealPoly_iff.mpr fun x ↦ ?_
      have h6q : 6 * q = 4 * p ^ 2 + 2 := by linarith only [hpq]
      have hp2 : p ^ 2 < 1 := by linarith only [hpq, hlt]
      have hev : (quarticPoly 1 (4 * p) (6 * q) (4 * p) 1).eval x =
          (x ^ 2 + 2 * p * x + 1) ^ 2 := by
        simp only [quarticPoly_def, eval_add, eval_mul, eval_C, eval_pow, eval_X]
        rw [h6q]; ring
      rw [hev]
      have hquad : 0 < x ^ 2 + 2 * p * x + 1 := by
        have : x ^ 2 + 2 * p * x + 1 = (x + p) ^ 2 + (1 - p ^ 2) := by ring
        nlinarith only [this, hp2, sq_nonneg (x + p)]
      exact sq_pos_of_pos hquad
    · have hps : NormPsd p q r := normPsd_of_normPd (Or.inr ⟨hdisc_pos, hpr, hbr⟩)
      have hnn := (normPsd_iff_isNonnegRealPoly p q r).mp hps
      refine isPosRealPoly_iff_isNonnegRealPoly_and_forall_not_isRoot.mpr ⟨hnn, fun x₀ hx₀ ↦ ?_⟩
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (hnn.even_rootMultiplicity hf_mon.ne_zero x₀)
      have hm_pos : 0 < f.rootMultiplicity x₀ := (rootMultiplicity_pos hf_mon.ne_zero).mpr hx₀
      have hm2 : 2 ≤ f.rootMultiplicity x₀ := by
        rcases k with _ | k
        · rw [hk, mul_zero] at hm_pos; exact absurd hm_pos (lt_irrefl 0)
        · rw [hk]; omega
      obtain ⟨g, hg⟩ := dvd_trans (pow_dvd_pow (X - C x₀) hm2) (pow_rootMultiplicity_dvd f x₀)
      have hmon_sq : ((X - C x₀) ^ 2 : ℝ[X]).Monic := (monic_X_sub_C x₀).pow 2
      have hg_mon : g.Monic := hmon_sq.of_mul_monic_left (hg ▸ hf_mon)
      have hg_deg : g.natDegree = 2 := by
        have := hmon_sq.natDegree_mul hg_mon
        rw [← hg, hf_deg, natDegree_X_sub_C_sq] at this
        omega
      have hgeq := monic_natDegree_eq_two_eq hg_mon hg_deg
      have hmul : (X ^ 2 + C (-2 * x₀) * X + C (x₀ ^ 2)) *
          (X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0)) =
          quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
        rw [← hgeq]
        calc (X ^ 2 + C (-2 * x₀) * X + C (x₀ ^ 2)) * g = (X - C x₀) ^ 2 * g := by
              simp only [C_mul, C_neg, C_pow, C_ofNat]; ring
          _ = f := hg.symm
          _ = quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := hf_def
      rw [norm_quartic_mul_quadratics, quarticPoly_eq_iff] at hmul
      rcases hmul with ⟨_, hp_eq, hq_eq, hr_eq, hbd⟩
      have hd0 := norm_disc_mul_quadratics hp_eq hq_eq hr_eq hbd
      have hz : (-2 * x₀) ^ 2 - 4 * x₀ ^ 2 = 0 := by ring
      rw [hz, zero_mul, zero_mul] at hd0
      linarith only [hd0, hdisc_pos]
  · intro hpos
    obtain ⟨Q, hQ_mem, hQ_prod⟩ :=
      monic_and_isPosRealPoly_iff_exists_multiset_irreducible_quadratic.mp ⟨hf_mon, hpos⟩
    have hnn := hpos.isNonnegRealPoly
    have hQc : Q.card = 2 := by
      have := two_mul_card_monicNonnegQuadraticFactors hf_mon hnn
      rw [← eq_monicNonnegQuadraticFactors_of_prod_eq
          (fun q hq ↦ (hQ_mem q hq).isMonicNonnegQuadratic) hQ_prod, hf_deg] at this
      omega
    obtain ⟨q₁, q₂, hQ_eq⟩ := Multiset.card_eq_two.mp hQc
    have hq₁ := hQ_mem q₁ (by rw [hQ_eq]; exact Multiset.mem_cons_self _ _)
    have hq₂ := hQ_mem q₂
      (by rw [hQ_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
    have hq1_eq := monic_natDegree_eq_two_eq hq₁.1 hq₁.2.1
    have hq2_eq := monic_natDegree_eq_two_eq hq₂.1 hq₂.2.1
    have hdisc1 : q₁.coeff 1 ^ 2 - 4 * q₁.coeff 0 < 0 := by
      simpa [discrim] using (isMonicIrreducibleQuadratic_iff_discrim_lt_zero.mp hq₁).2.2
    have hdisc2 : q₂.coeff 1 ^ 2 - 4 * q₂.coeff 0 < 0 := by
      simpa [discrim] using (isMonicIrreducibleQuadratic_iff_discrim_lt_zero.mp hq₂).2.2
    have hmul : (X ^ 2 + C (q₁.coeff 1) * X + C (q₁.coeff 0)) *
        (X ^ 2 + C (q₂.coeff 1) * X + C (q₂.coeff 0)) =
        quarticPoly 1 (4 * p) (6 * q) (4 * r) 1 := by
      rw [← hq1_eq, ← hq2_eq, ← Multiset.prod_pair, ← hQ_eq, hQ_prod, hf_def]
    rw [norm_quartic_mul_quadratics, quarticPoly_eq_iff] at hmul
    rcases hmul with ⟨_, hp_eq, hq_eq, hr_eq, hbd⟩
    set a := q₁.coeff 1
    set b := q₁.coeff 0
    set c := q₂.coeff 1
    set d := q₂.coeff 0
    have hb_pos : 0 < b := by nlinarith only [hdisc1, sq_nonneg a]
    have hd_pos : 0 < d := by nlinarith only [hdisc2, sq_nonneg c]
    set t : ℝ := Real.sqrt b
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hb_pos
    have ht_sq : t ^ 2 = b := Real.sq_sqrt hb_pos.le
    have hd_eq : d = 1 / t ^ 2 := by
      rw [ht_sq]; field_simp [hb_pos.ne']; linarith only [hbd, mul_comm b d]
    set u : ℝ := a / t
    set v : ℝ := c * t
    have ha_t : a = u * t := by simp only [u]; field_simp [ht_pos.ne']
    have hc_t : c = v / t := by simp only [v]; field_simp [ht_pos.ne']
    have hu2 : u ^ 2 < 4 := (mul_lt_mul_iff_left₀ hb_pos).mp (by
      calc u ^ 2 * b = (u * t) ^ 2 := by rw [← ht_sq]; ring
        _ = a ^ 2 := by rw [← ha_t]
        _ < 4 * b := by linarith only [hdisc1])
    have hv2 : v ^ 2 < 4 := (mul_lt_mul_iff_left₀ hd_pos).mp (by
      have hvd : d * v ^ 2 = c ^ 2 := by
        calc d * v ^ 2 = (v / t) ^ 2 * (t ^ 2 * d) := by field_simp [ht_pos.ne']
          _ = c ^ 2 * (b * d) := by rw [← hc_t, ht_sq]
          _ = c ^ 2 := by rw [hbd, mul_one]
      linarith only [hdisc2, hvd])
    have huv_lt4 : u * v < 4 := by nlinarith only [hu2, hv2, sq_nonneg (u - v)]
    have huv_gt_neg4 : -4 < u * v := by nlinarith only [hu2, hv2, sq_nonneg (u + v)]
    obtain ⟨_, _, id3, _, id5⟩ :=
      uv_identities ht_pos.ne' ht_sq.symm hd_eq ha_t hc_t hp_eq hq_eq hr_eq
    have hps := (normPsd_iff_isNonnegRealPoly p q r).mpr hnn
    rcases eq_or_lt_of_le hps.1 with hd0 | hd_pos'
    · refine Or.inl ⟨hd0.symm, ?_⟩
      have hd_eq2 := norm_disc_mul_quadratics hp_eq hq_eq hr_eq hbd
      rw [← hd0, mul_zero] at hd_eq2
      have h12 : 0 < (a ^ 2 - 4 * b) * (c ^ 2 - 4 * d) := mul_pos_of_neg_of_neg hdisc1 hdisc2
      have hR0 : (b - d) ^ 2 + (a - c) * (a * d - b * c) = 0 := by
        by_contra hR
        have : 0 < (a ^ 2 - 4 * b) * (c ^ 2 - 4 * d) *
            ((b - d) ^ 2 + (a - c) * (a * d - b * c)) ^ 2 :=
          mul_pos h12 (sq_pos_of_ne_zero hR)
        linarith only [hd_eq2, this]
      rw [id5] at hR0
      set w : ℝ := (t - 1 / t) ^ 2
      have hw : 0 ≤ w := sq_nonneg _
      have hw0 : w = 0 := by
        have h4uv : 0 < 4 - u * v := by linarith only [huv_lt4]
        nlinarith only [hR0, hw, h4uv, sq_nonneg w, sq_nonneg (u - v)]
      have ht_eq0 : t - 1 / t = 0 := sq_eq_zero_iff.mp hw0
      have huv_eq : u = v := by
        rw [hw0] at hR0
        have : (u - v) ^ 2 = 0 := by linarith only [hR0]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      have ht1 : t = 1 := by
        have : t ^ 2 = 1 := by field_simp [ht_pos.ne'] at ht_eq0; linarith only [ht_eq0]
        nlinarith only [ht_pos, this]
      have hb1 : b = 1 := by rw [← ht_sq, ht1]; norm_num
      have hd1 : d = 1 := by rw [hd_eq, ht1]; norm_num
      have hac1 : a = c := by rw [ha_t, hc_t, ht1, huv_eq]; ring
      rw [hb1, hd1, ← hac1] at hr_eq hq_eq
      have hp_eq' : p = a / 2 := by linarith only [hp_eq, hac1]
      have hr_eq' : r = a / 2 := by linarith only [hr_eq]
      have hq_eq' : 6 * q = 2 + a ^ 2 := by linear_combination -hq_eq
      have ha2 : a ^ 2 < 4 := by linarith only [hdisc1, hb1]
      refine ⟨by linarith only [hp_eq', hr_eq'], ?_, by linarith only [hq_eq', ha2]⟩
      rw [hp_eq']
      have ha_sq : (a / 2) ^ 2 = a ^ 2 / 4 := by ring
      linarith only [hq_eq', ha_sq]
    · refine Or.inr ⟨hd_pos', hps.2.1, ?_⟩
      rcases hps.2.2 with ⟨_, hq_le⟩ | h2
      · refine Or.inl ⟨?_, hq_le⟩
        have : 0 < 6 * q + 2 := by linarith only [id3, huv_gt_neg4, sq_nonneg (t - 1 / t)]
        linarith only [this]
      · exact Or.inr h2

end NormalizedQuartic

end Papers.arxiv_2409_01747
