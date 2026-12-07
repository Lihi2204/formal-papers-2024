module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Fathi, J. R. Villanueva, Thiago R.
   P. Caramês, Alejandro Morales-Díaz, "Null geodesics around a black hole with weakly coupled
   global monopole charge", arXiv:2409.17031 (v2), https://arxiv.org/abs/2409.17031v2, DOI:
   https://doi.org/10.1016/j.aop.2024.169863. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17031.Defs
public import PaperLib.Analysis.Polynomial.CubicRoots.Basic
public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Black Hole Horizons and Infinite-Redshift Surfaces

Algebraic discriminants, Vieta trigonometric root parametrizations, Cardano real-root regimes,
complex conjugate factorizations, causal sign profiles, and critical-coupling ordering for
`horizonCubic` and `redshiftCubic`.

## Main declarations

- `MonopoleBHParams.horizonCubic_discr_eq`, `MonopoleBHParams.redshiftCubic_discr_eq`: exact
  discriminants and depressed covariants.
- `MonopoleBHParams.horizonCubic_roots_ordered_of_coupling_neg`,
  `MonopoleBHParams.invMetricA_factorization_of_discr_nonneg`,
  `MonopoleBHParams.horizonCubic_vietaAngle_eq_angroot`: negative-coupling (`α < 0`, `Δ > 0`)
  two-horizon regime, factorization, causal signs, and Vieta trigonometric forms (and
  equivalents for `redshiftCubic` and `lapseB`).
- `MonopoleBHParams.invMetricA_eq_zero_iff_of_coupling_zero`,
  `MonopoleBHParams.lapseB_eq_zero_iff_of_coupling_zero`: degenerate `α = 0` or `Δ = 0` limits.
- `MonopoleBHParams.horizonCubic_discr_neg_of_delta_gt`,
  `MonopoleBHParams.horizonCubic_discr_neg_of_small_coupling`,
  `MonopoleBHParams.redshiftCubic_discr_neg_of_delta_gt`,
  `MonopoleBHParams.redshiftCubic_discr_neg_of_small_coupling`: single-real-root regimes.
- `MonopoleBHParams.eventHorizon`, `MonopoleBHParams.outerRedshiftRadius`: canonical outer
  horizon and outer infinite-redshift radius across all coupling regimes, with uniqueness and
  complex conjugate factorization for `discr < 0`.
- `MonopoleBHParams.eventHorizon_gt_schwarzschildRadius_of_lt_alphaStar`,
  `MonopoleBHParams.outerRedshiftRadius_lt_eventHorizon_of_pos_lt_alphaStar`: critical coupling
  `α_* = 4 M^2 / 5` transitions and horizon-versus-redshift ordering.

## Source correspondence

Formalized from `arXiv:2409.17031v2` (`Article_main.tex`, Section 2, Eqs. (265)–(338)).

## Formalization Notes

In `arXiv:2409.17031v2` (Section 2, Eqs. (282) and (330)), the `\arccos` arguments carry
spurious absolute values `|·|`, which flip the sign of `vietaRatio` when the inner factor is
negative; we formalize the exact signed formula unconditionally and match the `|·|` form under
nonnegativity. In Section 2 (`α = 0`), the single horizon is misprinted as `r_s / (1 - δ)`
instead of `r_s / δ`.
-/

public section

namespace Papers.arxiv_2409_17031

open Polynomial

noncomputable section

namespace MonopoleBHParams

/-! ### Private Cubic Depressed-Root and Largest-Root Helpers -/

private def depressedP (P : Cubic ℝ) : ℝ := -P.deltaZero / (3 * P.a ^ 2)
private def depressedQ (P : Cubic ℝ) : ℝ := P.deltaOne / (27 * P.a ^ 3)
private def cubicCardanoRoot (P : Cubic ℝ) : ℝ :=
  Real.cardanoRoot (depressedP P) (depressedQ P) - P.b / (3 * P.a)
private def cubicLargestRoot (P : Cubic ℝ) : ℝ :=
  if 0 ≤ P.discr then P.realRoot3 else cubicCardanoRoot P

private lemma depressedCubic_shift_eval (P : Cubic ℝ) (ha : P.a ≠ 0) (x : ℝ) :
    P.toPoly.eval x =
      P.a * Real.depressedCubic (depressedP P) (depressedQ P) (x + P.b / (3 * P.a)) := by
  rw [Cubic.eval_toPoly, Real.depressedCubic_def, depressedP, depressedQ, Cubic.deltaZero_def,
    Cubic.deltaOne_def]
  field_simp; ring

private lemma depressedCubicDiscriminant_eq (P : Cubic ℝ) (ha : P.a ≠ 0) :
    Real.depressedCubicDiscriminant (depressedP P) (depressedQ P) = P.discr / P.a ^ 4 := by
  have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
  rw [Real.depressedCubicDiscriminant_def, depressedP, depressedQ,
    show P.discr / P.a ^ 4 = (27 * P.a ^ 2 * P.discr) / (27 * P.a ^ 6) by field_simp, hsyz]
  field_simp; ring

private lemma cubicCardanoRoot_eval {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr ≤ 0) :
    P.toPoly.eval (cubicCardanoRoot P) = 0 := by
  have hdep : Real.depressedCubicDiscriminant (depressedP P) (depressedQ P) ≤ 0 := by
    rw [depressedCubicDiscriminant_eq P ha.ne']
    exact div_nonpos_of_nonpos_of_nonneg hdisc (by positivity)
  rw [depressedCubic_shift_eval P ha.ne', cubicCardanoRoot, sub_add_cancel,
    Real.depressedCubic_cardanoRoot hdep, mul_zero]

private lemma quadratic_factor_data_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : P.discr < 0) :
    let r₀ := cubicCardanoRoot P
    let β := r₀ + P.b / P.a
    let γ := r₀ ^ 2 + (P.b / P.a) * r₀ + P.c / P.a
    0 < 4 * γ - β ^ 2 ∧
      ∀ x : ℝ, P.toPoly.eval x = P.a * (x - r₀) * (x ^ 2 + β * x + γ) := by
  dsimp only
  set r₀ := cubicCardanoRoot P
  set y₀ := r₀ + P.b / (3 * P.a)
  set p := depressedP P
  set q := depressedQ P
  have hy₀ : y₀ = Real.cardanoRoot p q := by simp only [y₀, r₀, cubicCardanoRoot]; ring
  have hdepDisc : Real.depressedCubicDiscriminant p q < 0 := by
    rw [depressedCubicDiscriminant_eq P ha.ne']
    exact div_neg_of_neg_of_pos hdisc (by positivity)
  have hdepRoot : Real.depressedCubic p q y₀ = 0 := by
    rw [hy₀]; exact Real.depressedCubic_cardanoRoot hdepDisc.le
  have h4p3 : 0 < 4 * p ^ 3 + 27 * q ^ 2 := by
    rw [Real.depressedCubicDiscriminant_def] at hdepDisc; linarith
  have hq : q = -(y₀ ^ 3 + p * y₀) := by rw [Real.depressedCubic_def] at hdepRoot; linarith
  have hfac : 4 * p ^ 3 + 27 * q ^ 2 = (3 * y₀ ^ 2 + 4 * p) * (3 * y₀ ^ 2 + p) ^ 2 := by
    rw [hq]; ring
  have h3y2 : 0 < 3 * y₀ ^ 2 + 4 * p :=
    pos_of_mul_pos_left (hfac ▸ h4p3) (sq_nonneg _)
  have h4gb : 4 * (r₀ ^ 2 + P.b / P.a * r₀ + P.c / P.a) - (r₀ + P.b / P.a) ^ 2 =
      3 * y₀ ^ 2 + 4 * p := by
    simp only [y₀, p, depressedP, Cubic.deltaZero_def]; field_simp [ha.ne']; ring
  refine ⟨h4gb ▸ h3y2, fun x ↦ ?_⟩
  have hr₀ := cubicCardanoRoot_eval ha hdisc.le
  rw [Cubic.eval_toPoly] at hr₀
  rw [Cubic.eval_toPoly, show P.d = -(P.a * r₀ ^ 3 + P.b * r₀ ^ 2 + P.c * r₀) by linarith]
  field_simp [ha.ne']; ring

private lemma eval_toPoly_eq_mul_pos_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : P.discr < 0) (x : ℝ) :
    ∃ q : ℝ, 0 < q ∧ P.toPoly.eval x = P.a * (x - cubicCardanoRoot P) * q := by
  obtain ⟨hpos, heval⟩ := quadratic_factor_data_of_discr_neg ha hdisc
  set r₀ := cubicCardanoRoot P
  set β := r₀ + P.b / P.a
  set γ := r₀ ^ 2 + (P.b / P.a) * r₀ + P.c / P.a
  refine ⟨x ^ 2 + β * x + γ, ?_, heval x⟩
  have hsq : x ^ 2 + β * x + γ = (x + β / 2) ^ 2 + (4 * γ - β ^ 2) / 4 := by ring
  rw [hsq]; nlinarith [sq_nonneg (x + β / 2)]

private lemma eval_toPoly_sign_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a) (hdisc : P.discr < 0)
    (x : ℝ) :
    (P.toPoly.eval x = 0 ↔ x = cubicCardanoRoot P) ∧
      (0 < P.toPoly.eval x ↔ cubicCardanoRoot P < x) ∧
      (P.toPoly.eval x < 0 ↔ x < cubicCardanoRoot P) := by
  obtain ⟨q, hq, hev⟩ := eval_toPoly_eq_mul_pos_of_discr_neg ha hdisc x
  refine ⟨?_, ?_, ?_⟩
  · rw [hev]; simp [ha.ne', hq.ne', sub_eq_zero]
  · rw [hev, mul_pos_iff_of_pos_right hq, mul_pos_iff_of_pos_left ha, sub_pos]
  · rw [hev, ← neg_pos,
      show -(P.a * (x - cubicCardanoRoot P) * q) = (P.a * q) * (cubicCardanoRoot P - x) by ring,
      mul_pos_iff_of_pos_left (mul_pos ha hq), sub_pos]

private lemma toPoly_eq_mul_realRoots_of_discr_nonneg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 ≤ P.discr) :
    P.toPoly = C P.a * (X - C P.realRoot1) * (X - C P.realRoot2) * (X - C P.realRoot3) := by
  have hΔ₀ := Cubic.deltaZero_nonneg_of_discr_nonneg hdisc
  rcases hΔ₀.eq_or_lt with h0 | hpos
  · have hΔ₁ : P.deltaOne = 0 := by
      have hsyz := Cubic.twentySeven_mul_sq_mul_discr P
      have h1 : 0 ≤ 27 * P.a ^ 2 * P.discr := mul_nonneg (by positivity) hdisc
      rw [← h0] at hsyz; nlinarith [sq_nonneg P.deltaOne]
    have h1 : P.realRoot1 = -P.b / (3 * P.a) := by
      rw [Cubic.realRoot1_def, ← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    have h2 : P.realRoot2 = -P.b / (3 * P.a) := by
      rw [Cubic.realRoot2_def, ← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    have h3 : P.realRoot3 = -P.b / (3 * P.a) := by
      rw [Cubic.realRoot3_def, ← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    rw [h1, h2, h3, Cubic.C_mul_prod_X_sub_C_eq]
    rw [Cubic.deltaZero_def] at h0; rw [Cubic.deltaOne_def] at hΔ₁
    have hc : P.c = P.b ^ 2 / (3 * P.a) := by rw [eq_div_iff (by positivity)]; linarith
    have hd : P.d = (9 * P.a * P.b * P.c - 2 * P.b ^ 3) / (27 * P.a ^ 2) := by
      rw [eq_div_iff (by positivity)]; linarith
    congr 1; ext
    · rfl
    · field_simp [ha.ne']; ring
    · rw [hc]; field_simp [ha.ne']; ring
    · rw [hd, hc]; field_simp [ha.ne']; ring
  · exact Cubic.toPoly_eq_mul_realRoots ha hdisc hpos

private lemma realRoots_le_realRoot3_of_discr_nonneg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 ≤ P.discr) : P.realRoot1 ≤ P.realRoot3 ∧ P.realRoot2 ≤ P.realRoot3 := by
  rcases (Cubic.deltaZero_nonneg_of_discr_nonneg hdisc).eq_or_lt with h0 | hpos
  · have h1 : P.realRoot1 = -P.b / (3 * P.a) := by
      rw [Cubic.realRoot1_def, ← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    have h2 : P.realRoot2 = -P.b / (3 * P.a) := by
      rw [Cubic.realRoot2_def, ← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    have h3 : P.realRoot3 = -P.b / (3 * P.a) := by
      rw [Cubic.realRoot3_def, ← h0, Real.sqrt_zero]; field_simp [ha.ne']; ring
    exact ⟨by rw [h1, h3], by rw [h2, h3]⟩
  · exact ⟨Cubic.realRoot1_le_realRoot3 ha hdisc hpos,
      Cubic.realRoot2_le_realRoot3 ha hdisc hpos⟩

private lemma cubicLargestRoot_eval {P : Cubic ℝ} (ha : 0 < P.a) :
    P.toPoly.eval (cubicLargestRoot P) = 0 := by
  rw [cubicLargestRoot]
  split_ifs with hdisc
  · have h := congr_arg (Polynomial.eval P.realRoot3)
      (toPoly_eq_mul_realRoots_of_discr_nonneg ha hdisc)
    simpa only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] using h
  · exact cubicCardanoRoot_eval ha (not_le.mp hdisc).le

private lemma eval_toPoly_pos_of_gt_cubicLargestRoot {P : Cubic ℝ} (ha : 0 < P.a) {x : ℝ}
    (hx : cubicLargestRoot P < x) : 0 < P.toPoly.eval x := by
  rw [cubicLargestRoot] at hx
  split_ifs at hx with hdisc
  · have h := congr_arg (Polynomial.eval x) (toPoly_eq_mul_realRoots_of_discr_nonneg ha hdisc)
    have hle := realRoots_le_realRoot3_of_discr_nonneg ha hdisc
    simp only [eval_mul, eval_sub, eval_X, eval_C] at h
    rw [h]
    exact mul_pos (mul_pos (mul_pos ha (sub_pos.mpr (hle.1.trans_lt hx)))
      (sub_pos.mpr (hle.2.trans_lt hx))) (sub_pos.mpr hx)
  · exact (eval_toPoly_sign_of_discr_neg ha (not_le.mp hdisc) x).2.1.mpr hx

private lemma lt_cubicLargestRoot_of_eval_toPoly_neg {P : Cubic ℝ} (ha : 0 < P.a) {x : ℝ}
    (hx : P.toPoly.eval x < 0) : x < cubicLargestRoot P := by
  by_contra! hle
  rcases hle.eq_or_lt with rfl | hgt
  · exact hx.ne (cubicLargestRoot_eval ha)
  · exact (eval_toPoly_pos_of_gt_cubicLargestRoot ha hgt).not_gt hx

private lemma cubic_realRoots_of_eq_mul_sq {P : Cubic ℝ} (ha : 0 < P.a) {r₀ : ℝ}
    (hr₀ : 0 ≤ r₀) (hP : P.toPoly = X ^ 2 * (C P.a * X - C (P.a * r₀))) :
    P.discr = 0 ∧ P.realRoot1 = 0 ∧ P.realRoot2 = 0 ∧ P.realRoot3 = r₀ := by
  have hfac : P.toPoly = C P.a * (X - C 0) * (X - C 0) * (X - C r₀) := by
    rw [hP]; simp only [map_zero, sub_zero, map_mul]; ring
  have hdisc : P.discr = 0 := by
    have hQ : P = ⟨P.a, P.a * -(0 + 0 + r₀), P.a * (0 * 0 + 0 * r₀ + 0 * r₀),
        P.a * -(0 * 0 * r₀)⟩ :=
      (Cubic.toPoly_injective _ _).mp (hfac.trans Cubic.C_mul_prod_X_sub_C_eq)
    rw [hQ, Cubic.discr_mk]; ring
  have hroots := Cubic.eq_realRoots_of_toPoly_eq ha le_rfl hr₀ hfac
  exact ⟨hdisc, hroots.1.symm, hroots.2.1.symm, hroots.2.2.symm⟩

private lemma toPoly_complex_factorization_of_discr_neg {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : P.discr < 0) :
    ∃ z : ℂ, 0 < z.im ∧
      P.toPoly.map (algebraMap ℝ ℂ) =
        C (P.a : ℂ) * (X - C (cubicLargestRoot P : ℂ)) * (X - C z) * (X - C (star z)) := by
  rw [cubicLargestRoot, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hdisc))]
  obtain ⟨hpos, _⟩ := quadratic_factor_data_of_discr_neg ha hdisc
  set r₀ := cubicCardanoRoot P
  set β := r₀ + P.b / P.a
  set γ := r₀ ^ 2 + (P.b / P.a) * r₀ + P.c / P.a
  set u := -β / 2
  set v := Real.sqrt (4 * γ - β ^ 2) / 2
  let z : ℂ := ⟨u, v⟩
  refine ⟨z, div_pos (Real.sqrt_pos.mpr hpos) two_pos, ?_⟩
  have hr₀_eval := cubicCardanoRoot_eval ha hdisc.le
  rw [Cubic.eval_toPoly] at hr₀_eval
  have hd : P.d = -(P.a * r₀ ^ 3 + P.b * r₀ ^ 2 + P.c * r₀) := by linarith
  have hR : P.toPoly = C P.a * (X - C r₀) * (X ^ 2 + C β * X + C γ) := by
    have h1 : P.toPoly = (X - C r₀) *
        (C P.a * X ^ 2 + C (P.a * r₀ + P.b) * X + C (P.a * r₀ ^ 2 + P.b * r₀ + P.c)) := by
      rw [Cubic.toPoly, hd]; simp only [map_add, map_neg, map_mul, map_pow]; ring
    have hβ : P.a * β = P.a * r₀ + P.b := by dsimp [β]; field_simp [ha.ne']
    have hγ : P.a * γ = P.a * r₀ ^ 2 + P.b * r₀ + P.c := by dsimp [γ]; field_simp [ha.ne']
    have h2 : C P.a * (X ^ 2 + C β * X + C γ) =
        C P.a * X ^ 2 + C (P.a * r₀ + P.b) * X + C (P.a * r₀ ^ 2 + P.b * r₀ + P.c) := by
      rw [mul_add, mul_add, ← mul_assoc (C P.a) (C β), ← map_mul, ← map_mul, hβ, hγ]
    rw [h1, ← h2]; ring
  have hzv : u ^ 2 + v ^ 2 = γ := by
    have hsq := Real.sq_sqrt hpos.le
    dsimp only [u, v]; linear_combination hsq / 4
  have hquad : (X - C z) * (X - C (star z)) = X ^ 2 + C (β : ℂ) * X + C (γ : ℂ) := by
    have hsum : z + star z = (-β : ℂ) := by apply Complex.ext <;> simp [z, u]
    have hprod : z * star z = (γ : ℂ) := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, z]
        linear_combination hzv
      · simp [z]; ring
    calc
      (X - C z) * (X - C (star z)) = X ^ 2 - C (z + star z) * X + C (z * star z) := by
        simp only [map_add, map_mul]; ring
      _ = X ^ 2 + C (β : ℂ) * X + C (γ : ℂ) := by
        rw [hsum, hprod]; simp only [map_neg]; ring
  have hmap : ∀ r : ℝ, algebraMap ℝ ℂ r = (r : ℂ) := fun _ ↦ rfl
  rw [hR]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, hmap, ← hquad]
  ring

private lemma two_mul_cos_add_four_pi_div_three (φ : ℝ) :
    2 * Real.cos (φ + 4 * Real.pi / 3) = -(Real.cos φ - Real.sqrt 3 * Real.sin φ) := by
  have hc : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  rw [Real.cos_add, hc, hs]; ring

private lemma two_mul_cos_add_two_pi_div_three (φ : ℝ) :
    2 * Real.cos (φ + 2 * Real.pi / 3) = -(Real.cos φ + Real.sqrt 3 * Real.sin φ) := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [Real.cos_add, hc, hs]; ring

private lemma mul_neg_iff_of_pos_left' {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
  rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left ha, neg_pos]

private lemma cubic_roots_ordered_of_eval_zero_pos {P : Cubic ℝ} (ha : 0 < P.a)
    (hdisc : 0 < P.discr) (hb : 0 < -P.b / P.a) (h0 : 0 < P.toPoly.eval 0) :
    P.realRoot1 < 0 ∧ 0 < P.realRoot2 ∧ P.realRoot2 < P.realRoot3 := by
  have h23 := Cubic.realRoot2_lt_realRoot3_of_discr_pos ha hdisc
  have h12 := Cubic.realRoot1_lt_realRoot2_of_discr_pos ha hdisc
  rcases (Cubic.eval_toPoly_pos_iff ha hdisc (z := 0)).mp h0 with h | h3
  · exact ⟨h.1, h.2, h23⟩
  · exfalso; have hsum := Cubic.sum_realRoots ha (P := P); linarith

/-! ### Discriminants and Depressed Covariants -/

/-- Exact depressed covariant `deltaZero` of `horizonCubic`. -/
theorem horizonCubic_deltaZero_eq (p : MonopoleBHParams) :
    p.horizonCubic.deltaZero =
      p.schwarzschildRadius ^ 2 - 42 * p.coupling * p.deficit * p.delta := by
  rw [p.horizonCubic_apply, Cubic.deltaZero_mk]; ring

/-- Exact depressed covariant `deltaOne` of `horizonCubic`. -/
theorem horizonCubic_deltaOne_eq (p : MonopoleBHParams) :
    p.horizonCubic.deltaOne =
      -p.schwarzschildRadius *
        (2 * p.schwarzschildRadius ^ 2 +
          9 * p.coupling * p.deficit * p.delta * (27 * p.delta - 14)) := by
  rw [p.horizonCubic_apply, Cubic.deltaOne_mk]; ring

/-- Exact discriminant of `horizonCubic`. -/
theorem horizonCubic_discr_eq (p : MonopoleBHParams) :
    p.horizonCubic.discr =
      -p.coupling * p.deficit *
        (10976 * p.delta * (p.coupling * p.deficit) ^ 2 +
          p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) *
            (p.coupling * p.deficit) +
          36 * p.schwarzschildRadius ^ 4) := by
  rw [p.horizonCubic_apply, Cubic.discr_mk]; ring

/-- Exact depressed covariant `deltaZero` of `redshiftCubic`. -/
theorem redshiftCubic_deltaZero_eq (p : MonopoleBHParams) :
    p.redshiftCubic.deltaZero =
      p.schwarzschildRadius ^ 2 - 60 * p.coupling * p.deficit * p.delta := by
  rw [p.redshiftCubic_apply, Cubic.deltaZero_mk]; ring

/-- Exact depressed covariant `deltaOne` of `redshiftCubic`. -/
theorem redshiftCubic_deltaOne_eq (p : MonopoleBHParams) :
    p.redshiftCubic.deltaOne =
      -p.schwarzschildRadius *
        (2 * p.schwarzschildRadius ^ 2 +
          45 * p.coupling * p.deficit * p.delta * (9 * p.delta - 4)) := by
  rw [p.redshiftCubic_apply, Cubic.deltaOne_mk]; ring

/-- Exact discriminant of `redshiftCubic`. -/
theorem redshiftCubic_discr_eq (p : MonopoleBHParams) :
    p.redshiftCubic.discr =
      -5 * (p.coupling * p.deficit) *
        (6400 * p.delta * (p.coupling * p.deficit) ^ 2 +
          5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) *
            (p.coupling * p.deficit) +
          12 * p.schwarzschildRadius ^ 4) := by
  rw [p.redshiftCubic_apply, Cubic.discr_mk]; ring

/-! ### Negative Coupling (`α < 0`, `Δ > 0`): Three Real Roots and Vieta Formulas -/

/-- For nonpositive coupling, `horizonCubic.deltaZero` is strictly positive. -/
theorem horizonCubic_deltaZero_pos_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) : 0 < p.horizonCubic.deltaZero := by
  rw [p.horizonCubic_deltaZero_eq]
  have h1 : 0 ≤ -p.coupling * p.deficit * p.delta :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hα) p.deficit_nonneg) p.delta_pos.le
  linarith [sq_pos_of_pos p.schwarzschildRadius_pos]

/-- For negative coupling and positive deficit, `horizonCubic.discr` is strictly positive. -/
theorem horizonCubic_discr_pos_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) : 0 < p.horizonCubic.discr := by
  rw [p.horizonCubic_discr_eq]
  set k := p.coupling * p.deficit
  have hk : k < 0 := mul_neg_of_neg_of_pos hα hΔ
  have hδ := p.delta_pos; have hδ1 := p.delta_le_one
  have hrs := p.schwarzschildRadius_pos
  have hlin : 2187 * p.delta ^ 2 - 2268 * p.delta - 196 < 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr hδ1)]
  have hq : 0 < 10976 * p.delta * k ^ 2 +
      p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) * k +
      36 * p.schwarzschildRadius ^ 4 := by
    have h2 : 0 < p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) * k :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos hrs) hlin) hk
    have hk2 : 0 < k ^ 2 := sq_pos_of_neg hk
    linarith [show 0 < 10976 * p.delta * k ^ 2 by positivity,
      show 0 < 36 * p.schwarzschildRadius ^ 4 by positivity]
  simpa [neg_mul] using mul_pos (neg_pos.mpr hk) hq

/-- Ordering of the three real roots of `horizonCubic` when `α < 0` and `Δ > 0`:
`realRoot1 < 0 < realRoot2 < realRoot3`. -/
theorem horizonCubic_roots_ordered_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) :
    p.horizonCubic.realRoot1 < 0 ∧
      0 < p.horizonCubic.realRoot2 ∧ p.horizonCubic.realRoot2 < p.horizonCubic.realRoot3 := by
  refine cubic_roots_ordered_of_eval_zero_pos
    (by rw [horizonCubic_a]; exact p.delta_pos)
    (p.horizonCubic_discr_pos_of_coupling_neg hΔ hα) ?_ ?_
  · rw [horizonCubic_a, horizonCubic_b, neg_neg]
    exact div_pos p.schwarzschildRadius_pos p.delta_pos
  · rw [Cubic.eval_toPoly, horizonCubic_d]
    have := p.schwarzschildRadius_pos
    nlinarith [mul_neg_of_neg_of_pos hα hΔ]

/-- Linear factorization of `horizonCubic.toPoly` whenever `0 ≤ horizonCubic.discr`. -/
theorem horizonCubic_toPoly_eq_mul_realRoots (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.horizonCubic.discr) :
    p.horizonCubic.toPoly =
      C p.delta * (X - C p.horizonCubic.realRoot1) * (X - C p.horizonCubic.realRoot2) *
        (X - C p.horizonCubic.realRoot3) := by
  simpa only [horizonCubic_a] using
    toPoly_eq_mul_realRoots_of_discr_nonneg (by rw [horizonCubic_a]; exact p.delta_pos) hdisc

/-- Factorized form of `invMetricA` (Eq. (288)) whenever `0 ≤ horizonCubic.discr` and `r ≠ 0`. -/
theorem invMetricA_factorization_of_discr_nonneg (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.horizonCubic.discr) {r : ℝ} (hr : r ≠ 0) :
    p.invMetricA r =
      (p.delta / r ^ 3) * (r - p.horizonCubic.realRoot1) *
        (r - p.horizonCubic.realRoot2) * (r - p.horizonCubic.realRoot3) := by
  have hpoly := congr_arg (Polynomial.eval r) (p.horizonCubic_toPoly_eq_mul_realRoots hdisc)
  rw [p.horizonCubic_toPoly_eval hr] at hpoly
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hpoly
  field_simp [pow_ne_zero 3 hr]; linarith

/-- Causal positivity domains of `invMetricA` when `α < 0` and `Δ > 0`: for `r > 0`,
`0 < A(r)⁻¹ ↔ r ∈ (0, r_-) ∪ (r_+, ∞)`. -/
theorem invMetricA_pos_iff_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) {r : ℝ} (hr : 0 < r) :
    0 < p.invMetricA r ↔
      r ∈ Set.Ioo 0 p.horizonCubic.realRoot2 ∨ p.horizonCubic.realRoot3 < r := by
  have ha : 0 < p.horizonCubic.a := by rw [horizonCubic_a]; exact p.delta_pos
  have hdisc := p.horizonCubic_discr_pos_of_coupling_neg hΔ hα
  have hord := p.horizonCubic_roots_ordered_of_coupling_neg hΔ hα
  rw [← mul_pos_iff_of_pos_left (pow_pos hr 3), ← p.horizonCubic_toPoly_eval hr.ne',
    Cubic.eval_toPoly_pos_iff ha hdisc]
  exact ⟨fun h ↦ h.imp (fun h12 ↦ ⟨hr, h12.2⟩) id,
    fun h ↦ h.imp (fun h02 ↦ ⟨hord.1.trans h02.1, h02.2⟩) id⟩

/-- Causal negativity domain of `invMetricA` when `α < 0` and `Δ > 0`: for `r > 0`,
`A(r)⁻¹ < 0 ↔ r ∈ (r_-, r_+)`. -/
theorem invMetricA_neg_iff_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) {r : ℝ} (hr : 0 < r) :
    p.invMetricA r < 0 ↔ r ∈ Set.Ioo p.horizonCubic.realRoot2 p.horizonCubic.realRoot3 := by
  have ha : 0 < p.horizonCubic.a := by rw [horizonCubic_a]; exact p.delta_pos
  have hdisc := p.horizonCubic_discr_pos_of_coupling_neg hΔ hα
  have hord := p.horizonCubic_roots_ordered_of_coupling_neg hΔ hα
  have hev : p.invMetricA r < 0 ↔ p.horizonCubic.toPoly.eval r < 0 := by
    rw [p.horizonCubic_toPoly_eval hr.ne', mul_neg_iff_of_pos_left' (pow_pos hr 3)]
  rw [hev, Cubic.eval_toPoly_neg_iff ha hdisc]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (h1.trans hord.1) hr.not_gt) id, Or.inr⟩

/-- Unconditional signed Vieta angle formula (Eq. (282) without `|·|`) for `α ≤ 0`. -/
theorem horizonCubic_vietaAngle_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) :
    p.horizonCubic.vietaAngle =
      (1 / 3 : ℝ) * Real.arccos
        ((1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
          (1 - p.delta / deltaCrit)) * p.schwarzschildRadius ^ 3 /
          (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hrc : p.charRadius ^ 2 = -42 * p.coupling * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]; ring
  have hd0 : p.horizonCubic.deltaZero = p.schwarzschildRadius ^ 2 + p.charRadius ^ 2 := by
    rw [p.horizonCubic_deltaZero_eq, hrc]; ring
  have hnn : 0 ≤ p.schwarzschildRadius ^ 2 + p.charRadius ^ 2 := by positivity
  have hrpow : (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2) =
      Real.sqrt (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
  have hrs := p.schwarzschildRadius_ne_zero
  rw [Cubic.vietaAngle_def, Cubic.vietaRatio_def, hd0, p.horizonCubic_deltaOne_eq, hrpow,
    deltaCrit_eq, hrc, div_eq_mul_inv, mul_comm _ (3⁻¹), one_div]
  apply congr_arg (fun t ↦ (3 : ℝ)⁻¹ * Real.arccos t); field_simp; ring

/-- Paper's Eq. (282) with `|·|`, valid whenever `0 ≤ 1 + 3 r_c^2 / (2 r_s^2) * (1 - δ / δ_c)`
(e.g. `p.delta ≤ deltaCrit`). -/
theorem horizonCubic_vietaAngle_eq_angroot (p : MonopoleBHParams) (hα : p.coupling ≤ 0)
    (hnn : 0 ≤ 1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
      (1 - p.delta / deltaCrit)) :
    p.horizonCubic.vietaAngle =
      (1 / 3 : ℝ) * Real.arccos
        (|1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
          (1 - p.delta / deltaCrit)| * p.schwarzschildRadius ^ 3 /
          (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [p.horizonCubic_vietaAngle_of_coupling_nonpos hα, abs_of_nonneg hnn]

/-- Paper's Eq. (282) with `|·|` under `p.delta ≤ deltaCrit`. -/
theorem horizonCubic_vietaAngle_eq_angroot_of_le_deltaCrit (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) (hδ : p.delta ≤ deltaCrit) :
    p.horizonCubic.vietaAngle =
      (1 / 3 : ℝ) * Real.arccos
        (|1 + 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) *
          (1 - p.delta / deltaCrit)| * p.schwarzschildRadius ^ 3 /
          (p.schwarzschildRadius ^ 2 + p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by
  refine p.horizonCubic_vietaAngle_eq_angroot hα ?_
  have h1 : 0 ≤ 1 - p.delta / deltaCrit :=
    sub_nonneg.mpr ((div_le_one (by rw [deltaCrit_eq]; norm_num)).mpr hδ)
  have h2 : 0 ≤ 3 * p.charRadius ^ 2 / (2 * p.schwarzschildRadius ^ 2) := by positivity
  nlinarith

/-- Trigonometric expressions for `r₁ = realRoot2`, `r₂ = realRoot3`, `r₃ = realRoot1`
(Eqs. (267)–(278)) when `α ≤ 0`. -/
theorem horizonCubic_realRoots_eq_trig_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) :
    let s := Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2)
    let φ := p.horizonCubic.vietaAngle
    p.horizonCubic.realRoot2 =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 - s * (Real.cos φ - Real.sqrt 3 * Real.sin φ)) ∧
      p.horizonCubic.realRoot3 =
        p.schwarzschildRadius / (3 * p.delta) * (1 + 2 * s * Real.cos φ) ∧
      p.horizonCubic.realRoot1 =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 - s * (Real.cos φ + Real.sqrt 3 * Real.sin φ)) := by
  have hrc : p.charRadius ^ 2 = -42 * p.coupling * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]; ring
  have hd0 : p.horizonCubic.deltaZero =
      p.schwarzschildRadius ^ 2 * (1 + (p.charRadius / p.schwarzschildRadius) ^ 2) := by
    rw [p.horizonCubic_deltaZero_eq, div_pow, hrc]
    have hrs := p.schwarzschildRadius_ne_zero; field_simp; ring
  have hsqrt : Real.sqrt p.horizonCubic.deltaZero =
      p.schwarzschildRadius * Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2) := by
    rw [hd0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.schwarzschildRadius_pos.le]
  have hcos4 := two_mul_cos_add_four_pi_div_three p.horizonCubic.vietaAngle
  have hcos2 := two_mul_cos_add_two_pi_div_three p.horizonCubic.vietaAngle
  set s := Real.sqrt (1 + (p.charRadius / p.schwarzschildRadius) ^ 2)
  set φ := p.horizonCubic.vietaAngle
  refine ⟨?_, ?_, ?_⟩
  · rw [Cubic.realRoot2_def, horizonCubic_a, horizonCubic_b, neg_neg, hsqrt,
      show (p.schwarzschildRadius + 2 * (p.schwarzschildRadius * s) *
          Real.cos (φ + 4 * Real.pi / 3)) / (3 * p.delta) =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 + s * (2 * Real.cos (φ + 4 * Real.pi / 3))) by ring, hcos4]
    ring
  · rw [Cubic.realRoot3_def, horizonCubic_a, horizonCubic_b, neg_neg, hsqrt]; ring
  · rw [Cubic.realRoot1_def, horizonCubic_a, horizonCubic_b, neg_neg, hsqrt,
      show (p.schwarzschildRadius + 2 * (p.schwarzschildRadius * s) *
          Real.cos (φ + 2 * Real.pi / 3)) / (3 * p.delta) =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 + s * (2 * Real.cos (φ + 2 * Real.pi / 3))) by ring, hcos2]
    ring

/-- For nonpositive coupling, `redshiftCubic.deltaZero` is strictly positive. -/
theorem redshiftCubic_deltaZero_pos_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) : 0 < p.redshiftCubic.deltaZero := by
  rw [p.redshiftCubic_deltaZero_eq]
  have h1 : 0 ≤ -p.coupling * p.deficit * p.delta :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hα) p.deficit_nonneg) p.delta_pos.le
  linarith [sq_pos_of_pos p.schwarzschildRadius_pos]

/-- For negative coupling and positive deficit, `redshiftCubic.discr` is strictly positive. -/
theorem redshiftCubic_discr_pos_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) : 0 < p.redshiftCubic.discr := by
  rw [p.redshiftCubic_discr_eq]
  set k := p.coupling * p.deficit
  have hk : k < 0 := mul_neg_of_neg_of_pos hα hΔ
  have hk2 : 0 < k ^ 2 := sq_pos_of_neg hk
  have hδ := p.delta_pos; have hδ1 := p.delta_le_one; have hrs := p.schwarzschildRadius_pos
  have hq : 0 < 6400 * p.delta * k ^ 2 +
      5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
      12 * p.schwarzschildRadius ^ 4 := by
    by_cases hlin : 243 * p.delta ^ 2 - 216 * p.delta - 16 ≤ 0
    · have h2 : 0 ≤ 5 * p.schwarzschildRadius ^ 2 *
          (243 * p.delta ^ 2 - 216 * p.delta - 16) * k :=
        mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlin) hk.le
      linarith [show 0 < 6400 * p.delta * k ^ 2 by positivity,
        show 0 < 12 * p.schwarzschildRadius ^ 4 by positivity]
    · push Not at hlin
      have hδ89 : 8 / 9 < p.delta := by
        by_contra! hle
        have : 243 * p.delta ^ 2 - 216 * p.delta - 16 < 0 := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hδ.le (show 9 * p.delta - 8 ≤ 0 by linarith)]
        linarith
      have hsq : 4 * (6400 * p.delta) *
          (6400 * p.delta * k ^ 2 +
            5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
            12 * p.schwarzschildRadius ^ 4) =
          (12800 * p.delta * k +
            5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16)) ^ 2 -
          25 * p.schwarzschildRadius ^ 4 * (3 * p.delta - 4) * (27 * p.delta - 4) ^ 3 := by ring
      have hnegd :
          25 * p.schwarzschildRadius ^ 4 * (3 * p.delta - 4) * (27 * p.delta - 4) ^ 3 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
          (pow_pos (by linarith) 3)
      have hlhs : 0 < 4 * (6400 * p.delta) *
          (6400 * p.delta * k ^ 2 +
            5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
            12 * p.schwarzschildRadius ^ 4) := by
        rw [hsq]; linarith [sq_nonneg (12800 * p.delta * k +
          5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16))]
      exact pos_of_mul_pos_right hlhs (by positivity)
  simpa [neg_mul, mul_assoc] using mul_pos (show 0 < -5 * k by linarith) hq

/-- Ordering of the three real roots of `redshiftCubic` when `α < 0` and `Δ > 0`:
`realRoot1 < 0 < realRoot2 < realRoot3`. -/
theorem redshiftCubic_roots_ordered_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) :
    p.redshiftCubic.realRoot1 < 0 ∧
      0 < p.redshiftCubic.realRoot2 ∧ p.redshiftCubic.realRoot2 < p.redshiftCubic.realRoot3 := by
  refine cubic_roots_ordered_of_eval_zero_pos
    (by rw [redshiftCubic_a]; exact p.delta_pos)
    (p.redshiftCubic_discr_pos_of_coupling_neg hΔ hα) ?_ ?_
  · rw [redshiftCubic_a, redshiftCubic_b, neg_neg]
    exact div_pos p.schwarzschildRadius_pos p.delta_pos
  · rw [Cubic.eval_toPoly, redshiftCubic_d]
    have := p.schwarzschildRadius_pos
    nlinarith [mul_neg_of_neg_of_pos hα hΔ]

/-- Linear factorization of `redshiftCubic.toPoly` whenever `0 ≤ redshiftCubic.discr`. -/
theorem redshiftCubic_toPoly_eq_mul_realRoots (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.redshiftCubic.discr) :
    p.redshiftCubic.toPoly =
      C p.delta * (X - C p.redshiftCubic.realRoot1) * (X - C p.redshiftCubic.realRoot2) *
        (X - C p.redshiftCubic.realRoot3) := by
  simpa only [redshiftCubic_a] using
    toPoly_eq_mul_realRoots_of_discr_nonneg (by rw [redshiftCubic_a]; exact p.delta_pos) hdisc

/-- Factorized form of `lapseB` (Eq. (336)) whenever `0 ≤ redshiftCubic.discr` and `r ≠ 0`. -/
theorem lapseB_factorization_of_discr_nonneg (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.redshiftCubic.discr) {r : ℝ} (hr : r ≠ 0) :
    p.lapseB r =
      (p.delta / r ^ 3) * (r - p.redshiftCubic.realRoot1) *
        (r - p.redshiftCubic.realRoot2) * (r - p.redshiftCubic.realRoot3) := by
  have hpoly := congr_arg (Polynomial.eval r) (p.redshiftCubic_toPoly_eq_mul_realRoots hdisc)
  rw [p.redshiftCubic_toPoly_eval hr] at hpoly
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hpoly
  field_simp [pow_ne_zero 3 hr]; linarith

/-- Sign positivity domains of `lapseB` when `α < 0` and `Δ > 0`: for `r > 0`,
`0 < B(r) ↔ r ∈ (0, r_in^inf) ∪ (r_out^inf, ∞)`. -/
theorem lapseB_pos_iff_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) {r : ℝ} (hr : 0 < r) :
    0 < p.lapseB r ↔
      r ∈ Set.Ioo 0 p.redshiftCubic.realRoot2 ∨ p.redshiftCubic.realRoot3 < r := by
  have ha : 0 < p.redshiftCubic.a := by rw [redshiftCubic_a]; exact p.delta_pos
  have hdisc := p.redshiftCubic_discr_pos_of_coupling_neg hΔ hα
  have hord := p.redshiftCubic_roots_ordered_of_coupling_neg hΔ hα
  rw [← mul_pos_iff_of_pos_left (pow_pos hr 3), ← p.redshiftCubic_toPoly_eval hr.ne',
    Cubic.eval_toPoly_pos_iff ha hdisc]
  exact ⟨fun h ↦ h.imp (fun h12 ↦ ⟨hr, h12.2⟩) id,
    fun h ↦ h.imp (fun h02 ↦ ⟨hord.1.trans h02.1, h02.2⟩) id⟩

/-- Sign negativity domain of `lapseB` when `α < 0` and `Δ > 0`: for `r > 0`,
`B(r) < 0 ↔ r ∈ (r_in^inf, r_out^inf)`. -/
theorem lapseB_neg_iff_of_coupling_neg (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : p.coupling < 0) {r : ℝ} (hr : 0 < r) :
    p.lapseB r < 0 ↔ r ∈ Set.Ioo p.redshiftCubic.realRoot2 p.redshiftCubic.realRoot3 := by
  have ha : 0 < p.redshiftCubic.a := by rw [redshiftCubic_a]; exact p.delta_pos
  have hdisc := p.redshiftCubic_discr_pos_of_coupling_neg hΔ hα
  have hord := p.redshiftCubic_roots_ordered_of_coupling_neg hΔ hα
  have hev : p.lapseB r < 0 ↔ p.redshiftCubic.toPoly.eval r < 0 := by
    rw [p.redshiftCubic_toPoly_eval hr.ne', mul_neg_iff_of_pos_left' (pow_pos hr 3)]
  rw [hev, Cubic.eval_toPoly_neg_iff ha hdisc]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (h1.trans hord.1) hr.not_gt) id, Or.inr⟩

/-- Unconditional signed Vieta angle formula (Eq. (330) without `|·|`) for `α ≤ 0`. -/
theorem redshiftCubic_vietaAngle_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) :
    p.redshiftCubic.vietaAngle =
      (1 / 3 : ℝ) * Real.arccos
        ((1 + 15 * p.charRadius ^ 2 / (7 * p.schwarzschildRadius ^ 2) *
          (1 - 9 * p.delta / 4)) * p.schwarzschildRadius ^ 3 /
          (p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by
  have hrc : p.charRadius ^ 2 = -42 * p.coupling * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]; ring
  have hd0 : p.redshiftCubic.deltaZero =
      p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2 := by
    rw [p.redshiftCubic_deltaZero_eq, hrc]; ring
  have hnn : 0 ≤ p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2 := by positivity
  have hrpow : (p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2) ^ ((3 : ℝ) / 2) =
      Real.sqrt (p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]; norm_num
  have hrs := p.schwarzschildRadius_ne_zero
  rw [Cubic.vietaAngle_def, Cubic.vietaRatio_def, hd0, p.redshiftCubic_deltaOne_eq, hrpow, hrc,
    div_eq_mul_inv, mul_comm _ (3⁻¹), one_div]
  apply congr_arg (fun t ↦ (3 : ℝ)⁻¹ * Real.arccos t); field_simp; ring

/-- Paper's Eq. (330) with `|·|`, valid whenever `0 ≤ 1 + 15 r_c^2 / (7 r_s^2) * (1 - 9 δ / 4)`.
-/
theorem redshiftCubic_vietaAngle_eq_angroot (p : MonopoleBHParams) (hα : p.coupling ≤ 0)
    (hnn : 0 ≤ 1 + 15 * p.charRadius ^ 2 / (7 * p.schwarzschildRadius ^ 2) *
      (1 - 9 * p.delta / 4)) :
    p.redshiftCubic.vietaAngle =
      (1 / 3 : ℝ) * Real.arccos
        (|1 + 15 * p.charRadius ^ 2 / (7 * p.schwarzschildRadius ^ 2) *
          (1 - 9 * p.delta / 4)| * p.schwarzschildRadius ^ 3 /
          (p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [p.redshiftCubic_vietaAngle_of_coupling_nonpos hα, abs_of_nonneg hnn]

/-- Paper's Eq. (330) with `|·|` under `p.delta ≤ 4 / 9`. -/
theorem redshiftCubic_vietaAngle_eq_angroot_of_le_four_ninths (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) (hδ : p.delta ≤ 4 / 9) :
    p.redshiftCubic.vietaAngle =
      (1 / 3 : ℝ) * Real.arccos
        (|1 + 15 * p.charRadius ^ 2 / (7 * p.schwarzschildRadius ^ 2) *
          (1 - 9 * p.delta / 4)| * p.schwarzschildRadius ^ 3 /
          (p.schwarzschildRadius ^ 2 + 10 / 7 * p.charRadius ^ 2) ^ ((3 : ℝ) / 2)) := by
  refine p.redshiftCubic_vietaAngle_eq_angroot hα ?_
  have h1 : 0 ≤ 1 - 9 * p.delta / 4 := by linarith
  have h2 : 0 ≤ 15 * p.charRadius ^ 2 / (7 * p.schwarzschildRadius ^ 2) := by positivity
  nlinarith

/-- Trigonometric expressions for `r₄ = realRoot2`, `r₅ = realRoot3`, `r₆ = realRoot1`
(Eqs. (315)–(325)) when `α ≤ 0`. -/
theorem redshiftCubic_realRoots_eq_trig_of_coupling_nonpos (p : MonopoleBHParams)
    (hα : p.coupling ≤ 0) :
    let s := Real.sqrt (1 + 10 / 7 * (p.charRadius / p.schwarzschildRadius) ^ 2)
    let φ := p.redshiftCubic.vietaAngle
    p.redshiftCubic.realRoot2 =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 - s * (Real.cos φ - Real.sqrt 3 * Real.sin φ)) ∧
      p.redshiftCubic.realRoot3 =
        p.schwarzschildRadius / (3 * p.delta) * (1 + 2 * s * Real.cos φ) ∧
      p.redshiftCubic.realRoot1 =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 - s * (Real.cos φ + Real.sqrt 3 * Real.sin φ)) := by
  have hrc : p.charRadius ^ 2 = -42 * p.coupling * p.deficit * p.delta := by
    rw [p.charRadius_sq, abs_of_nonpos hα, p.one_sub_delta]; ring
  have hd0 : p.redshiftCubic.deltaZero =
      p.schwarzschildRadius ^ 2 *
        (1 + 10 / 7 * (p.charRadius / p.schwarzschildRadius) ^ 2) := by
    rw [p.redshiftCubic_deltaZero_eq, div_pow, hrc]
    have hrs := p.schwarzschildRadius_ne_zero; field_simp; ring
  have hsqrt : Real.sqrt p.redshiftCubic.deltaZero =
      p.schwarzschildRadius *
        Real.sqrt (1 + 10 / 7 * (p.charRadius / p.schwarzschildRadius) ^ 2) := by
    rw [hd0, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.schwarzschildRadius_pos.le]
  have hcos4 := two_mul_cos_add_four_pi_div_three p.redshiftCubic.vietaAngle
  have hcos2 := two_mul_cos_add_two_pi_div_three p.redshiftCubic.vietaAngle
  set s := Real.sqrt (1 + 10 / 7 * (p.charRadius / p.schwarzschildRadius) ^ 2)
  set φ := p.redshiftCubic.vietaAngle
  refine ⟨?_, ?_, ?_⟩
  · rw [Cubic.realRoot2_def, redshiftCubic_a, redshiftCubic_b, neg_neg, hsqrt,
      show (p.schwarzschildRadius + 2 * (p.schwarzschildRadius * s) *
          Real.cos (φ + 4 * Real.pi / 3)) / (3 * p.delta) =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 + s * (2 * Real.cos (φ + 4 * Real.pi / 3))) by ring, hcos4]
    ring
  · rw [Cubic.realRoot3_def, redshiftCubic_a, redshiftCubic_b, neg_neg, hsqrt]; ring
  · rw [Cubic.realRoot1_def, redshiftCubic_a, redshiftCubic_b, neg_neg, hsqrt,
      show (p.schwarzschildRadius + 2 * (p.schwarzschildRadius * s) *
          Real.cos (φ + 2 * Real.pi / 3)) / (3 * p.delta) =
        p.schwarzschildRadius / (3 * p.delta) *
          (1 + s * (2 * Real.cos (φ + 2 * Real.pi / 3))) by ring, hcos2]
    ring

/-! ### Degenerate Limits (`α = 0` or `Δ = 0`) -/

/-- Degenerate factorization of `horizonCubic` when `coupling * deficit = 0`. -/
theorem horizonCubic_toPoly_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.horizonCubic.toPoly = X ^ 2 * (C p.delta * X - C p.schwarzschildRadius) := by
  rw [p.horizonCubic_apply, Cubic.toPoly,
    show 14 * p.coupling * p.deficit = 14 * (p.coupling * p.deficit) by ring,
    show -9 * p.coupling * p.deficit * p.schwarzschildRadius =
      -9 * (p.coupling * p.deficit) * p.schwarzschildRadius by ring, h0]
  simp; ring

/-- Degenerate factorization of `horizonCubic` when `coupling = 0`. -/
theorem horizonCubic_toPoly_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0) :
    p.horizonCubic.toPoly = X ^ 2 * (C p.delta * X - C p.schwarzschildRadius) :=
  p.horizonCubic_toPoly_of_coupling_mul_deficit_zero (by rw [hα, zero_mul])

/-- Exact discriminant and Vieta roots of `horizonCubic` when `coupling * deficit = 0`. -/
theorem horizonCubic_realRoots_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.horizonCubic.discr = 0 ∧ p.horizonCubic.realRoot1 = 0 ∧
      p.horizonCubic.realRoot2 = 0 ∧
      p.horizonCubic.realRoot3 = p.schwarzschildRadius / p.delta := by
  refine cubic_realRoots_of_eq_mul_sq (by rw [horizonCubic_a]; exact p.delta_pos)
    (div_nonneg p.schwarzschildRadius_pos.le p.delta_pos.le) ?_
  have hdiv : p.delta * (p.schwarzschildRadius / p.delta) = p.schwarzschildRadius :=
    mul_div_cancel₀ _ p.delta_ne_zero
  rw [p.horizonCubic_toPoly_of_coupling_mul_deficit_zero h0, horizonCubic_a, hdiv]

/-- Unique positive horizon `r_+ = r_s / δ` when `coupling = 0` (correcting the paper's
`r_s / (1 - δ)` misprint). -/
theorem invMetricA_eq_zero_iff_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0)
    {r : ℝ} (hr : 0 < r) :
    p.invMetricA r = 0 ↔ r = p.schwarzschildRadius / p.delta := by
  have hev : p.horizonCubic.toPoly.eval r = r ^ 2 * (p.delta * r - p.schwarzschildRadius) := by
    rw [p.horizonCubic_toPoly_of_coupling_zero hα]; simp
  rw [← mul_eq_zero_iff_left (pow_pos hr 3).ne', ← p.horizonCubic_toPoly_eval hr.ne', hev,
    mul_eq_zero, or_iff_right (pow_pos hr 2).ne', sub_eq_zero, mul_comm,
    ← eq_div_iff p.delta_ne_zero]

/-- Positivity characterization of `invMetricA` when `coupling = 0` for `r > 0`. -/
theorem invMetricA_pos_iff_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0)
    {r : ℝ} (hr : 0 < r) :
    0 < p.invMetricA r ↔ p.schwarzschildRadius / p.delta < r := by
  have hev : p.horizonCubic.toPoly.eval r = r ^ 2 * (p.delta * r - p.schwarzschildRadius) := by
    rw [p.horizonCubic_toPoly_of_coupling_zero hα]; simp
  rw [← mul_pos_iff_of_pos_left (pow_pos hr 3), ← p.horizonCubic_toPoly_eval hr.ne', hev,
    mul_pos_iff_of_pos_left (pow_pos hr 2), sub_pos, div_lt_iff₀' p.delta_pos]

/-- Degenerate factorization of `redshiftCubic` when `coupling * deficit = 0`. -/
theorem redshiftCubic_toPoly_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.redshiftCubic.toPoly = X ^ 2 * (C p.delta * X - C p.schwarzschildRadius) := by
  rw [p.redshiftCubic_apply, Cubic.toPoly,
    show 20 * p.coupling * p.deficit = 20 * (p.coupling * p.deficit) by ring,
    show -15 * p.coupling * p.deficit * p.schwarzschildRadius =
      -15 * (p.coupling * p.deficit) * p.schwarzschildRadius by ring, h0]
  simp; ring

/-- Degenerate factorization of `redshiftCubic` when `coupling = 0`. -/
theorem redshiftCubic_toPoly_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0) :
    p.redshiftCubic.toPoly = X ^ 2 * (C p.delta * X - C p.schwarzschildRadius) :=
  p.redshiftCubic_toPoly_of_coupling_mul_deficit_zero (by rw [hα, zero_mul])

/-- Exact discriminant and Vieta roots of `redshiftCubic` when `coupling * deficit = 0`. -/
theorem redshiftCubic_realRoots_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.redshiftCubic.discr = 0 ∧ p.redshiftCubic.realRoot1 = 0 ∧
      p.redshiftCubic.realRoot2 = 0 ∧
      p.redshiftCubic.realRoot3 = p.schwarzschildRadius / p.delta := by
  refine cubic_realRoots_of_eq_mul_sq (by rw [redshiftCubic_a]; exact p.delta_pos)
    (div_nonneg p.schwarzschildRadius_pos.le p.delta_pos.le) ?_
  have hdiv : p.delta * (p.schwarzschildRadius / p.delta) = p.schwarzschildRadius :=
    mul_div_cancel₀ _ p.delta_ne_zero
  rw [p.redshiftCubic_toPoly_of_coupling_mul_deficit_zero h0, redshiftCubic_a, hdiv]

/-- Unique positive infinite-redshift surface `r = r_s / δ` when `coupling = 0`. -/
theorem lapseB_eq_zero_iff_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0)
    {r : ℝ} (hr : 0 < r) :
    p.lapseB r = 0 ↔ r = p.schwarzschildRadius / p.delta := by
  have hev : p.redshiftCubic.toPoly.eval r = r ^ 2 * (p.delta * r - p.schwarzschildRadius) := by
    rw [p.redshiftCubic_toPoly_of_coupling_zero hα]; simp
  rw [← mul_eq_zero_iff_left (pow_pos hr 3).ne', ← p.redshiftCubic_toPoly_eval hr.ne', hev,
    mul_eq_zero, or_iff_right (pow_pos hr 2).ne', sub_eq_zero, mul_comm,
    ← eq_div_iff p.delta_ne_zero]

/-- Positivity characterization of `lapseB` when `coupling = 0` for `r > 0`. -/
theorem lapseB_pos_iff_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0)
    {r : ℝ} (hr : 0 < r) :
    0 < p.lapseB r ↔ p.schwarzschildRadius / p.delta < r := by
  have hev : p.redshiftCubic.toPoly.eval r = r ^ 2 * (p.delta * r - p.schwarzschildRadius) := by
    rw [p.redshiftCubic_toPoly_of_coupling_zero hα]; simp
  rw [← mul_pos_iff_of_pos_left (pow_pos hr 3), ← p.redshiftCubic_toPoly_eval hr.ne', hev,
    mul_pos_iff_of_pos_left (pow_pos hr 2), sub_pos, div_lt_iff₀' p.delta_pos]

/-! ### Positive Coupling (`α > 0`), Event Horizon, and Outer Infinite-Redshift Radius -/

/-- Exact threshold `14 / 81 < delta` ensuring `horizonCubic.discr < 0` for `α > 0, Δ > 0`. -/
theorem horizonCubic_discr_neg_of_delta_gt (p : MonopoleBHParams) (hδ : 14 / 81 < p.delta)
    (hΔ : 0 < p.deficit) (hα : 0 < p.coupling) : p.horizonCubic.discr < 0 := by
  rw [p.horizonCubic_discr_eq]
  set k := p.coupling * p.deficit
  have hk : 0 < k := mul_pos hα hΔ
  have hδp := p.delta_pos; have hδ1 := p.delta_le_one; have hrs := p.schwarzschildRadius_pos
  have hsq : 4 * (10976 * p.delta) *
      (10976 * p.delta * k ^ 2 +
        p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) * k +
        36 * p.schwarzschildRadius ^ 4) =
      (21952 * p.delta * k +
        p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196)) ^ 2 -
      p.schwarzschildRadius ^ 4 * (9 * p.delta - 14) * (81 * p.delta - 14) ^ 3 := by ring
  have hnegd : p.schwarzschildRadius ^ 4 * (9 * p.delta - 14) * (81 * p.delta - 14) ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (pow_pos (by linarith) 3)
  have hlhs : 0 < 4 * (10976 * p.delta) *
      (10976 * p.delta * k ^ 2 +
        p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) * k +
        36 * p.schwarzschildRadius ^ 4) := by
    rw [hsq]; linarith [sq_nonneg (21952 * p.delta * k +
      p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196))]
  simpa [neg_mul] using mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk)
    (pos_of_mul_pos_right hlhs (by positivity))

/-- Sharp small-coupling bound ensuring `horizonCubic.discr < 0` for any `p.delta` when
`0 < p.coupling * p.deficit < 27 * r_s^2 / 196`. -/
theorem horizonCubic_discr_neg_of_small_coupling (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : 0 < p.coupling)
    (hsmall : p.coupling * p.deficit < 27 * p.schwarzschildRadius ^ 2 / 196) :
    p.horizonCubic.discr < 0 := by
  by_cases hδ : 14 / 81 < p.delta
  · exact p.horizonCubic_discr_neg_of_delta_gt hδ hΔ hα
  · push Not at hδ
    rw [p.horizonCubic_discr_eq]
    set k := p.coupling * p.deficit
    have hk : 0 < k := mul_pos hα hΔ
    have hrs := p.schwarzschildRadius_pos
    have hrs2 : 0 < p.schwarzschildRadius ^ 2 := sq_pos_of_pos hrs
    set t := k / p.schwarzschildRadius ^ 2
    set u := 27 / 196 - t; set v := 14 / 81 - p.delta
    have hu : 0 < u := by simp only [u, t]; rw [sub_pos, div_lt_iff₀ hrs2]; linarith
    have hv : 0 ≤ v := sub_nonneg.mpr hδ
    have hδp := p.delta_pos
    have h42 : 0 < 56 - 81 * v := by simp only [v]; linarith
    have hid : 10976 * p.delta * k ^ 2 +
        p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) * k +
        36 * p.schwarzschildRadius ^ 4 =
        p.schwarzschildRadius ^ 4 *
          (10976 * p.delta * u ^ 2 + 27 * u * v * (56 - 81 * v) + 59049 / 196 * v ^ 2) := by
      simp only [u, v, t]; field_simp; ring
    have hq : 0 < 10976 * p.delta * k ^ 2 +
        p.schwarzschildRadius ^ 2 * (2187 * p.delta ^ 2 - 2268 * p.delta - 196) * k +
        36 * p.schwarzschildRadius ^ 4 := by
      rw [hid]
      exact mul_pos (by positivity)
        (by nlinarith [show 0 < 10976 * p.delta * u ^ 2 by positivity,
          show 0 ≤ 27 * u * v * (56 - 81 * v) by positivity,
          show 0 ≤ 59049 / 196 * v ^ 2 by positivity])
    simpa [neg_mul] using mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hq

/-- Exact threshold `4 / 27 < delta` ensuring `redshiftCubic.discr < 0` for `α > 0, Δ > 0`. -/
theorem redshiftCubic_discr_neg_of_delta_gt (p : MonopoleBHParams) (hδ : 4 / 27 < p.delta)
    (hΔ : 0 < p.deficit) (hα : 0 < p.coupling) : p.redshiftCubic.discr < 0 := by
  rw [p.redshiftCubic_discr_eq]
  set k := p.coupling * p.deficit
  have hk : 0 < k := mul_pos hα hΔ
  have hδp := p.delta_pos; have hδ1 := p.delta_le_one; have hrs := p.schwarzschildRadius_pos
  have hsq : 4 * (6400 * p.delta) *
      (6400 * p.delta * k ^ 2 +
        5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
        12 * p.schwarzschildRadius ^ 4) =
      (12800 * p.delta * k +
        5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16)) ^ 2 -
      25 * p.schwarzschildRadius ^ 4 * (3 * p.delta - 4) * (27 * p.delta - 4) ^ 3 := by ring
  have hnegd :
      25 * p.schwarzschildRadius ^ 4 * (3 * p.delta - 4) * (27 * p.delta - 4) ^ 3 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (pow_pos (by linarith) 3)
  have hlhs : 0 < 4 * (6400 * p.delta) *
      (6400 * p.delta * k ^ 2 +
        5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
        12 * p.schwarzschildRadius ^ 4) := by
    rw [hsq]; linarith [sq_nonneg (12800 * p.delta * k +
      5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16))]
  simpa [neg_mul, mul_assoc] using mul_neg_of_neg_of_pos (show -5 * k < 0 by linarith)
    (pos_of_mul_pos_right hlhs (by positivity))

/-- Sharp small-coupling bound ensuring `redshiftCubic.discr < 0` for any `p.delta` when
`0 < p.coupling * p.deficit < 9 * r_s^2 / 80`. -/
theorem redshiftCubic_discr_neg_of_small_coupling (p : MonopoleBHParams) (hΔ : 0 < p.deficit)
    (hα : 0 < p.coupling)
    (hsmall : p.coupling * p.deficit < 9 * p.schwarzschildRadius ^ 2 / 80) :
    p.redshiftCubic.discr < 0 := by
  by_cases hδ : 4 / 27 < p.delta
  · exact p.redshiftCubic_discr_neg_of_delta_gt hδ hΔ hα
  · push Not at hδ
    rw [p.redshiftCubic_discr_eq]
    set k := p.coupling * p.deficit
    have hk : 0 < k := mul_pos hα hΔ
    have hrs := p.schwarzschildRadius_pos
    have hrs2 : 0 < p.schwarzschildRadius ^ 2 := sq_pos_of_pos hrs
    set t := k / p.schwarzschildRadius ^ 2
    set u := 9 / 80 - t; set v := 4 / 27 - p.delta
    have hu : 0 < u := by simp only [u, t]; rw [sub_pos, div_lt_iff₀ hrs2]; linarith
    have hv : 0 ≤ v := sub_nonneg.mpr hδ
    have hδp := p.delta_pos
    have h12 : 0 < 16 - 27 * v := by simp only [v]; linarith
    have hid : 6400 * p.delta * k ^ 2 +
        5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
        12 * p.schwarzschildRadius ^ 4 =
        p.schwarzschildRadius ^ 4 *
          (6400 * p.delta * u ^ 2 + 45 * u * v * (16 - 27 * v) + 2187 / 16 * v ^ 2) := by
      simp only [u, v, t]; field_simp; ring
    have hq : 0 < 6400 * p.delta * k ^ 2 +
        5 * p.schwarzschildRadius ^ 2 * (243 * p.delta ^ 2 - 216 * p.delta - 16) * k +
        12 * p.schwarzschildRadius ^ 4 := by
      rw [hid]
      exact mul_pos (by positivity)
        (by nlinarith [show 0 < 6400 * p.delta * u ^ 2 by positivity,
          show 0 ≤ 45 * u * v * (16 - 27 * v) by positivity,
          show 0 ≤ 2187 / 16 * v ^ 2 by positivity])
    simpa [neg_mul, mul_assoc] using mul_neg_of_neg_of_pos (show -5 * k < 0 by linarith) hq

/-- Canonical outer event horizon radius `r_+`: `horizonCubic.realRoot3` when
`0 ≤ horizonCubic.discr`, and the Cardano root when `horizonCubic.discr < 0`. -/
def eventHorizon (p : MonopoleBHParams) : ℝ :=
  if 0 ≤ p.horizonCubic.discr then p.horizonCubic.realRoot3
  else
    Real.cardanoRoot (-p.horizonCubic.deltaZero / (3 * p.horizonCubic.a ^ 2))
        (p.horizonCubic.deltaOne / (27 * p.horizonCubic.a ^ 3)) -
      p.horizonCubic.b / (3 * p.horizonCubic.a)

theorem eventHorizon_def :
    MonopoleBHParams.eventHorizon = fun p ↦
      if 0 ≤ p.horizonCubic.discr then p.horizonCubic.realRoot3
      else
        Real.cardanoRoot (-p.horizonCubic.deltaZero / (3 * p.horizonCubic.a ^ 2))
            (p.horizonCubic.deltaOne / (27 * p.horizonCubic.a ^ 3)) -
          p.horizonCubic.b / (3 * p.horizonCubic.a) := by rfl

theorem eventHorizon_apply (p : MonopoleBHParams) :
    p.eventHorizon =
      if 0 ≤ p.horizonCubic.discr then p.horizonCubic.realRoot3
      else
        Real.cardanoRoot (-p.horizonCubic.deltaZero / (3 * p.delta ^ 2))
            (p.horizonCubic.deltaOne / (27 * p.delta ^ 3)) +
          p.schwarzschildRadius / (3 * p.delta) := by
  rw [eventHorizon_def]; simp only [horizonCubic_a, horizonCubic_b]; ring_nf

private lemma eventHorizon_eq_cubicLargestRoot (p : MonopoleBHParams) :
    p.eventHorizon = cubicLargestRoot p.horizonCubic := by
  rw [eventHorizon_def, cubicLargestRoot, cubicCardanoRoot, depressedP, depressedQ]

theorem eventHorizon_of_discr_nonneg (p : MonopoleBHParams) (hdisc : 0 ≤ p.horizonCubic.discr) :
    p.eventHorizon = p.horizonCubic.realRoot3 := by
  rw [p.eventHorizon_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdisc h]

theorem eventHorizon_of_discr_neg (p : MonopoleBHParams) (hdisc : p.horizonCubic.discr < 0) :
    p.eventHorizon =
      Real.cardanoRoot (-p.horizonCubic.deltaZero / (3 * p.delta ^ 2))
          (p.horizonCubic.deltaOne / (27 * p.delta ^ 3)) +
        p.schwarzschildRadius / (3 * p.delta) := by
  rw [p.eventHorizon_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

theorem eventHorizon_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.eventHorizon = p.schwarzschildRadius / p.delta := by
  have h := p.horizonCubic_realRoots_of_coupling_mul_deficit_zero h0
  rw [p.eventHorizon_of_discr_nonneg h.1.ge, h.2.2.2]

theorem eventHorizon_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0) :
    p.eventHorizon = p.schwarzschildRadius / p.delta :=
  p.eventHorizon_of_coupling_mul_deficit_zero (by rw [hα, zero_mul])

theorem eventHorizon_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.eventHorizon = p.schwarzschildRadius := by
  have h := p.eventHorizon_of_coupling_mul_deficit_zero (by rw [hΔ, mul_zero])
  rwa [(p.delta_eq_one_iff).mpr hΔ, div_one] at h

/-- Strict positivity of `eventHorizon` for all `MonopoleBHParams`. -/
theorem eventHorizon_pos (p : MonopoleBHParams) : 0 < p.eventHorizon := by
  rw [eventHorizon_eq_cubicLargestRoot]
  have ha : 0 < p.horizonCubic.a := by rw [horizonCubic_a]; exact p.delta_pos
  rcases lt_trichotomy (p.coupling * p.deficit) 0 with hneg | hzero | hpos
  · have hΔ : 0 < p.deficit := lt_of_le_of_ne p.deficit_nonneg fun h ↦ by
      rw [← h, mul_zero] at hneg; exact hneg.ne rfl
    have hα : p.coupling < 0 := not_le.mp fun h ↦ hneg.not_ge (mul_nonneg h hΔ.le)
    rw [← eventHorizon_eq_cubicLargestRoot,
      p.eventHorizon_of_discr_nonneg (p.horizonCubic_discr_pos_of_coupling_neg hΔ hα).le]
    have hord := p.horizonCubic_roots_ordered_of_coupling_neg hΔ hα
    exact hord.2.1.trans hord.2.2
  · rw [← eventHorizon_eq_cubicLargestRoot, p.eventHorizon_of_coupling_mul_deficit_zero hzero]
    exact div_pos p.schwarzschildRadius_pos p.delta_pos
  · refine lt_cubicLargestRoot_of_eval_toPoly_neg ha ?_
    rw [Cubic.eval_toPoly, horizonCubic_d]; have := p.schwarzschildRadius_pos; nlinarith

theorem eventHorizon_ne_zero (p : MonopoleBHParams) : p.eventHorizon ≠ 0 := p.eventHorizon_pos.ne'

/-- `eventHorizon` is a root of `horizonCubic`. -/
theorem horizonCubic_eval_eventHorizon (p : MonopoleBHParams) :
    p.horizonCubic.toPoly.eval p.eventHorizon = 0 := by
  rw [eventHorizon_eq_cubicLargestRoot]
  exact cubicLargestRoot_eval (by rw [horizonCubic_a]; exact p.delta_pos)

/-- `invMetricA` vanishes at `eventHorizon`. -/
theorem invMetricA_eventHorizon_eq_zero (p : MonopoleBHParams) :
    p.invMetricA p.eventHorizon = 0 := by
  have h := p.horizonCubic_toPoly_eval p.eventHorizon_ne_zero
  rw [p.horizonCubic_eval_eventHorizon] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 3 p.eventHorizon_ne_zero)

/-- Domain of outer communications: `0 < invMetricA r` for all `r > eventHorizon`. -/
theorem invMetricA_pos_of_gt_eventHorizon (p : MonopoleBHParams) {r : ℝ}
    (hr : p.eventHorizon < r) : 0 < p.invMetricA r := by
  have hrpos := p.eventHorizon_pos.trans hr
  rw [eventHorizon_eq_cubicLargestRoot] at hr
  have heval := eval_toPoly_pos_of_gt_cubicLargestRoot
    (by rw [horizonCubic_a]; exact p.delta_pos) hr
  rw [p.horizonCubic_toPoly_eval hrpos.ne'] at heval
  exact pos_of_mul_pos_right heval (pow_pos hrpos 3).le

/-- Unique nonzero root of `invMetricA` when `horizonCubic.discr < 0`. -/
theorem invMetricA_eq_zero_iff_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.horizonCubic.discr < 0) {r : ℝ} (hr : r ≠ 0) :
    p.invMetricA r = 0 ↔ r = p.eventHorizon := by
  have hs := eval_toPoly_sign_of_discr_neg (by rw [horizonCubic_a]; exact p.delta_pos) hdisc r
  have hev : p.invMetricA r = 0 ↔ p.horizonCubic.toPoly.eval r = 0 := by
    rw [p.horizonCubic_toPoly_eval hr, mul_eq_zero_iff_left (pow_ne_zero 3 hr)]
  rw [hev, hs.1, eventHorizon_eq_cubicLargestRoot, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Positivity characterization of `invMetricA` when `horizonCubic.discr < 0` and `r > 0`. -/
theorem invMetricA_pos_iff_of_discr_neg (p : MonopoleBHParams) (hdisc : p.horizonCubic.discr < 0)
    {r : ℝ} (hr : 0 < r) : 0 < p.invMetricA r ↔ p.eventHorizon < r := by
  have hs := eval_toPoly_sign_of_discr_neg (by rw [horizonCubic_a]; exact p.delta_pos) hdisc r
  have hev : 0 < p.invMetricA r ↔ 0 < p.horizonCubic.toPoly.eval r := by
    rw [p.horizonCubic_toPoly_eval hr.ne', mul_pos_iff_of_pos_left (pow_pos hr 3)]
  rw [hev, hs.2.1, eventHorizon_eq_cubicLargestRoot, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Negativity characterization of `invMetricA` when `horizonCubic.discr < 0` and `r > 0`. -/
theorem invMetricA_neg_iff_of_discr_neg (p : MonopoleBHParams) (hdisc : p.horizonCubic.discr < 0)
    {r : ℝ} (hr : 0 < r) : p.invMetricA r < 0 ↔ r < p.eventHorizon := by
  have hs := eval_toPoly_sign_of_discr_neg (by rw [horizonCubic_a]; exact p.delta_pos) hdisc r
  have hev : p.invMetricA r < 0 ↔ p.horizonCubic.toPoly.eval r < 0 := by
    rw [p.horizonCubic_toPoly_eval hr.ne', mul_neg_iff_of_pos_left' (pow_pos hr 3)]
  rw [hev, hs.2.2, eventHorizon_eq_cubicLargestRoot, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Complex conjugate pair factorization of `horizonCubic.toPoly` when
`horizonCubic.discr < 0`. -/
theorem horizonCubic_toPoly_complex_factorization_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.horizonCubic.discr < 0) :
    ∃ z : ℂ, 0 < z.im ∧
      (p.horizonCubic.toPoly).map (algebraMap ℝ ℂ) =
        C (p.delta : ℂ) * (X - C (p.eventHorizon : ℂ)) * (X - C z) * (X - C (star z)) := by
  rw [eventHorizon_eq_cubicLargestRoot]
  simpa only [horizonCubic_a] using
    toPoly_complex_factorization_of_discr_neg (by rw [horizonCubic_a]; exact p.delta_pos) hdisc

/-- Canonical outer infinite-redshift radius `r_out^inf`: `redshiftCubic.realRoot3` when
`0 ≤ redshiftCubic.discr`, and the Cardano root when `redshiftCubic.discr < 0`. -/
def outerRedshiftRadius (p : MonopoleBHParams) : ℝ :=
  if 0 ≤ p.redshiftCubic.discr then p.redshiftCubic.realRoot3
  else
    Real.cardanoRoot (-p.redshiftCubic.deltaZero / (3 * p.redshiftCubic.a ^ 2))
        (p.redshiftCubic.deltaOne / (27 * p.redshiftCubic.a ^ 3)) -
      p.redshiftCubic.b / (3 * p.redshiftCubic.a)

theorem outerRedshiftRadius_def :
    MonopoleBHParams.outerRedshiftRadius = fun p ↦
      if 0 ≤ p.redshiftCubic.discr then p.redshiftCubic.realRoot3
      else
        Real.cardanoRoot (-p.redshiftCubic.deltaZero / (3 * p.redshiftCubic.a ^ 2))
            (p.redshiftCubic.deltaOne / (27 * p.redshiftCubic.a ^ 3)) -
          p.redshiftCubic.b / (3 * p.redshiftCubic.a) := by rfl

theorem outerRedshiftRadius_apply (p : MonopoleBHParams) :
    p.outerRedshiftRadius =
      if 0 ≤ p.redshiftCubic.discr then p.redshiftCubic.realRoot3
      else
        Real.cardanoRoot (-p.redshiftCubic.deltaZero / (3 * p.delta ^ 2))
            (p.redshiftCubic.deltaOne / (27 * p.delta ^ 3)) +
          p.schwarzschildRadius / (3 * p.delta) := by
  rw [outerRedshiftRadius_def]; simp only [redshiftCubic_a, redshiftCubic_b]; ring_nf

private lemma outerRedshiftRadius_eq_cubicLargestRoot (p : MonopoleBHParams) :
    p.outerRedshiftRadius = cubicLargestRoot p.redshiftCubic := by
  rw [outerRedshiftRadius_def, cubicLargestRoot, cubicCardanoRoot, depressedP, depressedQ]

theorem outerRedshiftRadius_of_discr_nonneg (p : MonopoleBHParams)
    (hdisc : 0 ≤ p.redshiftCubic.discr) :
    p.outerRedshiftRadius = p.redshiftCubic.realRoot3 := by
  rw [p.outerRedshiftRadius_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdisc h]

theorem outerRedshiftRadius_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.redshiftCubic.discr < 0) :
    p.outerRedshiftRadius =
      Real.cardanoRoot (-p.redshiftCubic.deltaZero / (3 * p.delta ^ 2))
          (p.redshiftCubic.deltaOne / (27 * p.delta ^ 3)) +
        p.schwarzschildRadius / (3 * p.delta) := by
  rw [p.outerRedshiftRadius_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

theorem outerRedshiftRadius_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) :
    p.outerRedshiftRadius = p.schwarzschildRadius / p.delta := by
  have h := p.redshiftCubic_realRoots_of_coupling_mul_deficit_zero h0
  rw [p.outerRedshiftRadius_of_discr_nonneg h.1.ge, h.2.2.2]

theorem outerRedshiftRadius_of_coupling_zero (p : MonopoleBHParams) (hα : p.coupling = 0) :
    p.outerRedshiftRadius = p.schwarzschildRadius / p.delta :=
  p.outerRedshiftRadius_of_coupling_mul_deficit_zero (by rw [hα, zero_mul])

theorem outerRedshiftRadius_of_deficit_zero (p : MonopoleBHParams) (hΔ : p.deficit = 0) :
    p.outerRedshiftRadius = p.schwarzschildRadius := by
  have h := p.outerRedshiftRadius_of_coupling_mul_deficit_zero (by rw [hΔ, mul_zero])
  rwa [(p.delta_eq_one_iff).mpr hΔ, div_one] at h

/-- Strict positivity of `outerRedshiftRadius` for all `MonopoleBHParams`. -/
theorem outerRedshiftRadius_pos (p : MonopoleBHParams) : 0 < p.outerRedshiftRadius := by
  rw [outerRedshiftRadius_eq_cubicLargestRoot]
  have ha : 0 < p.redshiftCubic.a := by rw [redshiftCubic_a]; exact p.delta_pos
  rcases lt_trichotomy (p.coupling * p.deficit) 0 with hneg | hzero | hpos
  · have hΔ : 0 < p.deficit := lt_of_le_of_ne p.deficit_nonneg fun h ↦ by
      rw [← h, mul_zero] at hneg; exact hneg.ne rfl
    have hα : p.coupling < 0 := not_le.mp fun h ↦ hneg.not_ge (mul_nonneg h hΔ.le)
    rw [← outerRedshiftRadius_eq_cubicLargestRoot,
      p.outerRedshiftRadius_of_discr_nonneg (p.redshiftCubic_discr_pos_of_coupling_neg hΔ hα).le]
    have hord := p.redshiftCubic_roots_ordered_of_coupling_neg hΔ hα
    exact hord.2.1.trans hord.2.2
  · rw [← outerRedshiftRadius_eq_cubicLargestRoot,
      p.outerRedshiftRadius_of_coupling_mul_deficit_zero hzero]
    exact div_pos p.schwarzschildRadius_pos p.delta_pos
  · refine lt_cubicLargestRoot_of_eval_toPoly_neg ha ?_
    rw [Cubic.eval_toPoly, redshiftCubic_d]; have := p.schwarzschildRadius_pos; nlinarith

theorem outerRedshiftRadius_ne_zero (p : MonopoleBHParams) : p.outerRedshiftRadius ≠ 0 :=
  p.outerRedshiftRadius_pos.ne'

/-- `outerRedshiftRadius` is a root of `redshiftCubic`. -/
theorem redshiftCubic_eval_outerRedshiftRadius (p : MonopoleBHParams) :
    p.redshiftCubic.toPoly.eval p.outerRedshiftRadius = 0 := by
  rw [outerRedshiftRadius_eq_cubicLargestRoot]
  exact cubicLargestRoot_eval (by rw [redshiftCubic_a]; exact p.delta_pos)

/-- `lapseB` vanishes at `outerRedshiftRadius`. -/
theorem lapseB_outerRedshiftRadius_eq_zero (p : MonopoleBHParams) :
    p.lapseB p.outerRedshiftRadius = 0 := by
  have h := p.redshiftCubic_toPoly_eval p.outerRedshiftRadius_ne_zero
  rw [p.redshiftCubic_eval_outerRedshiftRadius] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 3 p.outerRedshiftRadius_ne_zero)

/-- `0 < lapseB r` for all `r > outerRedshiftRadius`. -/
theorem lapseB_pos_of_gt_outerRedshiftRadius (p : MonopoleBHParams) {r : ℝ}
    (hr : p.outerRedshiftRadius < r) : 0 < p.lapseB r := by
  have hrpos := p.outerRedshiftRadius_pos.trans hr
  rw [outerRedshiftRadius_eq_cubicLargestRoot] at hr
  have heval := eval_toPoly_pos_of_gt_cubicLargestRoot
    (by rw [redshiftCubic_a]; exact p.delta_pos) hr
  rw [p.redshiftCubic_toPoly_eval hrpos.ne'] at heval
  exact pos_of_mul_pos_right heval (pow_pos hrpos 3).le

/-- Unique nonzero root of `lapseB` when `redshiftCubic.discr < 0`. -/
theorem lapseB_eq_zero_iff_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.redshiftCubic.discr < 0) {r : ℝ} (hr : r ≠ 0) :
    p.lapseB r = 0 ↔ r = p.outerRedshiftRadius := by
  have hs := eval_toPoly_sign_of_discr_neg (by rw [redshiftCubic_a]; exact p.delta_pos) hdisc r
  have hev : p.lapseB r = 0 ↔ p.redshiftCubic.toPoly.eval r = 0 := by
    rw [p.redshiftCubic_toPoly_eval hr, mul_eq_zero_iff_left (pow_ne_zero 3 hr)]
  rw [hev, hs.1, outerRedshiftRadius_eq_cubicLargestRoot, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Positivity characterization of `lapseB` when `redshiftCubic.discr < 0` and `r > 0`. -/
theorem lapseB_pos_iff_of_discr_neg (p : MonopoleBHParams) (hdisc : p.redshiftCubic.discr < 0)
    {r : ℝ} (hr : 0 < r) : 0 < p.lapseB r ↔ p.outerRedshiftRadius < r := by
  have hs := eval_toPoly_sign_of_discr_neg (by rw [redshiftCubic_a]; exact p.delta_pos) hdisc r
  have hev : 0 < p.lapseB r ↔ 0 < p.redshiftCubic.toPoly.eval r := by
    rw [p.redshiftCubic_toPoly_eval hr.ne', mul_pos_iff_of_pos_left (pow_pos hr 3)]
  rw [hev, hs.2.1, outerRedshiftRadius_eq_cubicLargestRoot, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Negativity characterization of `lapseB` when `redshiftCubic.discr < 0` and `r > 0`. -/
theorem lapseB_neg_iff_of_discr_neg (p : MonopoleBHParams) (hdisc : p.redshiftCubic.discr < 0)
    {r : ℝ} (hr : 0 < r) : p.lapseB r < 0 ↔ r < p.outerRedshiftRadius := by
  have hs := eval_toPoly_sign_of_discr_neg (by rw [redshiftCubic_a]; exact p.delta_pos) hdisc r
  have hev : p.lapseB r < 0 ↔ p.redshiftCubic.toPoly.eval r < 0 := by
    rw [p.redshiftCubic_toPoly_eval hr.ne', mul_neg_iff_of_pos_left' (pow_pos hr 3)]
  rw [hev, hs.2.2, outerRedshiftRadius_eq_cubicLargestRoot, cubicLargestRoot,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdisc)]

/-- Complex conjugate pair factorization of `redshiftCubic.toPoly` when
`redshiftCubic.discr < 0`. -/
theorem redshiftCubic_toPoly_complex_factorization_of_discr_neg (p : MonopoleBHParams)
    (hdisc : p.redshiftCubic.discr < 0) :
    ∃ z : ℂ, 0 < z.im ∧
      (p.redshiftCubic.toPoly).map (algebraMap ℝ ℂ) =
        C (p.delta : ℂ) * (X - C (p.outerRedshiftRadius : ℂ)) * (X - C z) *
          (X - C (star z)) := by
  rw [outerRedshiftRadius_eq_cubicLargestRoot]
  simpa only [redshiftCubic_a] using
    toPoly_complex_factorization_of_discr_neg (by rw [redshiftCubic_a]; exact p.delta_pos) hdisc

/-! ### Critical Coupling `α_* = 4 M^2 / 5` and Horizon-Redshift Ordering -/

/-- Value of `horizonCubic` at the Schwarzschild radius `2 * M`. -/
theorem horizonCubic_eval_schwarzschildRadius (p : MonopoleBHParams) :
    p.horizonCubic.toPoly.eval p.schwarzschildRadius =
      5 * p.deficit * p.schwarzschildRadius * (p.coupling - p.alphaStar) := by
  have hm := p.mass_pos.ne'
  rw [p.horizonCubic_toPoly_eval p.schwarzschildRadius_ne_zero,
    p.invMetricA_schwarzschildRadius_eq, p.schwarzschildRadius_apply, p.alphaStar_apply]
  field_simp; ring

/-- Coupling identity comparing `redshiftCubic` and `horizonCubic`:
`P_B(r) - P_A(r) = 6 α Δ (r - r_s)`. -/
theorem redshiftCubic_eval_sub_horizonCubic_eval (p : MonopoleBHParams) (r : ℝ) :
    p.redshiftCubic.toPoly.eval r - p.horizonCubic.toPoly.eval r =
      6 * p.coupling * p.deficit * (r - p.schwarzschildRadius) := by
  rw [Cubic.eval_toPoly, Cubic.eval_toPoly, redshiftCubic_a, redshiftCubic_b, redshiftCubic_c,
    redshiftCubic_d, horizonCubic_a, horizonCubic_b, horizonCubic_c, horizonCubic_d]
  ring

/-- For `Δ > 0` and `α < α_*`, the outer event horizon strictly exceeds `r_s = 2 M`. -/
theorem eventHorizon_gt_schwarzschildRadius_of_lt_alphaStar (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.coupling < p.alphaStar) :
    p.schwarzschildRadius < p.eventHorizon := by
  rw [eventHorizon_eq_cubicLargestRoot]
  refine lt_cubicLargestRoot_of_eval_toPoly_neg (by rw [horizonCubic_a]; exact p.delta_pos) ?_
  rw [p.horizonCubic_eval_schwarzschildRadius]
  exact mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (by norm_num) hΔ) p.schwarzschildRadius_pos) (sub_neg.mpr hα)

/-- At `α = α_*` in the single-horizon regime (`discr < 0`), `eventHorizon = r_s`. -/
theorem eventHorizon_eq_schwarzschildRadius_of_eq_alphaStar (p : MonopoleBHParams)
    (hα : p.coupling = p.alphaStar) (hdisc : p.horizonCubic.discr < 0) :
    p.eventHorizon = p.schwarzschildRadius :=
  ((p.invMetricA_eq_zero_iff_of_discr_neg hdisc p.schwarzschildRadius_ne_zero).mp
    (p.invMetricA_schwarzschildRadius_of_alphaStar hα)).symm

/-- For `Δ > 0` and `α > α_*` in the single-horizon regime (`discr < 0`), `eventHorizon < r_s`. -/
theorem eventHorizon_lt_schwarzschildRadius_of_gt_alphaStar (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.alphaStar < p.coupling) (hdisc : p.horizonCubic.discr < 0) :
    p.eventHorizon < p.schwarzschildRadius := by
  rw [p.alphaStar_apply] at hα
  have hev : 0 < p.invMetricA p.schwarzschildRadius := by
    rw [p.invMetricA_schwarzschildRadius_eq]
    have hm := p.mass_pos
    exact mul_pos hΔ (sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by linarith)))
  exact (p.invMetricA_pos_iff_of_discr_neg hdisc p.schwarzschildRadius_pos).mp hev

/-- For `α < 0` and `Δ > 0`, `r_+ < r_out^inf`. -/
theorem eventHorizon_lt_outerRedshiftRadius_of_coupling_neg (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.coupling < 0) :
    p.eventHorizon < p.outerRedshiftRadius := by
  rw [outerRedshiftRadius_eq_cubicLargestRoot]
  have hrs := p.eventHorizon_gt_schwarzschildRadius_of_lt_alphaStar hΔ (hα.trans p.alphaStar_pos)
  refine lt_cubicLargestRoot_of_eval_toPoly_neg (by rw [redshiftCubic_a]; exact p.delta_pos) ?_
  have hdiff := p.redshiftCubic_eval_sub_horizonCubic_eval p.eventHorizon
  rw [p.horizonCubic_eval_eventHorizon, sub_zero] at hdiff
  rw [hdiff]; nlinarith [mul_neg_of_neg_of_pos hα hΔ]

/-- When `coupling * deficit = 0`, `eventHorizon = outerRedshiftRadius`. -/
theorem eventHorizon_eq_outerRedshiftRadius_of_coupling_mul_deficit_zero (p : MonopoleBHParams)
    (h0 : p.coupling * p.deficit = 0) : p.eventHorizon = p.outerRedshiftRadius := by
  rw [p.eventHorizon_of_coupling_mul_deficit_zero h0,
    p.outerRedshiftRadius_of_coupling_mul_deficit_zero h0]

/-- At `α = α_*` with negative discriminants, `eventHorizon = outerRedshiftRadius`. -/
theorem eventHorizon_eq_outerRedshiftRadius_of_eq_alphaStar (p : MonopoleBHParams)
    (hα : p.coupling = p.alphaStar) (hdiscA : p.horizonCubic.discr < 0)
    (hdiscB : p.redshiftCubic.discr < 0) :
    p.eventHorizon = p.outerRedshiftRadius := by
  have hrA := p.eventHorizon_eq_schwarzschildRadius_of_eq_alphaStar hα hdiscA
  have hB0 : p.lapseB p.schwarzschildRadius = 0 := by
    have h := p.redshiftCubic_eval_sub_horizonCubic_eval p.schwarzschildRadius
    rw [p.horizonCubic_eval_schwarzschildRadius, hα, sub_self, mul_zero, sub_self,
      sub_zero, mul_zero] at h
    rw [p.redshiftCubic_toPoly_eval p.schwarzschildRadius_ne_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 p.schwarzschildRadius_ne_zero)
  rw [hrA, (p.lapseB_eq_zero_iff_of_discr_neg hdiscB p.schwarzschildRadius_ne_zero).mp hB0]

/-- For `0 < α < α_*` with `Δ > 0` and negative `redshiftCubic` discriminant,
`r_out^inf < r_+`. -/
theorem outerRedshiftRadius_lt_eventHorizon_of_pos_lt_alphaStar (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα0 : 0 < p.coupling) (hα : p.coupling < p.alphaStar)
    (hdiscB : p.redshiftCubic.discr < 0) :
    p.outerRedshiftRadius < p.eventHorizon := by
  have hrs := p.eventHorizon_gt_schwarzschildRadius_of_lt_alphaStar hΔ hα
  have hBpos : 0 < p.lapseB p.eventHorizon := by
    have h := p.redshiftCubic_eval_sub_horizonCubic_eval p.eventHorizon
    rw [p.horizonCubic_eval_eventHorizon, sub_zero,
      p.redshiftCubic_toPoly_eval p.eventHorizon_ne_zero] at h
    exact pos_of_mul_pos_right (by rw [h]; nlinarith [mul_pos hα0 hΔ])
      (pow_pos p.eventHorizon_pos 3).le
  exact (p.lapseB_pos_iff_of_discr_neg hdiscB p.eventHorizon_pos).mp hBpos

/-- For `α > α_*` with `Δ > 0` and negative discriminants, `r_+ < r_out^inf < r_s`. -/
theorem eventHorizon_lt_outerRedshiftRadius_of_gt_alphaStar (p : MonopoleBHParams)
    (hΔ : 0 < p.deficit) (hα : p.alphaStar < p.coupling) (hdiscA : p.horizonCubic.discr < 0)
    (hdiscB : p.redshiftCubic.discr < 0) :
    p.eventHorizon < p.outerRedshiftRadius := by
  have hlt := p.eventHorizon_lt_schwarzschildRadius_of_gt_alphaStar hΔ hα hdiscA
  have hBneg : p.lapseB p.eventHorizon < 0 := by
    have h := p.redshiftCubic_eval_sub_horizonCubic_eval p.eventHorizon
    rw [p.horizonCubic_eval_eventHorizon, sub_zero,
      p.redshiftCubic_toPoly_eval p.eventHorizon_ne_zero] at h
    have hα0 := p.alphaStar_pos.trans hα
    have hneg : p.eventHorizon ^ 3 * p.lapseB p.eventHorizon < 0 := by
      rw [h]; nlinarith [mul_pos hα0 hΔ]
    by_contra! hnn
    exact hneg.not_ge (mul_nonneg (pow_nonneg p.eventHorizon_pos.le 3) hnn)
  exact (p.lapseB_neg_iff_of_discr_neg hdiscB p.eventHorizon_pos).mp hBneg

/-- Non-vacuity witness on `typicalMonopoleParams` (`M = 1`, `Δ = 3/10`, `α = 1/5`): both
discriminants are negative and `r_s < r_out^inf < r_+`. -/
theorem typicalMonopoleParams_horizon_ordering :
    typicalMonopoleParams.horizonCubic.discr < 0 ∧
      typicalMonopoleParams.redshiftCubic.discr < 0 ∧
      typicalMonopoleParams.schwarzschildRadius < typicalMonopoleParams.outerRedshiftRadius ∧
      typicalMonopoleParams.outerRedshiftRadius < typicalMonopoleParams.eventHorizon := by
  have hΔ : 0 < typicalMonopoleParams.deficit := by norm_num
  have hα0 : 0 < typicalMonopoleParams.coupling := by norm_num
  have hα : typicalMonopoleParams.coupling < typicalMonopoleParams.alphaStar := by
    rw [alphaStar_apply]; norm_num
  have hdA := typicalMonopoleParams.horizonCubic_discr_neg_of_delta_gt
    (by rw [delta_apply]; norm_num) hΔ hα0
  have hdB := typicalMonopoleParams.redshiftCubic_discr_neg_of_delta_gt
    (by rw [delta_apply]; norm_num) hΔ hα0
  have hrsB : typicalMonopoleParams.schwarzschildRadius <
      typicalMonopoleParams.outerRedshiftRadius := by
    rw [outerRedshiftRadius_eq_cubicLargestRoot]
    refine lt_cubicLargestRoot_of_eval_toPoly_neg (by rw [redshiftCubic_a]; exact delta_pos _) ?_
    rw [Cubic.eval_toPoly, redshiftCubic_a, redshiftCubic_b, redshiftCubic_c, redshiftCubic_d,
      delta_apply, schwarzschildRadius_apply]; norm_num
  exact ⟨hdA, hdB, hrsB,
    typicalMonopoleParams.outerRedshiftRadius_lt_eventHorizon_of_pos_lt_alphaStar hΔ hα0 hα hdB⟩

end MonopoleBHParams

end

end Papers.arxiv_2409_17031
