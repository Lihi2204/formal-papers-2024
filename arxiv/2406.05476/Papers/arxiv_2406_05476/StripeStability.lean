module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabin Poudel, Yasemin Sengul, L. Angela
   Mihai, "Deformation localisation in stretched liquid crystal elastomers", arXiv:2406.05476
   (v2), https://arxiv.org/abs/2406.05476v2, DOI: https://doi.org/10.1007/s42558-024-00063-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05476.StripeKinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Stability Analysis and Instability Stretch Bounds for Shear Striping

Second-order Taylor expansion, director-angle minimization, linear instability criteria around the
trivial equilibrium states `(0, 0)` and `(0, π / 2)`, combined instability stretch band, and
neoclassical limit bounds following Section 3 of Poudel, Şengül, and
Mihai (`arXiv:2406.05476v2`).

## Main declarations

- `Papers.arxiv_2406_05476.stripeQuadApprox`,
  `Papers.arxiv_2406_05476.stripeQuadOptAngle`,
  `Papers.arxiv_2406_05476.hasDerivAt_stripeQuadApprox_theta`,
  `Papers.arxiv_2406_05476.stripeQuadOptAngle_stationary`,
  `Papers.arxiv_2406_05476.stripeQuadApprox_min`,
  `Papers.arxiv_2406_05476.stripeQuadApprox_eval_lt_zero_iff`.
- `Papers.arxiv_2406_05476.stripeBand_cubic_bounds`,
  `Papers.arxiv_2406_05476.stripeInstability_zero_zero_iff`,
  `Papers.arxiv_2406_05476.stripeInstability_zero_half_pi_iff`,
  `Papers.arxiv_2406_05476.stripeInstability_band`,
  `Papers.arxiv_2406_05476.stripeInstability_hessianDet_band`,
  `Papers.arxiv_2406_05476.stripeInstability_band_nonempty`,
  `Papers.arxiv_2406_05476.stripeLowerBound_neoclassical`,
  `Papers.arxiv_2406_05476.stripeUpperBound_neoclassical`.

## Source correspondence

- `LCE-localisation-2024.tex` (`arXiv:2406.05476v2`), Section 3:
  equations (19), (23)–(25), (29)–(31), and line 348 (`η = 0` neoclassical band `(1, a^(2/3))`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05476

/-! ### 1. Quadratic Energy Expansion and Optimal Director Angle -/

/-- Second-order quadratic expansion `(1 / 2) (w_ee ε² + 2 w_et ε θ + w_tt θ²)` of
`w(λ, ε, θ) - w(λ, 0, 0)` about a trivial equilibrium (eq. (19) / `\label{eq:W:2order}`). -/
noncomputable def stripeQuadApprox (w_ee w_et w_tt ε θ : ℝ) : ℝ :=
  (1 / 2) * (w_ee * ε ^ 2 + 2 * w_et * ε * θ + w_tt * θ ^ 2)

theorem stripeQuadApprox_def (w_ee w_et w_tt ε θ : ℝ) :
    stripeQuadApprox w_ee w_et w_tt ε θ =
      (1 / 2) * (w_ee * ε ^ 2 + 2 * w_et * ε * θ + w_tt * θ ^ 2) := by
  simp [stripeQuadApprox]

/-- Optimal linearized director angle `θ₀(ε) = -ε w_et / w_tt` minimizing the quadratic energy
expansion in `θ` (eq. (24)). -/
noncomputable def stripeQuadOptAngle (w_et w_tt ε : ℝ) : ℝ :=
  -ε * w_et / w_tt

theorem stripeQuadOptAngle_def (w_et w_tt ε : ℝ) :
    stripeQuadOptAngle w_et w_tt ε = -ε * w_et / w_tt := by
  simp [stripeQuadOptAngle]

/-- Exact `θ`-derivative `∂/∂θ (stripeQuadApprox) = ε w_et + θ w_tt`. -/
theorem hasDerivAt_stripeQuadApprox_theta (w_ee w_et w_tt ε θ : ℝ) :
    HasDerivAt (fun φ ↦ stripeQuadApprox w_ee w_et w_tt ε φ) (ε * w_et + θ * w_tt) θ := by
  simp_rw [stripeQuadApprox_def]
  have h1 : HasDerivAt (fun φ ↦ 2 * w_et * ε * φ) (2 * w_et * ε) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * w_et * ε)
  have h2 : HasDerivAt (fun φ ↦ w_tt * φ ^ 2) (w_tt * (2 * θ)) θ := by
    refine ((hasDerivAt_pow 2 θ).const_mul w_tt).congr_deriv ?_
    ring
  have htot := ((h1.const_add (w_ee * ε ^ 2)).fun_add h2).const_mul (1 / 2 : ℝ)
  refine htot.congr_deriv ?_
  ring

/-- Stationarity equation `ε w_et + θ₀(ε) w_tt = 0` for `w_tt ≠ 0` (eqs. (23)–(24)). -/
theorem stripeQuadOptAngle_stationary (w_et : ℝ) {w_tt : ℝ} (hw_tt : w_tt ≠ 0) (ε : ℝ) :
    ε * w_et + stripeQuadOptAngle w_et w_tt ε * w_tt = 0 := by
  rw [stripeQuadOptAngle_def]
  field_simp
  ring

/-- Completing-the-square identity decomposing `stripeQuadApprox` into the Schur-complement value
plus `(w_tt / 2) (θ - θ₀(ε))²`. -/
theorem stripeQuadApprox_eq_schur_add_sq (w_ee w_et : ℝ) {w_tt : ℝ} (hw_tt : w_tt ≠ 0)
    (ε θ : ℝ) :
    stripeQuadApprox w_ee w_et w_tt ε θ =
      (ε ^ 2 / 2) * (w_ee - w_et ^ 2 / w_tt) +
        (w_tt / 2) * (θ - stripeQuadOptAngle w_et w_tt ε) ^ 2 := by
  rw [stripeQuadApprox_def, stripeQuadOptAngle_def]
  field_simp
  ring

/-- For `w_tt > 0`, `θ₀(ε) = -ε w_et / w_tt` globally minimizes `θ ↦ stripeQuadApprox` and
evaluates to `(ε² / 2) (w_ee - w_et² / w_tt)` (eqs. (23)–(24), (29)). -/
theorem stripeQuadApprox_min (w_ee w_et : ℝ) {w_tt : ℝ} (hw_tt : 0 < w_tt) (ε : ℝ) :
    stripeQuadApprox w_ee w_et w_tt ε (stripeQuadOptAngle w_et w_tt ε) =
      (ε ^ 2 / 2) * (w_ee - w_et ^ 2 / w_tt) ∧
    ∀ θ : ℝ, stripeQuadApprox w_ee w_et w_tt ε (stripeQuadOptAngle w_et w_tt ε) ≤
      stripeQuadApprox w_ee w_et w_tt ε θ := by
  have heval :
      stripeQuadApprox w_ee w_et w_tt ε (stripeQuadOptAngle w_et w_tt ε) =
        (ε ^ 2 / 2) * (w_ee - w_et ^ 2 / w_tt) := by
    rw [stripeQuadApprox_eq_schur_add_sq w_ee w_et hw_tt.ne', sub_self]
    ring
  refine ⟨heval, fun θ ↦ ?_⟩
  rw [heval, stripeQuadApprox_eq_schur_add_sq w_ee w_et hw_tt.ne']
  have hsq : 0 ≤ (w_tt / 2) * (θ - stripeQuadOptAngle w_et w_tt ε) ^ 2 := by positivity
  linarith

private lemma pos_mul_lt_zero_iff {a b : ℝ} (ha : 0 < a) :
    a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ (mul_neg_iff.mp h).elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 ha.not_gt),
    fun hb ↦ mul_neg_of_pos_of_neg ha hb⟩

/-- For `w_tt > 0` and `ε ≠ 0`, the minimized quadratic energy expansion is negative iff the
Schur complement `w_ee - w_et² / w_tt` is negative (eq. (29)). -/
theorem stripeQuadApprox_eval_lt_zero_iff (w_ee w_et : ℝ) {w_tt : ℝ} (hw_tt : 0 < w_tt)
    {ε : ℝ} (hε : ε ≠ 0) :
    stripeQuadApprox w_ee w_et w_tt ε (stripeQuadOptAngle w_et w_tt ε) < 0 ↔
      w_ee - w_et ^ 2 / w_tt < 0 := by
  rw [(stripeQuadApprox_min w_ee w_et hw_tt ε).1]
  have hpos : 0 < ε ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hε) two_pos
  exact pos_mul_lt_zero_iff hpos

/-! ### 2. Cubic-Root Bounds and Linear Instability Intervals -/

private lemma rpow_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma lt_rpow_third_iff {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    x < y ^ (1 / 3 : ℝ) ↔ x ^ 3 < y := by
  constructor
  · intro h
    calc
      x ^ 3 < (y ^ (1 / 3 : ℝ)) ^ 3 := pow_lt_pow_left₀ h hx.le (by norm_num)
      _ = y := rpow_third_pow_three hy
  · intro h
    have hpow : x ^ 3 < (y ^ (1 / 3 : ℝ)) ^ 3 := by rwa [rpow_third_pow_three hy]
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ (Real.rpow_nonneg hy _) hle 3) hpow

private lemma rpow_third_lt_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ (1 / 3 : ℝ) < y ↔ x < y ^ 3 := by
  constructor
  · intro h
    calc
      x = (x ^ (1 / 3 : ℝ)) ^ 3 := (rpow_third_pow_three hx).symm
      _ < y ^ 3 := pow_lt_pow_left₀ h (Real.rpow_nonneg hx _) (by norm_num)
  · intro h
    have hpow : (x ^ (1 / 3 : ℝ)) ^ 3 < y ^ 3 := by rwa [rpow_third_pow_three hx]
    by_contra! hle
    exact not_lt_of_ge (pow_le_pow_left₀ hy.le hle 3) hpow

private lemma lower_bound_lt_iff {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η) (hlam : 0 < lam) :
    a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam ↔
      a * (η + 1) < lam ^ 3 * (η + a) := by
  have ha0 : 0 < a := by linarith
  have hprod : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) =
      (a * ((η + 1) / (η + a))) ^ (1 / 3 : ℝ) :=
    (Real.mul_rpow ha0.le (by positivity)).symm
  rw [hprod, rpow_third_lt_iff (by positivity) hlam, mul_div_assoc', div_lt_iff₀ (by linarith)]

private lemma lt_upper_bound_iff {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η) (hlam : 0 < lam) :
    lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) ↔
      lam ^ 3 * (η + 1) < a * (η + a) := by
  have ha0 : 0 < a := by linarith
  have hprod : a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) =
      (a * ((η + a) / (η + 1))) ^ (1 / 3 : ℝ) :=
    (Real.mul_rpow ha0.le (by positivity)).symm
  rw [hprod, lt_rpow_third_iff hlam (by positivity), mul_div_assoc', lt_div_iff₀ (by linarith)]

/-- Inside the combined shear-striping stretch band (eq. (31)), `λ > 0` and the polynomial
factors `λ³ (η + a) - a (η + 1)` and `a (η + a) - λ³ (η + 1)` are strictly positive. -/
theorem stripeBand_cubic_bounds {η a lam : ℝ} (ha : 1 < a) (hη : 0 ≤ η)
    (hlo : a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam)
    (hhi : lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ)) :
    0 < lam ∧ a * (η + 1) < lam ^ 3 * (η + a) ∧ lam ^ 3 * (η + 1) < a * (η + a) := by
  have ha0 : 0 < a := by linarith
  have hlo_pos : 0 < a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) := by positivity
  have hlam : 0 < lam := lt_trans hlo_pos hlo
  exact ⟨hlam, (lower_bound_lt_iff ha hη hlam).mp hlo,
    (lt_upper_bound_iff ha hη hlam).mp hhi⟩

private lemma wtt_zero_zero_pos_iff {μ₂ a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hlam : 0 < lam) :
    0 < μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1) ↔ lam ^ 3 < a := by
  have hsub : 0 < 1 - a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have hfac : 0 < μ₂ * lam⁻¹ * (1 - a⁻¹) := by positivity
  have hlam0 : lam ≠ 0 := hlam.ne'
  have heq : μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1) =
      (μ₂ * lam⁻¹ * (1 - a⁻¹)) * (a - lam ^ 3) := by
    field_simp
    ring
  rw [heq, mul_pos_iff_of_pos_left hfac, sub_pos]

private lemma wtt_zero_half_pi_pos_iff {μ₂ a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hlam : 0 < lam) :
    0 < μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹) ↔ a < lam ^ 3 := by
  have hsub : 0 < 1 - a⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)
  have hfac : 0 < μ₂ * lam⁻¹ * (1 - a⁻¹) := by positivity
  have hlam0 : lam ≠ 0 := hlam.ne'
  have heq : μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹) =
      (μ₂ * lam⁻¹ * (1 - a⁻¹)) * (lam ^ 3 - a) := by
    field_simp
  rw [heq, mul_pos_iff_of_pos_left hfac, sub_pos]

private lemma hessianDet_zero_zero {μ₁ μ₂ a lam : ℝ} (ha0 : a ≠ 0) (hμ₂0 : μ₂ ≠ 0)
    (hlam : 0 < lam) :
    let η := μ₁ / μ₂
    let w_ee := μ₁ + μ₂ * a
    let w_et := μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a)
    let w_tt := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)
    w_ee * w_tt - w_et ^ 2 =
      μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) * (a * (η + 1) - lam ^ 3 * (η + a)) := by
  intro η w_ee w_et w_tt
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hμ₁ : μ₁ = η * μ₂ := (div_mul_cancel₀ μ₁ hμ₂0).symm
  have hlam_sq : (lam ^ (-1 / 2 : ℝ)) ^ 2 = lam⁻¹ := rpow_neg_half_sq hlam
  dsimp only [w_ee, w_et, w_tt]
  rw [hμ₁]
  calc
    (η * μ₂ + μ₂ * a) * (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)) -
        (μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a)) ^ 2 =
      μ₂ * (η + a) * (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)) -
        μ₂ ^ 2 * (lam ^ (-1 / 2 : ℝ)) ^ 2 * (1 - a) ^ 2 := by ring
    _ = μ₂ * (η + a) * (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)) -
        μ₂ ^ 2 * lam⁻¹ * (1 - a) ^ 2 := by rw [hlam_sq]
    _ = μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) * (a * (η + 1) - lam ^ 3 * (η + a)) := by
      field_simp
      ring

private lemma hessianDet_zero_half_pi {μ₁ μ₂ a lam : ℝ} (ha0 : a ≠ 0) (hμ₂0 : μ₂ ≠ 0)
    (hlam : 0 < lam) :
    let η := μ₁ / μ₂
    let w_ee := μ₁ + μ₂
    let w_et := μ₂ * lam ^ (-1 / 2 : ℝ) * (a - 1)
    let w_tt := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)
    w_ee * w_tt - w_et ^ 2 =
      μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) * (lam ^ 3 * (η + 1) - a * (η + a)) := by
  intro η w_ee w_et w_tt
  have hlam0 : lam ≠ 0 := hlam.ne'
  have hμ₁ : μ₁ = η * μ₂ := (div_mul_cancel₀ μ₁ hμ₂0).symm
  have hlam_sq : (lam ^ (-1 / 2 : ℝ)) ^ 2 = lam⁻¹ := rpow_neg_half_sq hlam
  dsimp only [w_ee, w_et, w_tt]
  rw [hμ₁]
  calc
    (η * μ₂ + μ₂) * (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)) -
        (μ₂ * lam ^ (-1 / 2 : ℝ) * (a - 1)) ^ 2 =
      μ₂ * (η + 1) * (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)) -
        μ₂ ^ 2 * (lam ^ (-1 / 2 : ℝ)) ^ 2 * (a - 1) ^ 2 := by ring
    _ = μ₂ * (η + 1) * (μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)) -
        μ₂ ^ 2 * lam⁻¹ * (a - 1) ^ 2 := by rw [hlam_sq]
    _ = μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) * (lam ^ 3 * (η + 1) - a * (η + a)) := by
      field_simp
      ring

private lemma schur_lt_zero_iff {w_ee w_et w_tt : ℝ} (hw_tt : 0 < w_tt) :
    w_ee - w_et ^ 2 / w_tt < 0 ↔ w_ee * w_tt - w_et ^ 2 < 0 := by
  rw [sub_lt_zero, lt_div_iff₀ hw_tt, ← sub_lt_zero]

/-- Linear instability criterion at `(ε, θ) = (0, 0)` (eq. (25)): the Schur complement of the
Hessian is negative with `w_θθ > 0` iff `a^(1/3) ((η + 1)/(η + a))^(1/3) < λ < a^(1/3)`. -/
theorem stripeInstability_zero_zero_iff {μ₁ μ₂ a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hμ₁ : 0 ≤ μ₁) (hlam : 0 < lam) :
    let η := μ₁ / μ₂
    let w_ee := μ₁ + μ₂ * a
    let w_et := μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a)
    let w_tt := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)
    (w_ee - w_et ^ 2 / w_tt < 0 ∧ 0 < w_tt) ↔
      a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam ∧ lam < a ^ (1 / 3 : ℝ) := by
  intro η w_ee w_et w_tt
  have ha0 : 0 < a := by linarith
  have hη : 0 ≤ η := div_nonneg hμ₁ hμ₂.le
  have hfac : 0 < μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) := by positivity
  have hdet := hessianDet_zero_zero (μ₁ := μ₁) ha0.ne' hμ₂.ne' hlam
  dsimp only at hdet
  have hwtt_iff := wtt_zero_zero_pos_iff ha hμ₂ hlam
  rw [lower_bound_lt_iff ha hη hlam, lt_rpow_third_iff hlam ha0.le]
  constructor
  · rintro ⟨hschur, hwtt⟩
    have hnum : w_ee * w_tt - w_et ^ 2 < 0 := (schur_lt_zero_iff hwtt).mp hschur
    rw [hdet, pos_mul_lt_zero_iff hfac, sub_neg] at hnum
    exact ⟨hnum, hwtt_iff.mp hwtt⟩
  · rintro ⟨hgt, hlt⟩
    have hwtt : 0 < w_tt := hwtt_iff.mpr hlt
    refine ⟨(schur_lt_zero_iff hwtt).mpr ?_, hwtt⟩
    rw [hdet, pos_mul_lt_zero_iff hfac, sub_neg]
    exact hgt

/-- Linear instability criterion at `(ε, θ) = (0, π/2)` (eq. (30)): the Schur complement of the
Hessian is negative with `w_θθ > 0` iff `a^(1/3) < λ < a^(1/3) ((η + a)/(η + 1))^(1/3)`. -/
theorem stripeInstability_zero_half_pi_iff {μ₁ μ₂ a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hμ₁ : 0 ≤ μ₁) (hlam : 0 < lam) :
    let η := μ₁ / μ₂
    let w_ee := μ₁ + μ₂
    let w_et := μ₂ * lam ^ (-1 / 2 : ℝ) * (a - 1)
    let w_tt := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)
    (w_ee - w_et ^ 2 / w_tt < 0 ∧ 0 < w_tt) ↔
      a ^ (1 / 3 : ℝ) < lam ∧ lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) := by
  intro η w_ee w_et w_tt
  have ha0 : 0 < a := by linarith
  have hη : 0 ≤ η := div_nonneg hμ₁ hμ₂.le
  have hfac : 0 < μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) := by positivity
  have hdet := hessianDet_zero_half_pi (μ₁ := μ₁) ha0.ne' hμ₂.ne' hlam
  dsimp only at hdet
  have hwtt_iff := wtt_zero_half_pi_pos_iff ha hμ₂ hlam
  rw [rpow_third_lt_iff ha0.le hlam, lt_upper_bound_iff ha hη hlam]
  constructor
  · rintro ⟨hschur, hwtt⟩
    have hnum : w_ee * w_tt - w_et ^ 2 < 0 := (schur_lt_zero_iff hwtt).mp hschur
    rw [hdet, pos_mul_lt_zero_iff hfac, sub_neg] at hnum
    exact ⟨hwtt_iff.mp hwtt, hnum⟩
  · rintro ⟨hgt, hlt⟩
    have hwtt : 0 < w_tt := hwtt_iff.mpr hgt
    refine ⟨(schur_lt_zero_iff hwtt).mpr ?_, hwtt⟩
    rw [hdet, pos_mul_lt_zero_iff hfac, sub_neg]
    exact hlt

/-- Nonemptiness of the shear-striping instability band for `a > 1` and `η ≥ 0`:
the transition stretch `a^(1/3)` lies strictly between the lower and upper critical bounds. -/
theorem stripeInstability_band_nonempty {η a : ℝ} (ha : 1 < a) (hη : 0 ≤ η) :
    a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < a ^ (1 / 3 : ℝ) ∧
      a ^ (1 / 3 : ℝ) < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hm : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have h1 : ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < 1 := by
    rw [rpow_third_lt_iff (by positivity) zero_lt_one, one_pow, div_lt_one (by linarith)]
    linarith
  have h2 : 1 < ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) := by
    rw [lt_rpow_third_iff zero_lt_one (by positivity), one_pow, one_lt_div (by linarith)]
    linarith
  exact ⟨by simpa using mul_lt_mul_of_pos_left h1 hm,
    by simpa using mul_lt_mul_of_pos_left h2 hm⟩

/-- Combined linear instability stretch band (eq. (31)): `λ` falls in `(0, 0)`-instability,
the transition stretch `a^(1/3)`, or `(0, π/2)`-instability iff
`a^(1/3) ((η + 1)/(η + a))^(1/3) < λ < a^(1/3) ((η + a)/(η + 1))^(1/3)`. -/
theorem stripeInstability_band {μ₁ μ₂ a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hμ₁ : 0 ≤ μ₁) (hlam : 0 < lam) :
    let η := μ₁ / μ₂
    let w_ee0 := μ₁ + μ₂ * a
    let w_et0 := μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a)
    let w_tt0 := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)
    let w_ee1 := μ₁ + μ₂
    let w_et1 := μ₂ * lam ^ (-1 / 2 : ℝ) * (a - 1)
    let w_tt1 := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)
    ((w_ee0 - w_et0 ^ 2 / w_tt0 < 0 ∧ 0 < w_tt0) ∨
      lam = a ^ (1 / 3 : ℝ) ∨
      (w_ee1 - w_et1 ^ 2 / w_tt1 < 0 ∧ 0 < w_tt1)) ↔
      a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam ∧
        lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) := by
  intro η w_ee0 w_et0 w_tt0 w_ee1 w_et1 w_tt1
  have hη : 0 ≤ η := div_nonneg hμ₁ hμ₂.le
  obtain ⟨hLM, hMU⟩ := stripeInstability_band_nonempty ha hη
  have h0 := stripeInstability_zero_zero_iff ha hμ₂ hμ₁ hlam
  have h1 := stripeInstability_zero_half_pi_iff ha hμ₂ hμ₁ hlam
  dsimp only at h0 h1
  rw [h0, h1]
  constructor
  · rintro (⟨hlo, hhi⟩ | rfl | ⟨hlo, hhi⟩)
    · exact ⟨hlo, lt_trans hhi hMU⟩
    · exact ⟨hLM, hMU⟩
    · exact ⟨lt_trans hLM hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy lam (a ^ (1 / 3 : ℝ)) with hlt | heq | hgt
    · exact Or.inl ⟨hlo, hlt⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨hgt, hhi⟩)

/-- Both trivial uniform branches `(0, 0)` and `(0, π/2)` simultaneously have strictly negative
Hessian determinant iff `λ` lies in the combined instability band (eq. (31)). -/
theorem stripeInstability_hessianDet_band {μ₁ μ₂ a lam : ℝ} (ha : 1 < a) (hμ₂ : 0 < μ₂)
    (hμ₁ : 0 ≤ μ₁) (hlam : 0 < lam) :
    let η := μ₁ / μ₂
    let w_ee0 := μ₁ + μ₂ * a
    let w_et0 := μ₂ * lam ^ (-1 / 2 : ℝ) * (1 - a)
    let w_tt0 := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (a⁻¹ - 1)
    let w_ee1 := μ₁ + μ₂
    let w_et1 := μ₂ * lam ^ (-1 / 2 : ℝ) * (a - 1)
    let w_tt1 := μ₂ * (lam ^ 2 - lam⁻¹ * a) * (1 - a⁻¹)
    (w_ee0 * w_tt0 - w_et0 ^ 2 < 0 ∧ w_ee1 * w_tt1 - w_et1 ^ 2 < 0) ↔
      a ^ (1 / 3 : ℝ) * ((η + 1) / (η + a)) ^ (1 / 3 : ℝ) < lam ∧
        lam < a ^ (1 / 3 : ℝ) * ((η + a) / (η + 1)) ^ (1 / 3 : ℝ) := by
  intro η w_ee0 w_et0 w_tt0 w_ee1 w_et1 w_tt1
  have ha0 : 0 < a := by linarith
  have hη : 0 ≤ η := div_nonneg hμ₁ hμ₂.le
  have hfac : 0 < μ₂ ^ 2 * lam⁻¹ * a⁻¹ * (a - 1) := by positivity
  have hdet0 := hessianDet_zero_zero (μ₁ := μ₁) ha0.ne' hμ₂.ne' hlam
  have hdet1 := hessianDet_zero_half_pi (μ₁ := μ₁) ha0.ne' hμ₂.ne' hlam
  dsimp only at hdet0 hdet1
  rw [hdet0, hdet1, pos_mul_lt_zero_iff hfac, pos_mul_lt_zero_iff hfac, sub_neg, sub_neg,
    lower_bound_lt_iff ha hη hlam, lt_upper_bound_iff ha hη hlam]

/-- Neoclassical (`η = 0`) lower critical stretch `a^(1/3) ((0 + 1)/(0 + a))^(1/3) = 1`. -/
theorem stripeLowerBound_neoclassical {a : ℝ} (ha : 0 < a) :
    a ^ (1 / 3 : ℝ) * ((0 + 1) / (0 + a)) ^ (1 / 3 : ℝ) = 1 := by
  simp only [zero_add, one_div, Real.inv_rpow ha.le]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos ha _).ne'

/-- Neoclassical (`η = 0`) upper critical stretch `a^(1/3) ((0 + a)/(0 + 1))^(1/3) = a^(2/3)`. -/
theorem stripeUpperBound_neoclassical {a : ℝ} (ha : 0 < a) :
    a ^ (1 / 3 : ℝ) * ((0 + a) / (0 + 1)) ^ (1 / 3 : ℝ) = a ^ (2 / 3 : ℝ) := by
  simp only [zero_add, div_one, ← Real.rpow_add ha]
  norm_num

end Papers.arxiv_2406_05476
