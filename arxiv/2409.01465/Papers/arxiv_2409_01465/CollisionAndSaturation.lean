module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho,
   "Terminal Soft Landing Guidance Law Using Analytic Gravity Turn Trajectory", arXiv:2409.01465
   (v1), https://arxiv.org/abs/2409.01465, DOI: https://doi.org/10.2514/1.G007903. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01465.Defs
public import Papers.arxiv_2409_01465.TerminalVelocityField

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation

/-!
# Ground Collision Avoidance, Thrust Saturation, and Complete Guidance Step

Geometric and analytical verification of the glide-slope cone collision-avoidance logic, the
ball-constrained thrust-allocation operators (`sat` and `fit`), and the closed-loop six-step
landing guidance update under standard Lean axioms.

## Main declarations

- Section 4.5 (Ground collision avoidance): `glideSlopePredPoint_on_cone`,
  `norm_coneTangentNormal_eq_one`, `inner_predPoint_coneTangentNormal`,
  `inner_cone_coneTangentNormal_nonneg`, `planeSafetyDist_pos`, `normalAvoidAccel_net_normal`,
  `linearSigmoid_bounds`, `linearSigmoid_mono`, `norm_collisionAvoidAccel_le`,
  `norm_collisionAvoidCmd_le`.
- Section 4.6 (Thrust command saturation): `norm_vecSat_le`, `le_norm_vecSat`,
  `inner_vecSat_self`, `counterexample_vecFitSourceLiteral`, `vecFit_inner_ge`,
  `norm_add_vecFit_le`, `totalThrustAccel_norm_bounds`, `totalThrustAccel_preserves_col`.
- Section 4.7 (Bundled landing guidance step and Mars lander witness): `GuidanceStepOutput`,
  `guidanceStep`, `guidanceStep_def`, `norm_guidanceStep_aColL_le`, `norm_guidanceStep_bounds`,
  `marsLander_guidanceStep_witness`.

## Source correspondence

`main.tex` (`arXiv:2409.01465v1`):
- `\eqref{acol_cond}`–`\eqref{col_acc}` (Sec. 4.5): glide-slope cone intersection, tangent plane
  normal, safety margin, normal avoidance deceleration, and linear sigmoid scaling.
- `\eqref{sat_func}`–`\eqref{total_acc}` (Sec. 4.6): two-sided vector saturation, repaired
  ball-constrained vector fitting, and prioritized thrust allocation.
- Six-step guidance update (Sec. 4.7) and Mars powered-descent simulation parameters (Tables 1–2).

## Formalization Notes

See `README.md#formalization-notes` for the compiled discrepancy in the third branch of the
vector fitting formula (`+ x · ŷ` instead of `- x · ŷ`, and `sqrt(r² - c²)` instead of
`sqrt(c² - x²)` in the second branch), witnessed on `EuclideanSpace ℝ (Fin 3)` by
`counterexample_vecFitSourceLiteral`.
-/

public section

namespace Papers.arxiv_2409_01465

/-! ### 1. Section 4.5: Ground Collision Avoidance Logic -/

section GroundCollisionAvoidance

private lemma inner_euclidean3 (u w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

private lemma euclidean3_sq_sum_pos {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h ↦ hu ?_
  have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- The predicted ray-cone intersection point `r_p = r + t_p v` lies on the glide-slope cone
surface `r_{p,z}^2 = (r_p · r_p) sin^2 φ` whenever the quadratic coefficient `a_p` is nonzero
and the discriminant `b_p^2 - a_p c_p` is nonnegative. -/
theorem glideSlopePredPoint_on_cone {r v : EuclideanSpace ℝ (Fin 3)} {φ : ℝ}
    (ha : glideSlopeQuadCoeff v φ ≠ 0)
    (hdisc : 0 ≤ glideSlopeLinCoeff r v φ ^ 2 -
      glideSlopeQuadCoeff v φ * glideSlopeConstCoeff r φ) :
    let rp := glideSlopePredPoint r v φ
    rp 2 ^ 2 = inner ℝ rp rp * Real.sin φ ^ 2 := by
  dsimp only
  set ap := glideSlopeQuadCoeff v φ
  set bp := glideSlopeLinCoeff r v φ
  set cp := glideSlopeConstCoeff r φ
  set tp := glideSlopePredTime r v φ
  have htp : ap * tp + bp = -Real.sqrt |bp ^ 2 - ap * cp| := by
    dsimp only [tp]; rw [glideSlopePredTime_apply, mul_div_cancel₀ _ ha]; ring
  have hsq : (ap * tp + bp) ^ 2 = bp ^ 2 - ap * cp := by
    rw [htp, neg_sq, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg hdisc]
  have hquad : ap * tp ^ 2 + 2 * bp * tp + cp = 0 := mul_left_cancel₀ ha (by nlinarith)
  have hquad' : (v 2 ^ 2 - inner ℝ v v * Real.sin φ ^ 2) * tp ^ 2 +
      2 * (r 2 * v 2 - inner ℝ r v * Real.sin φ ^ 2) * tp +
      (r 2 ^ 2 - inner ℝ r r * Real.sin φ ^ 2) = 0 := by
    rw [← glideSlopeQuadCoeff_apply v φ, ← glideSlopeLinCoeff_apply r v φ,
      ← glideSlopeConstCoeff_apply r φ]
    exact hquad
  rw [glideSlopePredPoint_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [real_inner_comm r v]
  linear_combination hquad'

private lemma coneTangentNormal_denom_pos {rp : EuclideanSpace ℝ (Fin 3)} {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2) (hrp : rp ≠ 0) :
    0 < Real.sqrt ((rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ ^ 4 + rp 2 ^ 2 * Real.cos φ ^ 4) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hsum := euclidean3_sq_sum_pos hrp
  apply Real.sqrt_pos.mpr
  have h1 : 0 ≤ (rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ ^ 4 := by positivity
  have h2 : 0 ≤ rp 2 ^ 2 * Real.cos φ ^ 4 := by positivity
  rcases lt_or_eq_of_le (add_nonneg (sq_nonneg (rp 0)) (sq_nonneg (rp 1))) with hxy | hxy
  · have : 0 < (rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ ^ 4 := by positivity
    linarith
  · have hz : 0 < rp 2 ^ 2 := by linarith
    have : 0 < rp 2 ^ 2 * Real.cos φ ^ 4 := by positivity
    linarith

/-- The tangent-plane normal `n̂_p^L` to the glide-slope cone has Euclidean norm `1` for any
nonzero point `r_p` and glide-slope angle `φ ∈ (0, π / 2)`. -/
theorem norm_coneTangentNormal_eq_one {rp : EuclideanSpace ℝ (Fin 3)} {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2) (hrp : rp ≠ 0) :
    ‖coneTangentNormal rp φ‖ = 1 := by
  rw [coneTangentNormal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hφ0.ne')]
  dsimp only
  set denom := Real.sqrt
    ((rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ ^ 4 + rp 2 ^ 2 * Real.cos φ ^ 4)
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    ![-(rp 0) * Real.sin φ ^ 2, -(rp 1) * Real.sin φ ^ 2, rp 2 * Real.cos φ ^ 2]
  have hdenom : 0 < denom := coneTangentNormal_denom_pos hφ0 hφ1 hrp
  have hw_sq : ‖w‖ ^ 2 = denom ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euclidean3, Real.sq_sqrt (by positivity)]
    dsimp only [w]; simp only [vec3_zero, vec3_one, vec3_two]; ring
  have hw : ‖w‖ = denom := by nlinarith [norm_nonneg w]
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hdenom.le), hw,
    one_div_mul_cancel hdenom.ne']

/-- Any point `r_p` on the glide-slope cone is orthogonal to the cone tangent-plane normal
`n̂_p^L` at `r_p`. -/
theorem inner_predPoint_coneTangentNormal {rp : EuclideanSpace ℝ (Fin 3)} {φ : ℝ}
    (hcone : rp 2 ^ 2 = inner ℝ rp rp * Real.sin φ ^ 2) :
    inner ℝ rp (coneTangentNormal rp φ) = 0 := by
  rw [coneTangentNormal_def]
  split_ifs with hφ
  · subst hφ; rw [Real.sin_zero] at hcone
    have hrp2 : rp 2 = 0 := by nlinarith
    rw [inner_euclidean3]; simp [vec3_two, hrp2]
  · dsimp only
    rw [inner_smul_right, inner_euclidean3]; simp only [vec3_zero, vec3_one, vec3_two]
    rw [inner_euclidean3] at hcone
    have hnum : rp 0 * (-(rp 0) * Real.sin φ ^ 2) + rp 1 * (-(rp 1) * Real.sin φ ^ 2) +
        rp 2 * (rp 2 * Real.cos φ ^ 2) = 0 := by
      rw [Real.cos_sq']; linear_combination hcone
    rw [hnum, mul_zero]

/-- Every point `q` inside the glide-slope cone `sqrt(q_x^2 + q_y^2) sin φ ≤ q_z cos φ` has
nonnegative inner product with the inward cone tangent normal `n̂_p^L` at any cone point `r_p`
with `r_{p,z} > 0` and `φ ∈ (0, π / 2)`. -/
theorem inner_cone_coneTangentNormal_nonneg {rp q : EuclideanSpace ℝ (Fin 3)} {φ : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2) (hrpz : 0 < rp 2)
    (hcone : rp 2 ^ 2 = inner ℝ rp rp * Real.sin φ ^ 2)
    (hq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin φ ≤ q 2 * Real.cos φ) :
    0 ≤ inner ℝ q (coneTangentNormal rp φ) := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hrp : rp ≠ 0 := fun h ↦ by simp [h] at hrpz
  have hdenom := coneTangentNormal_denom_pos hφ0 hφ1 hrp
  rw [inner_euclidean3] at hcone
  have hrp_sq : (rp 2 * Real.cos φ) ^ 2 =
      (Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.cos_sq']; linear_combination hcone
  have hrp_eq : Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ = rp 2 * Real.cos φ := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (rp 0 ^ 2 + rp 1 ^ 2)) hsin.le, mul_pos hrpz hcos]
  have hcs_sq : (q 0 * rp 0 + q 1 * rp 1) ^ 2 ≤
      (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (q 0 * rp 1 - q 1 * rp 0)]
  have hcs : q 0 * rp 0 + q 1 * rp 1 ≤
      Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2) := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (q 0 ^ 2 + q 1 ^ 2))
      (Real.sqrt_nonneg (rp 0 ^ 2 + rp 1 ^ 2))]
  have hsin_sq_pos : 0 < Real.sin φ ^ 2 := sq_pos_of_pos hsin
  have hmul : (q 0 * rp 0 + q 1 * rp 1) * Real.sin φ ^ 2 ≤ q 2 * rp 2 * Real.cos φ ^ 2 := by
    calc
      (q 0 * rp 0 + q 1 * rp 1) * Real.sin φ ^ 2
          ≤ (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin φ) *
              (Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ) := by
            have := mul_le_mul_of_nonneg_right hcs hsin_sq_pos.le
            linarith [show (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2)) *
              Real.sin φ ^ 2 = (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin φ) *
              (Real.sqrt (rp 0 ^ 2 + rp 1 ^ 2) * Real.sin φ) by ring]
      _ = (Real.sqrt (q 0 ^ 2 + q 1 ^ 2) * Real.sin φ) * (rp 2 * Real.cos φ) := by rw [hrp_eq]
      _ ≤ (q 2 * Real.cos φ) * (rp 2 * Real.cos φ) :=
            mul_le_mul_of_nonneg_right hq (mul_pos hrpz hcos).le
      _ = q 2 * rp 2 * Real.cos φ ^ 2 := by ring
  rw [coneTangentNormal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hφ0.ne')]
  dsimp only; rw [inner_smul_right, inner_euclidean3]; simp only [vec3_zero, vec3_one, vec3_two]
  exact mul_nonneg (one_div_nonneg.mpr hdenom.le) (by linarith)

/-- The regularized distance `s = max((r - r_p) · n̂_p - δ, ε)` to the shifted tangent plane is
strictly positive whenever `0 < ε`. -/
theorem planeSafetyDist_pos (r rp np : EuclideanSpace ℝ (Fin 3)) (δ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    0 < planeSafetyDist r rp np δ ε := by
  rw [planeSafetyDist_apply]; exact lt_of_lt_of_le hε (le_max_right _ _)

/-- When closing on the tangent plane (`v · n̂_p < 0`) with unit normal `‖n̂_p‖ = 1`, the net
normal acceleration `a_n + g` along `n̂_p` equals `(v · n̂_p)^2 / (2 s)`. -/
theorem normalAvoidAccel_net_normal {v np gVec : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hnp : ‖np‖ = 1) (hv : inner ℝ v np < 0) :
    inner ℝ (normalAvoidAccel v np gVec s + gVec) np = (inner ℝ v np) ^ 2 / (2 * s) := by
  rw [normalAvoidAccel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hv h), inner_add_left,
    inner_smul_left, real_inner_self_eq_norm_sq, hnp]
  simp only [conj_trivial, one_pow, mul_one]; ring

/-- The linear sigmoid function `σ(x, a, b)` takes values in `[0, 1]` whenever `a < b`. -/
theorem linearSigmoid_bounds (x : ℝ) {a b : ℝ} (hab : a < b) :
    0 ≤ linearSigmoid x a b ∧ linearSigmoid x a b ≤ 1 := by
  rw [linearSigmoid_apply]
  split_ifs with hxa hbx
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at hxa hbx
    exact ⟨div_nonneg (sub_nonneg.mpr hxa) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hbx a)⟩

/-- The linear sigmoid function `σ(·, a, b)` is monotone on `ℝ` whenever `a < b`. -/
theorem linearSigmoid_mono {a b : ℝ} (hab : a < b) :
    Monotone (fun x ↦ linearSigmoid x a b) := by
  intro x y hxy
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [linearSigmoid_apply]
  split_ifs <;> try exact le_rfl
  · exact zero_le_one
  · exact div_nonneg (sub_nonneg.mpr (by linarith)) hba.le
  · linarith
  · linarith
  · linarith
  · exact (div_le_one hba).mpr (sub_le_sub_right (by linarith) a)
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hba.le

/-- Sigmoid activation never increases the Euclidean norm of the normal avoidance command:
`‖a_col^L‖ ≤ ‖a_n‖`. -/
theorem norm_collisionAvoidAccel_le (an : EuclideanSpace ℝ (Fin 3))
    {cUnder cOver tMax m : ℝ} (hc : cUnder < cOver) (ht : 0 < tMax) (hm : 0 < m) :
    ‖collisionAvoidAccel an cUnder cOver tMax m‖ ≤ ‖an‖ := by
  obtain ⟨h0, h1⟩ := linearSigmoid_bounds ‖an‖ (mul_lt_mul_of_pos_right hc (div_pos ht hm))
  rw [collisionAvoidAccel_apply, norm_smul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg an) h1

/-- The switched collision-avoidance command always satisfies `‖a_col^L‖ ≤ ‖a_n‖`. -/
theorem norm_collisionAvoidCmd_le (e aTrk an : EuclideanSpace ℝ (Fin 3))
    {cE cUnder cOver tMax m : ℝ} (hc : cUnder < cOver) (ht : 0 < tMax) (hm : 0 < m) :
    ‖collisionAvoidCmd e aTrk an cE cUnder cOver tMax m‖ ≤ ‖an‖ := by
  rw [collisionAvoidCmd_apply]
  split_ifs
  · rw [norm_zero]; exact norm_nonneg an
  · exact norm_collisionAvoidAccel_le an hc ht hm

end GroundCollisionAvoidance

/-! ### 2. Section 4.6: Thrust Command Saturation Logic -/

section ThrustSaturation

/-- Two-sided vector saturation `sat(x, a, b)` has norm at most `b` whenever `0 ≤ a ≤ b`. -/
theorem norm_vecSat_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖vecSat x a b‖ ≤ b := by
  have hb : 0 ≤ b := ha.trans hab
  rw [vecSat_apply]
  split_ifs with hxa hbx
  · by_cases hx : x = 0
    · simp [hx, hb]
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha hxp.le), div_mul_cancel₀ _ hxp.ne']
      exact hab
  · have hxp : 0 < ‖x‖ := hb.trans_lt hbx
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hb hxp.le), div_mul_cancel₀ _ hxp.ne']
  · exact not_lt.mp hbx

/-- Two-sided vector saturation `sat(x, a, b)` has norm at least `a` whenever `0 ≤ a ≤ b` and
either `a = 0` or `x ≠ 0`. -/
theorem le_norm_vecSat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : a = 0 ∨ x ≠ 0) :
    a ≤ ‖vecSat x a b‖ := by
  rcases hx with rfl | hx
  · exact norm_nonneg _
  · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hb : 0 ≤ b := ha.trans hab
    rw [vecSat_apply]
    split_ifs with hxa hbx
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha hxp.le), div_mul_cancel₀ _ hxp.ne']
    · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hb hxp.le), div_mul_cancel₀ _ hxp.ne']
      exact hab
    · exact not_lt.mp hxa

/-- Saturated vectors align positively with the input vector:
`inner ℝ (vecSat x a b) x = ‖vecSat x a b‖ * ‖x‖` whenever `0 ≤ a ≤ b`. -/
theorem inner_vecSat_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    inner ℝ (vecSat x a b) x = ‖vecSat x a b‖ * ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hb : 0 ≤ b := ha.trans hab
    rw [vecSat_apply]
    split_ifs with hxa hbx
    · rw [inner_smul_left, norm_smul, Real.norm_of_nonneg (div_nonneg ha hxp.le),
        real_inner_self_eq_norm_sq]; simp only [conj_trivial]; ring
    · rw [inner_smul_left, norm_smul, Real.norm_of_nonneg (div_nonneg hb hxp.le),
        real_inner_self_eq_norm_sq]; simp only [conj_trivial]; ring
    · rw [real_inner_self_eq_norm_sq, sq]

private lemma vecSat_zero_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y : E) {b : ℝ} (hb : 0 ≤ b) :
    ∃ α : ℝ, 0 ≤ α ∧ α * ‖y‖ ≤ b ∧ vecSat y 0 b = α • y := by
  rw [vecSat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (norm_nonneg y)))]
  split_ifs with hby
  · have hyp : 0 < ‖y‖ := hb.trans_lt hby
    exact ⟨b / ‖y‖, div_nonneg hb hyp.le, by rw [div_mul_cancel₀ _ hyp.ne'], rfl⟩
  · exact ⟨1, zero_le_one, by simpa using not_lt.mp hby, (one_smul ℝ y).symm⟩

private lemma inner_perp_proj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : ‖x‖ ≠ 0) (y : E) :
    inner ℝ (y - inner ℝ y ((1 / ‖x‖) • x) • ((1 / ‖x‖) • x)) x = 0 := by
  simp only [inner_sub_left, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    conj_trivial]
  field_simp [hx]; ring

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)` disproving the literal third branch of the
vector fitting formula: for `x = [1, 0, 0]ᵀ`, `y = [3, 0, 0]ᵀ`, `c = 2`, `r = 2`, the literal
expression evaluates to `y` and violates `‖x + fit(x, y, c)‖ ≤ c` since `‖x + y‖ = 4 > 2`. -/
theorem counterexample_vecFitSourceLiteral :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 0]
    ‖x‖ ≤ (2 : ℝ) ∧
      vecFitSourceLiteral x y 2 2 = y ∧
      (2 : ℝ) < ‖x + vecFitSourceLiteral x y 2 2‖ := by
  dsimp only
  set x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 0]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_euclidean3]; simp [x]
    nlinarith [norm_nonneg x]
  have hy_norm : ‖y‖ = 3 := by
    have hsq : ‖y‖ ^ 2 = 3 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_euclidean3]; simp [y]; norm_num
    nlinarith [norm_nonneg y]
  have hxy_inner : inner ℝ x y = 3 := by rw [inner_euclidean3]; simp [x, y]
  have hfit : vecFitSourceLiteral x y 2 2 = y := by
    rw [vecFitSourceLiteral_apply, hx_norm,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))]
    dsimp only; rw [hy_norm]
    have hxyhat : inner ℝ x ((1 / (3 : ℝ)) • y) = 1 := by
      rw [inner_smul_right, hxy_inner]; norm_num
    rw [hxyhat, show (1 : ℝ) ^ 2 + 2 ^ 2 - 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      vecSat_apply, hy_norm,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
  have hsum_norm : ‖x + y‖ = 4 := by
    have hsq : ‖x + y‖ ^ 2 = 4 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_euclidean3]; simp [x, y]; norm_num
    nlinarith [norm_nonneg (x + y)]
  exact ⟨by linarith, hfit, by rw [hfit, hsum_norm]; norm_num⟩

/-- The repaired ball-constrained fitting operator `vecFit x y c` preserves or increases the
component along `x`: `‖x‖^2 ≤ inner ℝ (x + vecFit x y c) x` whenever `‖x‖ ≤ c`. -/
theorem vecFit_inner_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {c : ℝ} (hx : ‖x‖ ≤ c) :
    ‖x‖ ^ 2 ≤ inner ℝ (x + vecFit x y c) x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hc0 : 0 ≤ c := hxp.le.trans hx
    rw [vecFit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx))]
    split_ifs with hxy
    · dsimp only
      obtain ⟨α, _, _, hsat⟩ := vecSat_zero_smul
        (y - inner ℝ y ((1 / ‖x‖) • x) • ((1 / ‖x‖) • x)) (Real.sqrt_nonneg (c ^ 2 - ‖x‖ ^ 2))
      rw [hsat, inner_add_left, inner_smul_left, inner_perp_proj_self hxp.ne' y,
        real_inner_self_eq_norm_sq]
      simp
    · dsimp only; push Not at hxy
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        set xyHat := inner ℝ x ((1 / ‖y‖) • y)
        have hxyHat_nonneg : 0 ≤ xyHat := by
          rw [show xyHat = (1 / ‖y‖) * inner ℝ x y by simp [xyHat, inner_smul_right]]
          exact mul_nonneg (one_div_nonneg.mpr hyp.le) hxy
        have hc_diff : 0 ≤ c ^ 2 - ‖x‖ ^ 2 :=
          sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg x]) hx)
        have hrad_ge : xyHat ≤ Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2) := by
          calc
            xyHat = Real.sqrt (xyHat ^ 2) := (Real.sqrt_sq hxyHat_nonneg).symm
            _ ≤ Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        obtain ⟨α, hα0, _, hsat⟩ := vecSat_zero_smul y (by linarith : 0 ≤ -xyHat + _)
        rw [hsat, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
          real_inner_comm x y]
        simp only [starRingEnd_apply, star_trivial]
        linarith [mul_nonneg hα0 hxy]

/-- The repaired ball-constrained fitting operator `vecFit x y c` enforces the ball constraint
`‖x + vecFit x y c‖ ≤ c` whenever `‖x‖ ≤ c`. -/
theorem norm_add_vecFit_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {c : ℝ} (hx : ‖x‖ ≤ c) :
    ‖x + vecFit x y c‖ ≤ c := by
  have hc0 : 0 ≤ c := (norm_nonneg x).trans hx
  have hc_diff : 0 ≤ c ^ 2 - ‖x‖ ^ 2 :=
    sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg x]) hx)
  rw [vecFit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx))]
  split_ifs with hxy
  · dsimp only
    by_cases hx0 : x = 0
    · simp [hx0] at hxy
    · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set xHat := (1 / ‖x‖) • x
      set yPerp := y - inner ℝ y xHat • xHat
      set R := Real.sqrt (c ^ 2 - ‖x‖ ^ 2)
      obtain ⟨α, _, hαR, hsat⟩ := vecSat_zero_smul yPerp (Real.sqrt_nonneg _)
      have hsq : ‖x + α • yPerp‖ ^ 2 ≤ c ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_comm yPerp x, inner_perp_proj_self hxp.ne' y,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        simp only [conj_trivial, mul_zero, add_zero]
        have h1 : α ^ 2 * ‖yPerp‖ ^ 2 ≤ R ^ 2 := by
          have : (α * ‖yPerp‖) ^ 2 ≤ R ^ 2 := sq_le_sq' (by nlinarith [norm_nonneg yPerp]) hαR
          linarith [show (α * ‖yPerp‖) ^ 2 = α ^ 2 * ‖yPerp‖ ^ 2 by ring]
        have hR2 : R ^ 2 = c ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt hc_diff
        linarith
      rw [hsat]; nlinarith [norm_nonneg (x + α • yPerp)]
  · dsimp only; push Not at hxy
    by_cases hy0 : y = 0
    · simpa [hy0] using hx
    · have hyp : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      set yHat := (1 / ‖y‖) • y
      set xyHat := inner ℝ x yHat
      have hxyHat_eq : xyHat * ‖y‖ = inner ℝ x y := by
        simp only [xyHat, yHat, inner_smul_right]; field_simp [hyp.ne']
      have hxyHat_nonneg : 0 ≤ xyHat := by
        rw [show xyHat = (1 / ‖y‖) * inner ℝ x y by simp [xyHat, yHat, inner_smul_right]]
        exact mul_nonneg (one_div_nonneg.mpr hyp.le) hxy
      have hrad_ge : xyHat ≤ Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2) := by
        calc
          xyHat = Real.sqrt (xyHat ^ 2) := (Real.sqrt_sq hxyHat_nonneg).symm
          _ ≤ Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      set b := -xyHat + Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2)
      have hb : 0 ≤ b := by dsimp only [b]; linarith
      have hb_quad : b ^ 2 + 2 * xyHat * b + ‖x‖ ^ 2 = c ^ 2 := by
        have hrad_sq : Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2) ^ 2 =
            xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg xyHat])
        have hsq' : (b + xyHat) ^ 2 = xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2 := by
          rw [show b + xyHat = Real.sqrt (xyHat ^ 2 + c ^ 2 - ‖x‖ ^ 2) by dsimp only [b]; ring,
            hrad_sq]
        linarith
      obtain ⟨α, hα0, hαb, hsat⟩ := vecSat_zero_smul y hb
      set s := α * ‖y‖
      have hs0 : 0 ≤ s := mul_nonneg hα0 hyp.le
      have hsq : ‖x + α • y‖ ^ 2 ≤ c ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        simp only [conj_trivial, real_inner_comm x y]
        have hcross : α * inner ℝ x y = xyHat * s := by
          rw [← hxyHat_eq]; dsimp only [s]; ring
        have hnorm_term : α * (α * ‖y‖ ^ 2) = s ^ 2 := by dsimp only [s]; ring
        have h1 : s ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hαb
        have h2 : 2 * (xyHat * s) ≤ 2 * (xyHat * b) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαb hxyHat_nonneg) zero_le_two
        linarith
      rw [hsat]; nlinarith [norm_nonneg (x + α • y)]

/-- The saturated total thrust acceleration `u = sat(a_col + fit(a_col, a_trk, T_max/m),
T_min/m, T_max/m)` always satisfies `T_min / m ≤ ‖u‖ ≤ T_max / m` whenever `0 ≤ T_min ≤ T_max`,
`0 < m`, `‖a_col‖ ≤ T_max / m`, and `a_col ≠ 0 ∨ T_min = 0`. -/
theorem totalThrustAccel_norm_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aCol aTrk : E) {tMin tMax m : ℝ}
    (htMin : 0 ≤ tMin) (ht : tMin ≤ tMax) (hm : 0 < m)
    (hColBound : ‖aCol‖ ≤ tMax / m) (hColNe : aCol ≠ 0 ∨ tMin = 0) :
    tMin / m ≤ ‖totalThrustAccel aCol aTrk tMin tMax m‖ ∧
      ‖totalThrustAccel aCol aTrk tMin tMax m‖ ≤ tMax / m := by
  have ha : 0 ≤ tMin / m := div_nonneg htMin hm.le
  have hab : tMin / m ≤ tMax / m := div_le_div_of_nonneg_right ht hm.le
  have hne : tMin / m = 0 ∨ aCol + vecFit aCol aTrk (tMax / m) ≠ 0 := by
    rcases hColNe with hcol | rfl
    · right; intro hzero
      have hpos : 0 < ‖aCol‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcol)
      have hge := vecFit_inner_ge aCol aTrk hColBound
      rw [hzero, inner_zero_left] at hge; linarith
    · left; simp
  rw [totalThrustAccel_apply]
  exact ⟨le_norm_vecSat _ ha hab hne, norm_vecSat_le _ ha hab⟩

/-- When `a_col + fit(a_col, a_trk, T_max/m)` already meets the lower thrust bound `T_min / m`,
`totalThrustAccel` equals `a_col + fit(a_col, a_trk, T_max/m)` and preserves the
collision-avoidance component `‖a_col‖^2 ≤ inner ℝ u a_col`. -/
theorem totalThrustAccel_preserves_col {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (aCol aTrk : E) {tMin tMax m : ℝ}
    (hColBound : ‖aCol‖ ≤ tMax / m)
    (hLower : tMin / m ≤ ‖aCol + vecFit aCol aTrk (tMax / m)‖) :
    totalThrustAccel aCol aTrk tMin tMax m = aCol + vecFit aCol aTrk (tMax / m) ∧
      ‖aCol‖ ^ 2 ≤ inner ℝ (totalThrustAccel aCol aTrk tMin tMax m) aCol := by
  have hUpper : ‖aCol + vecFit aCol aTrk (tMax / m)‖ ≤ tMax / m :=
    norm_add_vecFit_le aCol aTrk hColBound
  have heq : totalThrustAccel aCol aTrk tMin tMax m = aCol + vecFit aCol aTrk (tMax / m) := by
    rw [totalThrustAccel_apply, vecSat_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hLower)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hUpper))]
  exact ⟨heq, heq ▸ vecFit_inner_ge aCol aTrk hColBound⟩

end ThrustSaturation

/-! ### 3. Section 4.7: Bundled Landing Guidance Step and Mars Lander Witness -/

section GuidanceLawSummary

/-- Bundled outputs of the six-step closed-loop landing guidance update in frame `L` and
guidance frame `G`. -/
structure GuidanceStepOutput where
  /-- Thrust-to-weight parameter `β(t) = C_β T_max / (m g)`. -/
  beta : ℝ
  /-- Approximate rate `β̇(t) = β^2 g / c`. -/
  betaDot : ℝ
  /-- Direction cosine matrix `T_{G/L}` transforming frame `L` to frame `G`. -/
  dcm : Matrix (Fin 3) (Fin 3) ℝ
  /-- Horizontal downrange-to-go `x_go` in frame `L`. -/
  xGoVal : ℝ
  /-- Vertical coordinate-to-go `z_go = -r_z` in frame `L`. -/
  zGoVal : ℝ
  /-- Desired gravity-turn flight-path angle `γ*`. -/
  gammaStar : ℝ
  /-- Desired gravity-turn terminal speed `v*`. -/
  vStar : ℝ
  /-- Desired velocity vector `v_d^G` in frame `G`. -/
  vdG : EuclideanSpace ℝ (Fin 3)
  /-- Velocity tracking error `e^G = v_d^G - v^G` in frame `G`. -/
  eG : EuclideanSpace ℝ (Fin 3)
  /-- Estimated time-to-go `t̂_go`. -/
  tHat : ℝ
  /-- Velocity-tracking acceleration command `a_trk^L` in frame `L`. -/
  aTrkL : EuclideanSpace ℝ (Fin 3)
  /-- Ground collision-avoidance acceleration command `a_col^L` in frame `L`. -/
  aColL : EuclideanSpace ℝ (Fin 3)
  /-- Final saturated thrust acceleration command `u^L` in frame `L`. -/
  uL : EuclideanSpace ℝ (Fin 3)

/-- Six-step landing guidance law computation combining the analytic gravity-turn reference
field, feedback-linearization tracking command, glide-slope cone collision avoidance, and
ball-constrained thrust allocation. -/
noncomputable def guidanceStep (rL vL : EuclideanSpace ℝ (Fin 3))
    (g m tMax tMin c k cBeta cE δ ε cOver cUnder φ : ℝ) : GuidanceStepOutput :=
  let beta := timeVaryingBeta cBeta tMax m g
  let betaDot := timeVaryingBetaDotApprox beta g c
  let dcm := guidanceDCM rL
  let xGoVal := xGo rL
  let zGoVal := zGo rL
  let gammaStar := gtSolutionAngle beta xGoVal zGoVal
  let vStar := gtSolutionSpeed beta g xGoVal zGoVal
  let vdG := desiredVelG vStar gammaStar
  let vG := frameLToG rL vL
  let eG := vdG - vG
  let vx := vStar * Real.cos gammaStar
  let vz := vStar * Real.sin gammaStar
  let tHat := timeToGoEst beta g vx vz eG
  let aTrkG := trackingAccelGDecomp beta betaDot g k tHat xGoVal zGoVal vx vz vG
  let aTrkL := frameGToL rL aTrkG
  let rp := glideSlopePredPoint rL vL φ
  let np := coneTangentNormal rp φ
  let s := planeSafetyDist rL rp np δ ε
  let an := normalAvoidAccel vL np (landerGravity g) s
  let aColL := collisionAvoidCmd eG aTrkL an cE cUnder cOver tMax m
  let uL := totalThrustAccel aColL aTrkL tMin tMax m
  { beta, betaDot, dcm, xGoVal, zGoVal, gammaStar, vStar, vdG, eG, tHat, aTrkL, aColL, uL }

/-- Definitional rewrite for `guidanceStep`. -/
theorem guidanceStep_def (rL vL : EuclideanSpace ℝ (Fin 3))
    (g m tMax tMin c k cBeta cE δ ε cOver cUnder φ : ℝ) :
    guidanceStep rL vL g m tMax tMin c k cBeta cE δ ε cOver cUnder φ =
      let beta := timeVaryingBeta cBeta tMax m g
      let betaDot := timeVaryingBetaDotApprox beta g c
      let dcm := guidanceDCM rL
      let xGoVal := xGo rL
      let zGoVal := zGo rL
      let gammaStar := gtSolutionAngle beta xGoVal zGoVal
      let vStar := gtSolutionSpeed beta g xGoVal zGoVal
      let vdG := desiredVelG vStar gammaStar
      let vG := frameLToG rL vL
      let eG := vdG - vG
      let vx := vStar * Real.cos gammaStar
      let vz := vStar * Real.sin gammaStar
      let tHat := timeToGoEst beta g vx vz eG
      let aTrkG := trackingAccelGDecomp beta betaDot g k tHat xGoVal zGoVal vx vz vG
      let aTrkL := frameGToL rL aTrkG
      let rp := glideSlopePredPoint rL vL φ
      let np := coneTangentNormal rp φ
      let s := planeSafetyDist rL rp np δ ε
      let an := normalAvoidAccel vL np (landerGravity g) s
      let aColL := collisionAvoidCmd eG aTrkL an cE cUnder cOver tMax m
      let uL := totalThrustAccel aColL aTrkL tMin tMax m
      { beta, betaDot, dcm, xGoVal, zGoVal, gammaStar, vStar, vdG, eG, tHat,
        aTrkL, aColL, uL } := by rfl

/-- The collision-avoidance command output by `guidanceStep` is bounded in norm by `T_max / m`
whenever `cUnder < cOver`, `0 < tMax`, `0 < m`, and the raw normal deceleration `a_n` has norm at
most `T_max / m`. -/
theorem norm_guidanceStep_aColL_le (rL vL : EuclideanSpace ℝ (Fin 3))
    {g m tMax tMin c k cBeta cE δ ε cOver cUnder φ : ℝ}
    (hc : cUnder < cOver) (ht : 0 < tMax) (hm : 0 < m)
    (han : ‖let rp := glideSlopePredPoint rL vL φ
      let np := coneTangentNormal rp φ
      let s := planeSafetyDist rL rp np δ ε
      normalAvoidAccel vL np (landerGravity g) s‖ ≤ tMax / m) :
    ‖(guidanceStep rL vL g m tMax tMin c k cBeta cE δ ε cOver cUnder φ).aColL‖ ≤ tMax / m := by
  rw [guidanceStep_def]; dsimp only
  exact (norm_collisionAvoidCmd_le _ _ _ hc ht hm).trans han

/-- The final acceleration command `u^L` produced by `guidanceStep` always satisfies the actuator
thrust limits `T_min / m ≤ ‖u^L‖ ≤ T_max / m` whenever `0 ≤ T_min ≤ T_max`, `0 < m`,
`‖a_col^L‖ ≤ T_max / m`, and `a_col^L ≠ 0 ∨ T_min = 0`. -/
theorem norm_guidanceStep_bounds (rL vL : EuclideanSpace ℝ (Fin 3))
    {g m tMax tMin c k cBeta cE δ ε cOver cUnder φ : ℝ}
    (htMin : 0 ≤ tMin) (ht : tMin ≤ tMax) (hm : 0 < m)
    (haColBound :
      ‖(guidanceStep rL vL g m tMax tMin c k cBeta cE δ ε cOver cUnder φ).aColL‖ ≤ tMax / m)
    (haColNe :
      (guidanceStep rL vL g m tMax tMin c k cBeta cE δ ε cOver cUnder φ).aColL ≠ 0 ∨
        tMin = 0) :
    let out := guidanceStep rL vL g m tMax tMin c k cBeta cE δ ε cOver cUnder φ
    tMin / m ≤ ‖out.uL‖ ∧ ‖out.uL‖ ≤ tMax / m := by
  dsimp only; rw [guidanceStep_def]; dsimp only
  exact totalThrustAccel_norm_bounds _ _ htMin ht hm haColBound haColNe

private lemma marsLander_trig_bounds :
    let φ : ℝ := 4 * Real.pi / 180
    0 < φ ∧ φ < Real.pi / 2 ∧ Real.sin φ < 9 / 100 ∧ (65 : ℝ) / 1000 < Real.sin φ ∧
      0 < Real.cos φ ∧ Real.cos φ < 1 ∧ (995 : ℝ) / 1000 < Real.cos φ := by
  dsimp only; set φ : ℝ := 4 * Real.pi / 180
  have hφ_eq : φ = Real.pi / 45 := by dsimp only [φ]; ring
  have hφ0 : 0 < φ := by rw [hφ_eq]; exact div_pos Real.pi_pos (by norm_num)
  have hφ1 : φ < Real.pi / 2 := by rw [hφ_eq]; linarith [Real.pi_pos]
  have hsin_lt : Real.sin φ < 9 / 100 := by
    rw [hφ_eq]; have h1 := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 45))
    linarith [Real.pi_lt_four]
  have hsin_gt : (65 : ℝ) / 1000 < Real.sin φ := by
    rw [hφ_eq]; have h1 := Real.sin_gt_sub_cube (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 45))
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hcube : (Real.pi / 45) ^ 3 / 6 < (4 / 45 : ℝ) ^ 3 / 6 := by gcongr
    linarith
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hcos_lt : Real.cos φ < 1 := by
    have hsin_pos : 0 < Real.sin φ := by linarith
    nlinarith [Real.sin_sq_add_cos_sq φ]
  have hcos_gt : (995 : ℝ) / 1000 < Real.cos φ := by nlinarith [Real.sin_sq_add_cos_sq φ]
  exact ⟨hφ0, hφ1, hsin_lt, hsin_gt, hcos_pos, hcos_lt, hcos_gt⟩

private lemma marsLander_eG_norm_ge :
    let rL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1500, 0, 200]
    let vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -18]
    let β := timeVaryingBeta 0.95 13258 1905 3.7114
    (20 : ℝ) ≤ ‖desiredVelG (gtSolutionSpeed β 3.7114 (xGo rL) (zGo rL))
      (gtSolutionAngle β (xGo rL) (zGo rL)) - frameLToG rL vL‖ := by
  dsimp only
  set rL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1500, 0, 200]
  set vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -18]
  set β := timeVaryingBeta 0.95 13258 1905 3.7114
  have hbeta : 1 < β := by dsimp only [β]; rw [timeVaryingBeta_apply]; norm_num
  have hxGo : xGo rL = 1500 := by
    rw [xGo_apply]; simp only [rL, vec3_zero, vec3_one]
    rw [show (-1500 : ℝ) ^ 2 + 0 ^ 2 = 1500 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ := gtSolutionAngle_mem hbeta (by linarith [hxGo] : 0 < xGo rL) (zGo := zGo rL)
  have hsp := gtSolutionSpeed_pos hbeta (g := 3.7114) (by norm_num)
    (by linarith [hxGo] : 0 < xGo rL) (zGo := zGo rL)
  have hsq := gtSolutionSpeed_sq hbeta (g := 3.7114) (by norm_num)
    (by linarith [hxGo] : 0 < xGo rL) (zGo := zGo rL)
  have hden_pos := gtDenom_pos hbeta hγ
  have hden_le : (2 * β - Real.sin (gtSolutionAngle β (xGo rL) (zGo rL))) *
      Real.cos (gtSolutionAngle β (xGo rL) (zGo rL)) ≤ 2 * β + 1 := by
    have h1 : 2 * β - Real.sin (gtSolutionAngle β (xGo rL) (zGo rL)) ≤ 2 * β + 1 := by
      linarith [Real.neg_one_le_sin (gtSolutionAngle β (xGo rL) (zGo rL))]
    have h2 : Real.cos (gtSolutionAngle β (xGo rL) (zGo rL)) ≤ 1 := Real.cos_le_one _
    nlinarith [Real.cos_pos_of_mem_Ioo hγ]
  have h4 : 0 < 4 * β ^ 2 - 1 := by nlinarith
  have hnum_pos : 0 < (4 * β ^ 2 - 1) * 3.7114 * xGo rL := by rw [hxGo]; positivity
  have hge1 : ((4 * β ^ 2 - 1) * 3.7114 * xGo rL) / (2 * β + 1) ≤
      gtSolutionSpeed β 3.7114 (xGo rL) (zGo rL) ^ 2 := by
    rw [hsq]; exact div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_le
  have hge2 : (119 : ℝ) ^ 2 < ((4 * β ^ 2 - 1) * 3.7114 * xGo rL) / (2 * β + 1) := by
    rw [hxGo]; dsimp only [β]; rw [timeVaryingBeta_apply]; norm_num
  have hvStar_gt : 119 < gtSolutionSpeed β 3.7114 (xGo rL) (zGo rL) := by
    nlinarith [sq_nonneg (gtSolutionSpeed β 3.7114 (xGo rL) (zGo rL) - 119)]
  have hvG : frameLToG rL vL = WithLp.toLp 2 ![0, 0, -18] := by
    ext i; rw [frameLToG_apply]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, guidanceDCM_apply,
        guidanceBasisX_apply, guidanceBasisY_apply, guidanceBasisZ_apply, rL, vL]
  set vS := gtSolutionSpeed β 3.7114 (xGo rL) (zGo rL)
  set γS := gtSolutionAngle β (xGo rL) (zGo rL)
  have hvd_norm : ‖desiredVelG vS γS‖ = vS := by
    have hsq' : ‖desiredVelG vS γS‖ ^ 2 = vS ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_euclidean3]
      simp only [desiredVelG_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      calc
        vS * Real.cos γS * (vS * Real.cos γS) + 0 * 0 + vS * Real.sin γS * (vS * Real.sin γS) =
            vS ^ 2 * (Real.sin γS ^ 2 + Real.cos γS ^ 2) := by ring
        _ = vS ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    nlinarith [norm_nonneg (desiredVelG vS γS)]
  have hvG_norm : ‖frameLToG rL vL‖ = 18 := by
    have hsq' : ‖frameLToG rL vL‖ ^ 2 = 18 ^ 2 := by
      rw [hvG, ← real_inner_self_eq_norm_sq, inner_euclidean3]
      simp only [vec3_zero, vec3_one, vec3_two]; norm_num
    nlinarith [norm_nonneg (frameLToG rL vL)]
  linarith [norm_sub_norm_le (desiredVelG vS γS) (frameLToG rL vL)]

private lemma marsLander_an_bounds :
    let φ : ℝ := 4 * Real.pi / 180
    let rL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1500, 0, 200]
    let vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -18]
    let rp := glideSlopePredPoint rL vL φ
    let np := coneTangentNormal rp φ
    let s := planeSafetyDist rL rp np 5 0.1
    let an := normalAvoidAccel vL np (landerGravity 3.7114) s
    (0.75 : ℝ) * (13258 / 1905) < ‖an‖ ∧ ‖an‖ ≤ 13258 / 1905 := by
  dsimp only
  obtain ⟨hφ0, _, hsin_lt, hsin_gt, hcos_pos, hcos_lt, hcos_gt⟩ := marsLander_trig_bounds
  set φ : ℝ := 4 * Real.pi / 180
  set rL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1500, 0, 200]
  set vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -18]
  have hap : glideSlopeQuadCoeff vL φ = 324 * Real.cos φ ^ 2 := by
    rw [glideSlopeQuadCoeff_apply, inner_euclidean3]
    simp only [vL, vec3_zero, vec3_one, vec3_two, Real.cos_sq']; ring
  have hbp : glideSlopeLinCoeff rL vL φ = -3600 * Real.cos φ ^ 2 := by
    rw [glideSlopeLinCoeff_apply, inner_euclidean3]
    simp only [rL, vL, vec3_zero, vec3_one, vec3_two, Real.cos_sq']; ring
  have hcp : glideSlopeConstCoeff rL φ = 40000 * Real.cos φ ^ 2 - 2250000 * Real.sin φ ^ 2 := by
    rw [glideSlopeConstCoeff_apply, inner_euclidean3]
    simp only [rL, vec3_zero, vec3_one, vec3_two, Real.cos_sq']; ring
  have htp : glideSlopePredTime rL vL φ = 100 / 9 - (250 / 3) * (Real.sin φ / Real.cos φ) := by
    rw [glideSlopePredTime_apply, hap, hbp, hcp]
    have hdisc_eq : (-3600 * Real.cos φ ^ 2) ^ 2 -
        324 * Real.cos φ ^ 2 * (40000 * Real.cos φ ^ 2 - 2250000 * Real.sin φ ^ 2) =
        (27000 * Real.cos φ * Real.sin φ) ^ 2 := by ring
    rw [hdisc_eq, abs_of_nonneg (sq_nonneg _),
      Real.sqrt_sq (by positivity : 0 ≤ 27000 * Real.cos φ * Real.sin φ)]
    field_simp [hcos_pos.ne']; ring
  have hrp : glideSlopePredPoint rL vL φ =
      WithLp.toLp 2 ![-1500, 0, 1500 * (Real.sin φ / Real.cos φ)] := by
    ext i; rw [glideSlopePredPoint_apply, htp]; fin_cases i
    · simp [rL, vL]
    · simp [rL, vL]
    · change (![-1500, 0, 200] : Fin 3 → ℝ) 2 +
          (100 / 9 - 250 / 3 * (Real.sin φ / Real.cos φ)) * (![0, 0, -18] : Fin 3 → ℝ) 2 =
        (![-1500, 0, 1500 * (Real.sin φ / Real.cos φ)] : Fin 3 → ℝ) 2
      rw [vec3_two, vec3_two, vec3_two]; ring
  have hnp : coneTangentNormal (glideSlopePredPoint rL vL φ) φ =
      WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] := by
    rw [coneTangentNormal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hφ0.ne'), hrp]
    dsimp only; simp only [vec3_zero, vec3_one, vec3_two]
    have hrad_eq : ((-1500) ^ 2 + 0 ^ 2) * Real.sin φ ^ 4 +
        (1500 * (Real.sin φ / Real.cos φ)) ^ 2 * Real.cos φ ^ 4 =
        (1500 * Real.sin φ) ^ 2 := by
      have hcos_ne : Real.cos φ ≠ 0 := hcos_pos.ne'
      calc
        ((-1500) ^ 2 + 0 ^ 2) * Real.sin φ ^ 4 +
            (1500 * (Real.sin φ / Real.cos φ)) ^ 2 * Real.cos φ ^ 4 =
            1500 ^ 2 * Real.sin φ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
              field_simp [hcos_ne]; ring
        _ = (1500 * Real.sin φ) ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
    rw [hrad_eq, Real.sqrt_sq (by positivity : 0 ≤ 1500 * Real.sin φ)]
    ext i; fin_cases i
    · change (1 / (1500 * Real.sin φ)) *
          (![-(-1500) * Real.sin φ ^ 2, -0 * Real.sin φ ^ 2,
            1500 * (Real.sin φ / Real.cos φ) * Real.cos φ ^ 2] : Fin 3 → ℝ) 0 =
        (![Real.sin φ, 0, Real.cos φ] : Fin 3 → ℝ) 0
      rw [vec3_zero, vec3_zero]; field_simp [hcos_pos.ne']
    · simp
    · change (1 / (1500 * Real.sin φ)) *
          (![-(-1500) * Real.sin φ ^ 2, -0 * Real.sin φ ^ 2,
            1500 * (Real.sin φ / Real.cos φ) * Real.cos φ ^ 2] : Fin 3 → ℝ) 2 =
        (![Real.sin φ, 0, Real.cos φ] : Fin 3 → ℝ) 2
      rw [vec3_two, vec3_two]; field_simp [hcos_pos.ne']
  have hs_val : planeSafetyDist rL (glideSlopePredPoint rL vL φ)
      (coneTangentNormal (glideSlopePredPoint rL vL φ) φ) 5 0.1 =
      200 * Real.cos φ - 1500 * Real.sin φ - 5 := by
    rw [planeSafetyDist_apply, hnp, hrp, inner_euclidean3]
    simp only [rL, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two]
    have hinner : (-1500 - -1500) * Real.sin φ + (0 - 0) * 0 +
        (200 - 1500 * (Real.sin φ / Real.cos φ)) * Real.cos φ - 5 =
        200 * Real.cos φ - 1500 * Real.sin φ - 5 := by field_simp [hcos_pos.ne']; ring
    rw [hinner, max_eq_left]; linarith
  set s := planeSafetyDist rL (glideSlopePredPoint rL vL φ)
    (coneTangentNormal (glideSlopePredPoint rL vL φ) φ) 5 0.1
  set an := normalAvoidAccel vL (coneTangentNormal (glideSlopePredPoint rL vL φ) φ)
    (landerGravity 3.7114) s
  have hv_np : inner ℝ vL (coneTangentNormal (glideSlopePredPoint rL vL φ) φ) =
      -18 * Real.cos φ := by
    rw [hnp, inner_euclidean3]; simp only [vL, vec3_zero, vec3_one, vec3_two]; ring
  have hg_np : inner ℝ (landerGravity 3.7114)
      (coneTangentNormal (glideSlopePredPoint rL vL φ) φ) = -3.7114 * Real.cos φ := by
    rw [hnp, inner_euclidean3, landerGravity_def]; simp only [vec3_zero, vec3_one, vec3_two]; ring
  have han_eq : an = (-(-3.7114 * Real.cos φ) + (-18 * Real.cos φ) ^ 2 / (2 * s)) •
      WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] := by
    dsimp only [an]
    have hneg : inner ℝ vL (coneTangentNormal (glideSlopePredPoint rL vL φ) φ) < 0 := by linarith
    rw [normalAvoidAccel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hneg h), hv_np, hg_np, hnp]
  have han_norm : ‖an‖ = 3.7114 * Real.cos φ + (-18 * Real.cos φ) ^ 2 / (2 * s) := by
    have hcoeff_pos : 0 < 3.7114 * Real.cos φ + (-18 * Real.cos φ) ^ 2 / (2 * s) := by
      have hs_pos : 0 < s := by rw [hs_val]; linarith
      positivity
    have hunit : ‖(WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inner_euclidean3]
        simp only [vec3_zero, vec3_one, vec3_two]; linarith [Real.sin_sq_add_cos_sq φ]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sin φ, 0, Real.cos φ] :
        EuclideanSpace ℝ (Fin 3))]
    rw [han_eq, norm_smul, hunit, mul_one, Real.norm_of_nonneg] <;> linarith
  rw [han_norm, hs_val]
  have hs_gt : 59 < 200 * Real.cos φ - 1500 * Real.sin φ - 5 := by linarith
  have hs_lt : 200 * Real.cos φ - 1500 * Real.sin φ - 5 < 195 / 2 := by linarith
  have hnum_gt : (18 * (995 / 1000 : ℝ)) ^ 2 < (-18 * Real.cos φ) ^ 2 := by nlinarith
  have hnum_lt : (-18 * Real.cos φ) ^ 2 ≤ 18 ^ 2 := by nlinarith
  have hdiv_gt : (18 * (995 / 1000 : ℝ)) ^ 2 / (2 * (195 / 2)) <
      (-18 * Real.cos φ) ^ 2 / (2 * (200 * Real.cos φ - 1500 * Real.sin φ - 5)) :=
    lt_trans (div_lt_div_of_pos_right hnum_gt (by norm_num))
      (div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith))
  have hdiv_lt : (-18 * Real.cos φ) ^ 2 / (2 * (200 * Real.cos φ - 1500 * Real.sin φ - 5)) ≤
      18 ^ 2 / (2 * 59) :=
    le_trans (div_le_div_of_nonneg_right hnum_lt (by linarith))
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  constructor <;> linarith

/-- Non-vacuity witness instantiating `guidanceStep` on the nominal Mars powered-descent
lander and control parameters (`g = 3.7114`, `m = 1905`, `T_max = 13258`, `T_min = 4971.8`,
`c = 1965`, `k = 2.4`, `C_β = 0.95`, `C_e = 20`, `δ = 5`, `C_over = 0.95`, `C_under = 0.75`,
`φ = 4 π / 180`), verifying `1 < β`, active collision avoidance `a_col^L ≠ 0`, and actuator
bounds `T_min / m ≤ ‖u^L‖ ≤ T_max / m`. -/
theorem marsLander_guidanceStep_witness :
    let g : ℝ := 3.7114
    let m : ℝ := 1905
    let tMax : ℝ := 13258
    let tMin : ℝ := 4971.8
    let c : ℝ := 1965
    let k : ℝ := 2.4
    let cBeta : ℝ := 0.95
    let cE : ℝ := 20
    let δ : ℝ := 5
    let ε : ℝ := 0.1
    let cOver : ℝ := 0.95
    let cUnder : ℝ := 0.75
    let φ : ℝ := 4 * Real.pi / 180
    let rL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1500, 0, 200]
    let vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -18]
    let out := guidanceStep rL vL g m tMax tMin c k cBeta cE δ ε cOver cUnder φ
    1 < out.beta ∧ out.aColL ≠ 0 ∧ tMin / m ≤ ‖out.uL‖ ∧ ‖out.uL‖ ≤ tMax / m := by
  dsimp only; rw [guidanceStep_def]; dsimp only
  have hbeta : 1 < timeVaryingBeta 0.95 13258 1905 3.7114 := by
    rw [timeVaryingBeta_apply]; norm_num
  have heG := marsLander_eG_norm_ge; dsimp only at heG
  have han := marsLander_an_bounds; dsimp only at han
  set rL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1500, 0, 200]
  set vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -18]
  set φ : ℝ := 4 * Real.pi / 180
  set rp := glideSlopePredPoint rL vL φ
  set np := coneTangentNormal rp φ
  set s := planeSafetyDist rL rp np 5 0.1
  set an := normalAvoidAccel vL np (landerGravity 3.7114) s
  generalize heGVar : desiredVelG _ _ - frameLToG rL vL = eG at heG ⊢
  generalize haTrkVar : frameGToL rL _ = aTrkL
  have haCol_ne : collisionAvoidCmd eG aTrkL an 20 0.75 0.95 13258 1905 ≠ 0 := by
    rw [collisionAvoidCmd_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_lt_of_ge heG)),
      collisionAvoidAccel_apply]
    have hsig_pos : 0 < linearSigmoid ‖an‖ (0.75 * (13258 / 1905)) (0.95 * (13258 / 1905)) := by
      rw [linearSigmoid_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge han.1.le))]
      split_ifs
      · exact zero_lt_one
      · exact div_pos (sub_pos.mpr han.1) (by norm_num)
    have han_ne : an ≠ 0 := by intro h0; rw [h0, norm_zero] at han; linarith [han.1]
    exact smul_ne_zero hsig_pos.ne' han_ne
  have haCol_bound : ‖collisionAvoidCmd eG aTrkL an 20 0.75 0.95 13258 1905‖ ≤ 13258 / 1905 :=
    (norm_collisionAvoidCmd_le _ _ _ (by norm_num) (by norm_num) (by norm_num)).trans han.2
  have hub := totalThrustAccel_norm_bounds (collisionAvoidCmd eG aTrkL an 20 0.75 0.95 13258 1905)
    aTrkL (tMin := 4971.8) (by norm_num) (by norm_num) (by norm_num) haCol_bound (Or.inl haCol_ne)
  exact ⟨hbeta, haCol_ne, hub.1, hub.2⟩

end GuidanceLawSummary

end Papers.arxiv_2409_01465
