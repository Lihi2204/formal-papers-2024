module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.BondiGeodesicBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Radial Axis Transmission, Backward Grönwall Velocity Limit, and Null Escape

Establishes the center-crossing velocity transmission law across `r = 0`, the uniform
`O(r) + O(|r'|)` radial acceleration bound for radial Bondi–Sachs geodesics, strict negativity
`v_in 1 < 0` of incoming radial velocities reaching `r = 0` via backward Grönwall, and outgoing
radial null escape from `r = 0`, inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `transmitAxisVel`, `transmitAxisVel_def`, `transmitAxisVel_preserves`
- `radial_r_second_deriv_bound`, `radial_incoming_vel_limit_neg`, `radial_null_axis_escape`

## Source correspondence

Supports Section 1 (`\eqref{me}`) and Section 3 (lines 856–861, future causal geodesic
completeness in Theorem `\ref{M}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Center-crossing velocity transmission across `r = 0` -/

/-- Outgoing radial velocity transmitted across `r = 0` under the local Minkowski metric:
`v_out = ![v_in 0 + 2 * v_in 1 / g(u, 0), -v_in 1, 0, 0]`. -/
noncomputable def transmitAxisVel (g : ℝ → ℝ → ℝ) (u : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v 0 + 2 * v 1 / g u 0, -v 1, 0, 0]

/-- Unconditional defining equation for `transmitAxisVel`. -/
theorem transmitAxisVel_def (g : ℝ → ℝ → ℝ) (u : ℝ) (v : Fin 4 → ℝ) :
    transmitAxisVel g u v = ![v 0 + 2 * v 1 / g u 0, -v 1, 0, 0] := by rfl

/-- Conservation of `IsFutureCausalBondiVec`, `bondiQuadraticForm`, and `geoK` across the
center-crossing transmission `transmitAxisVel` at `r = 0`. -/
theorem transmitAxisVel_preserves {g q : ℝ → ℝ → ℝ} {u θ ψ : ℝ} {v : Fin 4 → ℝ}
    (hg : 0 < g u 0) (hq : q u 0 = g u 0) (hv2 : v 2 = 0) (hv3 : v 3 = 0)
    (hv1 : v 1 < 0) (hY : 0 ≤ q u 0 * v 0 + 2 * v 1)
    (_hE : bondiQuadraticForm g q ![u, 0, θ, ψ] v ≤ 0) :
    let v_out := transmitAxisVel g u v
    0 ≤ v_out 0 ∧
      (bondiQuadraticForm g q ![u, 0, θ, ψ] v = 0 ↔ v_out 0 = 0) ∧
      (bondiQuadraticForm g q ![u, 0, θ, ψ] v < 0 ↔ 0 < v_out 0) ∧
      v_out 1 = -v 1 ∧ 0 < v_out 1 ∧ v_out 2 = 0 ∧ v_out 3 = 0 ∧
      IsFutureCausalBondiVec g q ![u, 0, θ, ψ] v_out ∧
      bondiQuadraticForm g q ![u, 0, θ, ψ] v_out = bondiQuadraticForm g q ![u, 0, θ, ψ] v ∧
      g u 0 * (q u 0 * v_out 0 + v_out 1) = g u 0 * (q u 0 * v 0 + v 1) := by
  intro v_out
  have hq_pos : 0 < q u 0 := hq ▸ hg
  have hv0_pos : 0 < v 0 := by
    by_contra hle; push Not at hle
    have h1 : q u 0 * v 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq_pos.le hle
    linarith
  have hv_out0_eq : v_out 0 = (q u 0 * v 0 + 2 * v 1) / g u 0 := by
    dsimp only [v_out, transmitAxisVel]
    simp only [Matrix.cons_val_zero, hq]; field_simp [hg.ne']
  have hv_out0_nn : 0 ≤ v_out 0 := hv_out0_eq ▸ div_nonneg hY hg.le
  have hE_in : bondiQuadraticForm g q ![u, 0, θ, ψ] v =
      -(g u 0) ^ 2 * v 0 * v_out 0 := by
    rw [bondiQuadraticForm_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv2, hv3,
      zero_pow two_ne_zero, mul_zero, add_zero]
    dsimp only [v_out, transmitAxisVel]
    simp only [Matrix.cons_val_zero, hq]; field_simp [hg.ne']; ring
  have hE_eq : bondiQuadraticForm g q ![u, 0, θ, ψ] v_out =
      bondiQuadraticForm g q ![u, 0, θ, ψ] v := by
    rw [bondiQuadraticForm_apply, bondiQuadraticForm_apply]
    dsimp only [v_out, transmitAxisVel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hv2, hv3,
      zero_pow two_ne_zero, mul_zero, add_zero, hq]
    field_simp [hg.ne']; ring
  have hK_eq : g u 0 * (q u 0 * v_out 0 + v_out 1) = g u 0 * (q u 0 * v 0 + v 1) := by
    dsimp only [v_out, transmitAxisVel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq]
    field_simp [hg.ne']; ring
  have hY_out : q u 0 * v_out 0 + 2 * v_out 1 = g u 0 * v 0 := by
    dsimp only [v_out, transmitAxisVel]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq]
    field_simp [hg.ne']; ring
  have hv_out1_pos : 0 < v_out 1 := by
    dsimp only [v_out, transmitAxisVel]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  have hv_out_ne : v_out ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 1
    simp [v_out, transmitAxisVel] at h1
    linarith
  have hfc_out : IsFutureCausalBondiVec g q ![u, 0, θ, ψ] v_out := by
    rw [isFutureCausalBondiVec_iff]
    refine ⟨hE_eq ▸ _hE, hv_out0_nn, ?_, hv_out_ne⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hY_out]
    exact mul_nonneg hg.le hv0_pos.le
  have hg2v_pos : 0 < (g u 0) ^ 2 * v 0 := mul_pos (sq_pos_of_pos hg) hv0_pos
  refine ⟨hv_out0_nn, ?_, ?_, rfl, hv_out1_pos, rfl, rfl, hfc_out, hE_eq, hK_eq⟩
  · rw [hE_in]
    constructor
    · intro h0
      have heq : (g u 0) ^ 2 * v 0 * v_out 0 = 0 := by linarith
      exact (mul_eq_zero.mp heq).resolve_left hg2v_pos.ne'
    · intro hv0
      rw [hv0, mul_zero]
  · rw [hE_in]
    constructor
    · intro hlt
      have hpos : 0 < (g u 0) ^ 2 * v 0 * v_out 0 := by linarith
      exact pos_of_mul_pos_right hpos hg2v_pos.le
    · intro hpos
      nlinarith

/-! ### Uniform radial acceleration bound and backward Grönwall `v_in 1 < 0` -/

/-- Uniform linear-in-`(r, |r'|)` bound `|r''(s)| ≤ A * r(s) + B * |r'(s)|` for any radial
Bondi–Sachs geodesic with bounded `(u', r')` velocities. -/
theorem radial_r_second_deriv_bound {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {V_max : ℝ} (hV : 0 ≤ V_max) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ {J : Set ℝ} {γ : ℝ → Fin 4 → ℝ},
      IsBondiGeodesicOn (metricG h) (metricQ h) γ J →
      ∀ s ∈ J, 0 ≤ γ s 0 → 0 < γ s 1 →
      |deriv γ s 0| ≤ V_max → |deriv γ s 1| ≤ V_max →
      deriv γ s 2 = 0 → deriv γ s 3 = 0 →
      |deriv (deriv γ) s 1| ≤ A * γ s 1 + B * |deriv γ s 1| := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  obtain ⟨_, _, hgu_qu, L_gu, hL_gu, hdiff_u⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  let c := 5 / (ε * (1 - ε))
  let C_gr := 4 * Real.pi * c ^ 2 * xNorm ε h ^ 2
  let C_Δ := (1 + c) * xNorm ε h / 2 * (1 + 2 / ε)
  let C_gu := 8 * Real.pi * c * xNorm ε h * C_Δ / (1 + ε)
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁
  have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCgr_nn : 0 ≤ C_gr := by dsimp only [C_gr, c]; positivity
  have hCgu_nn : 0 ≤ C_gu := by dsimp only [C_gu, C_Δ, c]; positivity
  let A₀ := (max C_gr 1 * C_gu + L_gu + 2 * C_gr) / (2 * k)
  let A := A₀ * V_max ^ 2
  let B := (3 * C_gr / k) * V_max
  have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
  refine ⟨A, by dsimp only [A]; positivity, B, by dsimp only [B]; positivity, ?_⟩
  intro J γ hγ s hs hu_nn hr_pos hu'_bd hr'_bd hv2 hv3
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh hu_nn hr_pos.le
  have hg_pos : 0 < g (γ s 0) (γ s 1) := hk_pos.trans_le hbd.1
  have hq_pos : 0 < q (γ s 0) (γ s 1) := hk_pos.trans_le hbd.2.2.1
  have hrad := metricG_and_metricQ_radial_bounds hε₀ hε₁ hh hu_nn hr_pos.le
  have hguq := hgu_qu (γ s 0) hu_nn (γ s 1) hr_pos.le
  have hdu_diff := hdiff_u (γ s 0) hu_nn (γ s 1) hr_pos.le
  let u := γ s 0; let r := γ s 1
  let gu := derivWithin (fun u' ↦ g u' r) (Ici 0) u
  let gr := derivWithin (g u) (Ici 0) r
  let qu := derivWithin (fun u' ↦ q u' r) (Ici 0) u
  let qr := derivWithin (q u) (Ici 0) r
  have h1u : 1 ≤ (1 + u) ^ (1 + 2 * ε) := Real.one_le_rpow (by linarith) (by positivity)
  have hgu_abs : |gu| ≤ C_gu := by
    refine hguq.1.trans ((div_le_div_of_nonneg_left
      (mul_nonneg hCgu_nn (metricG_pos h u r).le) zero_lt_one h1u).trans ?_)
    rw [div_one]; exact mul_le_of_le_one_right hCgu_nn hbd.2.1
  have hgq_abs : |g u r - q u r| ≤ max C_gr 1 * r := by
    rw [abs_of_nonneg hrad.2.1]
    rcases le_or_gt r 1 with hr1 | hr1
    · exact hrad.2.2.1.trans (mul_le_mul (le_max_left _ _)
        (by nlinarith [hr_pos, hr1] : r ^ 2 ≤ r) (sq_nonneg _) (by positivity))
    · have hgq_le1 : g u r - q u r ≤ 1 := by linarith [hbd.2.1, hk_pos, hbd.2.2.1]
      exact hgq_le1.trans (by nlinarith [le_max_right C_gr 1, hr1])
  have hqu_gu : |qu - gu| ≤ L_gu * r := hdu_diff
  have hgr_r : |gr| ≤ C_gr * r := by rw [abs_of_nonneg hrad.2.2.2.1]; exact hrad.2.2.2.2.2.1
  have hqr_r : |qr| ≤ C_gr * r := by
    rw [abs_of_nonneg hrad.2.2.2.2.2.2.1]; exact hrad.2.2.2.2.2.2.2.2
  have hgr_c : |gr| ≤ C_gr := by
    rw [abs_of_nonneg hrad.2.2.2.1]
    refine hrad.2.2.2.2.1.trans ((div_le_div_of_nonneg_left
      (mul_nonneg hCgr_nn (metricG_pos h u r).le) zero_lt_one h1u).trans ?_)
    rw [div_one]; exact mul_le_of_le_one_right hCgr_nn hbd.2.1
  have hqr_c : |qr| ≤ C_gr := by
    rw [abs_of_nonneg hrad.2.2.2.2.2.2.1]
    refine hrad.2.2.2.2.2.2.2.1.trans ((div_le_div_of_nonneg_left hCgr_nn zero_lt_one h1u).trans ?_)
    rw [div_one]
  have hd1 : deriv (deriv γ) s 1 = -((1 / (2 * g u r)) *
      ((g u r - q u r) * gu + g u r * (qu - gu) + q u r * (q u r * gr + g u r * qr)) *
        (deriv γ s 0) ^ 2 +
      ((q u r * gr + g u r * qr) / g u r) * deriv γ s 0 * deriv γ s 1 +
      (gr / g u r) * (deriv γ s 1) ^ 2) := by
    have heq := eq_neg_of_add_eq_zero_left (((isBondiGeodesicOn_iff _ _ _ _).mp hγ).2.2.2 s hs 1)
    simp only [Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def, bondiPartialMetric_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.zero_apply] at heq
    rw [hv2, hv3] at heq
    dsimp only [u, r, gu, gr, qu, qr]
    rw [heq]; field_simp [hg_pos.ne']; ring
  have hterm0 : |(1 / (2 * g u r)) *
      ((g u r - q u r) * gu + g u r * (qu - gu) + q u r * (q u r * gr + g u r * qr)) *
      (deriv γ s 0) ^ 2| ≤ A * r := by
    have hinv : |1 / (2 * g u r)| ≤ 1 / (2 * k) := by
      rw [abs_of_pos (div_pos one_pos (mul_pos two_pos hg_pos))]
      exact div_le_div_of_nonneg_left zero_le_one (mul_pos two_pos hk_pos)
        (mul_le_mul_of_nonneg_left hbd.1 zero_le_two)
    have hnum : |(g u r - q u r) * gu + g u r * (qu - gu) + q u r * (q u r * gr + g u r * qr)| ≤
        (max C_gr 1 * C_gu + L_gu + 2 * C_gr) * r := by
      have ha : |(g u r - q u r) * gu| ≤ max C_gr 1 * r * C_gu := by
        rw [abs_mul]; exact mul_le_mul hgq_abs hgu_abs (abs_nonneg _) (by positivity)
      have hb : |g u r * (qu - gu)| ≤ 1 * (L_gu * r) := by
        rw [abs_mul, abs_of_pos hg_pos]
        exact mul_le_mul hbd.2.1 hqu_gu (abs_nonneg _) zero_le_one
      have hc : |q u r * (q u r * gr + g u r * qr)| ≤ 1 * (1 * (C_gr * r) + 1 * (C_gr * r)) := by
        rw [abs_mul, abs_of_pos hq_pos]
        refine mul_le_mul hbd.2.2.2 ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (abs_nonneg _) zero_le_one
        · rw [abs_mul, abs_of_pos hq_pos]
          exact mul_le_mul hbd.2.2.2 hgr_r (abs_nonneg _) zero_le_one
        · rw [abs_mul, abs_of_pos hg_pos]
          exact mul_le_mul hbd.2.1 hqr_r (abs_nonneg _) zero_le_one
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb))
        hc)).trans_eq (by ring)
    have hcoef : |(1 / (2 * g u r)) *
        ((g u r - q u r) * gu + g u r * (qu - gu) + q u r * (q u r * gr + g u r * qr))| ≤
        A₀ * r := by
      rw [abs_mul]
      exact (mul_le_mul hinv hnum (abs_nonneg _) (by positivity)).trans_eq (by dsimp [A₀]; ring)
    have hsq0 : (deriv γ s 0) ^ 2 ≤ V_max ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu'_bd 2
    rw [abs_mul, abs_of_nonneg (sq_nonneg (deriv γ s 0))]
    exact (mul_le_mul hcoef hsq0 (sq_nonneg _) (by positivity)).trans_eq (by dsimp [A]; ring)
  have hterm1 : |((q u r * gr + g u r * qr) / g u r) * deriv γ s 0 * deriv γ s 1| ≤
      ((2 * C_gr / k) * V_max) * |deriv γ s 1| := by
    have hnum : |q u r * gr + g u r * qr| ≤ 2 * C_gr := by
      refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul C_gr).symm)
      · rw [abs_mul, abs_of_pos hq_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) hbd.2.2.2).trans hgr_c
      · rw [abs_mul, abs_of_pos hg_pos]
        exact (mul_le_of_le_one_left (abs_nonneg _) hbd.2.1).trans hqr_c
    have hdiv : |(q u r * gr + g u r * qr) / g u r| ≤ 2 * C_gr / k := by
      rw [abs_div, abs_of_pos hg_pos]
      exact div_le_div₀ (by positivity) hnum hk_pos hbd.1
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hdiv hu'_bd (abs_nonneg _) (by positivity))
      (abs_nonneg _)
  have hterm2 : |(gr / g u r) * (deriv γ s 1) ^ 2| ≤ ((C_gr / k) * V_max) * |deriv γ s 1| := by
    have hdiv : |gr / g u r| ≤ C_gr / k := by
      rw [abs_div, abs_of_pos hg_pos]
      exact div_le_div₀ hCgr_nn hgr_c hk_pos hbd.1
    rw [abs_mul, abs_pow, sq]
    exact (mul_le_mul hdiv (mul_le_mul_of_nonneg_right hr'_bd (abs_nonneg _))
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [hd1, abs_neg]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hterm0 hterm1))
    hterm2)).trans_eq (by dsimp [B]; ring)

/-- Backward Grönwall strict incoming-velocity sign: any bounded-velocity radial geodesic on
`(a, b)` hitting `r(b) = 0` with left derivative limit `v_in` satisfies `v_in 1 < 0`. -/
theorem radial_incoming_vel_limit_neg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {a b V_max : ℝ} (hab : a < b) (hV : 0 ≤ V_max)
    {γ : ℝ → Fin 4 → ℝ} (hγ : IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ioo a b))
    (hdom : ∀ s ∈ Ioo a b, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
      |deriv γ s 0| ≤ V_max ∧ |deriv γ s 1| ≤ V_max ∧ deriv γ s 2 = 0 ∧ deriv γ s 3 = 0)
    (hcont_b : ContinuousWithinAt (fun s ↦ γ s 1) (Iic b) b) (hb_r : γ b 1 = 0)
    {v_in : Fin 4 → ℝ} (hd_in : HasDerivWithinAt γ v_in (Iic b) b)
    (hlim_in : Tendsto (deriv γ) (𝓝[<] b) (𝓝 v_in)) :
    v_in 1 < 0 := by
  obtain ⟨A, hA, B, hB, hacc⟩ := radial_r_second_deriv_bound hε₀ hε₁ hh hsol hV
  let M : ℝ := 1 + A + 2 * B
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  let E : ℝ → ℝ := fun s ↦ (γ s 1) ^ 2 + (deriv γ s 1) ^ 2
  let Φ : ℝ → ℝ := fun s ↦ E s * Real.exp (M * s)
  have hdiff_on : ∀ s ∈ Ioo a b,
      HasDerivAt E (2 * γ s 1 * deriv γ s 1 + 2 * deriv γ s 1 * deriv (deriv γ) s 1) s :=
    fun s hs ↦ by
      obtain ⟨_, _, hdiff, _⟩ := (isBondiGeodesicOn_iff _ _ _ _).mp hγ
      have hd1 := (hasDerivAt_pi.mp (hdiff s hs).1.hasDerivAt) 1
      have hd2 := (hasDerivAt_pi.mp (hdiff s hs).2.hasDerivAt) 1
      exact ((hd1.fun_pow 2).fun_add (hd2.fun_pow 2)).congr_deriv (by ring)
  have hΦ_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt Φ ((2 * γ s 1 * deriv γ s 1 + 2 * deriv γ s 1 * deriv (deriv γ) s 1 +
        M * E s) * Real.exp (M * s)) s := fun s hs ↦ by
    refine ((hdiff_on s hs).fun_mul (((hasDerivAt_id' s).const_mul M).exp)).congr_deriv ?_
    ring
  have hΦ_mono : MonotoneOn Φ (Ico m b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico m b)
      (fun s hs ↦ (hΦ_deriv s ⟨ham.trans_le hs.1, hs.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ico] at hs
        exact (hΦ_deriv s ⟨ham.trans hs.1, hs.2⟩).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ico] at hs
    have hs_ab : s ∈ Ioo a b := ⟨ham.trans hs.1, hs.2⟩
    have hdm := hdom s hs_ab
    have hdd := hacc hγ s hs_ab hdm.1 hdm.2.1 hdm.2.2.1 hdm.2.2.2.1 hdm.2.2.2.2.1 hdm.2.2.2.2.2
    rw [(hΦ_deriv s hs_ab).deriv]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hr1 : 2 * γ s 1 * |deriv γ s 1| ≤ E s := by
      dsimp only [E]; nlinarith [sq_nonneg (γ s 1 - |deriv γ s 1|), sq_abs (deriv γ s 1)]
    have habs_lin : |2 * γ s 1 * deriv γ s 1 + 2 * deriv γ s 1 * deriv (deriv γ) s 1| ≤
        M * E s := by
      have h1 : |2 * γ s 1 * deriv γ s 1| ≤ 2 * γ s 1 * |deriv γ s 1| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hdm.2.1]
      have h2 : |2 * deriv γ s 1 * deriv (deriv γ) s 1| ≤
          2 * A * (γ s 1 * |deriv γ s 1|) + 2 * B * (deriv γ s 1) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |deriv γ s 1| * |deriv (deriv γ) s 1|
            ≤ 2 * |deriv γ s 1| * (A * γ s 1 + B * |deriv γ s 1|) :=
              mul_le_mul_of_nonneg_left hdd (by positivity)
          _ = 2 * A * (γ s 1 * |deriv γ s 1|) + 2 * B * |deriv γ s 1| ^ 2 := by ring
          _ = 2 * A * (γ s 1 * |deriv γ s 1|) + 2 * B * (deriv γ s 1) ^ 2 := by
              rw [sq_abs]
      have h3 : 2 * A * (γ s 1 * |deriv γ s 1|) ≤ A * E s := by
        calc 2 * A * (γ s 1 * |deriv γ s 1|)
            = A * (2 * γ s 1 * |deriv γ s 1|) := by ring
          _ ≤ A * E s := mul_le_mul_of_nonneg_left hr1 hA
      have h4 : 2 * B * (deriv γ s 1) ^ 2 ≤ 2 * B * E s := by
        dsimp only [E]; nlinarith [sq_nonneg (γ s 1), hB]
      calc |2 * γ s 1 * deriv γ s 1 + 2 * deriv γ s 1 * deriv (deriv γ) s 1|
          ≤ |2 * γ s 1 * deriv γ s 1| + |2 * deriv γ s 1 * deriv (deriv γ) s 1| := abs_add_le _ _
        _ ≤ E s + (A * E s + 2 * B * E s) := add_le_add (h1.trans hr1) (h2.trans (add_le_add h3 h4))
        _ = M * E s := by dsimp [M]; ring
    linarith [neg_abs_le (2 * γ s 1 * deriv γ s 1 + 2 * deriv γ s 1 * deriv (deriv γ) s 1)]
  have hΦm_pos : 0 < Φ m := by
    have hm_ab : m ∈ Ioo a b := ⟨ham, hmb⟩
    have hm_r := (hdom m hm_ab).2.1
    exact mul_pos (by dsimp [E]; positivity) (Real.exp_pos _)
  have hΦ_tend : Tendsto Φ (𝓝[<] b) (𝓝 ((0 ^ 2 + (v_in 1) ^ 2) * Real.exp (M * b))) := by
    have hr_lt : Tendsto (fun s ↦ γ s 1) (𝓝[<] b) (𝓝 0) := by
      simpa [hb_r] using hcont_b.tendsto.mono_left (nhdsWithin_mono b Iio_subset_Iic_self)
    have hv_lt : Tendsto (fun s ↦ deriv γ s 1) (𝓝[<] b) (𝓝 (v_in 1)) :=
      (continuous_apply 1).continuousAt.tendsto.comp hlim_in
    have hexp : Tendsto (fun s ↦ Real.exp (M * s)) (𝓝[<] b) (𝓝 (Real.exp (M * b))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hr_lt.pow 2).add (hv_lt.pow 2)).mul hexp
  have hle_lim : Φ m ≤ (0 ^ 2 + (v_in 1) ^ 2) * Real.exp (M * b) := by
    refine ge_of_tendsto hΦ_tend (eventually_of_mem (Ico_mem_nhdsLT hmb) fun s hs ↦ ?_)
    exact hΦ_mono ⟨le_rfl, hmb⟩ hs hs.1
  have hvin_ne : v_in 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, add_zero, zero_mul] at hle_lim
    linarith
  have hvin_le : v_in 1 ≤ 0 := by
    have hd1 : HasDerivWithinAt (fun s ↦ γ s 1) (v_in 1) (Iic b) b :=
      (hasDerivWithinAt_pi.mp hd_in) 1
    have htend : Tendsto (slope (fun s ↦ γ s 1) b) (𝓝[<] b) (𝓝 (v_in 1)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd1).mono_left
        (nhdsWithin_mono b fun _ hx ↦ ⟨hx.le, hx.ne⟩)
    refine le_of_tendsto htend (eventually_of_mem (Ico_mem_nhdsLT hmb) fun s hs ↦ ?_)
    rw [slope_def_field, hb_r, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hdom s ⟨ham.trans_le hs.1, hs.2⟩).2.1.le
      (sub_nonpos.mpr hs.2.le)
  exact lt_of_le_of_ne hvin_le hvin_ne

/-! ### Outgoing radial null escape from `r = 0` (`v_out 0 = 0`, `v_out 1 > 0`) -/

/-- Global future outgoing radial null Bondi–Sachs geodesic starting from `(u₀, 0, θ₀, ψ₀)` at
affine parameter `s₀` with outgoing radial velocity `![0, v₁, 0, 0]` (`v₁ > 0`). -/
theorem radial_null_axis_escape {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {u₀ v₁ : ℝ} (hu₀ : 0 ≤ u₀) (hv₁ : 0 < v₁) (θ₀ ψ₀ s₀ : ℝ) :
    ∃ γ_out : ℝ → Fin 4 → ℝ, γ_out s₀ = ![u₀, 0, θ₀, ψ₀] ∧
      ContinuousOn γ_out (Ici s₀) ∧
      HasDerivWithinAt γ_out ![0, v₁, 0, 0] (Ici s₀) s₀ ∧
      Tendsto (deriv γ_out) (𝓝[>] s₀) (𝓝 ![0, v₁, 0, 0]) ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ_out (Ioi s₀) ∧
      ∀ s > s₀, γ_out s 0 = u₀ ∧ 0 < γ_out s 1 ∧
        γ_out s 2 = θ₀ ∧ γ_out s 3 = ψ₀ ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ_out s) (deriv γ_out s) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  obtain ⟨hg_c1, _, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  let c_out := g u₀ 0 * v₁
  have hc_pos : 0 < c_out := mul_pos (hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh hu₀
    le_rfl).1) hv₁
  let f_out : ℝ → ℝ → ℝ := fun _ r ↦ c_out / g u₀ (max 0 r)
  have hf_cont : Continuous (Function.uncurry f_out) :=
    continuous_const.div (hg_c1.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.max continuous_snd))
      fun _ ↦ ⟨hu₀, le_max_left _ _⟩) fun _ ↦ (metricG_pos h _ _).ne'
  have hf_bd : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ r, ‖f_out t r‖ ≤ L := fun _ _ ↦
    ⟨c_out / k, by positivity, fun _ _ r ↦ by
      have hlb := (metricG_and_metricQ_bounds hε₀ hε₁ hh hu₀ (le_max_left 0 r)).1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hc_pos, abs_of_pos (hk_pos.trans_le hlb)]
      exact div_le_div_of_nonneg_left hc_pos.le hk_pos hlb⟩
  obtain ⟨r_out, hr0, hrd⟩ := exists_global_peano_on_Ioi hf_cont hf_bd 0
  have hr_mono : MonotoneOn r_out (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hrd t (lt_of_lt_of_le (by norm_num) (mem_Ici.mp ht))
        ).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hrd t (lt_trans (by norm_num)
          (mem_Ioi.mp ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hrd t (lt_trans (by norm_num) (mem_Ioi.mp ht))).deriv]
        exact div_nonneg hc_pos.le (metricG_pos h _ _).le
  have hr_nn : ∀ τ ≥ 0, 0 ≤ r_out τ := fun τ hτ ↦
    hr0 ▸ hr_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hτ) hτ
  have hr_pos : ∀ τ > 0, 0 < r_out τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle
    have hrz : r_out τ = 0 := le_antisymm hle (hr_nn τ hτ.le)
    have hconst : ∀ t ∈ Icc 0 τ, r_out t = 0 := fun t ht ↦
      le_antisymm (hrz ▸ hr_mono (mem_Ici.mpr ht.1) (mem_Ici.mpr hτ.le) ht.2) (hr_nn t ht.1)
    have hd0 : deriv r_out (τ / 2) = 0 := by
      have hev : r_out =ᶠ[𝓝 (τ / 2)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (by linarith : 0 < τ / 2)
          (by linarith : τ / 2 < τ)] with t ht
        exact hconst t ⟨ht.1.le, ht.2.le⟩
      exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const _ _)).deriv
    have hd_pos : 0 < deriv r_out (τ / 2) := by
      rw [(hrd (τ / 2) (mem_Ioi.mpr (by linarith))).deriv]
      exact div_pos hc_pos (metricG_pos h _ _)
    exact hd_pos.ne' hd0
  let γ_half : ℝ → Fin 4 → ℝ := fun τ ↦ ![u₀, r_out τ, θ₀, ψ₀]
  have hγ_d : ∀ τ > 0, HasDerivAt γ_half ![0, c_out / g u₀ (r_out τ), 0, 0] τ := fun τ hτ ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasDerivAt_const τ _
    · simpa [γ_half, f_out, max_eq_right (hr_nn τ hτ.le)] using hrd τ (lt_trans (by norm_num) hτ)
    · exact hasDerivAt_const τ _
    · exact hasDerivAt_const τ _
  have hderiv_eq : ∀ τ > 0, deriv γ_half τ = ![0, c_out / g u₀ (r_out τ), 0, 0] :=
    fun τ hτ ↦ (hγ_d τ hτ).deriv
  have hr_d2 : ∀ τ > 0, HasDerivAt (fun t ↦ c_out / g u₀ (r_out t))
      (-c_out * (derivWithin (g u₀) (Ici 0) (r_out τ) * (c_out / g u₀ (r_out τ))) /
        g u₀ (r_out τ) ^ 2) τ := fun τ hτ ↦ by
    have hmem : ∀ᶠ t in 𝓝 τ, u₀ ∈ Ici (0 : ℝ) ∧ r_out t ∈ Ici (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hτ] with t ht; exact ⟨hu₀, hr_nn t (mem_Ioi.mp ht).le⟩
    have hr_dt : HasDerivAt r_out (c_out / g u₀ (r_out τ)) τ := by
      simpa [f_out, max_eq_right (hr_nn τ hτ.le)] using hrd τ (lt_trans (by norm_num) hτ)
    have hdg := hasDerivAt_comp_uncurry_Ici hg_c1 (hasDerivAt_const τ _) hr_dt hmem
    have hdg' : HasDerivAt (fun t ↦ g u₀ (r_out t))
        (derivWithin (g u₀) (Ici 0) (r_out τ) * (c_out / g u₀ (r_out τ))) τ :=
      hdg.congr_deriv (by rw [mul_zero, zero_add])
    refine ((hdg'.inv (metricG_pos h _ _).ne').const_mul c_out).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
    ring
  have hgeo_half : IsBondiGeodesicOn g q γ_half (Ioi 0) := by
    rw [isBondiGeodesicOn_iff]
    refine ⟨fun τ hτ ↦ (hr_pos τ (mem_Ioi.mp hτ)).ne',
      fun τ hτ _ ↦ by rw [hderiv_eq τ hτ]; rfl, fun τ hτ ↦ ?_, fun τ hτ lam ↦ ?_⟩
    · have h_ev : deriv γ_half =ᶠ[𝓝 τ] fun t ↦ ![0, c_out / g u₀ (r_out t), 0, 0] := by
        filter_upwards [Ioi_mem_nhds hτ] with t ht; exact hderiv_eq t ht
      have h_hd : HasDerivAt (fun t ↦ ![0, c_out / g u₀ (r_out t), 0, 0])
          ![0, -c_out * (derivWithin (g u₀) (Ici 0) (r_out τ) * (c_out / g u₀ (r_out τ))) /
            g u₀ (r_out τ) ^ 2, 0, 0] τ := by
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        fin_cases i <;> [exact hasDerivAt_const τ 0; exact hr_d2 τ hτ;
          exact hasDerivAt_const τ 0; exact hasDerivAt_const τ 0]
      exact ⟨(hγ_d τ hτ).differentiableAt, (h_hd.congr_of_eventuallyEq h_ev).differentiableAt⟩
    · have h_ev : deriv γ_half =ᶠ[𝓝 τ] fun t ↦ ![0, c_out / g u₀ (r_out t), 0, 0] := by
        filter_upwards [Ioi_mem_nhds hτ] with t ht; exact hderiv_eq t ht
      have h_hd : HasDerivAt (fun t ↦ ![0, c_out / g u₀ (r_out t), 0, 0])
          ![0, -c_out * (derivWithin (g u₀) (Ici 0) (r_out τ) * (c_out / g u₀ (r_out τ))) /
            g u₀ (r_out τ) ^ 2, 0, 0] τ := by
        refine hasDerivAt_pi.mpr fun i ↦ ?_
        fin_cases i <;> [exact hasDerivAt_const τ 0; exact hr_d2 τ hτ;
          exact hasDerivAt_const τ 0; exact hasDerivAt_const τ 0]
      rw [(h_hd.congr_of_eventuallyEq h_ev).deriv, hderiv_eq τ hτ]
      have hg_ne : g u₀ (r_out τ) ≠ 0 := (metricG_pos h _ _).ne'
      fin_cases lam <;> simp [γ_half, Fin.sum_univ_four, bondiChristoffel_def,
        bondiInvMetric_def, bondiPartialMetric_def]
      field_simp [hg_ne]; ring
  let γ_out : ℝ → Fin 4 → ℝ := fun s ↦ γ_half (s - s₀)
  have hr_d0 : HasDerivAt r_out v₁ 0 := by
    refine (hrd 0 (by norm_num)).congr_deriv ?_
    dsimp only [f_out, c_out]; rw [hr0, max_self, mul_div_cancel_left₀ _ (metricG_pos h u₀ 0).ne']
  have hγ_out_d0 : HasDerivAt γ_out ![0, v₁, 0, 0] s₀ := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
    have hr_sh := (hr_d0.comp_of_eq s₀ hsub (sub_self s₀).symm).congr_deriv (mul_one v₁)
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasDerivAt_const s₀ _
    · simpa [γ_out, γ_half, Function.comp_def] using hr_sh
    · exact hasDerivAt_const s₀ _
    · exact hasDerivAt_const s₀ _
  have hcont : ContinuousOn γ_out (Ici s₀) := fun s hs ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
    have hr_ds := (hrd (s - s₀) (mem_Ioi.mpr (by linarith [mem_Ici.mp hs]))).comp s hsub
    have hπ : HasDerivAt γ_out ![0, f_out (s - s₀) (r_out (s - s₀)) * 1, 0, 0] s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · exact hasDerivAt_const s _
      · simpa [γ_out, γ_half, Function.comp_def] using hr_ds
      · exact hasDerivAt_const s _
      · exact hasDerivAt_const s _
    exact hπ.continuousAt.continuousWithinAt
  have hmem : ∀ s ∈ Ioi s₀, s - s₀ ∈ Ioi (0 : ℝ) := fun s hs ↦ sub_pos.mpr hs
  have hshift : ∀ s ∈ Ioi s₀, HasDerivAt γ_out (deriv γ_half (s - s₀)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
    have hdγi := hasDerivAt_pi.mp (((isBondiGeodesicOn_iff g q γ_half (Ioi 0)).mp
      hgeo_half).2.2.1 (s - s₀) (hmem s hs)).1.hasDerivAt
    exact hasDerivAt_pi.mpr fun i ↦ by
      simpa [Function.comp_def, mul_one] using (hdγi i).comp s hsub
  have hd_eq : ∀ s ∈ Ioi s₀, deriv γ_out =ᶠ[𝓝 s] fun t ↦ deriv γ_half (t - s₀) := fun s hs ↦ by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht; exact (hshift t ht).deriv
  have hgeo_out : IsBondiGeodesicOn g q γ_out (Ioi s₀) := by
    rw [isBondiGeodesicOn_iff]
    obtain ⟨hr_ne, hpole, hdiff, hgeo⟩ := (isBondiGeodesicOn_iff g q γ_half (Ioi 0)).mp hgeo_half
    refine ⟨fun s hs ↦ hr_ne _ (hmem s hs), fun s hs hsin ↦ ?_, fun s hs ↦ ?_,
      fun s hs lam ↦ ?_⟩
    · rw [(hd_eq s hs).self_of_nhds]; exact hpole _ (hmem s hs) hsin
    · have hd2 : HasDerivAt (fun t ↦ deriv γ_half (t - s₀))
          (deriv (deriv γ_half) (s - s₀)) s := by
        have hsub : HasDerivAt (fun τ : ℝ ↦ τ - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
        have hdvi := hasDerivAt_pi.mp ((hdiff (s - s₀) (hmem s hs)).2.hasDerivAt)
        exact hasDerivAt_pi.mpr fun i ↦ by
          simpa [Function.comp_def, mul_one] using (hdvi i).comp s hsub
      exact ⟨(hshift s hs).differentiableAt,
        (hd2.congr_of_eventuallyEq (hd_eq s hs)).differentiableAt⟩
    · have hd2 : HasDerivAt (fun t ↦ deriv γ_half (t - s₀))
          (deriv (deriv γ_half) (s - s₀)) s := by
        have hsub : HasDerivAt (fun τ : ℝ ↦ τ - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
        have hdvi := hasDerivAt_pi.mp ((hdiff (s - s₀) (hmem s hs)).2.hasDerivAt)
        exact hasDerivAt_pi.mpr fun i ↦ by
          simpa [Function.comp_def, mul_one] using (hdvi i).comp s hsub
      rw [(hd2.congr_of_eventuallyEq (hd_eq s hs)).deriv, (hd_eq s hs).self_of_nhds]
      exact hgeo (s - s₀) (hmem s hs) lam
  have hlim_out : Tendsto (deriv γ_out) (𝓝[>] s₀) (𝓝 ![0, v₁, 0, 0]) := by
    have hsub_t : Tendsto (fun s : ℝ ↦ s - s₀) (𝓝[>] s₀) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ s - s₀) := continuous_id.sub continuous_const
      simpa [sub_self] using (hc.continuousAt (x := s₀)).tendsto.mono_left nhdsWithin_le_nhds
    have hr_t : Tendsto (fun s ↦ r_out (s - s₀)) (𝓝[>] s₀) (𝓝 0) := by
      have h1 : Tendsto (r_out ∘ fun s ↦ s - s₀) (𝓝[>] s₀) (𝓝 (r_out 0)) :=
        (hrd 0 (by norm_num)).continuousAt.tendsto.comp hsub_t
      rw [hr0] at h1; exact h1
    have hg_t : Tendsto (fun s ↦ g u₀ (r_out (s - s₀))) (𝓝[>] s₀) (𝓝 (g u₀ 0)) := by
      have hp : Tendsto (fun s ↦ (u₀, r_out (s - s₀))) (𝓝[>] s₀) (𝓝 (u₀, 0)) := by
        simpa [nhds_prod_eq] using (tendsto_const_nhds (x := u₀)).prodMk hr_t
      refine (hg_c1.continuousOn (u₀, 0) ⟨hu₀, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hu₀, hr_nn _ (sub_pos.mpr (mem_Ioi.mp hs)).le⟩
    have hc_t : Tendsto (fun s ↦ c_out / g u₀ (r_out (s - s₀))) (𝓝[>] s₀) (𝓝 v₁) := by
      have h1 := (tendsto_const_nhds (x := c_out)).div hg_t (metricG_pos h u₀ 0).ne'
      rwa [show c_out / g u₀ 0 = v₁ from by
        dsimp [c_out]; exact mul_div_cancel_left₀ _ (metricG_pos h u₀ 0).ne'] at h1
    have hvec : Tendsto (fun s ↦ ![0, c_out / g u₀ (r_out (s - s₀)), 0, 0])
        (𝓝[>] s₀) (𝓝 ![0, v₁, 0, 0]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_const_nhds
      · exact hc_t
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
    refine hvec.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [(hshift s hs).deriv, hderiv_eq (s - s₀) (sub_pos.mpr (mem_Ioi.mp hs))]
  refine ⟨γ_out, by simp [γ_out, γ_half, hr0], hcont, hγ_out_d0.hasDerivWithinAt, hlim_out,
    hgeo_out, fun s hs ↦ ?_⟩
  have hs0 : 0 < s - s₀ := sub_pos.mpr hs
  have hrt_pos : 0 < r_out (s - s₀) := hr_pos _ hs0
  have hd_out : deriv γ_out s = ![0, c_out / g u₀ (r_out (s - s₀)), 0, 0] := by
    rw [(hshift s hs).deriv, hderiv_eq (s - s₀) hs0]
  refine ⟨rfl, hrt_pos, rfl, rfl, (isFutureCausalBondiVec_iff g q _ _).mpr ?_⟩
  rw [hd_out]
  have hv1_pos : 0 < c_out / g u₀ (r_out (s - s₀)) := div_pos hc_pos (metricG_pos h _ _)
  refine ⟨?_, le_rfl, ?_, fun h0 ↦ ?_⟩
  · rw [bondiQuadraticForm_apply]; simp [γ_out, γ_half]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]; linarith
  · have h1 := congrFun h0 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
    exact hv1_pos.ne' h1

end Papers.arxiv_2404_19493
