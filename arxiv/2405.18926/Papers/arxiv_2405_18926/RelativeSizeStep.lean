module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RelativeSize
public import Papers.arxiv_2405_18926.UniversalBacktracking
public import Papers.arxiv_2405_18926.GreedyLinesearch


/-!
# Relative-Size Convergence Constants and One-Step Inequalities

Relative-size rate constants (`relRateExp`, `relRateConst`, `linrateThreshold`) and Lemma 10
(`\label{le:strictly_one_step}` across `s > q`, `2 ≤ s < q`, `s = q`) on
`EuclideanSpace ℝ (Fin d)` (`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- `Papers.arxiv_2405_18926.relRateExp`, `Papers.arxiv_2405_18926.relRateConst`,
  `Papers.arxiv_2405_18926.linrateThreshold`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.rpow_mul_ratio_le_sub_of_one_step_decrease`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.strictly_one_step_of_gt`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.strictly_one_step_of_lt`,
  `Papers.arxiv_2405_18926.HasPosDefHessian.strictly_one_step_of_eq`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section G (`\label{le:strictly_one_step}`, lines 1266–1312).
-/

public section

open Optimization Set
open scoped Gradient

namespace Papers.arxiv_2405_18926

/-! ### Relative-size convergence constants (`UN.tex`, lines 1266–1279) -/

section Constants

/-- Relative-size rate exponent `γ_hat = q * (s - 1) / ((q - 1) * s)`. -/
noncomputable def relRateExp (q s : ℝ) : ℝ := q * (s - 1) / ((q - 1) * s)

lemma relRateExp_def (q s : ℝ) :
    relRateExp q s = q * (s - 1) / ((q - 1) * s) := by unfold relRateExp; rfl

@[simp] lemma relRateExp_self {q : ℝ} (hq : q ≠ 1) (hq0 : q ≠ 0) :
    relRateExp q q = 1 := by
  rw [relRateExp_def]; field_simp [sub_ne_zero.mpr hq, hq0]

lemma one_sub_relRateExp {q s : ℝ} (hq : q ≠ 1) (hs : s ≠ 0) :
    1 - relRateExp q s = (q - s) / ((q - 1) * s) := by
  rw [relRateExp_def]; field_simp [sub_ne_zero.mpr hq, hs]; ring

lemma relRateExp_sub_one {q s : ℝ} (hq : q ≠ 1) (hs : s ≠ 0) :
    relRateExp q s - 1 = (s - q) / ((q - 1) * s) := by
  rw [relRateExp_def]; field_simp [sub_ne_zero.mpr hq, hs]; ring

lemma relRateExp_pos {q s : ℝ} (hq : 2 ≤ q) (hs : 2 ≤ s) : 0 < relRateExp q s := by
  rw [relRateExp_def]
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

lemma relRateExp_lt_two {q s : ℝ} (hq : 2 ≤ q) (hs : 2 ≤ s) : relRateExp q s < 2 := by
  rw [relRateExp_def, div_lt_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith

lemma one_sub_relRateExp_mem_Icc {q s : ℝ} (hq : 2 ≤ q) (hs : 2 ≤ s) (hsq : s ≤ q) :
    1 - relRateExp q s ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := one_sub_relRateExp (by linarith : q ≠ 1) (by linarith : s ≠ 0)
  exact ⟨by rw [h1]; exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)),
    by linarith [relRateExp_pos hq hs]⟩

lemma relRateExp_sub_one_mem_Icc {q s : ℝ} (hq : 2 ≤ q) (hs : 2 ≤ s) (hqs : q ≤ s) :
    relRateExp q s - 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := relRateExp_sub_one (by linarith : q ≠ 1) (by linarith : s ≠ 0)
  exact ⟨by rw [h1]; exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)),
    by linarith [relRateExp_lt_two hq hs]⟩

/-- Scaled relative-size one-step constant `ω_{q,s} / c_scale`. -/
noncomputable def relRateConst (q s V M_q D_s c_scale : ℝ) : ℝ :=
  (1 / (2 * c_scale)) * (s / (s - 1)) ^ relRateExp q s *
    (V ^ (q / s) / (9 * M_q * D_s ^ q)) ^ (1 / (q - 1))

lemma relRateConst_def (q s V M_q D_s c_scale : ℝ) :
    relRateConst q s V M_q D_s c_scale =
      (1 / (2 * c_scale)) * (s / (s - 1)) ^ relRateExp q s *
        (V ^ (q / s) / (9 * M_q * D_s ^ q)) ^ (1 / (q - 1)) := by unfold relRateConst; rfl

theorem relRateConst_nonneg {q s V M_q D_s c_scale : ℝ}
    (hs : 2 ≤ s) (hV : 0 ≤ V) (hM : 0 ≤ M_q) (hDs : 0 ≤ D_s) (hc : 0 ≤ c_scale) :
    0 ≤ relRateConst q s V M_q D_s c_scale := by
  rw [relRateConst_def]; have hs1 : 0 < s - 1 := by linarith
  exact mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (div_nonneg (by linarith) hs1.le) _))
    (Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg hV _)
      (mul_nonneg (by positivity) (Real.rpow_nonneg hDs _))) _)

theorem relRateConst_pos {q s V M_q D_s c_scale : ℝ}
    (hs : 2 ≤ s) (hV : 0 < V) (hM : 0 < M_q) (hDs : 0 < D_s) (hc : 0 < c_scale) :
    0 < relRateConst q s V M_q D_s c_scale := by
  rw [relRateConst_def]; have hs1 : 0 < s - 1 := by linarith
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos (by linarith) hs1) _))
    (Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hV _)
      (mul_pos (by positivity) (Real.rpow_pos_of_pos hDs _))) _)

/-- Two-stage switching threshold `f_m^* = (s / (s - 1)) ^ (s - 1) * (V * D ^ s / D_s ^ s)`. -/
noncomputable def linrateThreshold (s V D D_s : ℝ) : ℝ :=
  (s / (s - 1)) ^ (s - 1) * (V * D ^ s / D_s ^ s)

lemma linrateThreshold_def (s V D D_s : ℝ) :
    linrateThreshold s V D D_s = (s / (s - 1)) ^ (s - 1) * (V * D ^ s / D_s ^ s) := by
  unfold linrateThreshold; rfl

theorem linrateThreshold_pos {s V D D_s : ℝ}
    (hs : 2 ≤ s) (hV : 0 < V) (hD : 0 < D) (hDs : 0 < D_s) :
    0 < linrateThreshold s V D D_s := by
  rw [linrateThreshold_def]; have hs1 : 0 < s - 1 := by linarith
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (by linarith) hs1) _)
    (div_pos (mul_pos hV (Real.rpow_pos_of_pos hD _)) (Real.rpow_pos_of_pos hDs _))

theorem div_linrateThreshold {s V D D_s ε : ℝ} (hs : 2 ≤ s) :
    ε / linrateThreshold s V D D_s =
      ((s - 1) / s) ^ (s - 1) * (D_s ^ s / (V * D ^ s)) * ε := by
  rw [linrateThreshold_def]; have hs1 : 0 < s - 1 := by linarith
  have hinv : ((s / (s - 1)) ^ (s - 1))⁻¹ = ((s - 1) / s) ^ (s - 1) := by
    rw [← Real.inv_rpow (div_nonneg (by linarith) hs1.le), inv_div]
  rw [div_eq_mul_inv, mul_inv, hinv, inv_div]; ring

/-- Reciprocal of `relRateConst`. -/
lemma inv_relRateConst_eq {q s V M_q D_s c_scale : ℝ}
    (hs : 2 ≤ s) (hV : 0 < V) (hM : 0 ≤ M_q) (hDs : 0 ≤ D_s) :
    1 / relRateConst q s V M_q D_s c_scale =
      2 * c_scale * ((s - 1) / s) ^ relRateExp q s *
        (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) := by
  have hs1 : 0 < s - 1 := by linarith
  have hden : 0 ≤ 9 * M_q * D_s ^ q := mul_nonneg (by positivity) (Real.rpow_nonneg hDs _)
  rw [relRateConst_def, one_div, mul_inv, mul_inv, one_div, inv_inv,
    ← Real.inv_rpow (div_nonneg (by linarith) hs1.le), inv_div,
    ← Real.inv_rpow (div_nonneg (Real.rpow_nonneg hV.le _) hden), inv_div]

/-- Reciprocal of `relRateConst * (relRateExp - 1)`. -/
lemma inv_relRateConst_mul_sub_one {q s V M_q D_s c_scale : ℝ}
    (hq : 2 ≤ q) (hqs : q < s) (hV : 0 < V) (hM : 0 ≤ M_q) (hDs : 0 ≤ D_s) :
    1 / (relRateConst q s V M_q D_s c_scale * (relRateExp q s - 1)) =
      2 * c_scale * (s * (q - 1) / (s - q)) * ((s - 1) / s) ^ relRateExp q s *
        (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) := by
  have hsub : 1 / (relRateExp q s - 1) = s * (q - 1) / (s - q) := by
    rw [relRateExp_sub_one (by linarith) (by linarith), one_div_div]; ring
  rw [div_mul_eq_div_div, div_eq_mul_inv (1 / relRateConst q s V M_q D_s c_scale),
    ← one_div, hsub, inv_relRateConst_eq (by linarith) hV hM hDs]; ring

/-- Crossing threshold algebraic identity for `linrateThreshold`. -/
lemma crossing_const_eq {q s V M_q D D_s c_scale : ℝ}
    (hq : 2 ≤ q) (hs : 2 ≤ s)
    (hV : 0 < V) (hM : 0 < M_q) (hD : 0 < D) (hDs : 0 < D_s) :
    let b := linrateThreshold s V D D_s
    let K₁ := 2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) * D ^ (q / (q - 1))
    let U := 2 * c_scale * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
      (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1))
    K₁ * b ^ (-(1 / (q - 1))) = U ∧
      (1 / relRateConst q s V M_q D_s c_scale) * b ^ (1 - relRateExp q s) = U := by
  intro b K₁ U
  have hq1 : 0 < q - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hb : 0 < b := linrateThreshold_pos hs hV hD hDs
  have hinv_b : b⁻¹ = ((s - 1) / s) ^ (s - 1) * (D_s ^ s / (V * D ^ s)) := by
    simpa [one_div] using div_linrateThreshold (V := V) (D := D) (D_s := D_s) (ε := 1) hs
  have hU_split : U = 2 * c_scale * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
      ((9 * M_q) ^ (1 / (q - 1)) * D_s ^ (s / (q - 1)) * D ^ ((q - s) / (q - 1)) *
        V ^ (-(1 / (q - 1)))) := by
    dsimp [U]; rw [Real.div_rpow (by positivity) hV.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hD.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hDs.le _), ← Real.rpow_mul hDs.le,
      ← Real.rpow_mul hD.le, mul_one_div, mul_one_div,
      div_eq_mul_inv _ (V ^ (1 / (q - 1))), ← Real.rpow_neg hV.le]
  refine ⟨?_, ?_⟩
  · dsimp [K₁]
    rw [Real.rpow_neg hb.le, ← Real.inv_rpow hb.le, hinv_b,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div,
      Real.div_rpow (Real.rpow_nonneg hDs.le _) (by positivity),
      Real.mul_rpow hV.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hDs.le, mul_one_div,
      ← Real.rpow_mul hD.le, mul_one_div, div_eq_mul_inv (D_s ^ (s / (q - 1))), mul_inv,
      ← Real.rpow_neg hV.le, ← Real.rpow_neg hD.le, hU_split]
    have hDc : D ^ (q / (q - 1)) * D ^ (-(s / (q - 1))) = D ^ ((q - s) / (q - 1)) := by
      rw [← Real.rpow_add hD]; congr 1; ring
    rw [← hDc]; ring
  · let β := 1 - relRateExp q s
    have hβ_eq : β = (q - s) / ((q - 1) * s) := one_sub_relRateExp (by linarith) hs0.ne'
    have hb_rpow : b ^ β = ((s - 1) / s) ^ (-((s - 1) * β)) *
        (V ^ β * D ^ (s * β) * D_s ^ (-(s * β))) := by
      rw [show b = (s / (s - 1)) ^ (s - 1) * (V * D ^ s / D_s ^ s) from linrateThreshold_def ..,
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
        Real.div_rpow (mul_nonneg hV.le (Real.rpow_nonneg hD.le _)) (Real.rpow_nonneg hDs.le _),
        Real.mul_rpow hV.le (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hDs.le,
        ← Real.rpow_mul hD.le, ← Real.rpow_mul (by positivity), div_eq_mul_inv _ (D_s ^ (s * β)),
        ← Real.rpow_neg hDs.le, show s / (s - 1) = ((s - 1) / s)⁻¹ by rw [inv_div],
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hω_rpow : (9 * M_q * D_s ^ q / V ^ (q / s)) ^ (1 / (q - 1)) =
        (9 * M_q) ^ (1 / (q - 1)) * D_s ^ (q / (q - 1)) * V ^ (-((q / s) / (q - 1))) := by
      rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hV.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hDs.le _), ← Real.rpow_mul hDs.le,
        ← Real.rpow_mul hV.le, div_eq_mul_inv _ (V ^ ((q / s) * (1 / (q - 1)))),
        ← Real.rpow_neg hV.le, mul_one_div, mul_one_div]
    rw [inv_relRateConst_eq hs hV hM.le hDs.le, hb_rpow, hω_rpow, hU_split]
    have hs_exp : ((s - 1) / s) ^ relRateExp q s * ((s - 1) / s) ^ (-((s - 1) * β)) =
        ((s - 1) / s) ^ ((s - 1) / (q - 1)) := by
      rw [← Real.rpow_add (div_pos hs1 hs0)]; congr 1
      rw [hβ_eq, relRateExp_def]; field_simp [hq1.ne', hs0.ne']; ring
    have hDs_exp : D_s ^ (q / (q - 1)) * D_s ^ (-(s * β)) = D_s ^ (s / (q - 1)) := by
      rw [← Real.rpow_add hDs]; congr 1; rw [hβ_eq]; field_simp [hq1.ne', hs0.ne']; ring
    have hD_exp : D ^ (s * β) = D ^ ((q - s) / (q - 1)) := by
      congr 1; rw [hβ_eq]; field_simp [hq1.ne', hs0.ne']
    have hV_exp : V ^ (-((q / s) / (q - 1))) * V ^ β = V ^ (-(1 / (q - 1))) := by
      rw [← Real.rpow_add hV]; congr 1; rw [hβ_eq]; field_simp [hq1.ne', hs0.ne']; ring
    rw [← hs_exp, ← hDs_exp, ← hD_exp, ← hV_exp]; ring

end Constants

/-! ### Lemma 10 (`\label{le:strictly_one_step}`, `UN.tex`, lines 1281–1312) -/

section LemmaNine

variable {d : ℕ}

private lemma pos_V_Ds_of_sub_min_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ x_star x : EuclideanSpace ℝ (Fin d)} {s V D_s : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hrel : HasBoundedRelativeSize f x₀ s V D_s)
    (hx : x ∈ initialLevelSet f x₀) (hfx : 0 < f x - f x_star) : 0 < V ∧ 0 < D_s := by
  have hx_star := isMinOn_mem_initialLevelSet (f := f) (x₀ := x₀) hmin
  have hne : x ≠ x_star := fun h ↦ by subst h; linarith
  have hV := lt_of_lt_of_le (hf.bregmanSymm_pos_iff.mpr hne)
    (hrel.hasBoundedBregman.bregmanSymm_le hx hx_star)
  refine ⟨hV, ?_⟩
  rcases eq_or_lt_of_le hrel.nonneg with h0 | hpos
  · have hm := hrel.mul_localNorm_rpow_le hx hx_star
    rw [← h0, Real.zero_rpow (by linarith [hrel.s_ge_two] : s ≠ 0), zero_mul] at hm
    linarith [mul_pos hV
      (Real.rpow_pos_of_pos ((hf.localNorm_pos_iff x).mpr (sub_ne_zero.mpr hne)) s)]
  · exact hpos

/-- Strict positivity of `V`, `D_s`, `D`, and `‖∇f(x)‖_x^*` from positive suboptimality. -/
lemma pos_of_sub_min_pos {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ x_star x : EuclideanSpace ℝ (Fin d)} {s V D D_s : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f x₀ D)
    (hrel : HasBoundedRelativeSize f x₀ s V D_s) (hx : x ∈ initialLevelSet f x₀)
    (hfx : 0 < f x - f x_star) :
    0 < V ∧ 0 < D_s ∧ 0 < D ∧ 0 < localDualNorm f x (gradient f x) := by
  obtain ⟨hV, hDs⟩ := pos_V_Ds_of_sub_min_pos hf hmin hrel hx hfx
  have hDg := lt_of_lt_of_le hfx (hf.sub_min_le_diam_mul_localDualNorm hmin hD hx)
  exact ⟨hV, hDs, pos_of_mul_pos_left hDg (localDualNorm_nonneg _ _ _),
    pos_of_mul_pos_right hDg hD.nonneg⟩

private lemma rpow_mul_ratio_le_of_step {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x₀ x_star xk xk1 : EuclideanSpace ℝ (Fin d)}
    {q M_q s V D_s c_scale : ℝ} (hmin : IsMinOn f Set.univ x_star)
    (hrel : HasBoundedRelativeSize f x₀ s V D_s) (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hxk : xk ∈ initialLevelSet f x₀) (hfk_pos : 0 < f xk - f x_star)
    (hstep : ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))) *
        (localDualNorm f xk (gradient f xk1) ^ 2 /
          localDualNorm f xk (gradient f xk) ^ ((q - 2) / (q - 1))) ≤ f xk - f xk1) :
    relRateConst q s V M_q D_s c_scale *
        (localDualNorm f xk (gradient f xk1) ^ 2 / localDualNorm f xk (gradient f xk) ^ 2) *
        (f xk - f x_star) ^ relRateExp q s ≤ f xk - f xk1 := by
  have hs := hrel.s_ge_two
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  obtain ⟨hV, hDs⟩ := pos_V_Ds_of_sub_min_pos hf hmin hrel hxk hfk_pos
  let fk := f xk - f x_star; let gk := localDualNorm f xk (gradient f xk)
  let uk := localDualNorm f xk (gradient f xk1)
  have hsub := hf.div_bregman_sub_min_le_of_hasBoundedRelativeSize hmin hrel hV hxk
  change fk / V ≤ ((s - 1) / s) * (D_s * gk / V) ^ (s / (s - 1)) at hsub
  have hgk : 0 < gk := by
    by_contra hle
    have h0 : gk = 0 := le_antisymm (not_lt.mp hle) (localDualNorm_nonneg _ _ _)
    rw [h0, mul_zero, zero_div, Real.zero_rpow (div_pos hs0 hs1).ne', mul_zero] at hsub
    linarith [div_pos hfk_pos hV]
  let γ_hat := relRateExp q s; have hγ : 0 < γ_hat := relRateExp_pos hq hs
  have hsub_mul : (s / (s - 1)) * (fk / V) ≤ (D_s * gk / V) ^ (s / (s - 1)) := by
    have hm := mul_le_mul_of_nonneg_left hsub (div_nonneg hs0.le hs1.le)
    have hid : (s / (s - 1)) * (((s - 1) / s) * (D_s * gk / V) ^ (s / (s - 1))) =
        (D_s * gk / V) ^ (s / (s - 1)) := by field_simp [hs0.ne', hs1.ne']
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hsub_mul hγ.le
  have hexp : (s / (s - 1)) * γ_hat = q / (q - 1) := by
    dsimp [γ_hat]; rw [relRateExp_def]; field_simp [hs0.ne', hs1.ne', hq1.ne']
  rw [← Real.rpow_mul (by positivity), hexp,
    Real.mul_rpow (div_nonneg hs0.le hs1.le) (div_nonneg hfk_pos.le hV.le),
    Real.div_rpow hfk_pos.le hV.le, Real.div_rpow (mul_nonneg hDs.le hgk.le) hV.le,
    Real.mul_rpow hDs.le hgk.le] at hrpow
  have hpow_gk : (s / (s - 1)) ^ γ_hat * (V ^ (q / s) / D_s ^ q) ^ (1 / (q - 1)) * fk ^ γ_hat ≤
      gk ^ (q / (q - 1)) := by
    have hmulV := mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos hV (q / (q - 1))).le
    have hVl : (s / (s - 1)) ^ γ_hat * (fk ^ γ_hat / V ^ γ_hat) * V ^ (q / (q - 1)) =
        (s / (s - 1)) ^ γ_hat * V ^ (q / (q - 1) - γ_hat) * fk ^ γ_hat := by
      rw [Real.rpow_sub hV]; ring
    have hVr : D_s ^ (q / (q - 1)) * gk ^ (q / (q - 1)) / V ^ (q / (q - 1)) * V ^ (q / (q - 1)) =
        D_s ^ (q / (q - 1)) * gk ^ (q / (q - 1)) :=
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hV _).ne'
    rw [hVl, hVr] at hmulV
    have hdivDs := div_le_div_of_nonneg_right hmulV (Real.rpow_pos_of_pos hDs (q / (q - 1))).le
    rw [mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hDs _).ne'] at hdivDs
    refine le_trans (le_of_eq ?_) hdivDs
    have hVe : q / (q - 1) - γ_hat = (q / s) * (1 / (q - 1)) := by
      dsimp [γ_hat]; rw [relRateExp_def]; field_simp [hs0.ne', hq1.ne']; ring
    rw [hVe, Real.div_rpow (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hDs.le _),
      ← Real.rpow_mul hV.le, ← Real.rpow_mul hDs.le, mul_one_div q (q - 1)]; ring
  let c₅ := (1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))
  have hc₅ : 0 ≤ c₅ := by dsimp [c₅]; positivity
  have hω : relRateConst q s V M_q D_s c_scale =
      c₅ * ((s / (s - 1)) ^ γ_hat * (V ^ (q / s) / D_s ^ q) ^ (1 / (q - 1))) := by
    rw [relRateConst_def]; dsimp [c₅, γ_hat]
    rw [show (V ^ (q / s) / (9 * M_q * D_s ^ q)) ^ (1 / (q - 1)) =
        (1 / (9 * M_q)) ^ (1 / (q - 1)) * (V ^ (q / s) / D_s ^ q) ^ (1 / (q - 1)) by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring]; ring
  have hstep_gk := mul_le_mul_of_nonneg_left hpow_gk hc₅; rw [← mul_assoc, ← hω] at hstep_gk
  have hmul_r := mul_le_mul_of_nonneg_right hstep_gk (div_nonneg (sq_nonneg uk) (sq_nonneg gk))
  have hgk_exp : gk ^ (q / (q - 1)) / gk ^ 2 * gk ^ ((q - 2) / (q - 1)) = 1 := by
    rw [← Real.rpow_two gk, div_mul_eq_mul_div, ← Real.rpow_add hgk,
      show q / (q - 1) + (q - 2) / (q - 1) = 2 by field_simp [hq1.ne']; ring,
      Real.rpow_two, div_self (sq_pos_of_pos hgk).ne']
  have hrhs_eq : (c₅ * gk ^ (q / (q - 1))) * (uk ^ 2 / gk ^ 2) =
      c₅ * (uk ^ 2 / gk ^ ((q - 2) / (q - 1))) := by
    have hgk_q2 : gk ^ ((q - 2) / (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hgk _).ne'
    calc (c₅ * gk ^ (q / (q - 1))) * (uk ^ 2 / gk ^ 2)
        = c₅ * (uk ^ 2 * (gk ^ (q / (q - 1)) / gk ^ 2)) := by ring
      _ = c₅ * (uk ^ 2 / gk ^ ((q - 2) / (q - 1))) := by
          rw [← mul_div_cancel_right₀ (gk ^ (q / (q - 1)) / gk ^ 2) hgk_q2, hgk_exp, one_div]; ring
  rw [hrhs_eq] at hmul_r
  exact (le_trans (le_of_eq (by dsimp [fk, uk, gk]; ring)) hmul_r).trans hstep

/-- Unified base-point one-step decrease bound for Lemma 10 (`\label{le:strictly_one_step}`,
`UN.tex`, line 1295). -/
theorem HasPosDefHessian.rpow_mul_ratio_le_sub_of_one_step_decrease
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {n k : ℕ} {q M_q s V D_s c_scale : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hrel : HasBoundedRelativeSize f (x 0) s V D_s)
    (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x n q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hk : k < n) (hfk_pos : 0 < f (x k) - f x_star) :
    relRateConst q s V M_q D_s c_scale *
        (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2) *
        (f (x k) - f x_star) ^ relRateExp q s ≤ f (x k) - f (x (k + 1)) :=
  rpow_mul_ratio_le_of_step hf hmin hrel hq hM hc
    (hdec.mem_initialLevelSet (by positivity) hk.le) hfk_pos (hdec.le_sub hk)

/-- Lemma 10 (`\label{le:strictly_one_step}`, `q < s`, `UN.tex`, lines 1297–1303) with base-point
norm `‖∇f(x_{k+1})‖_{x_k}^{*2}`. -/
theorem HasPosDefHessian.strictly_one_step_of_gt
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {n k : ℕ} {q M_q s V D_s c_scale : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hrel : HasBoundedRelativeSize f (x 0) s V D_s)
    (hq : 2 ≤ q) (hqs : q < s) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x n q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hk : k < n) (hfk1_pos : 0 < f (x (k + 1)) - f x_star) :
    relRateConst q s V M_q D_s c_scale *
        (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2) ≤
      1 / ((relRateExp q s - 1) * (f (x (k + 1)) - f x_star) ^ (relRateExp q s - 1)) -
        1 / ((relRateExp q s - 1) * (f (x k) - f x_star) ^ (relRateExp q s - 1)) := by
  have hs := hrel.s_ge_two; have hle := hdec.apply_succ_le (by positivity) hk
  let a := f (x k) - f x_star; let b := f (x (k + 1)) - f x_star
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : b ≤ a := by dsimp [a, b]; linarith
  have hbase := hf.rpow_mul_ratio_le_sub_of_one_step_decrease hmin hrel hq hM hc hdec hk ha
  let β := relRateExp q s - 1
  have hβ : 0 < β := by
    dsimp [β]; rw [relRateExp_sub_one (by linarith) (by linarith)]
    exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have hconc := rpow_sub_rpow_ge_of_pos (relRateExp_sub_one_mem_Icc hq hs hqs.le) hfk1_pos.le ha
  change β / a ^ (1 - β) * (a - b) ≤ a ^ β - b ^ β at hconc
  have haβ : 0 < a ^ β := Real.rpow_pos_of_pos ha β
  have hbβ : 0 < b ^ β := Real.rpow_pos_of_pos hfk1_pos β
  have ha_split : a ^ (1 - β) * a ^ β = a := by
    rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]
  have hstep1 : (a - b) / (a * b ^ β) ≤ 1 / (β * b ^ β) - 1 / (β * a ^ β) := by
    have heq1 : 1 / (β * b ^ β) - 1 / (β * a ^ β) = (a ^ β - b ^ β) / (β * a ^ β * b ^ β) := by
      field_simp [hβ.ne', haβ.ne', hbβ.ne']
    rw [heq1]
    have hdiv := div_le_div_of_nonneg_right hconc (mul_pos (mul_pos hβ haβ) hbβ).le
    have hlhs :
        (β / a ^ (1 - β) * (a - b)) / (β * a ^ β * b ^ β) = (a - b) / (a * b ^ β) := by
      rw [div_mul_eq_mul_div, div_div,
        show a ^ (1 - β) * (β * a ^ β * b ^ β) = β * ((a ^ (1 - β) * a ^ β) * b ^ β) by ring,
        ha_split, mul_div_mul_left _ _ hβ.ne']
    rwa [hlhs] at hdiv
  have ha_pow : a * b ^ β ≤ a ^ relRateExp q s := by
    calc a * b ^ β ≤ a * a ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hfk1_pos.le hab hβ.le) ha.le
      _ = a ^ (1 : ℝ) * a ^ β := by rw [Real.rpow_one]
      _ = a ^ (1 + β) := (Real.rpow_add ha 1 β).symm
      _ = a ^ relRateExp q s := by dsimp [β]; rw [add_sub_cancel]
  have hstep2 :=
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (mul_pos ha hbβ) ha_pow).trans hstep1
  have ha_rpow := Real.rpow_pos_of_pos ha (relRateExp q s)
  have hdiv_base := div_le_div_of_nonneg_right hbase ha_rpow.le
  rw [mul_div_cancel_right₀ _ ha_rpow.ne'] at hdiv_base
  exact (hdiv_base.trans_eq (by dsimp [a, b]; ring)).trans hstep2

/-- Lemma 10 (`\label{le:strictly_one_step}`, `2 ≤ s < q`, `UN.tex`, lines 1304–1311) with
base-point norm `‖∇f(x_{k+1})‖_{x_k}^{*2}`. -/
theorem HasPosDefHessian.strictly_one_step_of_lt
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {n k : ℕ} {q M_q s V D_s c_scale : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hrel : HasBoundedRelativeSize f (x 0) s V D_s)
    (hq : 2 ≤ q) (hsq : s < q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x n q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hk : k < n) (hfk1_pos : 0 < f (x (k + 1)) - f x_star) :
    relRateConst q s V M_q D_s c_scale *
        (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2) ≤
      ((f (x k) - f x_star) ^ (1 - relRateExp q s) -
          (f (x (k + 1)) - f x_star) ^ (1 - relRateExp q s)) / (1 - relRateExp q s) := by
  have hs := hrel.s_ge_two; have hle := hdec.apply_succ_le (by positivity) hk
  let a := f (x k) - f x_star; let b := f (x (k + 1)) - f x_star
  have ha : 0 < a := by dsimp [a]; linarith
  have hbase := hf.rpow_mul_ratio_le_sub_of_one_step_decrease hmin hrel hq hM hc hdec hk ha
  let β := 1 - relRateExp q s
  have hs0 : 0 < s := by linarith
  have hβ : 0 < β := by
    dsimp [β]; rw [one_sub_relRateExp (by linarith) hs0.ne']
    exact div_pos (by linarith) (mul_pos (by linarith) hs0)
  have hconc := rpow_sub_rpow_ge_of_pos (one_sub_relRateExp_mem_Icc hq hs hsq.le) hfk1_pos.le ha
  rw [show 1 - β = relRateExp q s by dsimp [β]; ring] at hconc
  have hdiv_conc := div_le_div_of_nonneg_right hconc hβ.le
  rw [show β / a ^ relRateExp q s * (a - b) / β = (a - b) / a ^ relRateExp q s by
    field_simp [hβ.ne']] at hdiv_conc
  have ha_rpow := Real.rpow_pos_of_pos ha (relRateExp q s)
  have hdiv_base := div_le_div_of_nonneg_right hbase ha_rpow.le
  rw [mul_div_cancel_right₀ _ ha_rpow.ne'] at hdiv_base
  exact (hdiv_base.trans_eq (by dsimp [a, b]; ring)).trans hdiv_conc

/-- Algebraic identity equating the two forms of Lemma 10 for `2 ≤ s < q` (`UN.tex`, 1307). -/
theorem strictly_one_step_lt_eq_inv_rpow {γ_hat a b : ℝ}
    (hγ : γ_hat < 1) (ha : 0 < a) (hb : 0 < b) :
    1 / ((γ_hat - 1) * b ^ (γ_hat - 1)) - 1 / ((γ_hat - 1) * a ^ (γ_hat - 1)) =
      (a ^ (1 - γ_hat) - b ^ (1 - γ_hat)) / (1 - γ_hat) := by
  have h1γ : 0 < 1 - γ_hat := sub_pos.mpr hγ
  rw [show γ_hat - 1 = -(1 - γ_hat) by ring, Real.rpow_neg hb.le, Real.rpow_neg ha.le]
  field_simp [h1γ.ne', (Real.rpow_pos_of_pos ha _).ne', (Real.rpow_pos_of_pos hb _).ne']; ring

/-- Lemma 10 (`\label{le:strictly_one_step}`, `s = q` log regime, `γ_hat = 1`) with base-point
norm `‖∇f(x_{k+1})‖_{x_k}^{*2}`. -/
theorem HasPosDefHessian.strictly_one_step_of_eq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {n k : ℕ} {q M_q V D_q c_scale : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hrel : HasBoundedRelativeSize f (x 0) q V D_q)
    (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x n q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hk : k < n) (hfk1_pos : 0 < f (x (k + 1)) - f x_star) :
    relRateConst q q V M_q D_q c_scale *
        (localDualNorm f (x k) (gradient f (x (k + 1))) ^ 2 /
          localDualNorm f (x k) (gradient f (x k)) ^ 2) ≤
      Real.log ((f (x k) - f x_star) / (f (x (k + 1)) - f x_star)) := by
  have hle := hdec.apply_succ_le (by positivity) hk
  let a := f (x k) - f x_star; let b := f (x (k + 1)) - f x_star
  have ha : 0 < a := by dsimp [a]; linarith
  have hbase := hf.rpow_mul_ratio_le_sub_of_one_step_decrease hmin hrel hq hM hc hdec hk ha
  rw [relRateExp_self (by linarith) (by linarith), Real.rpow_one] at hbase
  have hdiv := div_le_div_of_nonneg_right hbase ha.le
  rw [mul_div_cancel_right₀ _ ha.ne'] at hdiv
  have hlog := Real.log_le_sub_one_of_pos (div_pos hfk1_pos ha)
  have hlog_neg : (f (x k) - f (x (k + 1))) / a ≤ Real.log (a / b) := by
    rw [← inv_div b a, Real.log_inv]
    have heq : (f (x k) - f (x (k + 1))) / a = 1 - b / a := by
      rw [one_sub_div ha.ne']; dsimp [a, b]; ring
    linarith
  exact hdiv.trans hlog_neg

end LemmaNine

end Papers.arxiv_2405_18926
