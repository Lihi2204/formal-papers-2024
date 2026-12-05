module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.EigenvalueCenters

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Two-Branch Eq. (2.6) Rouché Localization and Eventual Simplicity

This module proves Eq. (2.6) (`rhoBranch1_asymptotics`, `rhoBranch2_asymptotics`) and eventual
simplicity of large eigenvalues (`deriv L.charDelta (L.lambdaBranch_j k) ≠ 0`), following
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `rhoBranch1_asymptotics`, `rhoBranch2_asymptotics`: Eq. `(2.6)` quantitative `O(1/k)`
  localization, uniqueness in the branch ball, and eventual simplicity
  `deriv L.charDelta (L.lambdaBranch_j k) ≠ 0`.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 206–215 (Eq. (2.6)),
  lines 237–241 (eventual simplicity).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Unified Rouché simple-zero localization along an asymptotic ray of centers `c : ℕ → ℂ`. -/
private lemma rouche_unique_simple_zero_ray (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L)
    (a_dom a_sub ω_lead A : ℂ) (l_dom l_sub : ℝ)
    (ha_sub : a_sub ≠ 0) (hl_dom : 0 < l_dom) (hl_sub : 0 < l_sub)
    (hω : ω_lead ≠ 0) (hA : A ≠ 0)
    (hLead : ∀ z : ℂ, charDeltaLead L z =
      (-Complex.I * z / 4) * ω_lead *
        Complex.exp (-Complex.I * z * a_dom * l_dom) *
        Complex.exp (Complex.I * z * a_sub * l_sub) *
        ((Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) +
         (Complex.exp (Complex.I * z * a_dom * l_dom) /
          Complex.exp (-Complex.I * z * a_dom * l_dom)) *
           (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)))
    (hExpNorm : ∀ z : ℂ, ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖ =
      ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖)
    (c : ℕ → ℂ)
    (hc_root : ∀ k, Complex.exp (-2 * Complex.I * a_sub * l_sub * c k) = A)
    {M_c c_dom c_lo : ℝ} (hM_c : 0 ≤ M_c) (hc_dom : 0 < c_dom) (hc_lo : 0 < c_lo)
    (hc_im_sub : ∀ k, |(c k * a_sub).im| ≤ M_c)
    {k₁ : ℕ} (hc_im_dom : ∀ k ≥ k₁, c_dom * ‖c k‖ ≤ (c k * a_dom).im)
    (hc_norm : ∀ k ≥ k₁, c_lo * (k : ℝ) ≤ ‖c k‖) :
    ∃ k₀ : ℕ, ∃ C_loc ≥ (0 : ℝ), ∀ k ≥ k₀,
      ∃ w ∈ Metric.ball (c k) (branchBallRadius a_sub l_sub),
        L.charDelta (w ^ 2) = 0 ∧
        deriv L.charDelta (w ^ 2) ≠ 0 ∧
        ‖w - c k‖ ≤ C_loc / (k : ℝ) ∧
        ∀ w' ∈ Metric.ball (c k) (branchBallRadius a_sub l_sub),
          L.charDelta (w' ^ 2) = 0 → w' = w := by
  obtain ⟨ρ_as, _, C_as, hC_as, hΔ_as⟩ := charDelta_asymptotics L F
  set α : ℂ := -2 * Complex.I * a_sub * (l_sub : ℂ)
  have hα : α ≠ 0 := by
    simp only [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
      Complex.I_ne_zero) ha_sub) (Complex.ofReal_ne_zero.mpr hl_sub.ne')
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  set r_uni : ℝ := branchBallRadius a_sub l_sub
  have hr_uni_pos : 0 < r_uni := branchBallRadius_pos ha_sub hl_sub
  have hr_uni_le : r_uni ≤ Real.pi / (2 * ‖α‖) := branchBallRadius_le_half_period ha_sub hl_sub
  set M_sub : ℝ := (M_c + r_uni * ‖a_sub‖) * l_sub
  have hM_sub : 0 ≤ M_sub := by positivity
  set M_exp : ℝ := Real.exp M_sub
  set C_g : ℝ := (2 * (c_dom / 2) * l_dom)⁻¹ * (‖A‖ * M_exp ^ 2 + 1) +
    4 * C_as * M_exp ^ 2 / ‖ω_lead‖
  have hC_g : 0 ≤ C_g := by positivity
  set K_pert : ℝ := 2 * C_g / c_lo
  have hK_pert : 0 ≤ K_pert := by positivity
  set c_exp : ℝ := expZeroLowerConst α * ‖A‖
  have hc_exp : 0 < c_exp := mul_pos (expZeroLowerConst_pos hα) hA_pos
  set C_loc : ℝ := 2 * K_pert / c_exp + 1
  have hC_loc_pos : 0 < C_loc := by positivity
  set R_min : ℝ := max (max (2 * ρ_as + 2 * r_uni + 1)
    (2 * r_uni * (‖a_dom‖ + c_dom / 2) / (c_dom / 2) + 1)) 2
  set k₀ : ℕ := max (max k₁ (Nat.ceil (R_min / c_lo) + 1)) (Nat.ceil (C_loc / r_uni) + 1)
  refine ⟨k₀, C_loc, hC_loc_pos.le, fun k hk ↦ ?_⟩
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk_R : R_min / c_lo + 1 ≤ (k : ℝ) := by
    have hnat : Nat.ceil (R_min / c_lo) + 1 ≤ k :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have hcast : ((Nat.ceil (R_min / c_lo) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (R_min / c_lo)]
  have hk_loc : C_loc / r_uni + 1 ≤ (k : ℝ) := by
    have hnat : Nat.ceil (C_loc / r_uni) + 1 ≤ k := (le_max_right _ _).trans hk
    have hcast : ((Nat.ceil (C_loc / r_uni) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C_loc / r_uni)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have h1 : 0 < C_loc / r_uni := by positivity
    linarith
  have hck_ge_R : R_min ≤ ‖c k‖ := by
    have h1 : R_min ≤ c_lo * (k : ℝ) := by
      have h2 : R_min / c_lo ≤ (k : ℝ) := by linarith
      exact (div_le_iff₀ hc_lo).mp h2 |>.trans_eq (mul_comm _ _)
    exact h1.trans (hc_norm k hk₁)
  have hck_ge_2r : 2 * ρ_as + 2 * r_uni + 1 ≤ ‖c k‖ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hck_ge_R
  have hck_ge_dom : 2 * r_uni * (‖a_dom‖ + c_dom / 2) / (c_dom / 2) + 1 ≤ ‖c k‖ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hck_ge_R
  have hck_ge_2 : 2 ≤ ‖c k‖ := (le_max_right _ _).trans hck_ge_R
  set r_k : ℝ := C_loc / (k : ℝ)
  have hr_k_pos : 0 < r_k := div_pos hC_loc_pos hk_pos
  have hr_k_lt_uni : r_k < r_uni := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : C_loc < (k : ℝ) * r_uni := by
      have h2 : C_loc / r_uni < (k : ℝ) := by linarith
      exact (div_lt_iff₀ hr_uni_pos).mp h2
    linarith
  let denom : ℂ → ℂ := fun z ↦
    (-Complex.I * z / 4) * ω_lead *
      Complex.exp (-Complex.I * z * a_dom * l_dom) *
      Complex.exp (Complex.I * z * a_sub * l_sub)
  let f : ℂ → ℂ := fun z ↦ Complex.exp (α * z) - A
  let H : ℂ → ℂ := fun z ↦ L.charDelta (z ^ 2) / denom z
  let g : ℂ → ℂ := fun z ↦ H z - f z
  have hball_props : ∀ z ∈ Metric.closedBall (c k) r_uni,
      denom z ≠ 0 ∧ ‖g z‖ ≤ K_pert / (k : ℝ) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz_half : ‖c k‖ / 2 ≤ ‖z‖ := by
      have h1 : ‖c k‖ = ‖z - (z - c k)‖ := by congr 1; ring
      have h2 : ‖c k‖ ≤ ‖z‖ + ‖z - c k‖ := by rw [h1]; exact norm_sub_le _ _
      linarith
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_as : ρ_as ≤ ‖z‖ := by linarith
    have hz_dom : (c_dom / 2) * ‖z‖ ≤ (z * a_dom).im := by
      have hck_dom := hc_im_dom k hk₁
      have hdiff_im : |(z * a_dom).im - (c k * a_dom).im| ≤ r_uni * ‖a_dom‖ := by
        calc
          |(z * a_dom).im - (c k * a_dom).im| = |((z - c k) * a_dom).im| := by
            congr 1; simp [sub_mul]
          _ ≤ ‖(z - c k) * a_dom‖ := Complex.abs_im_le_norm _
          _ = ‖z - c k‖ * ‖a_dom‖ := norm_mul _ _
          _ ≤ r_uni * ‖a_dom‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      have hnorm_z : ‖z‖ ≤ ‖c k‖ + r_uni := by
        have h1 : ‖z‖ = ‖(z - c k) + c k‖ := by congr 1; ring
        rw [h1]; linarith [norm_add_le (z - c k) (c k)]
      have hmargin : r_uni * (‖a_dom‖ + c_dom / 2) ≤ (c_dom / 2) * ‖c k‖ := by
        have h1 : 2 * r_uni * (‖a_dom‖ + c_dom / 2) ≤ (c_dom / 2) * ‖c k‖ := by
          have h2 : 2 * r_uni * (‖a_dom‖ + c_dom / 2) / (c_dom / 2) ≤ ‖c k‖ := by linarith
          exact (div_le_iff₀ (half_pos hc_dom)).mp h2 |>.trans_eq (mul_comm _ _)
        nlinarith [norm_nonneg a_dom]
      have hsub_ge : (c k * a_dom).im - r_uni * ‖a_dom‖ ≤ (z * a_dom).im := by
        linarith [(abs_le.mp hdiff_im).1]
      nlinarith
    have hz_sub : |(z * a_sub).im| * l_sub ≤ M_sub := by
      have hdiff_im : |(z * a_sub).im - (c k * a_sub).im| ≤ r_uni * ‖a_sub‖ := by
        calc
          |(z * a_sub).im - (c k * a_sub).im| = |((z - c k) * a_sub).im| := by
            congr 1; simp [sub_mul]
          _ ≤ ‖(z - c k) * a_sub‖ := Complex.abs_im_le_norm _
          _ = ‖z - c k‖ * ‖a_sub‖ := norm_mul _ _
          _ ≤ r_uni * ‖a_sub‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
      have him_abs : |(z * a_sub).im| ≤ M_c + r_uni * ‖a_sub‖ := by
        have htri := abs_add_le (c k * a_sub).im ((z * a_sub).im - (c k * a_sub).im)
        rw [show (c k * a_sub).im + ((z * a_sub).im - (c k * a_sub).im) = (z * a_sub).im by
          ring] at htri
        linarith [hc_im_sub k]
      dsimp only [M_sub]
      nlinarith [hl_sub]
    obtain ⟨hden_ne, hg_le⟩ := normalized_charDelta_perturbation_bound L hl_dom hl_sub hω
      (half_pos hc_dom) hM_sub hC_as hLead hExpNorm hz_pos (hΔ_as z hz_as) hz_dom hz_sub
    refine ⟨hden_ne, ?_⟩
    have hck_lo : c_lo * (k : ℝ) ≤ ‖c k‖ := hc_norm k hk₁
    have hz_lo : (c_lo / 2) * (k : ℝ) ≤ ‖z‖ := by linarith
    calc
      ‖g z‖ ≤ C_g / ‖z‖ := by simpa only [g, H, f, α, C_g, M_exp] using hg_le
      _ ≤ C_g / ((c_lo / 2) * (k : ℝ)) :=
        div_le_div_of_nonneg_left hC_g (by positivity) hz_lo
      _ = K_pert / (k : ℝ) := by dsimp only [K_pert]; field_simp [hc_lo.ne', hk_pos.ne']
  have hdenom_diff : Differentiable ℂ denom := by dsimp only [denom]; fun_prop
  have hdenom_ne_open : ∀ z ∈ Metric.closedBall (c k) r_uni, denom z ≠ 0 :=
    fun z hz ↦ (hball_props z hz).1
  have hH_an : AnalyticOnNhd ℂ H (Metric.closedBall (c k) r_uni) := by
    intro z hz
    have hnum : AnalyticAt ℂ (fun w ↦ L.charDelta (w ^ 2)) z :=
      (L.differentiable_charDelta.comp (differentiable_pow 2)).analyticAt z
    exact hnum.div (hdenom_diff.analyticAt z) (hdenom_ne_open z hz)
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall (c k) r_uni) := by
    intro z _
    exact (Differentiable.analyticAt (by dsimp only [f]; fun_prop) z)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall (c k) r_uni) := hH_an.sub hf_an
  have hfck : f (c k) = 0 := sub_eq_zero.mpr (hc_root k)
  have hf'ck : deriv f (c k) ≠ 0 := by
    have hd : HasDerivAt f (α * Complex.exp (α * c k)) (c k) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ α * z) α (c k) := by
        simpa using (hasDerivAt_id (c k)).const_mul α
      simpa [f, mul_comm] using (Complex.hasDerivAt_exp (α * c k)).comp (c k) h1 |>.sub_const A
    rw [hd.deriv, hc_root k]
    exact mul_ne_zero hα hA
  have hf_uniq : ∀ r ≤ r_uni, ∀ z ∈ Metric.closedBall (c k) r, f z = 0 → z = c k := by
    intro r hr z hz hfz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hexp_one : Complex.exp (α * (z - c k)) = 1 := by
      rw [mul_sub, Complex.exp_sub, sub_eq_zero.mp hfz, hc_root k, div_self hA]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hnorm_m : 2 * Real.pi ≤ ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ := by
        rw [norm_mul, Complex.norm_intCast, show (2 * (Real.pi : ℂ) * Complex.I) =
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) by push_cast; rfl, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]
        nlinarith [Real.pi_pos]
      have hnorm_le : ‖α * (z - c k)‖ ≤ Real.pi / 2 := by
        rw [norm_mul]
        calc
          ‖α‖ * ‖z - c k‖ ≤ ‖α‖ * r_uni := mul_le_mul_of_nonneg_left (hz.trans hr) hα_pos.le
          _ ≤ ‖α‖ * (Real.pi / (2 * ‖α‖)) := mul_le_mul_of_nonneg_left hr_uni_le hα_pos.le
          _ = Real.pi / 2 := by field_simp [hα_pos.ne']
      rw [← hm] at hnorm_m
      linarith [Real.pi_pos]
    rw [hm0, Int.cast_zero, zero_mul] at hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hα)
  have hs_rk : ∀ z ∈ Metric.sphere (c k) r_k, ‖g z‖ < ‖f z‖ := by
    intro z hz
    have hz_cball : z ∈ Metric.closedBall (c k) r_uni :=
      (Metric.closedBall_subset_closedBall hr_k_lt_uni.le) (Metric.sphere_subset_closedBall hz)
    have hlow := exp_sub_const_simple_zero_lower_bound hA hα hfck hr_k_pos
      (hr_k_lt_uni.le.trans hr_uni_le) hz
    have hlt_rk : K_pert / (k : ℝ) < c_exp * r_k := by
      have h1 : K_pert < c_exp * C_loc := by
        dsimp only [C_loc]
        have h2 : c_exp * (2 * K_pert / c_exp + 1) = 2 * K_pert + c_exp := by
          field_simp [hc_exp.ne']
        linarith
      calc
        K_pert / (k : ℝ) < (c_exp * C_loc) / (k : ℝ) :=
          div_lt_div_of_pos_right h1 hk_pos
        _ = c_exp * r_k := by dsimp only [r_k]; ring
    calc
      ‖g z‖ ≤ K_pert / (k : ℝ) := (hball_props z hz_cball).2
      _ < c_exp * r_k := hlt_rk
      _ = expZeroLowerConst α * r_k * ‖A‖ := by dsimp only [c_exp]; ring
      _ ≤ ‖f z‖ := hlow
  have hs_uni : ∀ z ∈ Metric.sphere (c k) r_uni, ‖g z‖ < ‖f z‖ := by
    intro z hz
    have hlow := exp_sub_const_simple_zero_lower_bound hA hα hfck hr_uni_pos hr_uni_le hz
    have hlt_uni : K_pert / (k : ℝ) < c_exp * r_uni := by
      have h1 : K_pert < c_exp * C_loc := by
        dsimp only [C_loc]
        have h2 : c_exp * (2 * K_pert / c_exp + 1) = 2 * K_pert + c_exp := by
          field_simp [hc_exp.ne']
        linarith
      calc
        K_pert / (k : ℝ) < (c_exp * C_loc) / (k : ℝ) :=
          div_lt_div_of_pos_right h1 hk_pos
        _ = c_exp * r_k := by dsimp only [r_k]; ring
        _ < c_exp * r_uni := mul_lt_mul_of_pos_left hr_k_lt_uni hc_exp
    calc
      ‖g z‖ ≤ K_pert / (k : ℝ) := (hball_props z (Metric.sphere_subset_closedBall hz)).2
      _ < c_exp * r_uni := hlt_uni
      _ = expZeroLowerConst α * r_uni * ‖A‖ := by dsimp only [c_exp]; ring
      _ ≤ ‖f z‖ := hlow
  have hsub_ball : Metric.closedBall (c k) r_k ⊆ Metric.closedBall (c k) r_uni :=
    Metric.closedBall_subset_closedBall hr_k_lt_uni.le
  obtain ⟨_, w, hw_rk, ⟨hHw, hderiv_Hw⟩, _⟩ :=
    existsUnique_simple_zero_of_rouche_ball hr_k_pos (hf_an.mono hsub_ball) (hg_an.mono hsub_ball)
      hfck hf'ck (hf_uniq r_k hr_k_lt_uni.le) hs_rk
  obtain ⟨_, w_uni, hw_uni, ⟨hHw_uni, _⟩, huniq_uni⟩ :=
    existsUnique_simple_zero_of_rouche_ball hr_uni_pos hf_an hg_an
      hfck hf'ck (hf_uniq r_uni le_rfl) hs_uni
  have hw_in_uni : w ∈ Metric.ball (c k) r_uni :=
    Metric.ball_subset_ball hr_k_lt_uni.le hw_rk
  have hfg_eq_H : (fun z ↦ f z + g z) = H := by ext z; dsimp only [g]; ring
  have hHw0 : H w = 0 := hfg_eq_H ▸ hHw
  have hHw_f : f w + g w = 0 := hHw
  have hw_eq_uni : w = w_uni := huniq_uni w hw_in_uni hHw_f
  have hdenom_w_ne : denom w ≠ 0 := hdenom_ne_open w (Metric.ball_subset_closedBall hw_in_uni)
  have hΔw0 : L.charDelta (w ^ 2) = 0 := (div_eq_zero_iff.mp hHw0).resolve_right hdenom_w_ne
  have hderiv_H_ne : deriv H w ≠ 0 := hfg_eq_H ▸ hderiv_Hw
  have hderiv_Δ_ne : deriv L.charDelta (w ^ 2) ≠ 0 := by
    have hH_at : DifferentiableAt ℂ H w :=
      (hH_an w (Metric.ball_subset_closedBall hw_in_uni)).differentiableAt
    have hprod_eq : (fun z ↦ L.charDelta (z ^ 2)) =ᶠ[𝓝 w] (fun z ↦ denom z * H z) := by
      filter_upwards [isOpen_ball.mem_nhds hw_in_uni] with z hz
      have hdz : denom z ≠ 0 := hdenom_ne_open z (Metric.ball_subset_closedBall hz)
      exact (mul_div_cancel₀ _ hdz).symm
    have hd_prod : HasDerivAt (fun z ↦ denom z * H z)
        (deriv denom w * H w + denom w * deriv H w) w :=
      (hdenom_diff.differentiableAt.hasDerivAt).mul hH_at.hasDerivAt
    have hd_comp : HasDerivAt (fun z ↦ L.charDelta (z ^ 2))
        (deriv L.charDelta (w ^ 2) * (2 * w)) w := by
      have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w := by
        simpa using hasDerivAt_pow 2 w
      exact (L.differentiable_charDelta.differentiableAt.hasDerivAt).comp w hsq
    have heq_deriv : deriv L.charDelta (w ^ 2) * (2 * w) = denom w * deriv H w := by
      have h1 := hd_comp.deriv
      have h2 := hd_prod.deriv
      rw [hprod_eq.deriv_eq] at h1
      rw [hHw0, mul_zero, zero_add] at h2
      exact h1.symm.trans h2
    intro h0
    rw [h0, zero_mul] at heq_deriv
    exact mul_ne_zero hdenom_w_ne hderiv_H_ne heq_deriv.symm
  refine ⟨w, hw_in_uni, hΔw0, hderiv_Δ_ne, ?_, fun w' hw' hΔw' ↦ ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hw_rk
    exact hw_rk.le
  · have hHw' : f w' + g w' = 0 := by
      rw [show f w' + g w' = H w' by dsimp only [g]; ring]
      exact div_eq_zero_iff.mpr (Or.inl hΔw')
    exact (huniq_uni w' hw' hHw').trans hw_eq_uni.symm

/-- **Eq. (2.6) for Branch 1**: for sufficiently large `k ≥ k₀`, `L.rhoBranch1 k` is the unique
zero of `Δ(z²) = 0` in `Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁)`, satisfies
`‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ ≤ C / k`, and gives a simple eigenvalue
`deriv L.charDelta (L.lambdaBranch1 k) ≠ 0`. -/
theorem rhoBranch1_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      L.rhoBranch1 k ∈ Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁) ∧
      L.charDelta (L.lambdaBranch1 k) = 0 ∧
      deriv L.charDelta (L.lambdaBranch1 k) ≠ 0 ∧
      ‖L.rhoBranch1 k - L.asympRhoBranch1 k‖ ≤ C / (k : ℝ) ∧
      ∀ z ∈ Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁),
        L.charDelta (z ^ 2) = 0 → z = L.rhoBranch1 k := by
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  set C₁ := shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁
  set s₁ : ℝ := Real.pi / (‖L.a₁‖ * L.l₁)
  have hs₁ : 0 < s₁ := by have := norm_pos_iff.mpr L.ha₁_ne; have := L.hl₁_pos; positivity
  have him_q : 0 < (-L.a₂ / L.a₁).im := im_neg_a2_div_a1_pos L
  set μ₁ : ℝ := (Real.pi / L.l₁) * (-L.a₂ / L.a₁).im
  have hμ₁ : 0 < μ₁ := mul_pos (div_pos Real.pi_pos L.hl₁_pos) him_q
  set k₁ : ℕ := max (Nat.ceil (2 * ‖C₁‖ / s₁) + 1) (Nat.ceil (2 * |(C₁ * L.a₂).im| / μ₁) + 1)
  have hc_im_sub : ∀ k, |(L.asympRhoBranch1 k * L.a₁).im| ≤ |(C₁ * L.a₁).im| := by
    intro k
    have hmul : L.asympRhoBranch1 k * L.a₁ =
        ((-(k : ℝ) * Real.pi / L.l₁ : ℝ) : ℂ) + C₁ * L.a₁ := by
      rw [L.asympRhoBranch1_def, add_mul]
      have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
      push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
    rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
  have hc_norm : ∀ k ≥ k₁, (s₁ / 2) * (k : ℝ) ≤ ‖L.asympRhoBranch1 k‖ := by
    intro k hk
    have hk_ge : 2 * ‖C₁‖ / s₁ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * ‖C₁‖ / s₁) + 1 ≤ k := (le_max_left _ _).trans hk
      have hcast : ((Nat.ceil (2 * ‖C₁‖ / s₁) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * ‖C₁‖ / s₁)]
    have hC₁_le : ‖C₁‖ ≤ (s₁ / 2) * (k : ℝ) := by
      have h1 : 2 * ‖C₁‖ ≤ s₁ * (k : ℝ) :=
        (div_le_iff₀ hs₁).mp hk_ge |>.trans_eq (mul_comm _ _)
      linarith
    have hlead_norm : ‖(k : ℂ) * Real.pi / (L.a₁ * L.l₁)‖ = s₁ * (k : ℝ) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg L.hl₁_pos.le]
      dsimp only [s₁]; ring
    have htri := norm_sub_norm_le (-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))) (-C₁)
    rw [sub_neg_eq_add, norm_neg, norm_neg, hlead_norm] at htri
    rw [L.asympRhoBranch1_def]
    linarith
  have hc_im_dom : ∀ k ≥ k₁, (μ₁ / (3 * s₁)) * ‖L.asympRhoBranch1 k‖ ≤
      (L.asympRhoBranch1 k * L.a₂).im := by
    intro k hk
    have hk_ge1 : 2 * ‖C₁‖ / s₁ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * ‖C₁‖ / s₁) + 1 ≤ k := (le_max_left _ _).trans hk
      have hcast : ((Nat.ceil (2 * ‖C₁‖ / s₁) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * ‖C₁‖ / s₁)]
    have hk_ge2 : 2 * |(C₁ * L.a₂).im| / μ₁ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * |(C₁ * L.a₂).im| / μ₁) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (2 * |(C₁ * L.a₂).im| / μ₁) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * |(C₁ * L.a₂).im| / μ₁)]
    have hC₁_le : ‖C₁‖ ≤ (s₁ / 2) * (k : ℝ) := by
      have h1 : 2 * ‖C₁‖ ≤ s₁ * (k : ℝ) :=
        (div_le_iff₀ hs₁).mp hk_ge1 |>.trans_eq (mul_comm _ _)
      linarith
    have hC₁_im_le : |(C₁ * L.a₂).im| ≤ (μ₁ / 2) * (k : ℝ) := by
      have h1 : 2 * |(C₁ * L.a₂).im| ≤ μ₁ * (k : ℝ) :=
        (div_le_iff₀ hμ₁).mp hk_ge2 |>.trans_eq (mul_comm _ _)
      linarith
    have hnorm_up : ‖L.asympRhoBranch1 k‖ ≤ (3 * s₁ / 2) * (k : ℝ) := by
      rw [L.asympRhoBranch1_def]
      have hlead_norm : ‖-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))‖ = s₁ * (k : ℝ) := by
        rw [norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg L.hl₁_pos.le]
        dsimp only [s₁]; ring
      calc
        ‖-((k : ℂ) * Real.pi / (L.a₁ * L.l₁)) + C₁‖
            ≤ ‖-((k : ℂ) * Real.pi / (L.a₁ * L.l₁))‖ + ‖C₁‖ := norm_add_le _ _
        _ = s₁ * (k : ℝ) + ‖C₁‖ := by rw [hlead_norm]
        _ ≤ (3 * s₁ / 2) * (k : ℝ) := by linarith
    have him_eq : (L.asympRhoBranch1 k * L.a₂).im = μ₁ * (k : ℝ) + (C₁ * L.a₂).im := by
      have hmul : L.asympRhoBranch1 k * L.a₂ =
          (((k : ℝ) * (Real.pi / L.l₁) : ℝ) : ℂ) * (-L.a₂ / L.a₁) + C₁ * L.a₂ := by
        rw [L.asympRhoBranch1_def, add_mul]
        have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
        push_cast; field_simp [L.ha₁_ne, hl₁_ne]; rfl
      rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      dsimp only [μ₁]; ring
    have him_ge : (μ₁ / 2) * (k : ℝ) ≤ (L.asympRhoBranch1 k * L.a₂).im := by
      rw [him_eq]; linarith [neg_abs_le (C₁ * L.a₂).im]
    calc
      (μ₁ / (3 * s₁)) * ‖L.asympRhoBranch1 k‖
          ≤ (μ₁ / (3 * s₁)) * ((3 * s₁ / 2) * (k : ℝ)) := by gcongr
      _ = (μ₁ / 2) * (k : ℝ) := by field_simp [hs₁.ne']
      _ ≤ (L.asympRhoBranch1 k * L.a₂).im := him_ge
  obtain ⟨k₀, C_loc, hC_loc, hrouche⟩ := rouche_unique_simple_zero_ray L F
    L.a₂ L.a₁ (-L.omegaPlusL) (-L.omegaMinusL / L.omegaPlusL) L.l₂ L.l₁
    L.ha₁_ne L.hl₂_pos L.hl₁_pos (neg_ne_zero.mpr hwp) (div_ne_zero (neg_ne_zero.mpr hwm) hwp)
    (charDeltaLead_factor_branch1 L) (fun _ ↦ mul_comm _ _)
    L.asympRhoBranch1 (L.exp_neg_two_I_mul_asympRhoBranch1)
    (abs_nonneg _) (by positivity) (half_pos hs₁) hc_im_sub hc_im_dom hc_norm
  refine ⟨k₀, C_loc, hC_loc, fun k hk ↦ ?_⟩
  obtain ⟨w, hw_ball, hΔw, hderiv_w, hdist_w, huniq_w⟩ := hrouche k hk
  have hex_uniq : ∃! z : ℂ, z ∈ Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁) ∧
      L.charDelta (z ^ 2) = 0 :=
    ⟨w, ⟨hw_ball, hΔw⟩, fun z ⟨hz_b, hz_0⟩ ↦ huniq_w z hz_b hz_0⟩
  have hrho_eq : L.rhoBranch1 k = w :=
    L.rhoBranch1_eq_of_existsUnique k hex_uniq hw_ball hΔw
  rw [L.lambdaBranch1_def, hrho_eq]
  exact ⟨hw_ball, hΔw, hderiv_w, hdist_w, huniq_w⟩

/-- **Eq. (2.6) for Branch 2**: for sufficiently large `k ≥ k₀`, `L.rhoBranch2 k` is the unique
zero of `Δ(z²) = 0` in `Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂)`, satisfies
`‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ ≤ C / k`, and gives a simple eigenvalue
`deriv L.charDelta (L.lambdaBranch2 k) ≠ 0`. -/
theorem rhoBranch2_asymptotics (L : JumpSturmLiouville) [IsRegularJumpSL L]
    (F : HasBirkhoffSectorFSS L) :
    ∃ k₀ : ℕ, ∃ C ≥ (0 : ℝ), ∀ k ≥ k₀,
      L.rhoBranch2 k ∈ Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂) ∧
      L.charDelta (L.lambdaBranch2 k) = 0 ∧
      deriv L.charDelta (L.lambdaBranch2 k) ≠ 0 ∧
      ‖L.rhoBranch2 k - L.asympRhoBranch2 k‖ ≤ C / (k : ℝ) ∧
      ∀ z ∈ Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂),
        L.charDelta (z ^ 2) = 0 → z = L.rhoBranch2 k := by
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  have hwm : L.omegaMinusL ≠ 0 := IsRegularJumpSL.omegaMinus_ne
  set C₂ := shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂
  set s₂ : ℝ := Real.pi / (‖L.a₂‖ * L.l₂)
  have hs₂ : 0 < s₂ := by have := norm_pos_iff.mpr L.ha₂_ne; have := L.hl₂_pos; positivity
  have him_q : 0 < (L.a₁ / L.a₂).im := im_a1_div_a2_pos L
  set μ₂ : ℝ := (Real.pi / L.l₂) * (L.a₁ / L.a₂).im
  have hμ₂ : 0 < μ₂ := mul_pos (div_pos Real.pi_pos L.hl₂_pos) him_q
  set k₁ : ℕ := max (Nat.ceil (2 * ‖C₂‖ / s₂) + 1) (Nat.ceil (2 * |(C₂ * L.a₁).im| / μ₂) + 1)
  have hc_im_sub : ∀ k, |(L.asympRhoBranch2 k * L.a₂).im| ≤ |(C₂ * L.a₂).im| := by
    intro k
    have hmul : L.asympRhoBranch2 k * L.a₂ =
        (((k : ℝ) * Real.pi / L.l₂ : ℝ) : ℂ) + C₂ * L.a₂ := by
      rw [L.asympRhoBranch2_def, add_mul]
      have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
      push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
    rw [hmul, Complex.add_im, Complex.ofReal_im, zero_add]
  have hc_norm : ∀ k ≥ k₁, (s₂ / 2) * (k : ℝ) ≤ ‖L.asympRhoBranch2 k‖ := by
    intro k hk
    have hk_ge : 2 * ‖C₂‖ / s₂ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * ‖C₂‖ / s₂) + 1 ≤ k := (le_max_left _ _).trans hk
      have hcast : ((Nat.ceil (2 * ‖C₂‖ / s₂) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * ‖C₂‖ / s₂)]
    have hC₂_le : ‖C₂‖ ≤ (s₂ / 2) * (k : ℝ) := by
      have h1 : 2 * ‖C₂‖ ≤ s₂ * (k : ℝ) :=
        (div_le_iff₀ hs₂).mp hk_ge |>.trans_eq (mul_comm _ _)
      linarith
    have hlead_norm : ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂)‖ = s₂ * (k : ℝ) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg L.hl₂_pos.le]
      dsimp only [s₂]; ring
    have htri := norm_sub_norm_le ((k : ℂ) * Real.pi / (L.a₂ * L.l₂)) (-C₂)
    rw [sub_neg_eq_add, norm_neg, hlead_norm] at htri
    rw [L.asympRhoBranch2_def]
    linarith
  have hc_im_dom : ∀ k ≥ k₁, (μ₂ / (3 * s₂)) * ‖L.asympRhoBranch2 k‖ ≤
      (L.asympRhoBranch2 k * L.a₁).im := by
    intro k hk
    have hk_ge1 : 2 * ‖C₂‖ / s₂ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * ‖C₂‖ / s₂) + 1 ≤ k := (le_max_left _ _).trans hk
      have hcast : ((Nat.ceil (2 * ‖C₂‖ / s₂) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * ‖C₂‖ / s₂)]
    have hk_ge2 : 2 * |(C₂ * L.a₁).im| / μ₂ ≤ (k : ℝ) := by
      have hnat : Nat.ceil (2 * |(C₂ * L.a₁).im| / μ₂) + 1 ≤ k := (le_max_right _ _).trans hk
      have hcast : ((Nat.ceil (2 * |(C₂ * L.a₁).im| / μ₂) : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
        exact_mod_cast hnat
      linarith [Nat.le_ceil (2 * |(C₂ * L.a₁).im| / μ₂)]
    have hC₂_le : ‖C₂‖ ≤ (s₂ / 2) * (k : ℝ) := by
      have h1 : 2 * ‖C₂‖ ≤ s₂ * (k : ℝ) :=
        (div_le_iff₀ hs₂).mp hk_ge1 |>.trans_eq (mul_comm _ _)
      linarith
    have hC₂_im_le : |(C₂ * L.a₁).im| ≤ (μ₂ / 2) * (k : ℝ) := by
      have h1 : 2 * |(C₂ * L.a₁).im| ≤ μ₂ * (k : ℝ) :=
        (div_le_iff₀ hμ₂).mp hk_ge2 |>.trans_eq (mul_comm _ _)
      linarith
    have hnorm_up : ‖L.asympRhoBranch2 k‖ ≤ (3 * s₂ / 2) * (k : ℝ) := by
      rw [L.asympRhoBranch2_def]
      have hlead_norm : ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂)‖ = s₂ * (k : ℝ) := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Real.norm_of_nonneg L.hl₂_pos.le]
        dsimp only [s₂]; ring
      calc
        ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂) + C₂‖
            ≤ ‖(k : ℂ) * Real.pi / (L.a₂ * L.l₂)‖ + ‖C₂‖ := norm_add_le _ _
        _ = s₂ * (k : ℝ) + ‖C₂‖ := by rw [hlead_norm]
        _ ≤ (3 * s₂ / 2) * (k : ℝ) := by linarith
    have him_eq : (L.asympRhoBranch2 k * L.a₁).im = μ₂ * (k : ℝ) + (C₂ * L.a₁).im := by
      have hmul : L.asympRhoBranch2 k * L.a₁ =
          (((k : ℝ) * (Real.pi / L.l₂) : ℝ) : ℂ) * (L.a₁ / L.a₂) + C₂ * L.a₁ := by
        rw [L.asympRhoBranch2_def, add_mul]
        have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
        push_cast; field_simp [L.ha₂_ne, hl₂_ne]; rfl
      rw [hmul, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      dsimp only [μ₂]; ring
    have him_ge : (μ₂ / 2) * (k : ℝ) ≤ (L.asympRhoBranch2 k * L.a₁).im := by
      rw [him_eq]; linarith [neg_abs_le (C₂ * L.a₁).im]
    calc
      (μ₂ / (3 * s₂)) * ‖L.asympRhoBranch2 k‖
          ≤ (μ₂ / (3 * s₂)) * ((3 * s₂ / 2) * (k : ℝ)) := by gcongr
      _ = (μ₂ / 2) * (k : ℝ) := by field_simp [hs₂.ne']
      _ ≤ (L.asympRhoBranch2 k * L.a₁).im := him_ge
  obtain ⟨k₀, C_loc, hC_loc, hrouche⟩ := rouche_unique_simple_zero_ray L F
    L.a₁ L.a₂ (-L.omegaPlusL) (L.omegaMinusL / L.omegaPlusL) L.l₁ L.l₂
    L.ha₂_ne L.hl₁_pos L.hl₂_pos (neg_ne_zero.mpr hwp) (div_ne_zero hwm hwp)
    (charDeltaLead_factor_branch2 L) (fun _ ↦ rfl)
    L.asympRhoBranch2 (L.exp_neg_two_I_mul_asympRhoBranch2)
    (abs_nonneg _) (by positivity) (half_pos hs₂) hc_im_sub hc_im_dom hc_norm
  refine ⟨k₀, C_loc, hC_loc, fun k hk ↦ ?_⟩
  obtain ⟨w, hw_ball, hΔw, hderiv_w, hdist_w, huniq_w⟩ := hrouche k hk
  have hex_uniq : ∃! z : ℂ, z ∈ Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂) ∧
      L.charDelta (z ^ 2) = 0 :=
    ⟨w, ⟨hw_ball, hΔw⟩, fun z ⟨hz_b, hz_0⟩ ↦ huniq_w z hz_b hz_0⟩
  have hrho_eq : L.rhoBranch2 k = w :=
    L.rhoBranch2_eq_of_existsUnique k hex_uniq hw_ball hΔw
  rw [L.lambdaBranch2_def, hrho_eq]
  exact ⟨hw_ball, hΔw, hderiv_w, hdist_w, huniq_w⟩

end Papers.arxiv_2402_05697
