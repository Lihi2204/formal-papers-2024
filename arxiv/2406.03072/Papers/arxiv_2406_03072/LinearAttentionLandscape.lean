module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v1),
   https://arxiv.org/abs/2406.03072v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_03072.LinearAttentionLandscape4D

/-!
# Linear-Attention 3D Critical-Point Landscape and Non-Vacuity Witnesses

This module formalizes under standard Lean axioms the complete classification of 3D critical
points, global minima, bad local minima, local maxima, strict saddle points, stationary points,
and strict loss-value ordering for the optimal-bias 3D linear-attention population loss, together
with concrete low-switching and high-switching non-vacuity witnesses across both the 4D and 3D
landscapes.

## Main declarations

- `Papers.arxiv_2406_03072.attnThetaGlobalSet`, `attnThetaLocalMinSet`,
  `attnThetaLocalMaxSet`, `attnThetaSaddleSet`, `attnThetaStationSet`,
  `isMinOn_linearAttnLoss3D_iff`, `isLocalMin_of_mem_attnThetaLocalMinSet`,
  `isLocalMax_of_mem_attnThetaLocalMaxSet`, `saddle_of_mem_attnThetaSaddleSet`,
  `hasGradientAt_of_mem_attnThetaStationSet`, `setOf_hasGradientAt_linearAttnLoss3D`,
  `linearAttnLoss3D_strict_ordering`: 3D critical-point classification and strict loss-value
  ordering.
- `Papers.arxiv_2406_03072.nonvacuity_lowSwitch_witness`,
  `Papers.arxiv_2406_03072.nonvacuity_highSwitch_witness`: concrete non-vacuity witnesses for
  both the 4D and 3D critical sets.

## Source correspondence

- `arXiv:2406.03072v1`, `gf_analysis_linear_attn.tex`.
- `arXiv:2406.03072v1`, `optimality_conditions_linear_attn.tex`.

## Formalization Notes

- None in this module (see `Papers.arxiv_2406_03072.LinearAttentionLandscape4D` for the 4D
  loss-ordering display discrepancy in `\label{thm:all_character_lin_attn}`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology Matrix

/-! ### Private convexity and perturbation helpers for 3D critical points -/

private lemma norm_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, |x i| := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, by
    simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun i : Fin n ↦ |x i|) (fun _ _ ↦ abs_nonneg _)⟩

private lemma not_isLocalMin_of_ball_lt {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x : E}
    (h : ∀ r > 0, ∃ y ∈ Metric.ball x r, f y < f x) : ¬ IsLocalMin f x := fun hmin ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmin
  obtain ⟨y, hyb, hylt⟩ := h r hr; exact not_lt_of_ge (hball y hyb) hylt

private lemma not_isLocalMax_of_ball_gt {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x : E}
    (h : ∀ r > 0, ∃ y ∈ Metric.ball x r, f x < f y) : ¬ IsLocalMax f x := fun hmax ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hmax
  obtain ⟨y, hyb, hygt⟩ := h r hr; exact not_lt_of_ge (hball y hyb) hygt

private lemma strictMono_one_add_two_mul_abs : StrictMono (fun w : ℝ ↦ 1 + 2 * w * |w|) := by
  intro a b hab
  have hmul : a * |a| < b * |b| := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]; nlinarith
    · rw [abs_of_nonpos ha, abs_of_pos hb]; nlinarith [sq_nonneg a, sq_nonneg b]
    · exact absurd (ha.trans hab) (not_lt.mpr hb)
    · rw [abs_of_pos ha, abs_of_pos hb]; nlinarith
  linarith

private lemma one_add_two_mul_abs_eq_zero_iff (w : ℝ) :
    1 + 2 * w * |w| = 0 ↔ w = -1 / Real.sqrt 2 := by
  constructor
  · intro hw
    have hw_neg : w < 0 := by
      by_contra hle; rw [abs_of_nonneg (not_lt.mp hle)] at hw; nlinarith [sq_nonneg w]
    rw [abs_of_neg hw_neg] at hw
    have h := congrArg Real.sqrt (show w ^ 2 = 1 / 2 by linarith)
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hw_neg, Real.sqrt_div (by norm_num), Real.sqrt_one] at h
    rw [← neg_neg w, h]; ring
  · rintro rfl
    rw [abs_div, abs_neg, abs_one, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; linarith

private lemma deriv_phi_comp_nonneg {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {E : ℝ} (hsign : 0 ≤ (p + q - 1) * E) :
    phi p q 0 ≤ phi p q E := by
  have hd : HasDerivAt (phi p q) (deriv (phi p q) 0) 0 := by
    rw [deriv_phi hp hq 0]; exact hasDerivAt_phi hp hq 0
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  rcases lt_trichotomy E 0 with hlt | rfl | hgt
  · have hs := (strictConvexOn_phi hp hq).slope_lt_of_hasDerivAt (Set.mem_univ E)
      (Set.mem_univ 0) hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), deriv_phi_zero hp hq] at hs
    have hpq : p + q - 1 ≤ 0 := by nlinarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpi.le hpq]
  · exact le_rfl
  · have hs := (strictConvexOn_phi hp hq).lt_slope_of_hasDerivAt (Set.mem_univ 0)
      (Set.mem_univ E) hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), deriv_phi_zero hp hq] at hs
    have hpq : 0 ≤ p + q - 1 := by nlinarith
    nlinarith [mul_nonneg hpi.le hpq]

private lemma eStar_neg_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : eStar p q < 0 ↔ 1 < p + q := by
  have hnum : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have hden : 0 < p * q := mul_pos hp.1 hq.1
  rw [eStar_def, Real.log_neg_iff (div_pos hnum hden), div_lt_one hden]
  constructor <;> intro h <;> nlinarith

private lemma eStar_pos_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < eStar p q ↔ p + q < 1 := by
  have hnum : 0 < (1 - p) * (1 - q) := mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)
  have hden : 0 < p * q := mul_pos hp.1 hq.1
  rw [eStar_def, Real.log_pos_iff (div_pos hnum hden).le, one_lt_div hden]
  constructor <;> intro h <;> nlinarith

private lemma eStar_ne_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) : eStar p q ≠ 0 := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact ((eStar_pos_iff hp hq).mpr hlt).ne'
  · exact ((eStar_neg_iff hp hq).mpr hgt).ne

private lemma phi_le_phi_zero_local {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {E : ℝ}
    (h1 : (0 ≤ E ∧ E ≤ eStar p q) ∨ (eStar p q ≤ E ∧ E ≤ 0)) :
    phi p q E ≤ phi p q 0 := by
  have hmin : phi p q (eStar p q) ≤ phi p q 0 := isMinOn_phi_eStar hp hq (Set.mem_univ 0)
  rcases eq_or_ne (eStar p q) 0 with h0 | hne
  · have hE : E = 0 := by rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    rw [hE]
  · set t := E / eStar p q
    have ht : 0 ≤ t ∧ t ≤ 1 := by
      rcases h1 with ⟨h0E, hEs⟩ | ⟨hEs, hE0⟩
      · have hp' : 0 < eStar p q := lt_of_le_of_ne (h0E.trans hEs) hne.symm
        exact ⟨div_nonneg h0E hp'.le, (div_le_one hp').mpr hEs⟩
      · have hn' : eStar p q < 0 := lt_of_le_of_ne (hEs.trans hE0) hne
        exact ⟨div_nonneg_of_nonpos hE0 hn'.le, by
          have := (div_le_one (neg_pos.mpr hn')).mpr (neg_le_neg hEs)
          rwa [neg_div_neg_eq] at this⟩
    have hconv := (strictConvexOn_phi hp hq).convexOn.2 (Set.mem_univ 0)
      (Set.mem_univ (eStar p q)) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [show (1 - t) • (0 : ℝ) + t • eStar p q = E by
      simp [t, smul_eq_mul, div_mul_cancel₀ E hne]] at hconv
    simp only [smul_eq_mul] at hconv; nlinarith

private lemma exists_phi_sign_near_e_zero {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {w0 a0 s : ℝ} (_hs : s ≠ 0)
    (hs_cond : (s < 0 ∧ (p + q - 1) * (1 + 2 * w0 * |w0|) ≤ 0) ∨
      (0 < s ∧ 1 + 2 * w0 * |w0| = 0)) :
    ∀ r > 0, ∃ w' : ℝ, |w' - w0| < r ∧
      ∀ δ0 > 0, ∃ e' : ℝ, 0 < e' ∧ e' < δ0 ∧
        0 < s * (phi p q (linearAttnEnergy e' w' a0) - phi p q 0) := by
  intro r hr
  have ⟨w', hw'_dist, hw'_sign⟩ : ∃ w' : ℝ, |w' - w0| < r ∧
      0 < s * ((p + q - 1) * (1 + 2 * w' * |w'|)) := by
    rcases hs_cond with ⟨hs_neg, hle⟩ | ⟨hs_pos, hw0⟩
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact ⟨w0, by simpa, mul_pos_of_neg_of_neg hs_neg hlt⟩
      · have hw0 : 1 + 2 * w0 * |w0| = 0 :=
          (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hpq)
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq) with hpq_lt | hpq_gt
        · refine ⟨w0 + r / 2, by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith, ?_⟩
          have h1w : 0 < 1 + 2 * (w0 + r / 2) * |w0 + r / 2| := by
            rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
          exact mul_pos_of_neg_of_neg hs_neg (mul_neg_of_neg_of_pos hpq_lt h1w)
        · refine ⟨w0 - r / 2,
            by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith, ?_⟩
          have h1w : 1 + 2 * (w0 - r / 2) * |w0 - r / 2| < 0 := by
            rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
          exact mul_pos_of_neg_of_neg hs_neg (mul_neg_of_pos_of_neg hpq_gt h1w)
    · rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq) with hpq_lt | hpq_gt
      · refine ⟨w0 - r / 2,
          by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]; linarith, ?_⟩
        have h1w : 1 + 2 * (w0 - r / 2) * |w0 - r / 2| < 0 := by
          rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
        exact mul_pos hs_pos (mul_pos_of_neg_of_neg hpq_lt h1w)
      · refine ⟨w0 + r / 2, by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith, ?_⟩
        have h1w : 0 < 1 + 2 * (w0 + r / 2) * |w0 + r / 2| := by
          rw [← hw0]; exact strictMono_one_add_two_mul_abs (by linarith)
        exact mul_pos hs_pos (mul_pos hpq_gt h1w)
  refine ⟨w', hw'_dist, fun δ0 hδ0 ↦ ?_⟩
  set c := 1 + 2 * w' * |w'|
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  have hphi0 : HasDerivAt (fun t : ℝ ↦ phi p q (t * c))
      (piZero p q * piOne p q * ((p + q - 1) * c)) 0 := by
    have hc := (hasDerivAt_phi hp hq (0 * c)).comp 0 ((hasDerivAt_id 0).mul_const c)
    rw [zero_mul, ← deriv_phi hp hq 0, deriv_phi_zero hp hq] at hc
    simpa [Function.comp_def, mul_assoc] using hc
  have hslope := hasDerivAt_iff_tendsto_slope.mp ((hphi0.sub_const (phi p q 0)).const_mul s)
  have hlim : 0 < s * (piZero p q * piOne p q * ((p + q - 1) * c)) := by
    rw [show s * (piZero p q * piOne p q * ((p + q - 1) * c)) =
      (piZero p q * piOne p q) * (s * ((p + q - 1) * c)) by ring]
    exact mul_pos hpi hw'_sign
  have hev_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s * (phi p q (t * c) - phi p q 0) := by
    filter_upwards [nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht)
      (hslope.eventually (lt_mem_nhds hlim)), eventually_mem_nhdsWithin] with t ht htpos
    rw [slope_def_field, zero_mul, sub_self, mul_zero, sub_zero, sub_zero,
      lt_div_iff₀ htpos, zero_mul] at ht
    exact ht
  have hca : ContinuousAt (fun e : ℝ ↦ 1 + a0 * e ^ 2) 0 := by fun_prop
  have hte0 : Tendsto (fun e : ℝ ↦ e ^ 2 * (1 + a0 * e ^ 2)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun e : ℝ ↦ e ^ 2 * (1 + a0 * e ^ 2)) :=
      (continuous_pow 2).mul (continuous_const.add (continuous_const.mul (continuous_pow 2)))
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hte : Tendsto (fun e : ℝ ↦ e ^ 2 * (1 + a0 * e ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hte0.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [(hca.eventually (lt_mem_nhds
        (by norm_num : (0 : ℝ) < 1 + a0 * 0 ^ 2))).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with e ha (he : 0 < e)
    exact mul_pos (pow_pos he 2) ha
  have he_lt : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < δ0 :=
    ((continuousAt_id : ContinuousAt id (0 : ℝ)).eventually
      (gt_mem_nhds hδ0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e', he'_pos, he'_lt, hphi⟩ :=
    (eventually_mem_nhdsWithin.and (he_lt.and (hte.eventually hev_t))).exists
  exact ⟨e', he'_pos, he'_lt, by simpa [linearAttnEnergy_def, c] using hphi⟩

/-! ### Section 5: 3D critical-point landscape -/

/-- Set of 3D global minima $\Theta_\ast(p, q) \subseteq \mathbb{R}^3$. -/
noncomputable def attnThetaGlobalSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | linearAttnEnergy (θ 0) (θ 1) (θ 2) = eStar p q}

/-- Membership characterization for `attnThetaGlobalSet`. -/
theorem mem_attnThetaGlobalSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ attnThetaGlobalSet p q ↔
      linearAttnEnergy (θ 0) (θ 1) (θ 2) = Real.log ((1 - q) * (1 - p) / (p * q)) := by
  rw [attnThetaGlobalSet, Set.mem_ofPred_eq, eStar_def, mul_comm (1 - q)]

/-- Set of 3D local minima $\Theta_{\mathrm{min}}(p, q) \subseteq \mathbb{R}^3$. -/
noncomputable def attnThetaLocalMinSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * θ 1 * |θ 1|)}

/-- Membership characterization for `attnThetaLocalMinSet`. -/
theorem mem_attnThetaLocalMinSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ attnThetaLocalMinSet p q ↔ θ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) := Iff.rfl

/-- Set of 3D local maxima $\Theta_{\mathrm{max}}(p, q) \subseteq \mathbb{R}^3$. -/
noncomputable def attnThetaLocalMaxSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 = 0 ∧ (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) < 0}

/-- Membership characterization for `attnThetaLocalMaxSet`. -/
theorem mem_attnThetaLocalMaxSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ attnThetaLocalMaxSet p q ↔ θ 0 = 0 ∧ (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) < 0 := Iff.rfl

/-- Set of 3D saddle points $\Theta_{\mathrm{sad}}(p, q) = \{(0, -1/\sqrt{2}, a)\}$. -/
noncomputable def attnThetaSaddleSet (_p _q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 = 0 ∧ θ 1 = -1 / Real.sqrt 2}

/-- Membership characterization for `attnThetaSaddleSet`. -/
theorem mem_attnThetaSaddleSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ attnThetaSaddleSet p q ↔ θ 0 = 0 ∧ θ 1 = -1 / Real.sqrt 2 := Iff.rfl

/-- Set of 3D stationary points $\Theta_{\mathrm{station}}(p, q) \subseteq \mathbb{R}^3$. -/
noncomputable def attnThetaStationSet (_p _q : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 ≠ 0 ∧ 1 + θ 2 * (θ 0) ^ 2 = 0 ∧ 1 + 2 * θ 1 * |θ 1| = 0}

/-- Membership characterization for `attnThetaStationSet`. -/
theorem mem_attnThetaStationSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    θ ∈ attnThetaStationSet p q ↔
      θ 0 ≠ 0 ∧ 1 + θ 2 * (θ 0) ^ 2 = 0 ∧ 1 + 2 * θ 1 * |θ 1| = 0 := Iff.rfl

/-- Global minimality characterization in 3D: `IsMinOn (linearAttnLoss3D ...) Set.univ θ` holds if
and only if `θ ∈ attnThetaGlobalSet p q`. -/
theorem isMinOn_linearAttnLoss3D_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 3)) :
    IsMinOn (linearAttnLoss3D p q hp hq N) Set.univ θ ↔ θ ∈ attnThetaGlobalSet p q := by
  constructor
  · intro hmin
    have hle : linearAttnLoss3D p q hp hq N θ ≤
        linearAttnLoss3D p q hp hq N !₂[(1 : ℝ), 0, eStar p q - 1] :=
      hmin (Set.mem_univ !₂[(1 : ℝ), 0, eStar p q - 1])
    rw [linearAttnLoss3D_eq_phi hp hq hN, linearAttnLoss3D_eq_phi hp hq hN, show linearAttnEnergy
      (!₂[(1 : ℝ), 0, eStar p q - 1] 0) (!₂[(1 : ℝ), 0, eStar p q - 1] 1)
      (!₂[(1 : ℝ), 0, eStar p q - 1] 2) = eStar p q by
        change linearAttnEnergy 1 0 (eStar p q - 1) = _
        rw [linearAttnEnergy_def]; norm_num] at hle
    exact (phi_eq_phi_eStar_iff hp hq _).mp
      (le_antisymm hle (isMinOn_phi_eStar hp hq (Set.mem_univ _)))
  · intro hθ θ' _
    change linearAttnLoss3D p q hp hq N θ ≤ linearAttnLoss3D p q hp hq N θ'
    rw [linearAttnLoss3D_eq_phi hp hq hN, linearAttnLoss3D_eq_phi hp hq hN]
    rw [attnThetaGlobalSet, Set.mem_ofPred_eq] at hθ
    rw [hθ]; exact isMinOn_phi_eStar hp hq (Set.mem_univ _)

/-- Every point of `attnThetaLocalMinSet p q` is a local minimum of `linearAttnLoss3D`. -/
theorem isLocalMin_of_mem_attnThetaLocalMinSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ attnThetaLocalMinSet p q) :
    IsLocalMin (linearAttnLoss3D p q hp hq N) θ := by
  rw [mem_attnThetaLocalMinSet_iff] at hθ
  have hc0 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + x 2 * (x 0) ^ 2) θ := by
    fun_prop
  have hc1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p + q - 1) * (1 + 2 * x 1 * |x 1|)) θ := by fun_prop
  have hnb : ∀ᶠ x in 𝓝 θ, 0 < 1 + x 2 * (x 0) ^ 2 ∧ 0 < (p + q - 1) * (1 + 2 * x 1 * |x 1|) :=
    (hc0.eventually (lt_mem_nhds (by dsimp only; rw [hθ.1]; norm_num))).and
      (hc1.eventually (lt_mem_nhds hθ.2))
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [hnb] with x hx
  rw [linearAttnLoss3D_eq_phi hp hq hN, linearAttnLoss3D_eq_phi hp hq hN, hθ.1,
    linearAttnEnergy_zero_e]
  refine deriv_phi_comp_nonneg hp hq ?_
  rw [linearAttnEnergy_def, show (p + q - 1) *
      (x 0 ^ 2 * (1 + x 2 * x 0 ^ 2) * (1 + 2 * x 1 * |x 1|)) =
      (x 0 ^ 2 * (1 + x 2 * x 0 ^ 2)) * ((p + q - 1) * (1 + 2 * x 1 * |x 1|)) by ring]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hx.1.le) hx.2.le

/-- Every point of `attnThetaLocalMaxSet p q` is a local maximum of `linearAttnLoss3D` when
`p + q ≠ 1`. -/
theorem isLocalMax_of_mem_attnThetaLocalMaxSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ attnThetaLocalMaxSet p q) :
    IsLocalMax (linearAttnLoss3D p q hp hq N) θ := by
  rw [mem_attnThetaLocalMaxSet_iff] at hθ
  have hc0 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + x 2 * (x 0) ^ 2) θ := by
    fun_prop
  have hc1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (p + q - 1) * (1 + 2 * x 1 * |x 1|)) θ := by fun_prop
  have hcE : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      |linearAttnEnergy (x 0) (x 1) (x 2)|) θ :=
    (hasGradientAt_linearAttnEnergy θ).continuousAt.abs
  have hnb : ∀ᶠ x in 𝓝 θ, (0 < 1 + x 2 * (x 0) ^ 2 ∧
      (p + q - 1) * (1 + 2 * x 1 * |x 1|) < 0) ∧
      |linearAttnEnergy (x 0) (x 1) (x 2)| < |eStar p q| :=
    ((hc0.eventually (lt_mem_nhds (by dsimp only; rw [hθ.1]; norm_num))).and
      (hc1.eventually (gt_mem_nhds hθ.2))).and (hcE.eventually (gt_mem_nhds (by
        dsimp only; rw [hθ.1, linearAttnEnergy_zero_e, abs_zero]
        exact abs_pos.mpr (eStar_ne_zero hp hq hpq))))
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [hnb] with x ⟨⟨ha_pos, hneg⟩, hE_lt⟩
  rw [linearAttnLoss3D_eq_phi hp hq hN, linearAttnLoss3D_eq_phi hp hq hN, hθ.1,
    linearAttnEnergy_zero_e]
  refine phi_le_phi_zero_local hp hq ?_
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq) with hpq_lt | hpq_gt
  · have hs : 0 < 1 + 2 * x 1 * |x 1| := (mul_neg_iff.mp hneg).elim
      (fun ⟨h1, _⟩ ↦ False.elim (lt_asymm hpq_lt h1)) (fun ⟨_, h2⟩ ↦ h2)
    have hE : 0 ≤ linearAttnEnergy (x 0) (x 1) (x 2) := by
      rw [linearAttnEnergy_def]; exact mul_nonneg (mul_nonneg (sq_nonneg _) ha_pos.le) hs.le
    rw [abs_of_nonneg hE, abs_of_pos ((eStar_pos_iff hp hq).mpr (by linarith))] at hE_lt
    exact Or.inl ⟨hE, hE_lt.le⟩
  · have hs : 1 + 2 * x 1 * |x 1| < 0 := (mul_neg_iff.mp hneg).elim
      (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ False.elim (lt_asymm hpq_gt h1))
    have hE : linearAttnEnergy (x 0) (x 1) (x 2) ≤ 0 := by
      rw [linearAttnEnergy_def]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) ha_pos.le) hs.le
    rw [abs_of_nonpos hE, abs_of_neg ((eStar_neg_iff hp hq).mpr (by linarith))] at hE_lt
    exact Or.inr ⟨by linarith, hE⟩

/-- Every point of `attnThetaSaddleSet p q` is a strict saddle point of `linearAttnLoss3D`. -/
theorem saddle_of_mem_attnThetaSaddleSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ attnThetaSaddleSet p q) :
    HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ ∧
      ¬ IsLocalMin (linearAttnLoss3D p q hp hq N) θ ∧
      ¬ IsLocalMax (linearAttnLoss3D p q hp hq N) θ ∧
      (∀ r > 0, ∃ θ₁ ∈ Metric.ball θ r,
        linearAttnLoss3D p q hp hq N θ₁ < linearAttnLoss3D p q hp hq N θ) ∧
      (∀ r > 0, ∃ θ₂ ∈ Metric.ball θ r,
        linearAttnLoss3D p q hp hq N θ < linearAttnLoss3D p q hp hq N θ₂) := by
  rw [mem_attnThetaSaddleSet_iff] at hθ
  have hw0 : 1 + 2 * θ 1 * |θ 1| = 0 := (one_add_two_mul_abs_eq_zero_iff (θ 1)).mpr hθ.2
  have hgrad : HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ := by
    convert hasGradientAt_linearAttnLoss3D_phi hp hq hN θ using 1
    rw [hθ.1, linearAttnEnergyGrad_def]; ext i; fin_cases i <;> simp
  have hex : ∀ {s : ℝ}, s ≠ 0 →
      (s < 0 ∧ (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) ≤ 0) ∨ (0 < s ∧ 1 + 2 * θ 1 * |θ 1| = 0) →
      ∀ r > 0, ∃ θ' ∈ Metric.ball θ r,
        0 < s * (linearAttnLoss3D p q hp hq N θ' - linearAttnLoss3D p q hp hq N θ) :=
    fun hs hcond r hr ↦ by
      obtain ⟨w', hw'_dist, he_ex⟩ :=
        exists_phi_sign_near_e_zero hp hq hpq hs hcond (r / 2) (half_pos hr)
      obtain ⟨e', he'_pos, he'_lt, hphi⟩ := he_ex (r / 2) (half_pos hr)
      let θ' : EuclideanSpace ℝ (Fin 3) := !₂[e', w', θ 2]
      refine ⟨θ', Metric.mem_ball.mpr ?_, ?_⟩
      · rw [dist_eq_norm]
        have hle := norm_le_sum_abs (θ' - θ); rw [Fin.sum_univ_three] at hle
        have hc : |(θ' - θ) 0| = e' ∧ |(θ' - θ) 1| = |w' - θ 1| ∧ |(θ' - θ) 2| = 0 := by
          simp [θ', hθ.1, abs_of_pos he'_pos]
        rw [hc.1, hc.2.1, hc.2.2] at hle; linarith
      · rw [linearAttnLoss3D_eq_phi hp hq hN, linearAttnLoss3D_eq_phi hp hq hN, hθ.1,
          linearAttnEnergy_zero_e]; exact hphi
  have hlt_ball : ∀ r > 0, ∃ θ₁ ∈ Metric.ball θ r,
      linearAttnLoss3D p q hp hq N θ₁ < linearAttnLoss3D p q hp hq N θ := fun r hr ↦ by
    obtain ⟨θ₁, hm, h1⟩ :=
      hex (s := -1) (by norm_num) (Or.inl ⟨by norm_num, by rw [hw0, mul_zero]⟩) r hr
    exact ⟨θ₁, hm, by linarith⟩
  have hgt_ball : ∀ r > 0, ∃ θ₂ ∈ Metric.ball θ r,
      linearAttnLoss3D p q hp hq N θ < linearAttnLoss3D p q hp hq N θ₂ := fun r hr ↦ by
    obtain ⟨θ₂, hm, h2⟩ := hex (s := 1) one_ne_zero (Or.inr ⟨by norm_num, hw0⟩) r hr
    exact ⟨θ₂, hm, by linarith⟩
  exact ⟨hgrad, not_isLocalMin_of_ball_lt hlt_ball, not_isLocalMax_of_ball_gt hgt_ball,
    hlt_ball, hgt_ball⟩

/-- Every point of `attnThetaStationSet p q` has gradient `0` for `linearAttnLoss3D`. -/
theorem hasGradientAt_of_mem_attnThetaStationSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ : θ ∈ attnThetaStationSet p q) :
    HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ := by
  rw [mem_attnThetaStationSet_iff] at hθ
  convert hasGradientAt_linearAttnLoss3D_phi hp hq hN θ using 1
  rw [linearAttnEnergyGrad_def]; ext i; fin_cases i <;> simp [hθ.2.1, hθ.2.2]

/-- Complete 3D critical-point classification when `1 ≤ N` and `p + q ≠ 1`. -/
theorem setOf_hasGradientAt_linearAttnLoss3D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    {θ : EuclideanSpace ℝ (Fin 3) | HasGradientAt (linearAttnLoss3D p q hp hq N) 0 θ} =
      attnThetaGlobalSet p q ∪ attnThetaLocalMinSet p q ∪ attnThetaLocalMaxSet p q ∪
        attnThetaSaddleSet p q ∪ attnThetaStationSet p q := by
  ext θ; rw [Set.mem_ofPred_eq]; constructor
  · intro hgrad
    have hzero := (hasGradientAt_linearAttnLoss3D_phi hp hq hN θ).unique hgrad
    rcases eq_or_ne (deriv (phi p q) (linearAttnEnergy (θ 0) (θ 1) (θ 2))) 0 with hd0 | hd_ne
    · exact Or.inl (Or.inl (Or.inl (Or.inl ((deriv_phi_eq_zero_iff hp hq _).mp hd0))))
    · have hEgrad : linearAttnEnergyGrad (θ 0) (θ 1) (θ 2) = 0 :=
        (smul_eq_zero.mp hzero).resolve_left hd_ne
      have hc1 : (linearAttnEnergyGrad (θ 0) (θ 1) (θ 2)) 1 = 0 := by rw [hEgrad]; rfl
      have hc2 : (linearAttnEnergyGrad (θ 0) (θ 1) (θ 2)) 2 = 0 := by rw [hEgrad]; rfl
      rw [linearAttnEnergyGrad_def] at hc1 hc2
      change 4 * θ 0 ^ 2 * (1 + θ 2 * θ 0 ^ 2) * |θ 1| = 0 at hc1
      change θ 0 ^ 4 * (1 + 2 * θ 1 * |θ 1|) = 0 at hc2
      by_cases he0 : θ 0 = 0
      · rcases lt_trichotomy ((p + q - 1) * (1 + 2 * θ 1 * |θ 1|)) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inl (Or.inr ⟨he0, hlt⟩))
        · exact Or.inl (Or.inr ⟨he0, (one_add_two_mul_abs_eq_zero_iff (θ 1)).mp
            ((mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hpq))⟩)
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he0, hgt⟩)))
      · have hw0 : 1 + 2 * θ 1 * |θ 1| = 0 :=
          (mul_eq_zero.mp hc2).resolve_left (pow_ne_zero 4 he0)
        have hw_ne : θ 1 ≠ 0 := by
          rw [(one_add_two_mul_abs_eq_zero_iff (θ 1)).mp hw0]
          exact (div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))).ne
        have h1a : 1 + θ 2 * θ 0 ^ 2 = 0 := (mul_eq_zero.mp (by
          rw [show 4 * θ 0 ^ 2 * (1 + θ 2 * θ 0 ^ 2) * |θ 1| =
            (4 * θ 0 ^ 2 * |θ 1|) * (1 + θ 2 * θ 0 ^ 2) by ring] at hc1; exact hc1)).resolve_left
          (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 he0)) (abs_ne_zero.mpr hw_ne))
        exact Or.inr ⟨he0, h1a, hw0⟩
  · rintro ((((h | h) | h) | h) | h)
    · convert hasGradientAt_linearAttnLoss3D_phi hp hq hN θ using 1
      rw [attnThetaGlobalSet, Set.mem_ofPred_eq] at h; rw [h, deriv_phi_eStar hp hq, zero_smul]
    · have hg := (hasGradientAt_linearAttnLoss3D_phi hp hq hN θ).differentiableAt.hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt, map_zero,
        ← (isLocalMin_of_mem_attnThetaLocalMinSet hp hq hN h).hasFDerivAt_eq_zero hg]
      exact hg
    · have hg := (hasGradientAt_linearAttnLoss3D_phi hp hq hN θ).differentiableAt.hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt, map_zero,
        ← (isLocalMax_of_mem_attnThetaLocalMaxSet hp hq hpq hN h).hasFDerivAt_eq_zero hg]
      exact hg
    · exact (saddle_of_mem_attnThetaSaddleSet hp hq hpq hN h).1
    · exact hasGradientAt_of_mem_attnThetaStationSet hp hq hN h

/-- Strict loss-value ordering on the 3D critical sets when `1 ≤ N` and `p + q ≠ 1`. -/
theorem linearAttnLoss3D_strict_ordering {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {θStar θMin θMax θSad θStat : EuclideanSpace ℝ (Fin 3)}
    (hStar : θStar ∈ attnThetaGlobalSet p q) (hMin : θMin ∈ attnThetaLocalMinSet p q)
    (hMax : θMax ∈ attnThetaLocalMaxSet p q) (hSad : θSad ∈ attnThetaSaddleSet p q)
    (hStat : θStat ∈ attnThetaStationSet p q) :
    entropyRate p q = linearAttnLoss3D p q hp hq N θStar ∧
      linearAttnLoss3D p q hp hq N θStar < linearAttnLoss3D p q hp hq N θMin ∧
      linearAttnLoss3D p q hp hq N θMin = linearAttnLoss3D p q hp hq N θMax ∧
      linearAttnLoss3D p q hp hq N θMax = linearAttnLoss3D p q hp hq N θSad ∧
      linearAttnLoss3D p q hp hq N θSad = linearAttnLoss3D p q hp hq N θStat ∧
      linearAttnLoss3D p q hp hq N θStat = marginalEntropy p q := by
  have h1 : linearAttnLoss3D p q hp hq N θStar = entropyRate p q := by
    rw [linearAttnLoss3D_eq_phi hp hq hN, show linearAttnEnergy (θStar 0) (θStar 1) (θStar 2) =
      eStar p q from hStar, phi_eStar_eq_entropyRate hp hq]
  have h2 : linearAttnLoss3D p q hp hq N θMin = marginalEntropy p q := by
    rw [linearAttnLoss3D_eq_phi hp hq hN, hMin.1, linearAttnEnergy_zero_e,
      phi_zero_eq_marginalEntropy hp hq]
  have h3 : linearAttnLoss3D p q hp hq N θMax = marginalEntropy p q := by
    rw [linearAttnLoss3D_eq_phi hp hq hN, hMax.1, linearAttnEnergy_zero_e,
      phi_zero_eq_marginalEntropy hp hq]
  have h4 : linearAttnLoss3D p q hp hq N θSad = marginalEntropy p q := by
    rw [linearAttnLoss3D_eq_phi hp hq hN, hSad.1, linearAttnEnergy_zero_e,
      phi_zero_eq_marginalEntropy hp hq]
  have h5 : linearAttnLoss3D p q hp hq N θStat = marginalEntropy p q := by
    rw [linearAttnLoss3D_eq_phi hp hq hN, linearAttnEnergy_def, hStat.2.1, hStat.2.2]
    simp [phi_zero_eq_marginalEntropy hp hq]
  rw [h1, h2, h3, h4, h5]
  exact ⟨rfl, entropyRate_lt_marginalEntropy hp hq hpq, rfl, rfl, rfl, rfl⟩

/-! ### Section 6: Non-vacuity sanity witnesses (`N = 1`, low/high switching) -/

private lemma nonvacuity_diag_witness {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp2 : p + p ≠ 1)
    {wMin wMax : ℝ} (hMin : 0 < (p + p - 1) * (1 + 2 * wMin * |wMin|))
    (hMax : (p + p - 1) * (1 + 2 * wMax * |wMax|) < 0) :
    !₂[(1 : ℝ), 0, 0, eStar p p - 1] ∈ attnGammaGlobalSet p p ∧
      !₂[(0 : ℝ), wMin, 0, 0] ∈ attnGammaLocalMinSet p p ∧
      !₂[(0 : ℝ), wMax, 0, 0] ∈ attnGammaSaddleSet p p ∧
      !₂[(1 : ℝ), -1 / Real.sqrt 2, 0, -1] ∈ attnGammaStationSet p p ∧
      !₂[(1 : ℝ), 0, eStar p p - 1] ∈ attnThetaGlobalSet p p ∧
      !₂[(0 : ℝ), wMin, 0] ∈ attnThetaLocalMinSet p p ∧
      !₂[(0 : ℝ), wMax, 0] ∈ attnThetaLocalMaxSet p p ∧
      !₂[(0 : ℝ), -1 / Real.sqrt 2, 0] ∈ attnThetaSaddleSet p p ∧
      !₂[(1 : ℝ), -1 / Real.sqrt 2, -1] ∈ attnThetaStationSet p p ∧
      linearAttnLoss4D p p hp hp 1 !₂[1, 0, 0, eStar p p - 1] <
        linearAttnLoss4D p p hp hp 1 !₂[0, wMin, 0, 0] ∧
      linearAttnLoss3D p p hp hp 1 !₂[1, 0, eStar p p - 1] <
        linearAttnLoss3D p p hp hp 1 !₂[0, wMin, 0] := by
  have hp0 : p ≠ 0 := hp.1.ne'; have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hlog1 : Real.log (p / p) = 0 := by rw [div_self hp0, Real.log_one]
  have hlog2 : Real.log (p * (1 - p) / (p * (1 - p))) = 0 := by
    rw [div_self (mul_ne_zero hp0 h1p0), Real.log_one]
  have hw0 : 1 + 2 * (-1 / Real.sqrt 2) * |-1 / Real.sqrt 2| = 0 :=
    (one_add_two_mul_abs_eq_zero_iff (-1 / Real.sqrt 2)).mpr rfl
  have hgS : !₂[(1 : ℝ), 0, 0, eStar p p - 1] ∈ attnGammaGlobalSet p p := ⟨by
    change linearAttnShiftAbs 1 0 (eStar p p - 1) + 0 = _
    rw [linearAttnShiftAbs_zero_w, zero_add, hlog2, mul_zero],
    by change linearAttnEnergy 1 0 (eStar p p - 1) = _; rw [linearAttnEnergy_def]; norm_num⟩
  have hgM : !₂[(0 : ℝ), wMin, 0, 0] ∈ attnGammaLocalMinSet p p :=
    ⟨rfl, hMin, by change (0 : ℝ) = Real.log (p / p); rw [hlog1]⟩
  have hgSd : !₂[(0 : ℝ), wMax, 0, 0] ∈ attnGammaSaddleSet p p :=
    ⟨rfl, hMax.le, by change (0 : ℝ) = Real.log (p / p); rw [hlog1]⟩
  have hgSt : !₂[(1 : ℝ), -1 / Real.sqrt 2, 0, -1] ∈ attnGammaStationSet p p :=
    ⟨one_ne_zero, by change 1 + (-1 : ℝ) * 1 ^ 2 = 0; ring, hw0,
      by change (0 : ℝ) = Real.log (p / p); rw [hlog1]⟩
  have htS : !₂[(1 : ℝ), 0, eStar p p - 1] ∈ attnThetaGlobalSet p p := by
    change linearAttnEnergy 1 0 (eStar p p - 1) = _; rw [linearAttnEnergy_def]; norm_num
  have htM : !₂[(0 : ℝ), wMin, 0] ∈ attnThetaLocalMinSet p p := ⟨rfl, hMin⟩
  have htMx : !₂[(0 : ℝ), wMax, 0] ∈ attnThetaLocalMaxSet p p := ⟨rfl, hMax⟩
  have htSd : !₂[(0 : ℝ), -1 / Real.sqrt 2, 0] ∈ attnThetaSaddleSet p p := ⟨rfl, rfl⟩
  have htSt : !₂[(1 : ℝ), -1 / Real.sqrt 2, -1] ∈ attnThetaStationSet p p :=
    ⟨one_ne_zero, by change 1 + (-1 : ℝ) * 1 ^ 2 = 0; ring, hw0⟩
  exact ⟨hgS, hgM, hgSd, hgSt, htS, htM, htMx, htSd, htSt,
    (linearAttnLoss4D_strict_ordering hp hp hp2 le_rfl hgS hgM hgSd hgSt).2.1,
    (linearAttnLoss3D_strict_ordering hp hp hp2 le_rfl htS htM htMx htSd htSt).2.1⟩

/-- Non-vacuity witness in the low-switching regime `p = 1/4, q = 1/4, N = 1` (`p + q < 1`). -/
theorem nonvacuity_lowSwitch_witness :
    let hp : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    let hq : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    !₂[(1 : ℝ), 0, 0, eStar (1 / 4) (1 / 4) - 1] ∈ attnGammaGlobalSet (1 / 4) (1 / 4) ∧
      !₂[(0 : ℝ), -1, 0, 0] ∈ attnGammaLocalMinSet (1 / 4) (1 / 4) ∧
      !₂[(0 : ℝ), 0, 0, 0] ∈ attnGammaSaddleSet (1 / 4) (1 / 4) ∧
      !₂[(1 : ℝ), -1 / Real.sqrt 2, 0, -1] ∈ attnGammaStationSet (1 / 4) (1 / 4) ∧
      !₂[(1 : ℝ), 0, eStar (1 / 4) (1 / 4) - 1] ∈ attnThetaGlobalSet (1 / 4) (1 / 4) ∧
      !₂[(0 : ℝ), -1, 0] ∈ attnThetaLocalMinSet (1 / 4) (1 / 4) ∧
      !₂[(0 : ℝ), 0, 0] ∈ attnThetaLocalMaxSet (1 / 4) (1 / 4) ∧
      !₂[(0 : ℝ), -1 / Real.sqrt 2, 0] ∈ attnThetaSaddleSet (1 / 4) (1 / 4) ∧
      !₂[(1 : ℝ), -1 / Real.sqrt 2, -1] ∈ attnThetaStationSet (1 / 4) (1 / 4) ∧
      linearAttnLoss4D (1 / 4) (1 / 4) hp hq 1 !₂[1, 0, 0, eStar (1 / 4) (1 / 4) - 1] <
        linearAttnLoss4D (1 / 4) (1 / 4) hp hq 1 !₂[0, -1, 0, 0] ∧
      linearAttnLoss3D (1 / 4) (1 / 4) hp hq 1 !₂[1, 0, eStar (1 / 4) (1 / 4) - 1] <
        linearAttnLoss3D (1 / 4) (1 / 4) hp hq 1 !₂[0, -1, 0] := by
  intro hp _; exact nonvacuity_diag_witness hp (by norm_num) (wMin := -1) (wMax := 0)
    (by norm_num) (by norm_num)

/-- Non-vacuity witness in the high-switching regime `p = 3/4, q = 3/4, N = 1` (`p + q > 1`). -/
theorem nonvacuity_highSwitch_witness :
    let hp : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    let hq : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
    !₂[(1 : ℝ), 0, 0, eStar (3 / 4) (3 / 4) - 1] ∈ attnGammaGlobalSet (3 / 4) (3 / 4) ∧
      !₂[(0 : ℝ), 0, 0, 0] ∈ attnGammaLocalMinSet (3 / 4) (3 / 4) ∧
      !₂[(0 : ℝ), -1, 0, 0] ∈ attnGammaSaddleSet (3 / 4) (3 / 4) ∧
      !₂[(1 : ℝ), -1 / Real.sqrt 2, 0, -1] ∈ attnGammaStationSet (3 / 4) (3 / 4) ∧
      !₂[(1 : ℝ), 0, eStar (3 / 4) (3 / 4) - 1] ∈ attnThetaGlobalSet (3 / 4) (3 / 4) ∧
      !₂[(0 : ℝ), 0, 0] ∈ attnThetaLocalMinSet (3 / 4) (3 / 4) ∧
      !₂[(0 : ℝ), -1, 0] ∈ attnThetaLocalMaxSet (3 / 4) (3 / 4) ∧
      !₂[(0 : ℝ), -1 / Real.sqrt 2, 0] ∈ attnThetaSaddleSet (3 / 4) (3 / 4) ∧
      !₂[(1 : ℝ), -1 / Real.sqrt 2, -1] ∈ attnThetaStationSet (3 / 4) (3 / 4) ∧
      linearAttnLoss4D (3 / 4) (3 / 4) hp hq 1 !₂[1, 0, 0, eStar (3 / 4) (3 / 4) - 1] <
        linearAttnLoss4D (3 / 4) (3 / 4) hp hq 1 !₂[0, 0, 0, 0] ∧
      linearAttnLoss3D (3 / 4) (3 / 4) hp hq 1 !₂[1, 0, eStar (3 / 4) (3 / 4) - 1] <
        linearAttnLoss3D (3 / 4) (3 / 4) hp hq 1 !₂[0, 0, 0] := by
  intro hp _; exact nonvacuity_diag_witness hp (by norm_num) (wMin := 0) (wMax := -1)
    (by norm_num) (by norm_num)

end Papers.arxiv_2406_03072
