module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.ContourStep
public import TauCeti.Analysis.Analytic.Inverse

import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Implicit Singular Curve, Saddle-Point Sign, and Correction Factors (Steps 2–3)

Formalizes Steps 2 and 3 of `arXiv:2405.08133` under standard Lean axioms: the local analytic
implicit curves `implicitCritX` and `implicitCritU`, global uniqueness near `v = q`, the cubic
bound `implicitCritU v - p = O(‖v - q‖^3)`, strict minimality on `closedBall 0 q`, negativity
of `Re (saddleM)` (and positivity of `-q^2 M`), off-critical nonvanishing of `H`, and uniform
convergence to `1` of `correctionL`, `correctionK`, and `correctionN` (`lem:CorrectionN`).
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter Metric Set Topology

/-! ### Implicit singular curve and shifted curve -/

/-- Local implicit curve `x(v)` near `v = q` solving `H(x(v), v) = 0` with `x(q) = p`, defined via
the analytic implicit function theorem when `H` is analytic at `(p, q)`, `H(p, q) = 0`, and
`H_x(p, q) ≠ 0`, and defaulting to `p` otherwise. -/
noncomputable def implicitCritX (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) : ℂ :=
  @dite ℂ (AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H z.2 z.1) ((q : ℂ), (p : ℂ)) ∧
      H (p : ℂ) (q : ℂ) = 0 ∧ partialX H (p : ℂ) (q : ℂ) ≠ 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
      h.1 h.2.1 (by simpa [partialX_apply] using h.2.2)) v) (fun _ ↦ (p : ℂ))

/-- Unfolding formula for `implicitCritX`. -/
theorem implicitCritX_def :
    implicitCritX = fun (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) ↦
      @dite ℂ (AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H z.2 z.1) ((q : ℂ), (p : ℂ)) ∧
          H (p : ℂ) (q : ℂ) = 0 ∧ partialX H (p : ℂ) (q : ℂ) ≠ 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
          h.1 h.2.1 (by simpa [partialX_apply] using h.2.2)) v) (fun _ ↦ (p : ℂ)) := by rfl

@[simp]
theorem implicitCritX_apply (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) :
    implicitCritX H p q v =
      @dite ℂ (AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H z.2 z.1) ((q : ℂ), (p : ℂ)) ∧
          H (p : ℂ) (q : ℂ) = 0 ∧ partialX H (p : ℂ) (q : ℂ) ≠ 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
          h.1 h.2.1 (by simpa [partialX_apply] using h.2.2)) v) (fun _ ↦ (p : ℂ)) := by rfl

/-- Shifted implicit curve `u(v) = x(v) + χ₁(v - q) + χ₂(v - q)²` in `(u, v)` coordinates. -/
noncomputable def implicitCritU (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) : ℂ :=
  implicitCritX H p q v + chi1 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) +
    chi2 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) ^ 2

/-- Unfolding formula for `implicitCritU`. -/
theorem implicitCritU_def :
    implicitCritU = fun (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) ↦
      implicitCritX H p q v + chi1 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) +
        chi2 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) ^ 2 := by rfl

@[simp]
theorem implicitCritU_apply (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) :
    implicitCritU H p q v =
      implicitCritX H p q v + chi1 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) +
        chi2 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) ^ 2 := by rfl

/-- `changeVarX` recovers `implicitCritX` from `implicitCritU`. -/
theorem changeVarX_implicitCritU (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) :
    changeVarX H (p : ℂ) (q : ℂ) (implicitCritU H p q v) v = implicitCritX H p q v := by
  simp only [changeVarX_apply, implicitCritU_apply]; ring

/-- Evaluating `tildeH` along `implicitCritU` recovers `H` along `implicitCritX`. -/
theorem tildeH_implicitCritU (H : ℂ → ℂ → ℂ) (p q : ℝ) (v : ℂ) :
    tildeH H (p : ℂ) (q : ℂ) (implicitCritU H p q v) v = H (implicitCritX H p q v) v := by
  rw [tildeH_apply, changeVarX_implicitCritU]

namespace SmoothMinimalCritical

variable {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}

private theorem p_abs_lt (h : SmoothMinimalCritical H p q lam R₁ R₂) : |p| < R₁ :=
  (abs_of_pos h.p_pos).symm ▸ h.p_lt

private theorem q_abs_lt (h : SmoothMinimalCritical H p q lam R₁ R₂) : |q| < R₂ :=
  (abs_of_pos h.q_pos).symm ▸ h.q_lt

private theorem pq_mem_ball (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ((p : ℂ), (q : ℂ)) ∈ Metric.ball (0 : ℂ) R₁ ×ˢ Metric.ball (0 : ℂ) R₂ := by
  simp [p_abs_lt h, q_abs_lt h]

private theorem implicitCritX_spec (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticAt ℂ (implicitCritX H p q) (q : ℂ) ∧ implicitCritX H p q (q : ℂ) = (p : ℂ) ∧
      (∀ᶠ w in 𝓝 (q : ℂ), H (implicitCritX H p q w) w = 0) ∧
      ∀ᶠ z : ℂ × ℂ in 𝓝 ((q : ℂ), (p : ℂ)), H z.2 z.1 = 0 ↔ implicitCritX H p q z.1 = z.2 := by
  have hc : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ H z.2 z.1) ((q : ℂ), (p : ℂ)) ∧
      H (p : ℂ) (q : ℂ) = 0 ∧ partialX H (p : ℂ) (q : ℂ) ≠ 0 :=
    ⟨(h.analyticOn ((p : ℂ), (q : ℂ)) (pq_mem_ball h)).comp_of_eq
        (analyticAt_snd.prod analyticAt_fst) rfl, h.H_crit_zero, h.partialX_ne_zero⟩
  have hex := AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    hc.1 hc.2.1 (by simpa [partialX_apply] using hc.2.2)
  rw [show implicitCritX H p q = Classical.choose hex from funext fun v ↦ by
    rw [implicitCritX_apply, dite_eq_left_of_eq_true (eq_true hc)]]
  exact Classical.choose_spec hex

/-- `implicitCritX H p q` is complex-analytic at `q`. -/
theorem analyticAt_implicitCritX (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticAt ℂ (implicitCritX H p q) (q : ℂ) := (implicitCritX_spec h).1

/-- At `v = q`, `implicitCritX H p q` evaluates to `p`. -/
theorem implicitCritX_self (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    implicitCritX H p q (q : ℂ) = (p : ℂ) := (implicitCritX_spec h).2.1

/-- Near `v = q`, `H (implicitCritX H p q v) v = 0`. -/
theorem eventually_H_implicitCritX_eq_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∀ᶠ v in 𝓝 (q : ℂ), H (implicitCritX H p q v) v = 0 := (implicitCritX_spec h).2.2.1

/-- `implicitCritU H p q` is complex-analytic at `q`. -/
theorem analyticAt_implicitCritU (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    AnalyticAt ℂ (implicitCritU H p q) (q : ℂ) :=
  ((h.analyticAt_implicitCritX.add
      (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))).add
      (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2))).congr
    (.of_forall fun v ↦ (implicitCritU_apply H p q v).symm)

/-- At `v = q`, `implicitCritU H p q` evaluates to `p`. -/
theorem implicitCritU_self (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    implicitCritU H p q (q : ℂ) = (p : ℂ) := by
  rw [implicitCritU_apply, h.implicitCritX_self]; simp

/-- Near `v = q`, `tildeH H p q (implicitCritU H p q v) v = 0`. -/
theorem eventually_tildeH_implicitCritU_eq_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∀ᶠ v in 𝓝 (q : ℂ), tildeH H (p : ℂ) (q : ℂ) (implicitCritU H p q v) v = 0 := by
  filter_upwards [h.eventually_H_implicitCritX_eq_zero] with v hv; rwa [tildeH_implicitCritU]

/-! ### Step 2: Uniqueness, cubic bound, strict minimality, and sign of `M` -/

private theorem isOpen_H_ne_zero (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    IsOpen {z : ℂ × ℂ | z ∈ ball 0 R₁ ×ˢ ball 0 R₂ ∧ H z.1 z.2 ≠ 0} :=
  isOpen_iff_mem_nhds.mpr fun z hz ↦ Filter.inter_mem
    ((isOpen_ball.prod isOpen_ball).mem_nhds hz.1)
    ((h.analyticOn z hz.1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz.2))

private theorem exists_proj_closedBall {p η : ℝ} (hp : 0 < p) (hη : 0 ≤ η) {x : ℂ}
    (hx : ‖x‖ ≤ p + η) : ∃ x' : ℂ, ‖x'‖ ≤ p ∧ dist x x' ≤ η := by
  by_cases hxp : ‖x‖ ≤ p
  · exact ⟨x, hxp, by simpa using hη⟩
  · push Not at hxp; have hx_pos : 0 < ‖x‖ := hp.trans hxp
    refine ⟨((p / ‖x‖ : ℝ) : ℂ) * x, by simp [abs_of_pos hp, hx_pos.ne'], ?_⟩
    rw [dist_eq_norm, show x - ((p / ‖x‖ : ℝ) : ℂ) * x = ((1 - p / ‖x‖ : ℝ) : ℂ) * x by
        push_cast; ring, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hxp.le)), sub_mul, one_mul,
      div_mul_cancel₀ p hx_pos.ne']; linarith

/-- Global-in-`x` uniqueness of zeros of `H(·, v)` inside `closedBall 0 (p + η)` for `v` near
`q`: the unique zero is `implicitCritX H p q v`. -/
theorem exists_unique_zero_implicitCritX (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ δ > 0, ∃ η > 0, q + δ < R₂ ∧ p + η < R₁ ∧
      (∀ v ∈ Metric.ball (q : ℂ) δ, ‖implicitCritX H p q v - (p : ℂ)‖ < η / 2) ∧
      (∀ v ∈ Metric.ball (q : ℂ) δ, H (implicitCritX H p q v) v = 0) ∧
      (∀ v ∈ Metric.ball (q : ℂ) δ, partialX H (implicitCritX H p q v) v ≠ 0) ∧
      (∀ v ∈ Metric.ball (q : ℂ) δ, ∀ x ∈ Metric.closedBall (0 : ℂ) (p + η),
        H x v = 0 ↔ x = implicitCritX H p q v) := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (implicitCritX_spec h).2.2.2
  obtain ⟨r₁a, hr₁a_pos, hr₁a_sub⟩ := Metric.mem_nhds_iff.mp h.eventually_H_implicitCritX_eq_zero
  obtain ⟨r₁b, hr₁b_pos, hr₁b_sub⟩ := Metric.mem_nhds_iff.mp
    (((h.analyticOn_partialX _ (pq_mem_ball h)).continuousAt.comp_of_eq
      (h.analyticAt_implicitCritX.continuousAt.prodMk continuousAt_id)
      (Prod.ext h.implicitCritX_self rfl)).eventually_ne
      (by dsimp only [Function.comp_def, id_eq]; rw [h.implicitCritX_self]
          exact h.partialX_ne_zero))
  let K₀ : Set (ℂ × ℂ) := (closedBall (0 : ℂ) p \ ball (p : ℂ) (r₀ / 2)) ×ˢ {(q : ℂ)}
  have hK₀_sub : K₀ ⊆ {z : ℂ × ℂ | z ∈ ball 0 R₁ ×ˢ ball 0 R₂ ∧ H z.1 z.2 ≠ 0} := by
    rintro ⟨x, y⟩ ⟨⟨hx_cb, hx_out⟩, hy⟩; rw [mem_singleton_iff] at hy; subst hy
    exact ⟨⟨closedBall_subset_ball h.p_lt hx_cb, by simpa [abs_of_pos h.q_pos] using h.q_lt⟩,
      h.H_ne_zero_of_mem_closedBall hx_cb (by simp [abs_of_pos h.q_pos])
        fun heq ↦ hx_out (congrArg Prod.fst heq ▸ mem_ball_self (half_pos hr₀_pos))⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := (((isCompact_closedBall (0 : ℂ) p).diff isOpen_ball).prod
      isCompact_singleton).exists_thickening_subset_open (isOpen_H_ne_zero h) hK₀_sub
  let η : ℝ := min (ρ / 2) (min (r₀ / 4) ((R₁ - p) / 2))
  have hη_pos : 0 < η :=
    lt_min (half_pos hρ_pos) (lt_min (by positivity) (half_pos (sub_pos.mpr h.p_lt)))
  obtain ⟨δ_c, hδc_pos, hδc_sub⟩ := continuousAt_iff.mp
    h.analyticAt_implicitCritX.continuousAt (η / 2) (half_pos hη_pos)
  let δ : ℝ := min r₀ (min r₁a (min r₁b (min δ_c (min (ρ / 2) ((R₂ - q) / 2)))))
  refine ⟨δ, lt_min hr₀_pos (lt_min hr₁a_pos (lt_min hr₁b_pos (lt_min hδc_pos
    (lt_min (half_pos hρ_pos) (half_pos (sub_pos.mpr h.q_lt)))))), η, hη_pos,
    by linarith [show δ ≤ (R₂ - q) / 2 by simp [δ], h.q_lt],
    by linarith [show η ≤ (R₁ - p) / 2 by simp [η], h.p_lt],
    fun v hv ↦ by rw [← h.implicitCritX_self, ← dist_eq_norm]
                  exact hδc_sub ((mem_ball.mp hv).trans_le (by simp [δ])),
    fun v hv ↦ hr₁a_sub (ball_subset_ball (by simp [δ]) hv),
    fun v hv ↦ hr₁b_sub (ball_subset_ball (by simp [δ]) hv), fun v hv x hx ↦ ?_⟩
  by_cases hx_ball : x ∈ ball (p : ℂ) r₀
  · exact (@hr₀_sub (v, x) (mem_ball.mpr (by
      rw [Prod.dist_eq]; exact max_lt ((mem_ball.mp hv).trans_le (min_le_left _ _))
        (mem_ball.mp hx_ball)))).trans eq_comm
  · obtain ⟨x', hx'_le, hdist_x⟩ := exists_proj_closedBall h.p_pos hη_pos.le
      (by simpa [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ p + η)
    have hη_r0 : η ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hx'_out : x' ∉ ball (p : ℂ) (r₀ / 2) := fun hm ↦ hx_ball <| mem_ball.mpr
      (by have := dist_triangle x x' (p : ℂ); have := mem_ball.mp hm; linarith)
    have hth : (x, v) ∈ thickening ρ K₀ := mem_thickening_iff.mpr ⟨(x', (q : ℂ)),
      ⟨⟨mem_closedBall.mpr (by simpa [dist_zero_right] using hx'_le), hx'_out⟩, rfl⟩,
      by rw [Prod.dist_eq]; exact max_lt (lt_of_le_of_lt hdist_x (lt_of_le_of_lt (min_le_left _ _)
        (half_lt_self hρ_pos))) (lt_trans ((mem_ball.mp hv).trans_le (by simp [δ]))
        (half_lt_self hρ_pos))⟩
    refine ⟨fun h0 ↦ absurd h0 (hρ_sub hth).2, fun heq ↦ absurd (mem_ball.mpr ?_) hx_ball⟩
    have hlt := hδc_sub ((mem_ball.mp hv).trans_le (by simp [δ]))
    rw [h.implicitCritX_self, ← heq, dist_eq_norm] at hlt; rw [dist_eq_norm]; linarith

/-- Cubic deviation bound `‖implicitCritU H p q v - p‖ ≤ C * ‖v - q‖^3` near `v = q`. -/
theorem exists_norm_implicitCritU_sub_p_le (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ δ > 0, ∃ C > 0, ∀ v ∈ Metric.ball (q : ℂ) δ,
      ‖implicitCritU H p q v - (p : ℂ)‖ ≤ C * ‖v - (q : ℂ)‖ ^ 3 := by
  obtain ⟨δ₁, hδ₁_pos, C₁, hC₁_pos, htilde⟩ := h.exists_norm_tildeH_sub_le
  let A : ℝ := ‖partialX H (p : ℂ) (q : ℂ)‖
  have hA_pos : 0 < A := norm_pos_iff.mpr h.partialX_ne_zero
  let r_lim : ℝ := min δ₁ (A / (4 * C₁))
  have hr_lim_pos : 0 < r_lim := lt_min hδ₁_pos (by positivity)
  obtain ⟨δ_u, hδu_pos, hδu_sub⟩ := continuousAt_iff.mp
    h.analyticAt_implicitCritU.continuousAt r_lim hr_lim_pos
  obtain ⟨δ_0, hδ0_pos, hδ0_sub⟩ :=
    Metric.mem_nhds_iff.mp h.eventually_tildeH_implicitCritU_eq_zero
  refine ⟨min r_lim (min δ_u δ_0), lt_min hr_lim_pos (lt_min hδu_pos hδ0_pos),
    2 * C₁ / A, by positivity, fun v hv ↦ ?_⟩
  have hv_rlim := dist_eq_norm v (q : ℂ) ▸ (mem_ball.mp hv).trans_le (min_le_left _ _)
  have hu_rlim : ‖implicitCritU H p q v - (p : ℂ)‖ < r_lim := by
    rw [← h.implicitCritU_self, ← dist_eq_norm]
    exact hδu_sub ((mem_ball.mp hv).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hbound := htilde (implicitCritU H p q v)
    (mem_ball.mpr (by rw [dist_eq_norm]; exact hu_rlim.trans_le (min_le_left _ _)))
    v (mem_ball.mpr (by rw [dist_eq_norm]; exact hv_rlim.trans_le (min_le_left _ _)))
  rw [hδ0_sub (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hv),
    zero_sub, norm_neg, norm_mul] at hbound
  have hCu := hu_rlim.le.trans (min_le_right δ₁ (A / (4 * C₁)))
  have hCv := hv_rlim.le.trans (min_le_right δ₁ (A / (4 * C₁)))
  rw [le_div_iff₀ (by positivity)] at hCu hCv
  rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]; nlinarith [norm_nonneg (implicitCritU H p q v - p)]

/-- Strict minimality along `v ∈ closedBall 0 q \ {q}` near `q`: `p < ‖implicitCritX H p q v‖`. -/
theorem norm_implicitCritX_gt_p (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ δ > 0, ∀ v ∈ Metric.closedBall (0 : ℂ) q, v ≠ (q : ℂ) →
      v ∈ Metric.ball (q : ℂ) δ → p < ‖implicitCritX H p q v‖ := by
  obtain ⟨δ, hδ_pos, _, _, _, _, _, hH0, _, _⟩ := h.exists_unique_zero_implicitCritX
  refine ⟨δ, hδ_pos, fun v hv_cb hv_ne hv_ball ↦ ?_⟩; by_contra hle; push Not at hle
  exact hv_ne (h.strictly_minimal (implicitCritX H p q v) v hle
    (by simpa [mem_closedBall, dist_zero_right] using hv_cb) (hH0 v hv_ball)).2

/-- `saddleM H p q lam` has strictly negative real part. -/
theorem saddleM_re_neg (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    (saddleM H p q lam).re < 0 := by
  obtain ⟨δ_gt, hδgt_pos, hgt⟩ := h.norm_implicitCritX_gt_p
  obtain ⟨δ_u, hδu_pos, C_u, _, hu_le⟩ := h.exists_norm_implicitCritU_sub_p_le
  have ⟨hp_ne, hq_ne, hlam_ne⟩ : (p : ℂ) ≠ 0 ∧ (q : ℂ) ≠ 0 ∧ (lam : ℂ) ≠ 0 :=
    ⟨ofReal_ne_zero.mpr h.p_pos.ne', ofReal_ne_zero.mpr h.q_pos.ne',
      ofReal_ne_zero.mpr h.lam_pos.ne'⟩
  let v : ℝ → ℂ := fun θ ↦ (q : ℂ) * exp (I * (θ : ℂ))
  let B : ℂ := chi2 H (p : ℂ) (q : ℂ) / (p : ℂ)
  let c₂ : ℂ := 1 / (2 * (lam : ℂ)) + B * (q : ℂ) ^ 2
  have hM_id : 2 * c₂ + 1 / (lam : ℂ) ^ 2 = -((q : ℂ) ^ 2) * saddleM H p q lam := by
    dsimp [c₂, B]; rw [saddleM_apply, h.chi1_eq]; field_simp [hp_ne, hq_ne, hlam_ne]; ring
  let w : ℝ → ℂ := fun θ ↦ implicitCritX H p q (v θ) / (p : ℂ) - 1
  have hv0 : v 0 = (q : ℂ) := by simp [v]
  have hv_c : ContinuousAt v 0 := continuousAt_const.mul
    (continuous_exp.continuousAt.comp (continuousAt_const.mul continuous_ofReal.continuousAt))
  have hb (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ θ : ℝ in 𝓝[>] 0, v θ ∈ ball (q : ℂ) δ :=
    nhdsWithin_le_nhds <| hv_c.preimage_mem_nhds (isOpen_ball.mem_nhds (hv0 ▸ mem_ball_self hδ))
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < Real.pi ∧
      v θ ∈ ball (q : ℂ) δ_gt ∧ v θ ∈ ball (q : ℂ) δ_u := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos, hb δ_gt hδgt_pos, hb δ_u hδu_pos]
      with θ hθ h1 h2; exact ⟨hθ.1, hθ.2, h1, h2⟩
  have hg_pos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < (2 * (w θ).re + ‖w θ‖ ^ 2) / θ ^ 2 := by
    filter_upwards [hev] with θ ⟨hθ0, hθpi, hv_gt, _⟩
    have hv_ne : v θ ≠ (q : ℂ) := fun heq ↦ by
      have him := congrArg im heq
      simp only [v, mul_comm I, im_ofReal_mul, exp_ofReal_mul_I_im, ofReal_im] at him
      nlinarith [h.q_pos, Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi]
    have hw_gt1 : 1 < ‖1 + w θ‖ := by
      rw [show 1 + w θ = implicitCritX H p q (v θ) / (p : ℂ) by simp [w], norm_div, norm_real,
        Real.norm_eq_abs, abs_of_pos h.p_pos, one_lt_div h.p_pos]
      exact hgt (v θ) (by simp [v, abs_of_pos h.q_pos, mul_comm I]) hv_ne hv_gt
    have hnsq : ‖1 + w θ‖ ^ 2 = 1 + 2 * (w θ).re + ‖w θ‖ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_add, normSq_one, normSq_eq_norm_sq]; simp; ring
    exact div_pos (by nlinarith) (sq_pos_of_pos hθ0)
  have hv_lim : Tendsto (fun θ : ℝ ↦ (v θ - (q : ℂ)) / (θ : ℂ)) (𝓝[>] 0) (𝓝 (I * (q : ℂ))) := by
    have hd : HasDerivAt v (I * (q : ℂ)) 0 := by
      simpa [v, mul_comm] using
        ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul I).cexp.const_mul (q : ℂ)
    exact ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr'
      (hev.mono fun θ _ ↦ by simp [slope, hv0, vsub_eq_sub, real_smul, div_eq_inv_mul])
  have hcos_lim : Tendsto (fun θ : ℝ ↦ (1 - Real.cos θ) / θ ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hhalf : Tendsto (fun θ : ℝ ↦ θ / 2) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_id.div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp), hev.mono fun θ ⟨hθ0, _⟩ ↦ div_ne_zero hθ0.ne' two_ne_zero⟩
    refine (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        ((Real.tendsto_sin_div_nhdsNE_zero.comp hhalf).pow 2)).congr'
      (hev.mono fun θ ⟨hθ0, _⟩ ↦ ?_)).trans_eq (by norm_num)
    dsimp only [Function.comp_def]
    rw [show 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 by
      have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]]; field_simp [hθ0.ne']
  have hu_lim : Tendsto (fun θ : ℝ ↦ (implicitCritU H p q (v θ) - (p : ℂ)) / (θ : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim_u := ((tendsto_const_nhds (x := C_u)).mul
      ((continuous_norm.continuousAt.tendsto.comp hv_lim).pow 3)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ ↦ norm_nonneg _) (hev.mono fun θ ⟨hθ0, _, _, hv_u⟩ ↦ ?_)
      (by simpa using hlim_u))
    rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hθ0]
    exact (div_le_div_of_nonneg_right (hu_le (v θ) hv_u) (sq_nonneg θ)).trans_eq
      (by field_simp [hθ0.ne'])
  have hw_decomp (θ : ℝ) : w θ = ((-1 / (lam * q) : ℝ) : ℂ) * (v θ - (q : ℂ)) -
      B * (v θ - (q : ℂ)) ^ 2 + (implicitCritU H p q (v θ) - (p : ℂ)) / (p : ℂ) := by
    dsimp [w, B]; rw [implicitCritU_apply, h.chi1_eq]; push_cast
    field_simp [hp_ne, hq_ne, hlam_ne]; ring
  have hw_re_lim : Tendsto (fun θ : ℝ ↦ (w θ).re / θ ^ 2) (𝓝[>] 0) (𝓝 c₂.re) := by
    have hre_div (z : ℂ) (θ : ℝ) : z.re / θ ^ 2 = (z / (θ : ℂ) ^ 2).re := by
      rw [← ofReal_pow, Complex.div_ofReal_re]
    have heq : (fun θ : ℝ ↦ (w θ).re / θ ^ 2) =ᶠ[𝓝[>] 0] fun θ ↦ (1 / lam) *
        ((1 - Real.cos θ) / θ ^ 2) - (B * ((v θ - (q : ℂ)) / (θ : ℂ)) ^ 2).re +
        ((implicitCritU H p q (v θ) - (p : ℂ)) / (θ : ℂ) ^ 2 / (p : ℂ)).re := by
      filter_upwards [hev] with θ ⟨hθ0, _⟩
      have h1 : (((-1 / (lam * q) : ℝ) : ℂ) * (v θ - (q : ℂ))).re / θ ^ 2 =
          (1 / lam) * ((1 - Real.cos θ) / θ ^ 2) := by
        rw [re_ofReal_mul, show (v θ - (q : ℂ)).re = q * (Real.cos θ - 1) by
          simp [v, mul_comm I]; ring]; field_simp [h.q_pos.ne', hθ0.ne']; ring
      rw [hw_decomp θ, add_re, sub_re, add_div, sub_div, h1, hre_div, mul_div_assoc, div_pow,
        hre_div, div_right_comm]
    have hc2_re : c₂.re = (1 / lam) * (1 / 2) - (B * (I * (q : ℂ)) ^ 2).re + 0 := by
      rw [show (I * (q : ℂ)) ^ 2 = -((q : ℂ) ^ 2) by rw [mul_pow, I_sq]; ring, mul_neg, neg_re,
        sub_neg_eq_add, add_zero, show c₂ = ((1 / lam * (1 / 2) : ℝ) : ℂ) + B * (q : ℂ) ^ 2 by
          dsimp [c₂]; push_cast; ring, add_re, ofReal_re]
    exact Tendsto.congr' heq.symm <| hc2_re ▸ (((tendsto_const_nhds.mul hcos_lim).sub
      (continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hv_lim.pow 2)))).add
      ((continuous_re.continuousAt.tendsto.comp (hu_lim.div_const (p : ℂ))).trans_eq (by simp)))
  have hw_norm_lim : Tendsto (fun θ : ℝ ↦ ‖w θ‖ ^ 2 / θ ^ 2) (𝓝[>] 0) (𝓝 (1 / lam ^ 2)) := by
    have hdiv : Tendsto (fun θ : ℝ ↦ w θ / (θ : ℂ)) (𝓝[>] 0) (𝓝 (-I / (lam : ℂ))) := by
      have heq : (fun θ : ℝ ↦ w θ / (θ : ℂ)) =ᶠ[𝓝[>] 0] fun θ ↦
          ((-1 / (lam * q) : ℝ) : ℂ) * ((v θ - (q : ℂ)) / (θ : ℂ)) -
            B * (θ : ℂ) * ((v θ - (q : ℂ)) / (θ : ℂ)) ^ 2 +
            ((implicitCritU H p q (v θ) - (p : ℂ)) / (θ : ℂ) ^ 2 / (p : ℂ)) * (θ : ℂ) :=
        hev.mono fun θ ⟨hθ0, _⟩ ↦ by
          dsimp only; rw [hw_decomp θ]; field_simp [ofReal_ne_zero.mpr hθ0.ne']
      have hc : Tendsto (fun θ : ℝ ↦ (θ : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.continuousAt (x := 0))
      exact Tendsto.congr' heq.symm ((by push_cast; field_simp [hq_ne, hlam_ne]; ring :
        ((-1 / (lam * q) : ℝ) : ℂ) * (I * (q : ℂ)) - B * 0 * (I * (q : ℂ)) ^ 2 + 0 * 0 =
          -I / (lam : ℂ)) ▸ (((tendsto_const_nhds.mul hv_lim).sub
        ((tendsto_const_nhds.mul hc).mul (hv_lim.pow 2))).add
        (((hu_lim.div_const (p : ℂ)).mul hc).trans_eq (by simp))))
    have heq2 : (fun θ : ℝ ↦ ‖w θ‖ ^ 2 / θ ^ 2) =ᶠ[𝓝[>] 0] fun θ ↦ ‖w θ / (θ : ℂ)‖ ^ 2 :=
      hev.mono fun θ ⟨hθ0, _⟩ ↦ by
        dsimp only; rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hθ0, div_pow]
    exact (by simp [abs_of_pos h.lam_pos] : ‖-I / (lam : ℂ)‖ ^ 2 = 1 / lam ^ 2) ▸
      Tendsto.congr' heq2.symm ((continuous_norm.continuousAt.tendsto.comp hdiv).pow 2)
  have hg_lim : Tendsto (fun θ : ℝ ↦ (2 * (w θ).re + ‖w θ‖ ^ 2) / θ ^ 2) (𝓝[>] 0)
      (𝓝 (-((q : ℂ) ^ 2) * saddleM H p q lam).re) := by
    have hre_id : 2 * c₂.re + 1 / lam ^ 2 = (-((q : ℂ) ^ 2) * saddleM H p q lam).re := by
      have hm := congrArg re hM_id
      rwa [add_re, show (2 : ℂ) * c₂ = ((2 : ℝ) : ℂ) * c₂ by norm_cast, re_ofReal_mul,
        show (1 / (lam : ℂ) ^ 2) = ((1 / lam ^ 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re] at hm
    rw [show (fun θ : ℝ ↦ (2 * (w θ).re + ‖w θ‖ ^ 2) / θ ^ 2) =
        fun θ ↦ 2 * ((w θ).re / θ ^ 2) + ‖w θ‖ ^ 2 / θ ^ 2 by ext θ; ring, ← hre_id]
    exact ((tendsto_const_nhds (x := (2 : ℝ))).mul hw_re_lim).add hw_norm_lim
  have hnonneg := le_of_tendsto_of_tendsto tendsto_const_nhds hg_lim (hg_pos.mono fun _ hh ↦ hh.le)
  rw [← ofReal_pow, neg_mul, neg_re, re_ofReal_mul] at hnonneg
  exact lt_of_le_of_ne (by nlinarith [sq_pos_of_pos h.q_pos] : (saddleM H p q lam).re ≤ 0)
    fun h0 ↦ h.saddleM_ne_zero (Complex.ext h0 h.saddleM_im)

/-- `-((q : ℂ) ^ 2) * saddleM H p q lam` is strictly positive and real. -/
theorem neg_q_sq_mul_saddleM_pos (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    0 < (-((q : ℂ) ^ 2) * saddleM H p q lam).re ∧
      (-((q : ℂ) ^ 2) * saddleM H p q lam).im = 0 := by
  rw [← ofReal_pow, neg_mul, neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, h.saddleM_im]
  exact ⟨by nlinarith [sq_pos_of_pos h.q_pos, h.saddleM_re_neg], by ring⟩

/-- Off any open neighborhood `ball q δ` of `q`, `H` does not vanish on `closedBall 0 (p + η) ×
(closedBall 0 q \ ball q δ)` for small `η > 0`. -/
theorem exists_H_ne_zero_off_q (h : SmoothMinimalCritical H p q lam R₁ R₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, p + η < R₁ ∧ ∀ x ∈ Metric.closedBall (0 : ℂ) (p + η),
      ∀ y ∈ Metric.closedBall (0 : ℂ) q \ Metric.ball (q : ℂ) δ, H x y ≠ 0 := by
  let K₁ : Set (ℂ × ℂ) := closedBall (0 : ℂ) p ×ˢ (closedBall (0 : ℂ) q \ ball (q : ℂ) δ)
  have hK₁_sub : K₁ ⊆ {z : ℂ × ℂ | z ∈ ball 0 R₁ ×ˢ ball 0 R₂ ∧ H z.1 z.2 ≠ 0} := by
    rintro ⟨x, y⟩ ⟨hx_cb, ⟨hy_cb, hy_out⟩⟩
    exact ⟨⟨closedBall_subset_ball h.p_lt hx_cb, closedBall_subset_ball h.q_lt hy_cb⟩,
      h.H_ne_zero_of_mem_closedBall hx_cb hy_cb
        fun heq ↦ hy_out (congrArg Prod.snd heq ▸ mem_ball_self hδ)⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := ((isCompact_closedBall (0 : ℂ) p).prod
      ((isCompact_closedBall (0 : ℂ) q).diff isOpen_ball)).exists_thickening_subset_open
      (isOpen_H_ne_zero h) hK₁_sub
  let η : ℝ := min (ρ / 2) ((R₁ - p) / 2)
  have hη_pos : 0 < η := lt_min (half_pos hρ_pos) (half_pos (sub_pos.mpr h.p_lt))
  refine ⟨η, hη_pos, by linarith [show η ≤ (R₁ - p) / 2 by simp [η], h.p_lt], fun x hx y hy ↦ ?_⟩
  obtain ⟨x', hx'_le, hdist_x⟩ := exists_proj_closedBall h.p_pos hη_pos.le
    (by simpa [mem_closedBall, dist_zero_right] using hx : ‖x‖ ≤ p + η)
  have hmem : (x, y) ∈ thickening ρ K₁ := mem_thickening_iff.mpr ⟨(x', y),
    ⟨mem_closedBall.mpr (by simpa [dist_zero_right] using hx'_le), hy⟩,
    by rw [Prod.dist_eq]; dsimp only; rw [dist_self]
       exact max_lt (lt_of_le_of_lt hdist_x (lt_of_le_of_lt (min_le_left _ _)
         (half_lt_self hρ_pos))) hρ_pos⟩
  exact (hρ_sub hmem).2

/-! ### Step 3: Uniform convergence of correction factors (`K`, `L`, `N`) -/

private theorem tendsto_const_mul_nat_rpow (c : ℝ) {s : ℝ} (hs : s < 0) :
    Tendsto (fun r : ℕ ↦ c * (r : ℝ) ^ s) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, neg_neg] using (tendsto_const_nhds (x := c)).mul ht

private theorem ev_nat_rpow_lt (c : ℝ) {s : ℝ} (hs : s < 0) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r : ℕ in atTop, c * (r : ℝ) ^ s < d :=
  (tendsto_const_mul_nat_rpow c hs).eventually (gt_mem_nhds hd)

/-- Uniform convergence `tildeH(u, v) / (H_x(p, q)(u - p)) → 1` on the Step 3 local region. -/
theorem tildeH_div_linear_tendsto_one (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' : ℝ} (hcu : 0 < c_u) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hsum : ε + ε' < 1 / 2) :
    ∀ η > 0, ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖tildeH H (p : ℂ) (q : ℂ) u v / (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))) - 1‖ <
            η := by
  intro η hη
  obtain ⟨δ, hδ_pos, C, _, htilde⟩ := h.exists_norm_tildeH_sub_le
  let A : ℝ := ‖partialX H (p : ℂ) (q : ℂ)‖
  have hA_pos : 0 < A := norm_pos_iff.mpr h.partialX_ne_zero
  have h_ev := tendsto_const_mul_nat_rpow C_v (s := -(1 / 2 : ℝ) + ε) (by linarith)
  have h_eu := tendsto_const_mul_nat_rpow C_u (s := -(1 : ℝ) + ε') (by linarith)
  have h_e3 := tendsto_const_mul_nat_rpow (C_v ^ 3 / c_u) (s := 3 * ε - 1 / 2) (by linarith)
  have hbound_lim := (tendsto_const_nhds (x := C / A)).mul ((h_eu.add h_ev).add h_e3)
  rw [add_zero, add_zero, mul_zero] at hbound_lim
  filter_upwards [eventually_ge_atTop 1, h_ev.eventually (gt_mem_nhds hδ_pos),
    h_eu.eventually (gt_mem_nhds hδ_pos), hbound_lim.eventually (gt_mem_nhds hη)]
    with r hr1 hvr hur herr v hv u hu_lo hu_hi
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < ‖u - (p : ℂ)‖ := lt_of_lt_of_le (div_pos hcu hr_pos) hu_lo
  have hv_norm := dist_eq_norm v (q : ℂ) ▸ mem_ball.mp hv
  have hsub := htilde u (mem_ball.mpr (by rw [dist_eq_norm]; exact hu_hi.trans_lt hur))
    v (mem_ball.mpr (by rw [dist_eq_norm]; exact hv_norm.trans hvr))
  rw [div_sub_one (mul_ne_zero h.partialX_ne_zero (norm_pos_iff.mp hu_pos)), norm_div, norm_mul]
  have hv3 : ‖v - (q : ℂ)‖ ^ 3 / ‖u - (p : ℂ)‖ ≤
      (C_v ^ 3 / c_u) * (r : ℝ) ^ (3 * ε - 1 / 2) := by
    have hrpow : ((r : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ 3 * (r : ℝ) = (r : ℝ) ^ (3 * ε - 1 / 2) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr_pos.le]
      nth_rw 2 [← Real.rpow_one (r : ℝ)]; rw [← Real.rpow_add hr_pos]; congr 1; ring
    refine (div_le_div₀ (pow_nonneg ((norm_nonneg _).trans hv_norm.le) 3)
      (pow_le_pow_left₀ (norm_nonneg _) hv_norm.le 3) (div_pos hcu hr_pos) hu_lo).trans_eq ?_
    rw [mul_pow, ← hrpow]; simp [div_eq_mul_inv]; ring
  have h1 : ‖tildeH H (p : ℂ) (q : ℂ) u v - partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))‖ /
      (A * ‖u - (p : ℂ)‖) ≤ (C / A) * (‖u - (p : ℂ)‖ + ‖v - (q : ℂ)‖ +
        ‖v - (q : ℂ)‖ ^ 3 / ‖u - (p : ℂ)‖) :=
    (div_le_div_of_nonneg_right hsub (by positivity)).trans_eq
      (by field_simp [hA_pos.ne', hu_pos.ne'])
  exact h1.trans_lt ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hu_hi hv_norm.le) hv3) (by positivity)).trans_lt herr)

/-- Uniform convergence `correctionL → 1` on the Step 3 local region for any exponent `α : ℂ`. -/
theorem correctionL_tendsto_one (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' : ℝ} (hcu : 0 < c_u) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hsum : ε + ε' < 1 / 2) (α : ℂ) :
    ∀ η > 0, ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖correctionL H (p : ℂ) (q : ℂ) u v α - 1‖ < η := by
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := continuousAt_iff.mp
    (continuousAt_cpow_const (b := -α) one_mem_slitPlane) η hη
  filter_upwards [h.tildeH_div_linear_tendsto_one hcu hε0 hε16 hsum δ hδ_pos]
    with r hr v hv u hu_lo hu_hi
  have h1 := hδ (by rw [dist_eq]; exact hr v hv u hu_lo hu_hi)
  rw [one_cpow, dist_eq] at h1; rwa [correctionL_apply]

private theorem norm_one_add_pow_sub_one_le (w : ℂ) (n : ℕ) :
    ‖(1 + w) ^ n - 1‖ ≤ (1 + ‖w‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1w : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le 1 w).trans (by simp)
    rw [show (1 + w) ^ (n + 1) - 1 = (1 + w) * ((1 + w) ^ n - 1) + w by rw [pow_succ']; ring]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul h1w ih (norm_nonneg _) (by positivity))) le_rfl)).trans_eq
      (by rw [pow_succ']; ring)

/-- Uniform convergence `correctionK → 1` on the Step 3 local region. -/
theorem correctionK_tendsto_one (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v C_u ε ε' : ℝ} (hε0 : 0 < ε) (hε' : 0 ≤ ε') (hsum : ε + ε' < 1 / 2) :
    ∀ η > 0, ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖correctionK H (p : ℂ) (q : ℂ) u v r - 1‖ < η := by
  intro η hη
  obtain ⟨δ_e, hδe_pos, hδe⟩ :=
    continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := 0)) η hη
  let C_χ : ℝ := ‖chi1 H (p : ℂ) (q : ℂ)‖ + ‖chi2 H (p : ℂ) (q : ℂ)‖
  let C_K : ℝ := 4 * C_χ * C_v * C_u / p ^ 2
  have hp4 : 0 < p / 4 := by linarith [h.p_pos]
  filter_upwards [eventually_ge_atTop 1,
    ev_nat_rpow_lt C_v (s := -(1 / 2 : ℝ) + ε) (by linarith) one_pos,
    ev_nat_rpow_lt (C_χ * C_v) (s := -(1 / 2 : ℝ) + ε) (by linarith) hp4,
    ev_nat_rpow_lt C_u (s := -(1 : ℝ) + ε') (by linarith) hp4,
    ev_nat_rpow_lt C_K (s := ε + ε' - 1 / 2) (by linarith) hδe_pos]
    with r hr1 hvr hΔr hur hkr v hv u hu_hi
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hv_norm := dist_eq_norm v (q : ℂ) ▸ mem_ball.mp hv
  let Δ : ℂ := chi1 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) +
    chi2 H (p : ℂ) (q : ℂ) * (v - (q : ℂ)) ^ 2
  have hΔ_le : ‖Δ‖ ≤ C_χ * ‖v - (q : ℂ)‖ := by
    have hsq : ‖v - (q : ℂ)‖ ^ 2 ≤ ‖v - (q : ℂ)‖ := by
      nlinarith [norm_nonneg (v - (q : ℂ)), hv_norm.trans hvr]
    have hadd : ‖Δ‖ ≤ ‖chi1 H (p : ℂ) (q : ℂ)‖ * ‖v - (q : ℂ)‖ +
        ‖chi2 H (p : ℂ) (q : ℂ)‖ * ‖v - (q : ℂ)‖ ^ 2 :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, norm_pow])
    dsimp [C_χ]; linarith [mul_le_mul_of_nonneg_left hsq (norm_nonneg (chi2 H (p : ℂ) (q : ℂ)))]
  have hΔ_lt : ‖Δ‖ < p / 4 := hΔ_le.trans_lt <| ((mul_le_mul_of_nonneg_left hv_norm.le
    (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm).trans_lt hΔr
  have hu_low : 3 * p / 4 ≤ ‖u‖ := by
    have ht := norm_sub_norm_le (p : ℂ) u
    rw [norm_real, Real.norm_eq_abs, abs_of_pos h.p_pos, norm_sub_rev] at ht
    linarith [hu_hi.trans_lt hur]
  have huΔ_low : p / 2 ≤ ‖u - Δ‖ := by linarith [norm_sub_norm_le u Δ]
  have ⟨hu_ne, huΔ_ne, hp_ne⟩ : u ≠ 0 ∧ u - Δ ≠ 0 ∧ (p : ℂ) ≠ 0 :=
    ⟨norm_pos_iff.mp (by linarith [h.p_pos]), norm_pos_iff.mp (by linarith [h.p_pos]),
      ofReal_ne_zero.mpr h.p_pos.ne'⟩
  let w : ℂ := Δ * ((p : ℂ) - u) / ((p : ℂ) * (u - Δ))
  have hK_eq : correctionK H (p : ℂ) (q : ℂ) u v r = (1 + w) ^ (r + 1) := by
    rw [correctionK_apply]
    change ((1 - Δ / u) / (1 - Δ / (p : ℂ))) ^ (-(((r + 1 : ℕ) : ℤ))) = (1 + w) ^ (r + 1)
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div, one_sub_div hu_ne, one_sub_div hp_ne,
      div_div_div_eq]
    congr 1; dsimp [w]; field_simp [hu_ne, hp_ne, huΔ_ne]; ring
  have hw_le : ‖w‖ ≤ (2 * C_χ / p ^ 2) * ‖v - (q : ℂ)‖ * ‖u - (p : ℂ)‖ := by
    rw [show w = Δ * ((p : ℂ) - u) / ((p : ℂ) * (u - Δ)) from rfl, norm_div, norm_mul, norm_mul,
      norm_real, Real.norm_eq_abs, abs_of_pos h.p_pos, norm_sub_rev (p : ℂ) u]
    have hden : p ^ 2 / 2 ≤ p * ‖u - Δ‖ := by nlinarith [h.p_pos]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hΔ_le (norm_nonneg _))
      (div_pos (sq_pos_of_pos h.p_pos) two_pos) hden).trans_eq (by ring)
  have hnw_lt : ((r + 1 : ℕ) : ℝ) * ‖w‖ < δ_e := by
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ 2 * r)
    have hprod_r : (r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε) * (r : ℝ) ^ (-(1 : ℝ) + ε') =
        (r : ℝ) ^ (ε + ε' - 1 / 2) := by
      nth_rw 1 [← Real.rpow_one (r : ℝ)]
      rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
    have hcv_nn : 0 ≤ C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε) := (norm_nonneg _).trans hv_norm.le
    have hw_bd : ‖w‖ ≤ (2 * C_χ / p ^ 2) * (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)) *
        (C_u * (r : ℝ) ^ (-(1 : ℝ) + ε')) := hw_le.trans (by gcongr)
    exact ((mul_le_mul hr_le hw_bd (norm_nonneg _) (by positivity)).trans_eq
      (by dsimp [C_K]; rw [← hprod_r]; ring)).trans_lt hkr
  rw [hK_eq]
  have hm := hδe (x := ((r + 1 : ℕ) : ℝ) * ‖w‖)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]; exact hnw_lt)
  rw [Real.dist_eq, Real.exp_zero,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity)))] at hm
  exact ((norm_one_add_pow_sub_one_le w (r + 1)).trans (sub_le_sub_right (by
    rw [Real.exp_nat_mul]; gcongr; linarith [Real.add_one_le_exp ‖w‖]) 1)).trans_lt hm

/-- Cone branch-splitting lemma: when `-(u - p)` avoids the negative real ray by angle `ε₀ > 0`,
`Complex.log (tildeH H p q u v)` splits additively for large `r`. -/
theorem eventually_log_tildeH_eq_add_of_cone (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' ε₀ : ℝ} (hcu : 0 < c_u) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hsum : ε + ε' < 1 / 2) (hε₀ : 0 < ε₀) :
    ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          -Real.pi + ε₀ ≤ Complex.arg (-(u - (p : ℂ))) →
          Complex.arg (-(u - (p : ℂ))) ≤ Real.pi - ε₀ →
          Complex.log (tildeH H (p : ℂ) (q : ℂ) u v) =
            Complex.log (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))) +
              Complex.log (tildeH H (p : ℂ) (q : ℂ) u v /
                (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ)))) := by
  obtain ⟨δ_a, hδa_pos, hδa⟩ := continuousAt_iff.mp
    (continuousAt_arg one_mem_slitPlane) (ε₀ / 2) (half_pos hε₀)
  have hdiv := h.tildeH_div_linear_tendsto_one (C_v := C_v) (C_u := C_u)
    hcu hε0 hε16 hsum (min (1 / 2) δ_a) (lt_min (by positivity) hδa_pos)
  filter_upwards [eventually_ge_atTop 1, hdiv] with r hr1 hr_w v hv u hu_lo hu_hi harg_lo harg_hi
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let a : ℂ := partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))
  let w : ℂ := tildeH H (p : ℂ) (q : ℂ) u v / a
  have ha_ne : a ≠ 0 := mul_ne_zero h.partialX_ne_zero
    (norm_pos_iff.mp (lt_of_lt_of_le (div_pos hcu hr_pos) hu_lo))
  have hw_dist : ‖w - 1‖ < min (1 / 2) δ_a := hr_w v hv u hu_lo hu_hi
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, norm_neg, norm_one] at hw_dist; linarith [min_le_left (1 / 2) δ_a]
  have hw_arg : |w.arg| < ε₀ / 2 := by
    have h1 := hδa (by rw [dist_eq_norm]; exact hw_dist.trans_le (min_le_right _ _))
    rwa [Real.dist_eq, arg_one, sub_zero] at h1
  have ha_arg : a.arg = arg (-(u - (p : ℂ))) := by
    let c : ℝ := -(partialX H (p : ℂ) (q : ℂ)).re
    have hpx : partialX H (p : ℂ) (q : ℂ) = -(c : ℂ) := Complex.ext (by simp [c])
      (by rw [neg_im, ofReal_im, neg_zero]; exact h.partialX_im (p_abs_lt h) (q_abs_lt h))
    rw [show a = (c : ℂ) * -(u - (p : ℂ)) by dsimp [a]; rw [hpx]; ring,
      arg_real_mul _ (neg_pos.mpr h.partialX_re_neg)]
  obtain ⟨h1, h2⟩ := abs_lt.mp hw_arg
  have hmul := log_mul ha_ne hw_ne (⟨by linarith, by linarith⟩ : a.arg + w.arg ∈ Ioc _ _)
  rwa [show a * w = tildeH H (p : ℂ) (q : ℂ) u v by dsimp [w]; exact mul_div_cancel₀ _ ha_ne]
    at hmul

/-- Left-half-plane cone specialization (`(u - p).re < 0`) of
`eventually_log_tildeH_eq_add_of_cone`. -/
theorem eventually_log_tildeH_eq_add_of_re_lt (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' : ℝ} (hcu : 0 < c_u) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hsum : ε + ε' < 1 / 2) :
    ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          (u - (p : ℂ)).re < 0 →
          Complex.log (tildeH H (p : ℂ) (q : ℂ) u v) =
            Complex.log (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))) +
              Complex.log (tildeH H (p : ℂ) (q : ℂ) u v /
                (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ)))) := by
  filter_upwards [h.eventually_log_tildeH_eq_add_of_cone (ε₀ := Real.pi / 2)
    hcu hε0 hε16 hsum (half_pos Real.pi_pos)] with r hr v hv u hu_lo hu_hi hre
  obtain ⟨h1, h2⟩ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (-(u - (p : ℂ))).re by rw [neg_re]; exact neg_pos.mpr hre)))
  exact hr v hv u hu_lo hu_hi (by linarith) (by linarith)

private theorem correctionN_tendsto_one_of_log_diff_bound
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' B : ℝ} (hcu : 0 < c_u) (hε' : ε' < 1) (hB : 0 < B) (β : ℕ)
    (hdiff : ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖log (tildeH H (p : ℂ) (q : ℂ) u v) -
            log (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ)))‖ ≤ B) :
    ∀ η > 0, ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖correctionN H (p : ℂ) (q : ℂ) u v β - 1‖ < η := by
  intro η hη
  obtain ⟨δ_p, hδp_pos, hδp⟩ :=
    continuousAt_iff.mp ((continuous_pow β).continuousAt (x := (1 : ℂ))) η hη
  let A : ℝ := ‖partialX H (p : ℂ) (q : ℂ)‖
  have hA_pos : 0 < A := norm_pos_iff.mpr h.partialX_ne_zero
  let M : ℝ := B / δ_p
  have hM_pos : 0 < M := div_pos hB hδp_pos
  filter_upwards [eventually_ge_atTop 1, hdiff,
    ev_nat_rpow_lt (A * C_u) (s := -(1 : ℝ) + ε') (by linarith) (Real.exp_pos (-M))]
    with r hr1 hr_diff hr_exp v hv u hu_lo hu_hi
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let a : ℂ := partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (mul_ne_zero h.partialX_ne_zero
    (norm_pos_iff.mp (lt_of_lt_of_le (div_pos hcu hr_pos) hu_lo)))
  have ha_lt : ‖a‖ < Real.exp (-M) := by
    rw [show ‖a‖ = A * ‖u - (p : ℂ)‖ from norm_mul _ _]
    exact (mul_le_mul_of_nonneg_left hu_hi hA_pos.le).trans_lt (by simpa [mul_assoc] using hr_exp)
  have hlog_gt : M < ‖log a‖ := by
    linarith [Real.log_lt_log ha_pos ha_lt, Real.log_exp (-M),
      (neg_le_abs (log a).re).trans (abs_re_le_norm (log a)), log_re a]
  have hq_lt : ‖log (tildeH H (p : ℂ) (q : ℂ) u v) / log a - 1‖ < δ_p := by
    rw [div_sub_one (norm_pos_iff.mp (hM_pos.trans hlog_gt)), norm_div]
    exact ((div_le_div_of_nonneg_right (hr_diff v hv u hu_lo hu_hi) (norm_nonneg _)).trans_lt
      (div_lt_div_of_pos_left hB hM_pos hlog_gt)).trans_eq (by dsimp [M]; field_simp)
  have h1 := hδp (by rw [dist_eq]; exact hq_lt); rw [one_pow, dist_eq] at h1
  rwa [correctionN_apply]

/-- Uniform convergence `correctionN → 1` (`lem:CorrectionN`) under the logarithmic branch-split
identity on the Step 3 local region. -/
theorem correctionN_tendsto_one_of_branchSplit (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' : ℝ} (hcu : 0 < c_u) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hsum : ε + ε' < 1 / 2) (β : ℕ)
    (hsplit : ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          Complex.log (tildeH H (p : ℂ) (q : ℂ) u v) =
            Complex.log (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))) +
              Complex.log (tildeH H (p : ℂ) (q : ℂ) u v /
                (partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))))) :
    ∀ η > 0, ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖correctionN H (p : ℂ) (q : ℂ) u v β - 1‖ < η := by
  obtain ⟨δ_l, hδl_pos, hδl⟩ :=
    continuousAt_iff.mp (continuousAt_clog one_mem_slitPlane) 1 zero_lt_one
  refine correctionN_tendsto_one_of_log_diff_bound h hcu (by linarith) zero_lt_one β ?_
  filter_upwards [hsplit, h.tildeH_div_linear_tendsto_one hcu hε0 hε16 hsum δ_l hδl_pos]
    with r hr_sp hr_w v hv u hu_lo hu_hi
  rw [hr_sp v hv u hu_lo hu_hi, add_sub_cancel_left]
  have h1 := hδl (by rw [dist_eq]; exact hr_w v hv u hu_lo hu_hi)
  rw [log_one, dist_eq, sub_zero] at h1; exact h1.le

/-- Uniform convergence `correctionN → 1` (`lem:CorrectionN`) on the Step 3 local region, holding
unconditionally across all branches of `Complex.log`. -/
theorem correctionN_tendsto_one (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {C_v c_u C_u ε ε' : ℝ} (hcu : 0 < c_u) (hε0 : 0 < ε) (hε16 : ε < 1 / 6)
    (hsum : ε + ε' < 1 / 2) (β : ℕ) :
    ∀ η > 0, ∀ᶠ r : ℕ in atTop,
      ∀ v ∈ Metric.ball (q : ℂ) (C_v * (r : ℝ) ^ (-(1 / 2 : ℝ) + ε)),
        ∀ u : ℂ, c_u / (r : ℝ) ≤ ‖u - (p : ℂ)‖ →
          ‖u - (p : ℂ)‖ ≤ C_u * (r : ℝ) ^ (-(1 : ℝ) + ε') →
          ‖correctionN H (p : ℂ) (q : ℂ) u v β - 1‖ < η := by
  obtain ⟨δ_l, hδl_pos, hδl⟩ :=
    continuousAt_iff.mp (continuousAt_clog one_mem_slitPlane) 1 zero_lt_one
  have hdiv := h.tildeH_div_linear_tendsto_one (C_v := C_v) (C_u := C_u)
    hcu hε0 hε16 hsum (min (1 / 2) δ_l) (lt_min (by positivity) hδl_pos)
  refine correctionN_tendsto_one_of_log_diff_bound h hcu (by linarith)
    (by positivity : 0 < 1 + 3 * Real.pi) β ?_
  filter_upwards [eventually_ge_atTop 1, hdiv] with r hr1 hr_w v hv u hu_lo hu_hi
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  let t := tildeH H (p : ℂ) (q : ℂ) u v; let a := partialX H (p : ℂ) (q : ℂ) * (u - (p : ℂ))
  let w : ℂ := t / a
  have ha_ne : a ≠ 0 := mul_ne_zero h.partialX_ne_zero
    (norm_pos_iff.mp (lt_of_lt_of_le (div_pos hcu hr_pos) hu_lo))
  have hw_dist : ‖w - 1‖ < min (1 / 2) δ_l := hr_w v hv u hu_lo hu_hi
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, zero_sub, norm_neg, norm_one] at hw_dist; linarith [min_le_left (1 / 2) δ_l]
  have hexp_eq : exp (log t) = exp (log a + log w) := by
    rw [show t = a * w from (mul_div_cancel₀ _ ha_ne).symm,
      exp_log (mul_ne_zero ha_ne hw_ne), exp_add, exp_log ha_ne, exp_log hw_ne]
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hexp_eq
  have hk_im : |(k : ℝ) * (2 * Real.pi)| < 3 * Real.pi := by
    have him := congrArg im hk
    simp only [add_im, mul_im, mul_re, intCast_re, intCast_im, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, mul_zero, add_zero, mul_one, zero_mul] at him
    exact abs_lt.mpr ⟨by linarith [neg_pi_lt_log_im t, log_im_le_pi a, log_im_le_pi w],
      by linarith [log_im_le_pi t, neg_pi_lt_log_im a, neg_pi_lt_log_im w]⟩
  have hk_norm : ‖(k : ℂ) * (2 * Real.pi * I)‖ < 3 * Real.pi := by
    simpa [norm_mul, abs_of_pos Real.pi_pos, abs_mul] using hk_im
  have h1 := hδl (by rw [dist_eq]; exact hw_dist.trans_le (min_le_right _ _))
  rw [log_one, dist_eq, sub_zero] at h1; rw [hk, add_assoc, add_sub_cancel_left]
  exact ((norm_add_le _ _).trans_lt (add_lt_add h1 hk_norm)).le

end SmoothMinimalCritical

end Papers.arxiv_2405_08133
