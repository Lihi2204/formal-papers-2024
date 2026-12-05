module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.PlanarBows

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Excised-Component Boundary Disjointness and Global Cut Characterization of $\mathcal{F}_\varrho$

Disjointness of $\partial^- E(t, x)$ from $\mathrm{int}(t)$ and the global cut characterization
of $\mathcal{F}_\varrho$ inside a compact convex body $T \in \mathcal{T}$ with $d(T) \le 1$ and
$\varrho \ge 1$, formalized under standard Lean axioms.

## Main declarations

* `negFrontier_excisedComponent_disjoint_interior`,
  `negFrontier_excisedComponent_inter_interior_eq_empty`: $\partial^- E(t, x)$ is disjoint from
  $\mathrm{int}(t)$ for $t \in \mathcal{F}_\varrho$ and $x \in T \setminus t$.
* `subset_rhoCut_of_mem_rhoConvexFamily`, `rhoConvexFamily_tfae`,
  `mem_rhoConvexFamily_iff_exists_biInter_rhoCutFamily`,
  `mem_rhoConvexFamily_iff_forall_subset_rhoCut`: equivalence of $t \in \mathcal{F}_\varrho$,
  cut-family intersection representation, and $t \subseteq C(t, x)$ for all $x \in T \setminus t$.

## Source correspondence

* `negFrontier_excisedComponent_disjoint_interior`:  in
  `main.tex` lines 2054–2073 (`arXiv:2407.03016v1`).
* `subset_rhoCut_of_mem_rhoConvexFamily`, `rhoConvexFamily_tfae`,
  `mem_rhoConvexFamily_iff_exists_biInter_rhoCutFamily`,
  `mem_rhoConvexFamily_iff_forall_subset_rhoCut`:  in
  `main.tex` lines 1960–1967 and 2077–2087 (`arXiv:2407.03016v1`).

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2407_03016

/-! ### 1. Disjointness of $\partial^- E(t, x)$ from $\mathrm{int}(t)$ -/

private theorem combo_mem_interior {s : Set Plane} (hs : Convex ℝ s) {y w : Plane}
    (hy : y ∈ s) (hw : w ∈ interior s) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1) :
    (1 - τ) • y + τ • w ∈ interior s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨τ * r, by positivity, fun q hq ↦ ?_⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hq
  obtain ⟨w', hw'_def⟩ : ∃ w', w' = w + τ⁻¹ • (q - ((1 - τ) • y + τ • w)) := ⟨_, rfl⟩
  have hw' : w' ∈ s := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, hw'_def, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ hτ₀).mpr hq
  have hcomb : (1 - τ) • y + τ • w' = q := by
    rw [hw'_def, smul_add, smul_smul, mul_inv_cancel₀ hτ₀.ne', one_smul]; abel
  exact hcomb ▸ hs hy hw' (sub_nonneg.mpr hτ₁) hτ₀.le (sub_add_cancel 1 τ)

private theorem negFrontier_connectedComponentIn_subset_sdiff {T B : Set Plane}
    (hT_cl : IsClosed T) (hT_cv : Convex ℝ T) (hB : IsClosed B) {x : Plane} :
    negFrontier (connectedComponentIn (T \ B) x) ⊆ T ∩ frontier B := by
  rintro z hz; rw [negFrontier_eq_closure_sdiff] at hz; rcases hz with ⟨hz_cl, hz_notE⟩
  have hE_sub := connectedComponentIn_subset (T \ B) x
  have hzT : z ∈ T := hT_cl.closure_eq ▸ closure_mono (hE_sub.trans Set.sdiff_subset) hz_cl
  have hzB : z ∈ B := by
    by_contra hz_notB
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB.isOpen_compl z hz_notB
    have hsub_cc : T ∩ Metric.ball z r ⊆ connectedComponentIn (T \ B) z :=
      (hT_cv.inter (convex_ball z r)).isPreconnected.subset_connectedComponentIn
        ⟨hzT, Metric.mem_ball_self hr⟩ fun p ⟨hpT, hpB⟩ ↦ ⟨hpT, hball hpB⟩
    obtain ⟨w, hwE, hw_ball⟩ := Metric.mem_closure_iff.mp hz_cl r hr
    have hw_z := hsub_cc ⟨(hE_sub hwE).1, Metric.mem_ball_comm.mp hw_ball⟩
    exact hz_notE (((connectedComponentIn_eq hw_z).trans (connectedComponentIn_eq hwE).symm) ▸
      mem_connectedComponentIn ⟨hzT, hz_notB⟩)
  refine ⟨hzT, subset_closure hzB, fun hz_intB ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_intB)
  obtain ⟨w, hwE, hw_ball⟩ := Metric.mem_closure_iff.mp hz_cl r hr
  exact (hE_sub hwE).2 (hball (Metric.mem_ball_comm.mp hw_ball))

private theorem capHeight_chord_le {ρ s₁ s₂ τ : ℝ} (h1 : s₁ ^ 2 ≤ ρ ^ 2) (h2 : s₂ ^ 2 ≤ ρ ^ 2)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    (1 - τ) * Real.sqrt (ρ ^ 2 - s₁ ^ 2) + τ * Real.sqrt (ρ ^ 2 - s₂ ^ 2) ≤
      Real.sqrt (ρ ^ 2 - ((1 - τ) * s₁ + τ * s₂) ^ 2) := by
  have hsq1 := Real.sq_sqrt (sub_nonneg.mpr h1); have hsq2 := Real.sq_sqrt (sub_nonneg.mpr h2)
  have ha1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ₁
  have hrad_mid : 0 ≤ ρ ^ 2 - ((1 - τ) * s₁ + τ * s₂) ^ 2 := by
    have h_id : (1 - τ) * s₁ ^ 2 + τ * s₂ ^ 2 - ((1 - τ) * s₁ + τ * s₂) ^ 2 =
        (1 - τ) * τ * (s₁ - s₂) ^ 2 := by ring
    have hc1 := mul_le_mul_of_nonneg_left h1 ha1
    have hc2 := mul_le_mul_of_nonneg_left h2 hτ₀
    have hc3 : 0 ≤ (1 - τ) * τ * (s₁ - s₂) ^ 2 := by positivity
    linarith
  refine (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_; rw [Real.sq_sqrt hrad_mid]
  have hprod_le : s₁ * s₂ + Real.sqrt (ρ ^ 2 - s₁ ^ 2) * Real.sqrt (ρ ^ 2 - s₂ ^ 2) ≤ ρ ^ 2 := by
    by_cases hnn : 0 ≤ s₁ * s₂ + Real.sqrt (ρ ^ 2 - s₁ ^ 2) * Real.sqrt (ρ ^ 2 - s₂ ^ 2)
    · refine (sq_le_sq₀ hnn (sq_nonneg ρ)).mp ?_
      have hlag : (s₁ * s₂ + Real.sqrt (ρ ^ 2 - s₁ ^ 2) * Real.sqrt (ρ ^ 2 - s₂ ^ 2)) ^ 2 +
          (s₁ * Real.sqrt (ρ ^ 2 - s₂ ^ 2) - s₂ * Real.sqrt (ρ ^ 2 - s₁ ^ 2)) ^ 2 =
          (ρ ^ 2) ^ 2 := by
        calc _ = (s₁ ^ 2 + Real.sqrt (ρ ^ 2 - s₁ ^ 2) ^ 2) *
              (s₂ ^ 2 + Real.sqrt (ρ ^ 2 - s₂ ^ 2) ^ 2) := by ring
          _ = (ρ ^ 2) ^ 2 := by rw [hsq1, hsq2]; ring
      linarith [sq_nonneg (s₁ * Real.sqrt (ρ ^ 2 - s₂ ^ 2) - s₂ * Real.sqrt (ρ ^ 2 - s₁ ^ 2))]
    · linarith [sq_nonneg ρ]
  have hexp : ρ ^ 2 - ((1 - τ) * s₁ + τ * s₂) ^ 2 -
      ((1 - τ) * Real.sqrt (ρ ^ 2 - s₁ ^ 2) + τ * Real.sqrt (ρ ^ 2 - s₂ ^ 2)) ^ 2 =
      2 * (1 - τ) * τ * (ρ ^ 2 -
        (s₁ * s₂ + Real.sqrt (ρ ^ 2 - s₁ ^ 2) * Real.sqrt (ρ ^ 2 - s₂ ^ 2))) := by
    linear_combination -(1 - τ) ^ 2 * hsq1 - τ ^ 2 * hsq2
  linarith [mul_nonneg (by positivity : 0 ≤ 2 * (1 - τ) * τ) (sub_nonneg.mpr hprod_le)]

private theorem pt_vert_mem_of_convex {T : Set Plane} (hT_cv : Convex ℝ T) {s y₁ y₂ y : ℝ}
    (h1 : pt s y₁ ∈ T) (h2 : pt s y₂ ∈ T) (hy1 : y₁ ≤ y) (hy2 : y ≤ y₂) : pt s y ∈ T := by
  rcases eq_or_lt_of_le (hy1.trans hy2) with rfl | hlt
  · exact (le_antisymm hy2 hy1) ▸ h1
  · have hden : 0 < y₂ - y₁ := sub_pos.mpr hlt
    rw [show pt s y = (1 - (y - y₁) / (y₂ - y₁)) • pt s y₁ + ((y - y₁) / (y₂ - y₁)) • pt s y₂ by
      ext i; fin_cases i
      · simp; ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, pt_one, smul_eq_mul]
        field_simp [hden.ne']; ring]
    exact hT_cv h1 h2 (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
      (div_nonneg (sub_nonneg.mpr hy1) hden.le) (sub_add_cancel 1 _)

private theorem pt_seg_mem_of_convex {T : Set Plane} (hT_cv : Convex ℝ T) {s₁ y₁ s₂ y₂ s : ℝ}
    (h1 : pt s₁ y₁ ∈ T) (h2 : pt s₂ y₂ ∈ T) (hs_lt : s₁ < s₂) (hs1 : s₁ ≤ s) (hs2 : s ≤ s₂) :
    pt s (((s₂ - s) / (s₂ - s₁)) * y₁ + ((s - s₁) / (s₂ - s₁)) * y₂) ∈ T := by
  have hden : 0 < s₂ - s₁ := sub_pos.mpr hs_lt
  rw [show pt s (((s₂ - s) / (s₂ - s₁)) * y₁ + ((s - s₁) / (s₂ - s₁)) * y₂) =
      ((s₂ - s) / (s₂ - s₁)) • pt s₁ y₁ + ((s - s₁) / (s₂ - s₁)) • pt s₂ y₂ by
    ext i; fin_cases i
    · simp; field_simp [hden.ne']; ring
    · simp]
  exact hT_cv h1 h2 (div_nonneg (sub_nonneg.mpr hs2) hden.le)
    (div_nonneg (sub_nonneg.mpr hs1) hden.le) (by field_simp [hden.ne']; ring)

private theorem exists_strip_above_arc_subset {T : Set Plane} (hT_cv : Convex ℝ T)
    {ρ χ ξ r : ℝ} (hρ : 1 ≤ ρ) (hχ : 0 < χ) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) (hr : 0 < r)
    (h0T : (0 : Plane) ∈ T) (hxT : pt 0 χ ∈ T)
    (hz_ball : Metric.closedBall (pt ξ (Real.sqrt (ρ ^ 2 - ξ ^ 2) - ρ)) r ⊆ T)
    (hE : ∀ s ∈ Set.Icc 0 ξ, ∃ y_s, Real.sqrt (ρ ^ 2 - s ^ 2) - ρ < y_s ∧ pt s y_s ∈ T) :
    ∃ ε₁ > 0, ∀ s ∈ Set.Icc 0 ξ, ∀ y,
      Real.sqrt (ρ ^ 2 - s ^ 2) - ρ ≤ y → y ≤ Real.sqrt (ρ ^ 2 - s ^ 2) - ρ + ε₁ →
        pt s y ∈ T := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (ρ ^ 2 - s ^ 2) - ρ
  have hg_cont : Continuous g :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).sub continuous_const
  have hbot_mem : ∀ s ∈ Set.Icc 0 ξ, pt s (g s) ∈ T := fun s hs ↦ by
    have hch := pt_seg_mem_of_convex hT_cv (pt_zero_zero.symm ▸ h0T)
      (hz_ball (Metric.mem_closedBall_self hr.le)) hξ_pos hs.1 hs.2
    rw [show ((ξ - s) / (ξ - 0)) * 0 + ((s - 0) / (ξ - 0)) * g ξ = (s / ξ) * g ξ by simp] at hch
    have hg_conc : (s / ξ) * g ξ ≤ g s := by
      have h1 := capHeight_chord_le (ρ := ρ) (s₁ := 0) (s₂ := ξ) (τ := s / ξ)
        (by simp [sq_nonneg]) (by nlinarith)
        (div_nonneg hs.1 hξ_pos.le) ((div_le_one hξ_pos).mpr hs.2)
      rw [show (1 - s / ξ) * 0 + s / ξ * ξ = s by field_simp [hξ_pos.ne']; ring,
        zero_pow (by norm_num), sub_zero, Real.sqrt_sq hρ_pos.le] at h1
      dsimp only [g]; linarith
    obtain ⟨y_hi, hy_hi_gt, hy_hi_T⟩ := hE s hs
    exact pt_vert_mem_of_convex hT_cv hch hy_hi_T hg_conc hy_hi_gt.le
  have hp_hi_T : pt ξ (g ξ + r / 2) ∈ T := hz_ball <| by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd : ‖pt ξ (g ξ + r / 2) - pt ξ (g ξ)‖ = r / 2 := (sq_eq_sq₀ (norm_nonneg _)
      (by positivity)).mp (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
    rw [hd]; linarith
  have hlocal : ∀ q : Set.Icc (0 : ℝ) ξ, ∃ δ > 0, ∃ η > 0,
      ∀ s ∈ Set.Icc 0 ξ, s ∈ Metric.ball (q : ℝ) δ → pt s (g s + η) ∈ T := fun ⟨s₀, hs₀⟩ ↦ by
    have hstep : ∀ {a b y_a y_b η₀ : ℝ}, 0 ≤ a → b ≤ ξ → a < b → pt a y_a ∈ T → pt b y_b ∈ T →
        0 < η₀ → ((b - s₀) / (b - a)) * y_a + ((s₀ - a) / (b - a)) * y_b - g s₀ = 2 * η₀ →
        ∃ δ > 0, ∀ s ∈ Set.Icc a b, s ∈ Metric.ball s₀ δ → pt s (g s + η₀) ∈ T := by
      intro a b y_a y_b η₀ ha0 hbξ hab haT hbT hη₀ hat
      let f : ℝ → ℝ := fun s ↦ ((b - s) / (b - a)) * y_a + ((s - a) / (b - a)) * y_b
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        ((show Continuous f by dsimp only [f]; fun_prop).sub hg_cont).continuousAt η₀ hη₀
      refine ⟨δ, hδ_pos, fun s hs hs_ball ↦ ?_⟩
      have hdiff : |(f s - g s) - (f s₀ - g s₀)| < η₀ := by
        simpa only [Pi.sub_apply, Real.dist_eq] using hδ hs_ball
      have hval : f s₀ - g s₀ = 2 * η₀ := hat
      have hf_ge : g s + η₀ ≤ f s := by linarith [(abs_lt.mp hdiff).1]
      exact pt_vert_mem_of_convex hT_cv (hbot_mem s ⟨ha0.trans hs.1, hs.2.trans hbξ⟩)
        (pt_seg_mem_of_convex hT_cv haT hbT hab hs.1 hs.2) (by linarith) hf_ge
    rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
    · obtain ⟨y_ξ, _, hy_ξ_T⟩ := hE ξ ⟨hξ_pos.le, le_rfl⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := hstep le_rfl le_rfl hξ_pos hxT hy_ξ_T (half_pos hχ) (by
        simp [g, div_self hξ_pos.ne', Real.sqrt_sq hρ_pos.le]; ring)
      exact ⟨δ, hδ_pos, χ / 2, half_pos hχ, fun s hs hsb ↦ hδ s hs hsb⟩
    · rcases eq_or_lt_of_le hs₀.2 with rfl | hs₀_lt
      · obtain ⟨δ, hδ_pos, hδ⟩ := hstep le_rfl le_rfl hs₀_pos hxT hp_hi_T (by positivity :
          0 < r / 4) (by simp [div_self hs₀_pos.ne']; ring)
        exact ⟨δ, hδ_pos, r / 4, by positivity, fun s hs hsb ↦ hδ s hs hsb⟩
      · obtain ⟨y₀, hy₀_gt, hy₀_T⟩ := hE s₀ hs₀
        have hη₀ : 0 < (y₀ - g s₀) / 2 := by dsimp only [g]; linarith
        obtain ⟨δ₁, hδ₁, h1⟩ := hstep le_rfl hs₀_lt.le hs₀_pos hxT hy₀_T hη₀
          (by simp [div_self hs₀_pos.ne']; ring)
        obtain ⟨δ₂, hδ₂, h2⟩ := hstep hs₀_pos.le le_rfl hs₀_lt hy₀_T hp_hi_T hη₀
          (by simp [div_self (sub_ne_zero.mpr hs₀_lt.ne')]; ring)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (y₀ - g s₀) / 2, hη₀, fun s hs hsb ↦ ?_⟩
        rcases le_total s s₀ with hle | hge
        · exact h1 s ⟨hs.1, hle⟩ (Metric.ball_subset_ball (min_le_left _ _) hsb)
        · exact h2 s ⟨hge, hs.2⟩ (Metric.ball_subset_ball (min_le_right _ _) hsb)
  choose δ hδ_pos η hη_pos hsub using hlocal
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun q : Set.Icc (0 : ℝ) ξ ↦ Metric.ball (q : ℝ) (δ q)) (fun _ ↦ Metric.isOpen_ball)
    (fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ_pos ⟨s, hs⟩)⟩)
  let ε₁ : ℝ := if hFne : F.Nonempty then F.inf' hFne η else 1
  have hε₁_pos : 0 < ε₁ := by
    dsimp only [ε₁]; split_ifs with hFne
    · exact (Finset.lt_inf'_iff hFne).mpr fun q _ ↦ hη_pos q
    · norm_num
  refine ⟨ε₁, hε₁_pos, fun s hs y hy_lo hy_hi ↦ ?_⟩
  obtain ⟨q, hqF, hs_ball⟩ := Set.mem_iUnion₂.mp (hF hs)
  have hε_le : ε₁ ≤ η q := by
    dsimp only [ε₁]; split_ifs with hFne
    · exact Finset.inf'_le _ hqF
    · exact (hFne ⟨q, hqF⟩).elim
  exact pt_vert_mem_of_convex hT_cv (hbot_mem s hs) (hsub q s hs hs_ball) hy_lo (by linarith)

private theorem capHeight_shift_bound {ρ ξ η s : ℝ} (hρ : 1 ≤ ρ) (hξ_pos : 0 < ξ)
    (hξ_lt : ξ < 1) (hη_pos : 0 < η) (hη_le : η ≤ ξ / 4) (hs : s ∈ Set.Icc 0 ξ) :
    0 ≤ (Real.sqrt (ρ ^ 2 - (s - η) ^ 2) - Real.sqrt (ρ ^ 2 - η ^ 2)) -
        (Real.sqrt (ρ ^ 2 - s ^ 2) - ρ) ∧
    (Real.sqrt (ρ ^ 2 - (s - η) ^ 2) - Real.sqrt (ρ ^ 2 - η ^ 2)) -
        (Real.sqrt (ρ ^ 2 - s ^ 2) - ρ) ≤
      2 * ρ * η / Real.sqrt (ρ ^ 2 - ξ ^ 2) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hξ_sq_lt : ξ ^ 2 < ρ ^ 2 := by nlinarith
  have hs_sq : s ^ 2 ≤ ξ ^ 2 := (sq_le_sq₀ hs.1 hξ_pos.le).mpr hs.2
  have hsη_sq : (s - η) ^ 2 ≤ ξ ^ 2 := sq_abs (s - η) ▸
    (sq_le_sq₀ (abs_nonneg _) hξ_pos.le).mpr (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have hη_sq : η ^ 2 ≤ ξ ^ 2 := (sq_le_sq₀ hη_pos.le hξ_pos.le).mpr (by linarith)
  obtain ⟨R, hR_def⟩ : ∃ R, R = Real.sqrt (ρ ^ 2 - ξ ^ 2) := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h, h = Real.sqrt (ρ ^ 2 - η ^ 2) := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A, A = Real.sqrt (ρ ^ 2 - (s - η) ^ 2) := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B, B = Real.sqrt (ρ ^ 2 - s ^ 2) := ⟨_, rfl⟩
  rw [← hR_def, ← hh_def, ← hA_def, ← hB_def]
  have hR_pos : 0 < R := hR_def ▸ Real.sqrt_pos.mpr (by linarith)
  have hA_ge : R ≤ A := hR_def ▸ hA_def ▸ Real.sqrt_le_sqrt (by linarith)
  have hB_ge : R ≤ B := hR_def ▸ hB_def ▸ Real.sqrt_le_sqrt (by linarith)
  have hh_ge : R ≤ h := hR_def ▸ hh_def ▸ Real.sqrt_le_sqrt (by linarith)
  have hA_pos : 0 < A := hR_pos.trans_le hA_ge
  have hB_pos : 0 < B := hR_pos.trans_le hB_ge
  have hh_pos : 0 < h := hR_pos.trans_le hh_ge
  have hA_sq : A ^ 2 = ρ ^ 2 - (s - η) ^ 2 := hA_def ▸ Real.sq_sqrt (by linarith)
  have hB_sq : B ^ 2 = ρ ^ 2 - s ^ 2 := hB_def ▸ Real.sq_sqrt (by linarith)
  have hh_sq : h ^ 2 = ρ ^ 2 - η ^ 2 := hh_def ▸ Real.sq_sqrt (by linarith)
  have hh_le_ρ : h ≤ ρ := (sq_le_sq₀ hh_pos.le hρ_pos.le).mp (by nlinarith)
  refine ⟨?_, ?_⟩
  · have hAB_pos : 0 ≤ A * ρ - B * h := sub_nonneg.mpr <|
      (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
        have hid : (A * ρ) ^ 2 - (B * h) ^ 2 = s * η * (2 * ρ ^ 2 - s * η) := by
          rw [mul_pow, mul_pow, hA_sq, hB_sq, hh_sq]; ring
        have hsn_le : s * η ≤ 2 * ρ ^ 2 := by nlinarith [hs.1, hs.2]
        linarith [mul_nonneg (mul_nonneg hs.1 hη_pos.le) (sub_nonneg.mpr hsn_le)]
    have hsq_diff : (A + ρ) ^ 2 - (B + h) ^ 2 = 2 * s * η + 2 * (A * ρ - B * h) := by
      linear_combination hA_sq - hB_sq - hh_sq
    have hsum_le : B + h ≤ A + ρ := (sq_le_sq₀ (by linarith) (by linarith)).mp
      (by linarith [mul_nonneg hs.1 hη_pos.le])
    linarith
  · have hA_sub_B : (A - B) * (A + B) = η * (2 * s - η) := by linear_combination hA_sq - hB_sq
    have hρ_sub_h : (ρ - h) * (ρ + h) = η ^ 2 := by linear_combination -hh_sq
    have h1 : A - B ≤ s * η / R := by
      rw [le_div_iff₀ hR_pos]
      by_cases hAB : A - B ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hAB hR_pos.le).trans (mul_nonneg hs.1 hη_pos.le)
      · push Not at hAB
        have hmul : (A - B) * (2 * R) ≤ (A - B) * (A + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hAB.le
        linarith [sq_nonneg η]
    have h2 : ρ - h ≤ η ^ 2 / R := by
      rw [le_div_iff₀ hR_pos]
      have hmul : (ρ - h) * R ≤ (ρ - h) * (ρ + h) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have h3 : s * η / R + η ^ 2 / R = (s + η) * η / R := by ring
    have h4 : (s + η) * η / R ≤ 2 * ρ * η / R :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hs.2]) hη_pos.le)
        hR_pos.le
    linarith

private theorem shifted_arc_graph_coords {ρ ξ η R h Q px py : ℝ}
    (hρ : 1 ≤ ρ) (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) (hη_pos : 0 < η) (hη_le_ξ : η ≤ ξ / 4)
    (hR_pos : 0 < R) (hR_sq : R ^ 2 = ρ ^ 2 - ξ ^ 2) (hR_lt_ρ : R < ρ)
    (hh_sq : h ^ 2 = ρ ^ 2 - η ^ 2) (hh_lt_ρ : h < ρ)
    (hQ_sq : Q ^ 2 = ρ ^ 2 - (ξ - η) ^ 2) (hQ_gt_R : R < Q) (hQ_lt_h : Q < h)
    (hη_le_ξR : 4 * ρ * η ≤ ξ * R)
    (hpc_sq : (px - η) ^ 2 + (py + h) ^ 2 = ρ ^ 2)
    (hp_in : 0 ≤ ξ * py - (Q - h) * px) :
    px ∈ Set.Icc 0 ξ ∧ py = Real.sqrt (ρ ^ 2 - (px - η) ^ 2) - h := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  set y_v : ℝ := Q - h
  have hy_v_neg : y_v < 0 := sub_neg.mpr hQ_lt_h
  have hpx_hi : px ≤ η + ρ := by
    have hle : (px - η) ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg (py + h)]
    have habs : |px - η| ≤ ρ := (sq_le_sq₀ (abs_nonneg _) hρ_pos.le).mp (by rwa [sq_abs])
    linarith [(abs_le.mp habs).2]
  have hRξ_gt : ρ < R + ξ := (sq_lt_sq₀ hρ_pos.le (by positivity)).mp <| by
    have hexp : (R + ξ) ^ 2 = ρ ^ 2 + 2 * R * ξ := by linear_combination hR_sq
    linarith [mul_pos hR_pos hξ_pos]
  have hRξ_gap : 2 * ξ * R ≤ 3 * ρ * (R + ξ - ρ) := by
    have hid : (R + ξ - ρ) * (R + ξ + ρ) = 2 * ξ * R := by linear_combination hR_sq
    have hmul : (R + ξ - ρ) * (R + ξ + ρ) ≤ (R + ξ - ρ) * (3 * ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hrhs_pos : 0 < y_v * px + ξ * h := by
    have h1 : y_v * (η + ρ) + ξ * h ≤ y_v * px + ξ * h := by
      have := mul_le_mul_of_nonpos_left hpx_hi hy_v_neg.le
      linarith
    have h2 : R * (η + ρ) - ρ * (η + ρ - ξ) < Q * (η + ρ) - h * (η + ρ - ξ) := by
      have hlt1 := mul_lt_mul_of_pos_right hQ_gt_R (by positivity : 0 < η + ρ)
      have hlt2 := mul_lt_mul_of_pos_right hh_lt_ρ (by linarith : 0 < η + ρ - ξ)
      linarith
    have h3 : Q * (η + ρ) - h * (η + ρ - ξ) = y_v * (η + ρ) + ξ * h := by dsimp only [y_v]; ring
    have h4 : R * (η + ρ) - ρ * (η + ρ - ξ) = ρ * (R + ξ - ρ) - η * (ρ - R) := by ring
    have h5 : η * (ρ - R) ≤ η * ρ := mul_le_mul_of_nonneg_left (by linarith) hη_pos.le
    linarith [mul_pos hξ_pos hR_pos]
  have hξ_ph_pos : 0 < ξ * (py + h) := by linarith
  have hph_pos : 0 < py + h := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos hξ_pos.le hle]
  have hpy_eq : py = Real.sqrt (ρ ^ 2 - (px - η) ^ 2) - h := by
    have heq : py + h = Real.sqrt (ρ ^ 2 - (px - η) ^ 2) :=
      (sq_eq_sq₀ hph_pos.le (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by linarith [sq_nonneg (py + h)])]; linarith)
    linarith
  have hquad_le : (ξ ^ 2 + y_v ^ 2) * px * (px - ξ) ≤ 0 := by
    have hsq_le : (y_v * px + ξ * h) ^ 2 ≤ (ξ * (py + h)) ^ 2 :=
      (sq_le_sq₀ hrhs_pos.le hξ_ph_pos.le).mpr (by linarith)
    have hv_circ : ξ ^ 2 - 2 * η * ξ + y_v ^ 2 + 2 * h * y_v = 0 := by
      dsimp only [y_v]; linear_combination hQ_sq - hh_sq
    have hp_circ : (ξ * (py + h)) ^ 2 = ξ ^ 2 * (ρ ^ 2 - (px - η) ^ 2) := by
      linear_combination ξ ^ 2 * hpc_sq
    have hexp : (y_v * px + ξ * h) ^ 2 - ξ ^ 2 * (ρ ^ 2 - (px - η) ^ 2) =
        (ξ ^ 2 + y_v ^ 2) * px * (px - ξ) +
          px * ξ * (ξ ^ 2 - 2 * η * ξ + y_v ^ 2 + 2 * h * y_v) := by
      linear_combination ξ ^ 2 * hh_sq
    rw [hv_circ, mul_zero, add_zero] at hexp
    linarith
  have hprod_le : px * (px - ξ) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hc_pos : 0 < ξ ^ 2 + y_v ^ 2 := by positivity
    have := mul_pos hc_pos hgt
    linarith [show (ξ ^ 2 + y_v ^ 2) * (px * (px - ξ)) = (ξ ^ 2 + y_v ^ 2) * px * (px - ξ) by ring]
  refine ⟨⟨?_, ?_⟩, hpy_eq⟩
  · by_contra hlt; push Not at hlt
    linarith [mul_pos_of_neg_of_neg hlt (by linarith : px - ξ < 0)]
  · by_contra hgt; push Not at hgt
    linarith [mul_pos (by linarith : 0 < px) (by linarith : 0 < px - ξ)]

private theorem exists_bow_in_strip_rising_above_zero {ρ ξ ε₁ r : ℝ} (hρ : 1 ≤ ρ)
    (hξ_pos : 0 < ξ) (hξ_lt : ξ < 1) (hε₁ : 0 < ε₁) (hr : 0 < r) :
    ∃ v : Plane, ∃ l_v : Set Plane,
      v ∈ Metric.closedBall (pt ξ (Real.sqrt (ρ ^ 2 - ξ ^ 2) - ρ)) r ∧
      IsBow ρ v 0 l_v ∧
      (∀ p ∈ l_v, p 0 ∈ Set.Icc 0 ξ ∧
        Real.sqrt (ρ ^ 2 - p 0 ^ 2) - ρ ≤ p 1 ∧
        p 1 ≤ Real.sqrt (ρ ^ 2 - p 0 ^ 2) - ρ + ε₁) ∧
      ∃ p ∈ l_v, 0 < p 1 := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hρ_sq : 1 ≤ ρ ^ 2 := by have := mul_le_mul hρ hρ zero_le_one hρ_pos.le; linarith
  have hξ_sq : ξ ^ 2 < 1 := by have := mul_lt_mul'' hξ_lt hξ_lt hξ_pos.le hξ_pos.le; linarith
  have hξ_sq_pos : 0 < ξ ^ 2 := sq_pos_of_pos hξ_pos
  obtain ⟨R, hR_def⟩ : ∃ R, R = Real.sqrt (ρ ^ 2 - ξ ^ 2) := ⟨_, rfl⟩
  have hR_pos : 0 < R := hR_def ▸ Real.sqrt_pos.mpr (by linarith)
  have hR_sq : R ^ 2 = ρ ^ 2 - ξ ^ 2 := hR_def ▸ Real.sq_sqrt (by linarith)
  have hR_lt_ρ : R < ρ := (sq_lt_sq₀ hR_pos.le hρ_pos.le).mp (by linarith)
  obtain ⟨η, hη_def⟩ : ∃ η,
      η = min (min (ξ / 4) (ξ * R / (4 * ρ))) (min (r * R / (4 * ρ)) (ε₁ * R / (4 * ρ))) :=
    ⟨_, rfl⟩
  have hη_pos : 0 < η := hη_def ▸ lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  have hη_le_ξ : η ≤ ξ / 4 := hη_def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_ξR : η ≤ ξ * R / (4 * ρ) := hη_def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_r : η ≤ r * R / (4 * ρ) := hη_def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_ε : η ≤ ε₁ * R / (4 * ρ) := hη_def ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hη_sq_pos : 0 < η ^ 2 := sq_pos_of_pos hη_pos
  have hη_sq_lt_ξη : η ^ 2 < (ξ - η) ^ 2 := (sq_lt_sq₀ hη_pos.le (by linarith)).mpr (by linarith)
  have hξη_sq_lt : (ξ - η) ^ 2 < ξ ^ 2 := (sq_lt_sq₀ (by linarith) hξ_pos.le).mpr (by linarith)
  obtain ⟨h, hh_def⟩ : ∃ h, h = Real.sqrt (ρ ^ 2 - η ^ 2) := ⟨_, rfl⟩
  have hh_pos : 0 < h := hh_def ▸ Real.sqrt_pos.mpr (by linarith)
  have hh_sq : h ^ 2 = ρ ^ 2 - η ^ 2 := hh_def ▸ Real.sq_sqrt (by linarith)
  have hh_lt_ρ : h < ρ := (sq_lt_sq₀ hh_pos.le hρ_pos.le).mp (by linarith)
  obtain ⟨c, hc_def⟩ : ∃ c, c = pt η (-h) := ⟨_, rfl⟩
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = Real.sqrt (ρ ^ 2 - (ξ - η) ^ 2) := ⟨_, rfl⟩
  have hQ_pos : 0 < Q := hQ_def ▸ Real.sqrt_pos.mpr (by linarith)
  have hQ_sq : Q ^ 2 = ρ ^ 2 - (ξ - η) ^ 2 := hQ_def ▸ Real.sq_sqrt (by linarith)
  have hQ_gt_R : R < Q := (sq_lt_sq₀ hR_pos.le hQ_pos.le).mp (by linarith)
  have hQ_lt_h : Q < h := (sq_lt_sq₀ hQ_pos.le hh_pos.le).mp (by linarith)
  obtain ⟨y_v, hy_v_def⟩ : ∃ y_v, y_v = Q - h := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = pt ξ y_v := ⟨_, rfl⟩
  have h2ρη_r : 2 * ρ * η / R ≤ r / 2 := by
    rw [div_le_iff₀ hR_pos]
    have h1 := mul_le_mul_of_nonneg_left hη_le_r (by positivity : 0 ≤ 4 * ρ)
    rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
  have h2ρη_ε : 2 * ρ * η / R ≤ ε₁ / 2 := by
    rw [div_le_iff₀ hR_pos]
    have h1 := mul_le_mul_of_nonneg_left hη_le_ε (by positivity : 0 ≤ 4 * ρ)
    rw [mul_div_cancel₀ _ (by positivity)] at h1; linarith
  have hηρ_le : 4 * ρ * η ≤ ξ * R := by
    have := mul_le_mul_of_nonneg_left hη_le_ξR (by positivity : 0 ≤ 4 * ρ)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hv_cb : v ∈ Metric.closedBall (pt ξ (R - ρ)) r := by
    have hb := capHeight_shift_bound hρ hξ_pos hξ_lt hη_pos hη_le_ξ ⟨hξ_pos.le, le_rfl⟩
    rw [← hQ_def, ← hh_def, ← hR_def, ← hy_v_def] at hb
    rw [Metric.mem_closedBall, dist_eq_norm, hv_def]
    have hd : ‖pt ξ y_v - pt ξ (R - ρ)‖ = y_v - (R - ρ) :=
      (sq_eq_sq₀ (norm_nonneg _) (by linarith [hb.1])).mp
        (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp)
    rw [hd]; linarith [hb.2]
  have h0_dist : dist (0 : Plane) c = ρ := by
    rw [dist_zero_left]
    exact (sq_eq_sq₀ (norm_nonneg _) hρ_pos.le).mp
      (by rw [hc_def, norm_sq_pt]; linear_combination hh_sq)
  have hv_dist : dist v c = ρ := (sq_eq_sq₀ dist_nonneg hρ_pos.le).mp <| by
    rw [hv_def, hc_def, dist_sq_pt, hy_v_def, show Q - h - -h = Q by ring]
    linear_combination hQ_sq
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· 0) (hv_def.symm.trans h0); simp at h1; linarith
  obtain ⟨n_up, hn_up_def⟩ : ∃ n_up, n_up = pt (-y_v) ξ := ⟨_, rfl⟩
  have hn_up_ne : n_up ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· 1) (hn_up_def.symm.trans h0); simp at h1; linarith
  have h0v_n : ⟪(0 : Plane) - v, n_up⟫ = 0 := by
    rw [show (0 : Plane) - v = pt (-ξ) (-y_v) by ext i; fin_cases i <;> simp [hv_def],
      hn_up_def, inner_pt]; ring
  have hinner_eq : ∀ p : Plane, ⟪p - v, n_up⟫ = ξ * p 1 - y_v * p 0 := fun p ↦ by
    rw [show p - v = pt (p 0 - ξ) (p 1 - y_v) by ext i; fin_cases i <;> simp [hv_def],
      hn_up_def, inner_pt]; ring
  have hcm_neg : ⟪c - (2 : ℝ)⁻¹ • (v + 0), n_up⟫ ≤ 0 := by
    have hsub : c - (2 : ℝ)⁻¹ • (v + 0) = pt (η - ξ / 2) (-h - y_v / 2) := by
      ext i; fin_cases i <;> simp [hc_def, hv_def] <;> ring
    rw [hsub, hn_up_def, inner_pt,
      show (η - ξ / 2) * -y_v + (-h - y_v / 2) * ξ = -y_v * η - ξ * h by ring, hy_v_def]
    have h1 : (h - Q) * η ≤ h * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
    have h2 : h * η ≤ h * ξ := mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
    linarith
  let l_v : Set Plane := { p ∈ frontier (Metric.closedBall c ρ) | 0 ≤ ⟪p - v, n_up⟫ }
  have hbow : IsBow ρ v 0 l_v :=
    isBow_of_minor_arc hρ_pos hv_ne hv_dist h0_dist hn_up_ne h0v_n hcm_neg
  have hlv_graph : ∀ p ∈ l_v, p 0 ∈ Set.Icc 0 ξ ∧
      p 1 = Real.sqrt (ρ ^ 2 - (p 0 - η) ^ 2) - h := by
    rintro p ⟨hp_fr, hp_in⟩
    rw [frontier_closedBall_eq_sphere c hρ_pos, Metric.mem_sphere] at hp_fr
    rw [hinner_eq, hy_v_def] at hp_in
    have hpc_sq : (p 0 - η) ^ 2 + (p 1 + h) ^ 2 = ρ ^ 2 := by
      have h1 : dist p c ^ 2 = ρ ^ 2 := by rw [hp_fr]
      rw [← pt_eta p, hc_def, dist_sq_pt] at h1; linarith
    exact shifted_arc_graph_coords hρ hξ_pos hξ_lt hη_pos hη_le_ξ hR_pos hR_sq hR_lt_ρ
      hh_sq hh_lt_ρ hQ_sq hQ_gt_R hQ_lt_h hηρ_le hpc_sq hp_in
  refine ⟨v, l_v, hR_def ▸ hv_cb, hbow, fun p hp ↦ ?_, ?_⟩
  · rcases hlv_graph p hp with ⟨hp0, hp1⟩
    have hb := capHeight_shift_bound hρ hξ_pos hξ_lt hη_pos hη_le_ξ hp0
    rw [← hh_def, ← hR_def, ← hp1] at hb
    exact ⟨hp0, by linarith [hb.1], by linarith [hb.2]⟩
  · refine ⟨pt η (ρ - h), ⟨?_, ?_⟩, by simp; linarith⟩
    · rw [frontier_closedBall_eq_sphere c hρ_pos, Metric.mem_sphere]
      exact (sq_eq_sq₀ dist_nonneg hρ_pos.le).mp (by rw [hc_def, dist_sq_pt]; ring)
    · rw [hinner_eq, pt_zero, pt_one, hy_v_def]
      linarith [mul_nonneg hξ_pos.le (sub_nonneg.mpr hh_lt_ρ.le),
        mul_nonneg (sub_nonneg.mpr hQ_lt_h.le) hη_pos.le]

/-- For $t \in \mathcal{F}_\varrho$ ($\varrho \ge 1$) inside a compact convex body $T$ of diameter
at most $1$, and any $x \in T \setminus t$, the negative boundary $\partial^- E(t, x)$ is disjoint
from $\mathrm{int}(t)$. -/
theorem negFrontier_excisedComponent_disjoint_interior {T : Set Plane}
    (hT : T ∈ compactConvexBodies) (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T ρ) {x : Plane} (hx : x ∈ T \ t) :
    Disjoint (negFrontier (excisedComponent T ρ t x)) (interior t) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, _, _⟩
  have ht_ne := nonempty_of_mem_compactConvexBodies ht_body
  have ht_cl := isClosed_of_mem_compactConvexBodies ht_body
  have ht_cv := convex_of_mem_compactConvexBodies ht_body
  rw [Set.disjoint_left]; intro z hz_neg hz_int
  obtain ⟨y₀, hy₀_def⟩ : ∃ y₀, y₀ = minDistProj t x := ⟨_, rfl⟩
  have hxy_ne : y₀ ≠ x := hy₀_def ▸ minDistProj_ne_self_of_notMem ht_ne ht_cl ht_cv hx.2
  obtain ⟨χ, hχ_def⟩ : ∃ χ, χ = ‖x - y₀‖ := ⟨_, rfl⟩
  have hχ_pos : 0 < χ := hχ_def ▸ norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne.symm)
  obtain ⟨u₂, hu₂_def⟩ : ∃ u₂, u₂ = χ⁻¹ • (x - y₀) := ⟨_, rfl⟩
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [hu₂_def, norm_smul, Real.norm_of_nonneg (by positivity), ← hχ_def,
      inv_mul_cancel₀ hχ_pos.ne']
  have hu₂_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by
    have h1 : ‖u₂‖ ^ 2 = 1 := by rw [hu₂_norm, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
  obtain ⟨w, hw_def⟩ : ∃ w, w = pt (-u₂ 1) (u₂ 0) := ⟨_, rfl⟩
  have hw_norm : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [hw_def, norm_sq_pt]; linear_combination hu₂_sq)
  have hwu₂ : ⟪w, u₂⟫ = 0 := by rw [hw_def, PiLp.inner_apply, Fin.sum_univ_two]; simp; ring
  obtain ⟨u₁, hu₁_def⟩ : ∃ u₁, u₁ = if 0 ≤ ⟪z - y₀, w⟫ then w else -w := ⟨_, rfl⟩
  have hu₁_norm : ‖u₁‖ = 1 := by rw [hu₁_def]; split_ifs <;> simp [hw_norm]
  have hu₁₂ : ⟪u₁, u₂⟫ = 0 := by rw [hu₁_def]; split_ifs <;> simp [hwu₂]
  have hz_u₁_nn : 0 ≤ ⟪z - y₀, u₁⟫ := by
    rw [hu₁_def]; split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  let e : Plane ≃ₗᵢ[ℝ] Plane := orthoLIE u₁ u₂ hu₁_norm hu₂_norm hu₁₂
  let φ : Plane ≃ₜ Plane := affHomeo y₀ e
  obtain ⟨T', hT'_def⟩ : ∃ T', T' = φ ⁻¹' T := ⟨_, rfl⟩
  obtain ⟨t', ht'_def⟩ : ∃ t', t' = φ ⁻¹' t := ⟨_, rfl⟩
  have hφT : φ '' T' = T := hT'_def ▸ φ.image_preimage T
  have hφt : φ '' t' = t := ht'_def ▸ φ.image_preimage t
  have hT' : T' ∈ compactConvexBodies :=
    (affHomeo_mem_compactConvexBodies_iff y₀ e).mp (hφT.symm ▸ hT)
  have hdiam' : Metric.diam T' ≤ 1 := by
    have h := (isometry_affHomeo y₀ e).diam_image T'
    change Metric.diam (φ '' T') = Metric.diam T' at h; rw [hφT] at h; linarith
  have ht' : t' ∈ rhoConvexFamily T' ρ :=
    (affHomeo_mem_rhoConvexFamily_iff y₀ e).mp (hφt.symm ▸ hφT.symm ▸ ht)
  have hT'_cl := isClosed_of_mem_compactConvexBodies hT'
  have hT'_cv := convex_of_mem_compactConvexBodies hT'
  have hφx : φ (pt 0 χ) = x := by
    simp only [φ, affHomeo_apply, e, orthoLIE_apply, pt_zero, pt_one, zero_smul, zero_add,
      hu₂_def, smul_smul, mul_inv_cancel₀ hχ_pos.ne', one_smul]; abel
  have h0_t' : (0 : Plane) ∈ t' := by
    rw [ht'_def, Set.mem_preimage, show φ 0 = y₀ by simp [φ], hy₀_def]
    exact minDistProj_mem ht_ne ht_cl ht_cv x
  have hx'_T' : pt 0 χ ∈ T' := by rw [hT'_def, Set.mem_preimage, hφx]; exact hx.1
  have ht'_le_zero : ∀ p ∈ t', p 1 ≤ 0 := fun p hp ↦ by
    have hp_t : φ p ∈ t := by rw [ht'_def] at hp; exact hp
    have hin := inner_sub_minDistProj_le_zero ht_ne ht_cl ht_cv x hp_t
    rw [← hy₀_def, show φ p - y₀ = p 0 • u₁ + p 1 • u₂ by simp [φ, e],
      show x - y₀ = χ • u₂ by rw [hu₂_def, smul_smul, mul_inv_cancel₀ hχ_pos.ne', one_smul],
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm u₁ u₂, hu₁₂, real_inner_self_eq_norm_sq, hu₂_norm] at hin
    simp only [mul_zero, zero_add, one_pow, mul_one] at hin
    by_contra hgt; push Not at hgt; linarith [mul_pos hχ_pos hgt]
  have hB_img : φ '' Metric.closedBall (pt 0 (-ρ)) ρ = tangentDisc ρ t x := by
    rw [affHomeo_image_closedBall, tangentDisc_def, ← hy₀_def, ← hχ_def]; congr 1
    simp only [affHomeo_apply, e, orthoLIE_apply, pt_zero, pt_one, zero_smul, zero_add,
      hu₂_def, smul_smul, div_eq_mul_inv, neg_mul, neg_smul, sub_eq_add_neg]
  obtain ⟨B', hB'_def⟩ : ∃ B', B' = Metric.closedBall (pt 0 (-ρ)) ρ := ⟨_, rfl⟩
  have hx'_TB' : pt 0 χ ∈ T' \ B' := ⟨hx'_T', by
    rw [hB'_def, Metric.mem_closedBall, not_le]
    have hd : dist (pt 0 χ) (pt 0 (-ρ)) = χ + ρ :=
      (sq_eq_sq₀ dist_nonneg (by linarith)).mp (by rw [dist_sq_pt]; ring)
    rw [hd]; linarith⟩
  obtain ⟨E', hE'_def⟩ : ∃ E', E' = connectedComponentIn (T' \ B') (pt 0 χ) := ⟨_, rfl⟩
  have hφE' : φ '' E' = excisedComponent T ρ t x := by
    rw [hE'_def, φ.image_connectedComponentIn hx'_TB', Set.image_sdiff φ.injective,
      hφT, hB'_def, hB_img, hφx, ← excisedComponent_def]
  obtain ⟨z', hz'_def⟩ : ∃ z', z' = φ.symm z := ⟨_, rfl⟩
  have hφz' : φ z' = z := hz'_def ▸ φ.apply_symm_apply z
  have hz'_neg : z' ∈ negFrontier E' := by
    rw [negFrontier_eq_closure_sdiff] at hz_neg ⊢
    rw [← hφE', ← φ.image_closure, ← Set.image_sdiff φ.injective] at hz_neg
    rcases hz_neg with ⟨w', hw', hwe⟩; exact φ.injective (hwe.trans hφz'.symm) ▸ hw'
  have hz'_int_t' : z' ∈ interior t' := by
    rcases (show z ∈ φ '' interior t' by rw [φ.image_interior, hφt]; exact hz_int) with
      ⟨w', hw', hwe⟩
    exact φ.injective (hwe.trans hφz'.symm) ▸ hw'
  have hz'_frB' : z' ∈ T' ∩ frontier B' :=
    negFrontier_connectedComponentIn_subset_sdiff hT'_cl hT'_cv
      (hB'_def ▸ Metric.isClosed_closedBall) (hE'_def ▸ hz'_neg)
  have hz'_1_neg : z' 1 < 0 := by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz'_int_t')
    have hmem : z' + pt 0 (r₀ / 2) ∈ t' := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hd : ‖pt 0 (r₀ / 2)‖ = r₀ / 2 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
        (by rw [norm_sq_pt]; ring)
      rw [hd]; linarith
    have hle := ht'_le_zero _ hmem; simp only [PiLp.add_apply, pt_one] at hle; linarith
  have hz'_0_nn : 0 ≤ z' 0 := by rw [hz'_def]; simpa [φ, e] using hz_u₁_nn
  have hz'_norm : ‖z'‖ ≤ 1 := by
    rw [← dist_zero_right]
    exact (Metric.dist_le_diam_of_mem (isBounded_of_mem_compactConvexBodies hT')
      hz'_frB'.1 ((mem_rhoConvexFamily_iff.mp ht').2.1 h0_t')).trans hdiam'
  have hz'_coord_sq : z' 0 ^ 2 + z' 1 ^ 2 ≤ 1 := by
    have h1 : ‖z'‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg z') zero_le_one).mpr hz'_norm
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h1
  have hz1_ge : -1 ≤ z' 1 := (abs_le.mp ((abs_coord_one_le_norm z').trans hz'_norm)).1
  have hz'_sq : z' 0 ^ 2 + (z' 1 + ρ) ^ 2 = ρ ^ 2 := by
    have hfr := hz'_frB'.2
    rw [hB'_def, frontier_closedBall_eq_sphere _ hρ_pos, Metric.mem_sphere] at hfr
    have h1 : dist z' (pt 0 (-ρ)) ^ 2 = ρ ^ 2 := by rw [hfr]
    rw [← pt_eta z', dist_sq_pt] at h1; linarith
  have hρ_sq : 1 ≤ ρ ^ 2 := by have := mul_le_mul hρ hρ zero_le_one hρ_pos.le; linarith
  have hz'_0_pos : 0 < z' 0 := lt_of_le_of_ne hz'_0_nn fun h0 ↦ by
    have hsq : (z' 1 + ρ) ^ 2 = ρ ^ 2 := by rw [← h0] at hz'_sq; linarith
    have hpos : 0 < z' 1 + ρ := by
      by_contra hle; push Not at hle
      have heq0 : z' 1 + ρ = 0 := by linarith
      rw [heq0] at hsq; linarith
    linarith [(sq_eq_sq₀ hpos.le hρ_pos.le).mp hsq]
  have hz'_0_lt : z' 0 < 1 :=
    (sq_lt_sq₀ hz'_0_pos.le zero_le_one).mp (by linarith [sq_pos_of_neg hz'_1_neg])
  have hz'_1_eq : z' 1 = Real.sqrt (ρ ^ 2 - z' 0 ^ 2) - ρ := by
    have h1 : ρ ^ 2 - z' 0 ^ 2 = (z' 1 + ρ) ^ 2 := by linarith
    rw [h1, Real.sqrt_sq (by linarith)]; ring
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ, ξ = z' 0 := ⟨_, rfl⟩
  have hξ_pos : 0 < ξ := hξ_def ▸ hz'_0_pos
  have hξ_lt : ξ < 1 := hξ_def ▸ hz'_0_lt
  have hξ_sq : ξ ^ 2 < 1 := by have := mul_lt_mul'' hξ_lt hξ_lt hξ_pos.le hξ_pos.le; linarith
  obtain ⟨r₀, hr₀_pos, hball_t'⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz'_int_t')
  obtain ⟨r, hr_def⟩ : ∃ r, r = min (r₀ / 2) (ξ / 2) := ⟨_, rfl⟩
  have hr_pos : 0 < r := hr_def ▸ lt_min (by positivity) (by positivity)
  have hcb_t' : Metric.closedBall z' r ⊆ interior t' :=
    (Metric.closedBall_subset_ball (by linarith : r < 2 * r)).trans <|
      interior_maximal (fun p hp ↦ hball_t' <| Metric.ball_subset_ball
        (by linarith [hr_def ▸ min_le_left (r₀ / 2) (ξ / 2)]) hp) Metric.isOpen_ball
  have hcb_T' : Metric.closedBall z' r ⊆ T' :=
    hcb_t'.trans (interior_subset.trans (mem_rhoConvexFamily_iff.mp ht').2.1)
  have hz'_eq_pt : z' = pt ξ (Real.sqrt (ρ ^ 2 - ξ ^ 2) - ρ) := by
    ext i; fin_cases i <;> simp [hξ_def, hz'_1_eq]
  have hE_proj : ∀ s ∈ Set.Icc 0 ξ, ∃ y_s, Real.sqrt (ρ ^ 2 - s ^ 2) - ρ < y_s ∧ pt s y_s ∈ T' := by
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (ρ ^ 2 - s ^ 2) - ρ
    have hg_cont : Continuous g :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).sub continuous_const
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := ξ))
      (r / 4) (by positivity)
    obtain ⟨δ_g, hδ_g_def⟩ : ∃ δ_g, δ_g = min δ₀ (r / 4) := ⟨_, rfl⟩
    have hδ_g_pos : 0 < δ_g := hδ_g_def ▸ lt_min hδ₀_pos (by positivity)
    have hE_conn : IsPreconnected E' := hE'_def ▸ isPreconnected_connectedComponentIn
    have hx'_E' : pt 0 χ ∈ E' := hE'_def ▸ mem_connectedComponentIn hx'_TB'
    obtain ⟨w_e, hw_e_E', hw_e_ball⟩ :=
      Metric.mem_closure_iff.mp (negFrontier_eq_closure_sdiff E' ▸ hz'_neg).1 δ_g hδ_g_pos
    have hw_0_gt : ξ - δ_g < w_e 0 := by
      have h1 : |w_e 0 - z' 0| < δ_g := by
        simpa [PiLp.sub_apply] using (abs_coord_zero_le_norm (w_e - z')).trans_lt
          (by rwa [← dist_eq_norm, dist_comm])
      linarith [(abs_lt.mp h1).1, hξ_def]
    intro s hs
    rcases le_or_gt s (w_e 0) with hs_le | hs_gt
    · have him :=
        (hE_conn.image (fun p : Plane ↦ p 0) continuous_coord_zero.continuousOn).Icc_subset
          ⟨pt 0 χ, hx'_E', pt_zero 0 χ⟩ ⟨w_e, hw_e_E', rfl⟩ ⟨hs.1, hs_le⟩
      obtain ⟨p, hpE, hp0⟩ := him
      have hp0' : p 0 = s := hp0
      have hp_sdiff : p ∈ T' \ B' := connectedComponentIn_subset (T' \ B') (pt 0 χ) (hE'_def ▸ hpE)
      have hp_norm : ‖p‖ ≤ 1 := by
        rw [← dist_zero_right]
        exact (Metric.dist_le_diam_of_mem (isBounded_of_mem_compactConvexBodies hT')
          hp_sdiff.1 ((mem_rhoConvexFamily_iff.mp ht').2.1 h0_t')).trans hdiam'
      have hp1_ge : -1 ≤ p 1 := (abs_le.mp ((abs_coord_one_le_norm p).trans hp_norm)).1
      have hp_notB : ρ < dist p (pt 0 (-ρ)) :=
        not_le.mp (Metric.mem_closedBall.not.mp (hB'_def ▸ hp_sdiff.2))
      have hp_sq : ρ ^ 2 < s ^ 2 + (p 1 + ρ) ^ 2 := by
        have h1 := (sq_lt_sq₀ hρ_pos.le dist_nonneg).mpr hp_notB
        rw [← pt_eta p, dist_sq_pt, hp0'] at h1; linarith
      have hs_sq_le : s ^ 2 ≤ ξ ^ 2 := (sq_le_sq₀ hs.1 hξ_pos.le).mpr hs.2
      have hgt : Real.sqrt (ρ ^ 2 - s ^ 2) < p 1 + ρ :=
        (sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
          (by rw [Real.sq_sqrt (by linarith)]; linarith)
      exact ⟨p 1, by linarith, by rw [← hp0', pt_eta]; exact hp_sdiff.1⟩
    · refine ⟨g s + r / 4, by dsimp only [g]; linarith, hcb_T' ?_⟩
      have hs_dist : dist s ξ < δ₀ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hδ_g_def ▸ min_le_left δ₀ (r / 4)]
      have hg_close : |g s - z' 1| < r / 4 := by
        have h1 := hδ₀ hs_dist; rw [Real.dist_eq] at h1
        simpa [g, hξ_def, hz'_1_eq] using h1
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hd : ‖pt s (g s + r / 4) - z'‖ ≤ |s - ξ| + |g s + r / 4 - z' 1| := by
        simpa [PiLp.sub_apply, pt_zero, pt_one, hξ_def] using
          norm_le_abs_coord_add (pt s (g s + r / 4) - z')
      have habs1 : |s - ξ| < r / 4 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
        linarith [hδ_g_def ▸ min_le_right δ₀ (r / 4)]
      have habs2 : |g s + r / 4 - z' 1| ≤ |g s - z' 1| + r / 4 := by
        calc |g s + r / 4 - z' 1| = |(g s - z' 1) + r / 4| := by ring_nf
          _ ≤ |g s - z' 1| + |r / 4| := abs_add_le _ _
          _ = |g s - z' 1| + r / 4 := by rw [abs_of_pos (by positivity : 0 < r / 4)]
      linarith
  obtain ⟨ε₁, hε₁_pos, hstrip⟩ := exists_strip_above_arc_subset hT'_cv hρ hχ_pos hξ_pos hξ_lt hr_pos
    ((mem_rhoConvexFamily_iff.mp ht').2.1 h0_t') hx'_T' (hz'_eq_pt ▸ hcb_T') hE_proj
  obtain ⟨v, l_v, hv_cb, hbow, hlv_strip, ⟨p_pos, hp_pos_lv, hp_pos_gt⟩⟩ :=
    exists_bow_in_strip_rising_above_zero hρ hξ_pos hξ_lt hε₁_pos hr_pos
  have hv_int_t' : v ∈ interior t' := hcb_t' (hz'_eq_pt.symm ▸ hv_cb)
  have hv_int_T' : v ∈ interior T' := interior_mono (mem_rhoConvexFamily_iff.mp ht').2.1 hv_int_t'
  have hlv_T' : l_v ⊆ T' := fun p hp ↦ by
    rcases hlv_strip p hp with ⟨hp0, hlo, hhi⟩
    rw [← pt_eta p]; exact hstrip (p 0) hp0 (p 1) hlo hhi
  have hlv_t' : l_v ⊆ t' := bow_subset_of_mem_rhoConvexFamily hT' hdiam' hρ ht' hbow
    (interior_subset hv_int_t') h0_t' hv_int_T' hlv_T'
  linarith [ht'_le_zero p_pos (hlv_t' hp_pos_lv)]

/-- Set-equality form of disjointness $\partial^- E(t, x) \cap \mathrm{int}(t) = \emptyset$. -/
theorem negFrontier_excisedComponent_inter_interior_eq_empty {T : Set Plane}
    (hT : T ∈ compactConvexBodies) (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T ρ) {x : Plane} (hx : x ∈ T \ t) :
    negFrontier (excisedComponent T ρ t x) ∩ interior t = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp
    (negFrontier_excisedComponent_disjoint_interior hT hdiam hρ ht hx)

/-! ### 2. Global cut characterization of $\mathcal{F}_\varrho$ -/

/-- Condition $(\alpha)$ implies $(\gamma)$: for $T \in \mathcal{T}$ with $d(T) \le 1$,
$\varrho \ge 1$, $t \in \mathcal{F}_\varrho$, and $x \in T \setminus t$, we have
$t \subseteq C(t, x)$. -/
theorem subset_rhoCut_of_mem_rhoConvexFamily {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {t : Set Plane}
    (ht : t ∈ rhoConvexFamily T ρ) {x : Plane} (hx : x ∈ T \ t) :
    t ⊆ rhoCut T ρ t x := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, ht_sub, _⟩
  have ht_ne := nonempty_of_mem_compactConvexBodies ht_body
  have ht_cl := isClosed_of_mem_compactConvexBodies ht_body
  have ht_cv := convex_of_mem_compactConvexBodies ht_body
  intro z hzt
  refine mem_rhoCut_iff.mpr ⟨ht_sub hzt, fun hzE ↦ ?_⟩
  have hz_notB : z ∉ tangentDisc ρ t x := (excisedComponent_subset_sdiff T ρ t x hzE).2
  have hB_cl : IsClosed (tangentDisc ρ t x) := by
    rw [tangentDisc_def]; exact Metric.isClosed_closedBall
  obtain ⟨ε, hε_pos, hball_disj⟩ := Metric.isOpen_iff.mp hB_cl.isOpen_compl z hz_notB
  obtain ⟨z₁, hz₁_int, hz₁_ball⟩ := interior_inter_open_nonempty ht_body Metric.isOpen_ball
    ⟨z, hzt, Metric.mem_ball_self hε_pos⟩
  have hz₁_t : z₁ ∈ t := interior_subset hz₁_int
  have hseg_sub : segment ℝ z z₁ ⊆ T \ tangentDisc ρ t x := fun p hp ↦
    ⟨ht_sub (ht_cv.segment_subset hzt hz₁_t hp),
      hball_disj <| (convex_ball z ε).segment_subset (Metric.mem_ball_self hε_pos) hz₁_ball hp⟩
  have hz₁_E : z₁ ∈ excisedComponent T ρ t x := by
    rw [excisedComponent_def] at hzE ⊢; rw [connectedComponentIn_eq hzE]
    exact (convex_segment z z₁).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ z z₁) hseg_sub (right_mem_segment ℝ z z₁)
  obtain ⟨y₀, hy₀_def⟩ : ∃ y₀, y₀ = minDistProj t x := ⟨_, rfl⟩
  have hy₀_t : y₀ ∈ t := hy₀_def ▸ minDistProj_mem ht_ne ht_cl ht_cv x
  have hxy_pos : 0 < ‖x - y₀‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (hy₀_def ▸ minDistProj_ne_self_of_notMem ht_ne ht_cl ht_cv hx.2).symm)
  obtain ⟨c, hc_def⟩ : ∃ c, c = y₀ - (ρ / ‖x - y₀‖) • (x - y₀) := ⟨_, rfl⟩
  have hB_eq : tangentDisc ρ t x = Metric.closedBall c ρ := by
    rw [tangentDisc_def, ← hy₀_def, hc_def]
  have hinner_neg : ⟪x - y₀, z₁ - y₀⟫ < 0 := by
    obtain ⟨δ, hδ_pos, hball_z₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₁_int)
    have hmem : z₁ + (δ / (2 * ‖x - y₀‖)) • (x - y₀) ∈ t := hball_z₁ <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity),
        show δ / (2 * ‖x - y₀‖) * ‖x - y₀‖ = δ / 2 by field_simp]
      linarith
    have hin := inner_sub_minDistProj_le_zero ht_ne ht_cl ht_cv x hmem
    rw [← hy₀_def, show z₁ + (δ / (2 * ‖x - y₀‖)) • (x - y₀) - y₀ =
        (z₁ - y₀) + (δ / (2 * ‖x - y₀‖)) • (x - y₀) by abel,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hin
    linarith [show 0 < δ / (2 * ‖x - y₀‖) * ‖x - y₀‖ ^ 2 by positivity]
  let γ : ℝ → Plane := fun τ ↦ (1 - τ) • y₀ + τ • z₁
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hf_sq : ∀ τ : ℝ, ‖γ τ - c‖ ^ 2 =
      ρ ^ 2 + τ * (2 * (ρ / ‖x - y₀‖) * ⟪x - y₀, z₁ - y₀⟫ + τ * ‖z₁ - y₀‖ ^ 2) := fun τ ↦ by
    have hdiff : γ τ - c = (ρ / ‖x - y₀‖) • (x - y₀) + τ • (z₁ - y₀) := by
      dsimp only [γ]; rw [hc_def]; module
    rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, div_mul_cancel₀ _ hxy_pos.ne', real_inner_smul_left,
      real_inner_smul_right, mul_pow, sq_abs]; ring
  obtain ⟨τ₁, hτ₁, hγτ₁_lt⟩ : ∃ τ₁ ∈ Set.Ioo (0 : ℝ) 1, dist (γ τ₁) c < ρ := by
    let num := -(ρ / ‖x - y₀‖) * ⟪x - y₀, z₁ - y₀⟫
    have hnum_pos : 0 < num := by
      dsimp only [num]; rw [neg_mul, neg_pos]
      exact mul_neg_of_pos_of_neg (div_pos hρ_pos hxy_pos) hinner_neg
    let τ₁ := min (1 / 2) (num / (‖z₁ - y₀‖ ^ 2 + 1))
    have hτ₁_pos : 0 < τ₁ := lt_min (by norm_num) (div_pos hnum_pos (by positivity))
    refine ⟨τ₁, ⟨hτ₁_pos, (min_le_left _ _).trans_lt (by norm_num)⟩,
      (sq_lt_sq₀ dist_nonneg hρ_pos.le).mp ?_⟩
    rw [dist_eq_norm, hf_sq]
    have hle : τ₁ * (‖z₁ - y₀‖ ^ 2 + 1) ≤ num := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (num / (‖z₁ - y₀‖ ^ 2 + 1)))
        (by positivity : 0 ≤ ‖z₁ - y₀‖ ^ 2 + 1)
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    have hneg : 2 * (ρ / ‖x - y₀‖) * ⟪x - y₀, z₁ - y₀⟫ + τ₁ * ‖z₁ - y₀‖ ^ 2 < 0 := by
      dsimp only [num] at hle; linarith
    linarith [mul_neg_of_pos_of_neg hτ₁_pos hneg]
  let S_B : Set ℝ := { τ ∈ Set.Icc (0 : ℝ) 1 | dist (γ τ) c ≤ ρ }
  have hS_B_cp : IsCompact S_B := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (isClosed_le (hγ_cont.dist continuous_const) continuous_const))
    fun _ h ↦ h.1
  have hτ₁_S : τ₁ ∈ S_B := ⟨⟨hτ₁.1.le, hτ₁.2.le⟩, hγτ₁_lt.le⟩
  obtain ⟨τ₀, hτ₀_S, hτ₀_max⟩ := hS_B_cp.exists_isMaxOn ⟨τ₁, hτ₁_S⟩ continuous_id.continuousOn
  have hτ₀_pos : 0 < τ₀ := hτ₁.1.trans_le (show τ₁ ≤ τ₀ from hτ₀_max hτ₁_S)
  have hτ₀_lt : τ₀ < 1 := lt_of_le_of_ne hτ₀_S.1.2 fun h1 ↦ by
    have hnot : z₁ ∉ Metric.closedBall c ρ :=
      hB_eq ▸ (excisedComponent_subset_sdiff T ρ t x hz₁_E).2
    have hle : dist (γ 1) c ≤ ρ := h1 ▸ hτ₀_S.2
    simp only [γ, sub_self, zero_smul, one_smul, zero_add] at hle
    exact hnot (Metric.mem_closedBall.mpr hle)
  have hγτ₀_notE : γ τ₀ ∉ excisedComponent T ρ t x := fun hE ↦
    (excisedComponent_subset_sdiff T ρ t x hE).2 (hB_eq.symm ▸ Metric.mem_closedBall.mpr hτ₀_S.2)
  have hIoc_E : ∀ τ ∈ Set.Ioc τ₀ 1, γ τ ∈ excisedComponent T ρ t x := fun τ hτ ↦ by
    have hz₁_cc : z₁ ∈ connectedComponentIn (T \ tangentDisc ρ t x) x :=
      excisedComponent_def T ρ t x ▸ hz₁_E
    rw [excisedComponent_def, connectedComponentIn_eq hz₁_cc]
    refine (isPreconnected_Ioc.image γ hγ_cont.continuousOn).subset_connectedComponentIn
      ⟨1, ⟨hτ₀_lt, le_rfl⟩, by simp [γ]⟩ ?_ ⟨τ, hτ, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨ht_sub (ht_cv hy₀_t hz₁_t (sub_nonneg.mpr hs.2) (by linarith [hs.1])
      (sub_add_cancel 1 s)), fun hB ↦ ?_⟩
    have : s ≤ τ₀ := hτ₀_max ⟨⟨by linarith [hs.1], hs.2⟩, Metric.mem_closedBall.mp (hB_eq ▸ hB)⟩
    linarith [hs.1]
  have hγτ₀_cl : γ τ₀ ∈ closure (excisedComponent T ρ t x) :=
    Metric.mem_closure_iff.mpr fun δ hδ ↦ by
      obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt δ hδ
      let τ' := min 1 (τ₀ + η / 2)
      have hτ'_Ioc : τ' ∈ Set.Ioc τ₀ 1 := ⟨lt_min hτ₀_lt (by linarith), min_le_left _ _⟩
      refine ⟨γ τ', hIoc_E τ' hτ'_Ioc, ?_⟩
      rw [dist_comm]
      exact hη (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ'_Ioc.1)]
        linarith [min_le_right 1 (τ₀ + η / 2)])
  exact Set.disjoint_left.mp
    (negFrontier_excisedComponent_disjoint_interior hT hdiam hρ ht hx)
    ((negFrontier_eq_closure_sdiff _).symm ▸ ⟨hγτ₀_cl, hγτ₀_notE⟩)
    (combo_mem_interior ht_cv hy₀_t hz₁_int hτ₀_pos hτ₀_lt.le)

/-- Global equivalence of $\varrho$-convexity, cut-family intersection representation, and the
excised-cut containment property for $t \in \mathcal{F}$ inside a compact convex body $T$ with
$d(T) \le 1$ and $\varrho \ge 1$. -/
theorem rhoConvexFamily_tfae {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {t : Set Plane} (ht : t ∈ subBodies T) :
    List.TFAE [
      t ∈ rhoConvexFamily T ρ,
      ∃ D ⊆ rhoCutFamily T ρ, t = ⋂ C ∈ D ∪ {T}, C,
      ∀ x ∈ T \ t, t ⊆ rhoCut T ρ t x
    ] := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  tfae_have 1 → 3 := fun h1 x hx ↦ subset_rhoCut_of_mem_rhoConvexFamily hT hdiam hρ h1 hx
  tfae_have 3 → 2 := exists_biInter_rhoCutFamily_of_forall_subset_rhoCut hρ_pos ht
  tfae_have 2 → 1 := mem_rhoConvexFamily_of_biInter_rhoCutFamily hρ_pos ht
  tfae_finish

/-- Pairwise equivalence $t \in \mathcal{F}_\varrho \iff \exists \mathcal{D} \subseteq
\mathcal{C}_\varrho,\; t = \bigcap_{C \in \mathcal{D} \cup \{T\}} C$ for $t \in \mathcal{F}$. -/
theorem mem_rhoConvexFamily_iff_exists_biInter_rhoCutFamily {T : Set Plane}
    (hT : T ∈ compactConvexBodies) (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {t : Set Plane} (ht : t ∈ subBodies T) :
    t ∈ rhoConvexFamily T ρ ↔ ∃ D ⊆ rhoCutFamily T ρ, t = ⋂ C ∈ D ∪ {T}, C :=
  (rhoConvexFamily_tfae hT hdiam hρ ht).out 1 2

/-- Pairwise equivalence $t \in \mathcal{F}_\varrho \iff \forall x \in T \setminus t,\;
t \subseteq C(t, x)$ for $t \in \mathcal{F}$. -/
theorem mem_rhoConvexFamily_iff_forall_subset_rhoCut {T : Set Plane}
    (hT : T ∈ compactConvexBodies) (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {t : Set Plane} (ht : t ∈ subBodies T) :
    t ∈ rhoConvexFamily T ρ ↔ ∀ x ∈ T \ t, t ⊆ rhoCut T ρ t x :=
  (rhoConvexFamily_tfae hT hdiam hρ ht).out 1 3

end Papers.arxiv_2407_03016
