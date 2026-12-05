module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. J. van Wijk, Samuel Coogan, Tamas
   G. Molnar, Manoranjan Majji, Kerianne L. Hobbs, "Disturbance-Robust Backup Control Barrier
   Functions: Safety Under Uncertain Dynamics", arXiv:2409.07700 (v1),
   https://arxiv.org/abs/2409.07700v1, DOI: https://doi.org/10.1109/LCSYS.2024.3514998. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07700.Defs
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.NagumoViability
public import PaperLib.Analysis.ODE.PiecewiseSmooth

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Control Barrier Functions, Pointwise CBF-QP, and Backup Invariant Sets

Formalization of Section III (`sections/03_Preliminaries.tex`) of `arXiv:2409.07700v1`:
CBF invariance, pointwise `(CBF-QP)` feasibility and minimizer uniqueness, and backup invariant
sets, sensitivity ODEs, and discretized backup
barrier safety.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_07700

/-! ## 1. Control Barrier Function Forward Invariance -/

section CBFInvariance

private lemma lipschitzWith_smul_of_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C₂ : Set E} {v : E → E} {L L_χ : ℝ≥0} {M₀ : ℝ} (hM₀_nn : 0 ≤ M₀)
    (hv_lip : LipschitzWith L v) (hM₀_bd : ∀ x ∈ C₂, ‖v x‖ ≤ M₀) {χ : E → ℝ}
    (hχ_lip : LipschitzWith L_χ χ) (hχ_bounds : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ_supp : ∀ x ∉ C₂, χ x = 0) :
    LipschitzWith (L + L_χ * M₀.toNNReal) (fun x ↦ χ x • v x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal M₀ hM₀_nn]
  have hpoint : ∀ a ∈ C₂, ∀ b : E,
      ‖χ a • v a - χ b • v b‖ ≤ ((L : ℝ) + (L_χ : ℝ) * M₀) * dist a b := fun a ha b ↦ by
    have heq : χ a • v a - χ b • v b = χ b • (v a - v b) + (χ a - χ b) • v a := by
      rw [smul_sub, sub_smul]; abel
    have h1 : ‖χ b • (v a - v b)‖ ≤ (L : ℝ) * dist a b := by
      rw [norm_smul, Real.norm_of_nonneg (hχ_bounds b).1]
      exact (mul_le_mul_of_nonneg_right (hχ_bounds b).2 (norm_nonneg _)).trans
        (by simpa only [one_mul, dist_eq_norm] using hv_lip.dist_le_mul a b)
    have h2 : ‖(χ a - χ b) • v a‖ ≤ ((L_χ : ℝ) * M₀) * dist a b := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (by simpa only [Real.dist_eq] using hχ_lip.dist_le_mul a b)
        (hM₀_bd a ha) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (heq ▸ norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  by_cases hx : x ∈ C₂
  · exact hpoint x hx y
  · by_cases hy : y ∈ C₂
    · rw [norm_sub_rev, dist_comm]; exact hpoint y hy x
    · simp only [hχ_supp x hx, hχ_supp y hy, zero_smul, sub_self, norm_zero]; positivity

private lemma lipschitzWith_cutoff_infDist {E : Type*} [NormedAddCommGroup E]
    (C₁ : Set E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (2 / r).toNNReal (fun x ↦ max 0 (1 - (2 / r) * Metric.infDist x C₁)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hinf : |Metric.infDist x C₁ - Metric.infDist y C₁| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (Metric.lipschitz_infDist_pt C₁).dist_le_mul x y
  have hsub : |(1 - (2 / r) * Metric.infDist x C₁) - (1 - (2 / r) * Metric.infDist y C₁)| =
      (2 / r) * |Metric.infDist x C₁ - Metric.infDist y C₁| := by
    rw [show (1 - (2 / r) * Metric.infDist x C₁) - (1 - (2 / r) * Metric.infDist y C₁) =
      (2 / r) * (Metric.infDist y C₁ - Metric.infDist x C₁) by ring, abs_mul,
      abs_of_pos (by positivity), abs_sub_comm]
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rw [abs_le]; constructor <;>
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;>
      linarith [neg_abs_le (a - b), le_abs_self (a - b)]
  exact (hmax _ _).trans (hsub.le.trans (mul_le_mul_of_nonneg_left hinf (by positivity)))

private lemma exists_cutoff_of_sets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C₁ C₂ : Set E} (hC₁_ne : C₁.Nonempty) (hC₂_comp : IsCompact C₂) {r : ℝ} (hr : 0 < r)
    (hthick_C₂ : Metric.thickening (r / 2) C₁ ⊆ C₂) (v : E → E) {L : ℝ≥0}
    (hv_lip : LipschitzWith L v) :
    ∃ (χ : E → ℝ) (L_cut : ℝ≥0), (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ C₁, χ x = 1) ∧
      (∀ x ∉ Metric.thickening (r / 2) C₁, χ x = 0) ∧
      LipschitzWith L_cut (fun x ↦ χ x • v x) := by
  have hχ_bounds : ∀ x, 0 ≤ max 0 (1 - (2 / r) * Metric.infDist x C₁) ∧
      max 0 (1 - (2 / r) * Metric.infDist x C₁) ≤ 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one
      (sub_le_self 1 (mul_nonneg (by positivity) Metric.infDist_nonneg))⟩
  have hχ_zero : ∀ x ∉ Metric.thickening (r / 2) C₁,
      max 0 (1 - (2 / r) * Metric.infDist x C₁) = 0 := fun x hx ↦ by
    have hge : r / 2 ≤ Metric.infDist x C₁ := by
      by_contra hlt; push Not at hlt
      exact hx (Metric.mem_thickening_iff.mpr ((Metric.infDist_lt_iff hC₁_ne).mp hlt))
    exact max_eq_left (sub_nonpos.mpr
      ((by field_simp : (2 / r) * (r / 2) = 1) ▸ mul_le_mul_of_nonneg_left hge (by positivity)))
  obtain ⟨M, hM⟩ := hC₂_comp.exists_bound_of_continuousOn hv_lip.continuous.norm.continuousOn
  have hM₀_bd : ∀ x ∈ C₂, ‖v x‖ ≤ max M 0 := fun x hx ↦ by
    have h1 := hM x hx; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)
  exact ⟨fun x ↦ max 0 (1 - (2 / r) * Metric.infDist x C₁),
    L + (2 / r).toNNReal * (max M 0).toNNReal, hχ_bounds,
    fun x hx ↦ by simp [Metric.infDist_zero_of_mem hx], hχ_zero,
    lipschitzWith_smul_of_support (le_max_right M 0) hv_lip hM₀_bd
      (lipschitzWith_cutoff_infDist C₁ hr) hχ_bounds
      (fun x hx ↦ hχ_zero x fun hmem ↦ hx (hthick_C₂ hmem))⟩

private lemma exists_cutoff_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {K₀ X : Set E} (hK₀_ne : K₀.Nonempty) (hK₀_comp : IsCompact K₀)
    (hX : IsOpen X) (hK₀_sub : K₀ ⊆ X) (v : E → E) {L : ℝ≥0} (hv_lip : LipschitzWith L v) :
    ∃ (C₁ C₂ : Set E) (r : ℝ) (χ : E → ℝ) (L_cut : ℝ≥0), 0 < r ∧ C₂ ⊆ X ∧ IsClosed C₂ ∧
      K₀ ⊆ C₁ ∧ Metric.thickening (r / 2) C₁ ⊆ C₂ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ C₁, χ x = 1) ∧ (∀ x ∉ Metric.thickening (r / 2) C₁, χ x = 0) ∧
      LipschitzWith L_cut (fun x ↦ χ x • v x) := by
  obtain ⟨δ, hδ, hδ_sub⟩ := hK₀_comp.exists_thickening_subset_open hX hK₀_sub
  rcases hK₀_ne with ⟨x₀, hx₀⟩
  obtain ⟨R, hR⟩ := hK₀_comp.isBounded.subset_closedBall x₀
  have hcthick : Metric.cthickening (δ / 2) K₀ ⊆ Metric.thickening δ K₀ := by
    simpa [Real.coe_toNNReal _ (by positivity), max_eq_left (by positivity : 0 ≤ δ / 2)] using
      Metric.cthickening_subset_thickening (δ₁ := (δ / 2).toNNReal)
        (by rw [Real.coe_toNNReal _ (by positivity)]; exact half_lt_self hδ) K₀
  have hC₂_comp : IsCompact (Metric.cthickening (δ / 2) K₀) :=
    (isCompact_closedBall x₀ (R + δ)).of_isClosed_subset Metric.isClosed_cthickening fun x hx ↦ by
      obtain ⟨y, hyK₀, hxy⟩ := Metric.mem_thickening_iff.mp (hcthick hx)
      have hyR : dist y x₀ ≤ R := Metric.mem_closedBall.mp (hR hyK₀)
      exact Metric.mem_closedBall.mpr ((dist_triangle x y x₀).trans (by linarith only [hxy, hyR]))
  have hthick_C₂ := Metric.thickening_subset_cthickening (δ / 2) K₀
  obtain ⟨χ, L_cut, hχ_bounds, hχ_one, hχ_zero, hv_cut_lip⟩ :=
    exists_cutoff_of_sets ⟨x₀, hx₀⟩ hC₂_comp hδ hthick_C₂ v hv_lip
  exact ⟨K₀, Metric.cthickening (δ / 2) K₀, δ, χ, L_cut, hδ, fun _ hx ↦ hδ_sub (hcthick hx),
    Metric.isClosed_cthickening, Subset.rfl, hthick_C₂, hχ_bounds, hχ_one, hχ_zero, hv_cut_lip⟩

private lemma mem_tangentConeAt_localized_cbf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X C₁ C₂ : Set E} {r : ℝ} (hC₂_sub : C₂ ⊆ X) (hthick_C₂ : Metric.thickening (r / 2) C₁ ⊆ C₂)
    {χ : E → ℝ} (hχ_nn : ∀ x, 0 ≤ χ x) (hχ_zero : ∀ x ∉ Metric.thickening (r / 2) C₁, χ x = 0)
    {h : E → ℝ} (hh : ∀ x ∈ X, HasFDerivAt h (fderiv ℝ h x) x)
    (hgrad : ∀ x ∈ superlevelSet X h, h x = 0 → fderiv ℝ h x ≠ 0)
    {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {v : E → E}
    (hcbf : ∀ x ∈ superlevelSet X h, -α (h x) ≤ fderiv ℝ h x (v x)) :
    ∀ x ∈ C₂ ∩ superlevelSet X h, χ x • v x ∈ tangentConeAt ℝ≥0 (C₂ ∩ superlevelSet X h) x := by
  intro x hx
  set S : Set E := C₂ ∩ superlevelSet X h
  by_cases hthick : x ∈ Metric.thickening (r / 2) C₁
  · have hC₂_nhds : C₂ ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds hthick) hthick_C₂
    have hxX : x ∈ X := hC₂_sub hx.1
    rcases hx.2.2.lt_or_eq with hpos | hzero
    · have hS_nhds : S ∈ 𝓝 x := Filter.mem_of_superset
        (Filter.inter_mem hC₂_nhds ((hh x hxX).continuousAt (Ioi_mem_nhds hpos)))
        fun y hy ↦ ⟨hy.1, hC₂_sub hy.1, le_of_lt hy.2⟩
      rw [ODE.tangentConeAt_eq_univ_of_mem_interior (mem_interior_iff_mem_nhds.mpr hS_nhds)]
      trivial
    · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : E, fderiv ℝ h x w₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hgrad x hx.2 hzero.symm (ContinuousLinearMap.ext hall)
      obtain ⟨w, hw⟩ : ∃ w : E, 0 < fderiv ℝ h x w :=
        (lt_or_gt_of_ne hw₀).elim (fun hlt ↦ ⟨-w₀, by simp [hlt]⟩) (fun hgt ↦ ⟨w₀, hgt⟩)
      have hvcut_nn : 0 ≤ fderiv ℝ h x (χ x • v x) := by
        have h1 := hcbf x hx.2; rw [← hzero, hα.isClassK.map_zero, neg_zero] at h1
        rw [map_smul, smul_eq_mul]; exact mul_nonneg (hχ_nn x) h1
      have hu_tan : ∀ ε > (0 : ℝ), χ x • v x + ε • w ∈ tangentConeAt ℝ≥0 S x := fun ε hε ↦ by
        set u : E := χ x • v x + ε • w
        have hu_pos : 0 < fderiv ℝ h x u := by
          have h1 : 0 < ε * fderiv ℝ h x w := mul_pos hε hw
          simp only [u, map_add, map_smul, smul_eq_mul] at hvcut_nn ⊢; linarith
        set c : ℝ := fderiv ℝ h x u / (2 * (‖u‖ + 1))
        have hc : 0 < c := by positivity
        obtain ⟨δ₁, _, hball₁⟩ := Metric.mem_nhds_iff.mp
          ((Asymptotics.isLittleO_iff.mp (hh x hxX).isLittleO) hc)
        obtain ⟨δ₂, _, hball₂⟩ := Metric.mem_nhds_iff.mp hC₂_nhds
        set δ₀ : ℝ := min δ₁ δ₂ / (‖u‖ + 1)
        have hδ₀ : 0 < δ₀ := by positivity
        refine ODE.mem_tangentConeAt_nnreal_iff_seq.mpr
          ⟨fun k ↦ δ₀ / ((k : ℝ) + 2), fun k ↦ x + (δ₀ / ((k : ℝ) + 2)) • u,
            fun _ ↦ by positivity, ?_, fun k ↦ ?_, ?_⟩
        · have ht1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
              fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
          simpa only [mul_zero] using (ht1.const_mul δ₀).congr fun k ↦ by ring
        · set t : ℝ := δ₀ / ((k : ℝ) + 2)
          have ht_pos : 0 < t := by positivity
          have ht_lt : t < δ₀ := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
          have hnorm_tu : ‖(x + t • u) - x‖ < min δ₁ δ₂ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
            calc t * ‖u‖ < δ₀ * (‖u‖ + 1) := by nlinarith [norm_nonneg u]
              _ = min δ₁ δ₂ := div_mul_cancel₀ _ (by positivity)
          have hyC₂ : x + t • u ∈ C₂ := hball₂ (Metric.mem_ball.mpr
            (by rw [dist_eq_norm]; exact hnorm_tu.trans_le (min_le_right _ _)))
          have hrem := hball₁ (Metric.mem_ball.mpr
            (by rw [dist_eq_norm]; exact hnorm_tu.trans_le (min_le_left _ _)))
          change ‖h (x + t • u) - h x - fderiv ℝ h x ((x + t • u) - x)‖ ≤
            c * ‖(x + t • u) - x‖ at hrem
          rw [Real.norm_eq_abs, abs_le, add_sub_cancel_left, ← hzero, sub_zero, map_smul,
            smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hrem
          have hcu : c * ‖u‖ ≤ fderiv ℝ h x u / 2 := by
            simp only [c]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith [norm_nonneg u]
          exact ⟨hyC₂, hC₂_sub hyC₂, by nlinarith [hrem.1]⟩
        · have hsimp : (fun k : ℕ ↦
              (δ₀ / ((k : ℝ) + 2))⁻¹ • ((x + (δ₀ / ((k : ℝ) + 2)) • u) - x)) = fun _ ↦ u := by
            ext k; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
          rw [hsimp]; exact tendsto_const_nhds
      have hseq_lim : Tendsto (fun k : ℕ ↦ χ x • v x + ((1 : ℝ) / ((k : ℝ) + 1)) • w)
          atTop (𝓝 (χ x • v x)) := by
        simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := χ x • v x)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w)
      exact (ODE.isClosed_tangentConeAt S x).mem_of_tendsto hseq_lim
        (Filter.Eventually.of_forall fun k ↦ hu_tan _ (by positivity))
  · rw [hχ_zero x hthick, zero_smul]
    exact ODE.mem_tangentConeAt_nnreal_iff_seq.mpr ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ x,
      fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ ↦ hx, by simp⟩

/-- **CBF Forward Invariance (Ames et al. 2017)**: on an open domain `X`, if
`h` is differentiable with non-vanishing gradient on `{x ∈ X | h x = 0}`, `α` is class
$\mathcal{K}_\infty$, and `closedLoopField f g k` is globally Lipschitz and satisfies
`-α (h x) ≤ fderiv ℝ h x (closedLoopField f g k x)` on `superlevelSet X h`, then every local
forward ODE solution starting in `superlevelSet X h` remains there on `[0, T]`. -/
theorem superlevelSet_invariance_of_cbf {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ x ∈ X, HasFDerivAt h (fderiv ℝ h x) x)
    (hgrad : ∀ x ∈ superlevelSet X h, h x = 0 → fderiv ℝ h x ≠ 0)
    {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L : ℝ≥0} (hlip : LipschitzWith L (closedLoopField f g k))
    (hcbf : ∀ x ∈ superlevelSet X h, -α (h x) ≤ fderiv ℝ h x (closedLoopField f g k x))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ superlevelSet X h) {T : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ODE.IsLocalForwardODESol (closedLoopField f g k) X x₀ T γ) :
    ∀ t ∈ Icc 0 T, γ t ∈ superlevelSet X h := by
  rcases hγ.nonneg.eq_or_lt with hT0 | _
  · intro t ht; rw [le_antisymm (hT0 ▸ ht.2) ht.1, hγ.apply_zero]; exact hx₀
  · set K₀ : Set (EuclideanSpace ℝ (Fin n)) := γ '' Icc 0 T
    have hx₀K : x₀ ∈ K₀ := ⟨0, ⟨le_rfl, hγ.nonneg⟩, hγ.apply_zero⟩
    obtain ⟨C₁, C₂, r, χ, L_cut, hr, hC₂_sub, hC₂_closed, hK₀_C₁, hthick_C₂,
      hχ_bounds, hχ_one, hχ_zero, hv_cut_lip⟩ := exists_cutoff_lipschitz ⟨x₀, hx₀K⟩
      (isCompact_Icc.image_of_continuousOn hγ.continuousOn) hX
      (by rintro _ ⟨t, ht, rfl⟩; exact hγ.mem_domain ht) (closedLoopField f g k) hlip
    set v_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ χ x • closedLoopField f g k x
    set S : Set (EuclideanSpace ℝ (Fin n)) := C₂ ∩ superlevelSet X h
    have hS_closed : IsClosed S := by
      rw [show S = C₂ ∩ h ⁻¹' Ici 0 by ext x; simp [S, superlevelSet_def]; tauto]
      exact ContinuousOn.preimage_isClosed_of_isClosed
        (fun x hx ↦ (hh x (hC₂_sub hx)).continuousAt.continuousWithinAt) hC₂_closed isClosed_Ici
    have hx₀S : x₀ ∈ S := ⟨hthick_C₂ (Metric.mem_thickening_iff.mpr
      ⟨x₀, hK₀_C₁ hx₀K, by simpa only [dist_self] using half_pos hr⟩), hx₀⟩
    have hv_cut_lip' : ∀ τ ∈ Icc 0 T, ∀ x y, ‖v_cut x - v_cut y‖ ≤ (L_cut : ℝ) * ‖x - y‖ :=
      fun _ _ x y ↦ by simpa only [dist_eq_norm] using hv_cut_lip.dist_le_mul x y
    have hv_cut_cont : Continuous (Function.uncurry fun _ : ℝ ↦ v_cut) :=
      hv_cut_lip.continuous.comp continuous_snd
    set ψ : ℝ → EuclideanSpace ℝ (Fin n) := ODE.nonautFlowGlobal (fun _ ↦ v_cut) 0 x₀
    have hψ_deriv : ∀ t ∈ Icc 0 T, HasDerivAt ψ (v_cut (ψ t)) t := fun t _ ↦
      ODE.hasDerivAt_nonautFlowGlobal hv_cut_cont (fun _ ↦ hv_cut_lip' 0 ⟨le_rfl, hγ.nonneg⟩) 0 x₀ t
    have hψ_viab : ∀ t ∈ Icc 0 T, ψ t ∈ S := ODE.nagumo_viability hS_closed hv_cut_lip
      (mem_tangentConeAt_localized_cbf hC₂_sub hthick_C₂ (fun x ↦ (hχ_bounds x).1)
        hχ_zero hh hgrad hα hcbf)
      (by simpa only [ψ, ODE.nonautFlowGlobal_init] using hx₀S) hψ_deriv
    intro t ht
    rw [(ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hγ.nonneg⟩ hv_cut_cont.continuousOn
      hv_cut_lip' hγ.continuousOn hγ.apply_zero
      (fun s hs ↦ by
        rw [show v_cut (γ s) = closedLoopField f g k (γ s) by
          simp [v_cut, hχ_one (γ s) (hK₀_C₁ ⟨s, hs, rfl⟩)]]
        exact hγ.hasDerivWithinAt hs) ht).trans
      (ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hγ.nonneg⟩ hv_cut_cont.continuousOn hv_cut_lip'
        (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
        (ODE.nonautFlowGlobal_init (fun _ ↦ v_cut) 0 x₀)
        (fun s hs ↦ hψ_deriv s (Ioo_subset_Icc_self hs)) ht).symm]
    exact (hψ_viab t ht).2

private lemma nonneg_of_hasDerivAt_Ioo_nonneg_when_neg {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hgd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hsign : ∀ s ∈ Ioo a b, g s < 0 → 0 ≤ g' s) : ∀ t ∈ Icc a b, 0 ≤ g t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact hga
  · by_contra hneg; push Not at hneg
    have hg_cc : ContinuousOn g (Icc a t) := hg.mono (Icc_subset_Icc_right ht.2)
    set tstar : ℝ := sSup {s ∈ Icc a t | 0 ≤ g s}
    have hmem : tstar ∈ {s ∈ Icc a t | 0 ≤ g s} :=
      (hg_cc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
        ⟨a, ⟨le_rfl, hat.le⟩, hga⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
    have hlt_neg : ∀ s ∈ Ioc tstar t, g s < 0 := fun s hs ↦ by
      by_contra hnn; push Not at hnn
      exact (not_le_of_gt hs.1)
        (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, hnn⟩)
    have hgt_le : ∀ u ∈ Ioo tstar t, g u ≤ g t := fun u hu ↦ by
      have hg_ut : ContinuousOn g (Icc u t) :=
        hg.mono fun r hr ↦ ⟨hmem.1.1.trans (hu.1.le.trans hr.1), hr.2.trans ht.2⟩
      have hsub : Ico u t ⊆ Ioo a b := fun s hs ↦
        ⟨lt_of_le_of_lt hmem.1.1 (hu.1.trans_le hs.1), lt_of_lt_of_le hs.2 ht.2⟩
      have hle := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc
        (a := u) (b := t) (g := fun r ↦ g r - g u) (g' := g') (hg_ut.sub continuousOn_const)
        (by simp) (fun s hs ↦ ((hgd s (hsub hs)).sub_const (g u)).hasDerivWithinAt)
        (fun s hs _ ↦ hsign s (hsub hs) (hlt_neg s ⟨hu.1.trans_le hs.1, hs.2.le⟩))
        t ⟨hu.2.le, le_rfl⟩
      linarith
    have _ : (𝓝[Ioo tstar t] tstar).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hlt]; infer_instance
    have hcr : ContinuousWithinAt g (Ioo tstar t) tstar :=
      (hg_cc tstar hmem.1).mono fun _ hs ↦ ⟨hmem.1.1.trans hs.1.le, hs.2.le⟩
    linarith [le_of_tendsto hcr (eventually_nhdsWithin_of_forall hgt_le), hmem.2]

private lemma isPiecewiseODESolOn_nonneg_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {h : E → ℝ} {X : Set E}
    (hh : ∀ x ∈ X, HasFDerivAt h (fderiv ℝ h x) x) {v : E → E} {d : ℝ → E}
    (hd : ∀ x ∈ X, ∀ t, -α (h x) ≤ fderiv ℝ h x (v x + d t)) :
    ∀ (n : ℕ) {a b : ℝ}, a ≤ b → ∀ {γ : ℝ → E}, ContinuousOn γ (Icc a b) →
      (∀ t ∈ Icc a b, γ t ∈ X) → 0 ≤ h (γ a) → ∀ s : Finset ℝ,
      (s.filter (· ∈ Ioo a b)).card ≤ n →
      (∀ t ∈ Ioo a b, t ∉ s → HasDerivAt γ (v (γ t) + d t) t) → ∀ t ∈ Icc a b, 0 ≤ h (γ t) := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b _ γ hγ_cont hγX hga s hs_card hderiv
    exact nonneg_of_hasDerivAt_Ioo_nonneg_when_neg
      (fun t ht ↦ (hh (γ t) (hγX t ht)).continuousAt.continuousWithinAt.comp (hγ_cont t ht)
        (fun _ _ ↦ mem_univ _)) hga
      (fun t ht ↦ (hh (γ t) (hγX t (Ioo_subset_Icc_self ht))).comp_hasDerivAt t
        (hderiv t ht fun hts ↦ by
          have hpos : 0 < (s.filter (· ∈ Ioo a b)).card :=
            Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨hts, ht⟩⟩
          omega))
      (fun t ht hneg ↦ (neg_pos.mpr (hα.neg_of_neg hneg)).le.trans
        (hd (γ t) (hγX t (Ioo_subset_Icc_self ht)) t))
  | succ n ih =>
    intro a b hab γ hγ_cont hγX hga s hs_card hderiv t ht
    by_cases hemp : (s.filter (· ∈ Ioo a b)).Nonempty
    · obtain ⟨c, hc⟩ := hemp
      have hmem_f := hc; rw [Finset.mem_filter] at hc
      have hcard_sub : ∀ {u w : ℝ}, a ≤ u → w ≤ b → (w ≤ c ∨ c ≤ u) →
          (s.filter (· ∈ Ioo u w)).card ≤ n := fun {u w} hau hwb hor ↦ by
        have h1 := Finset.card_le_card (s := s.filter (· ∈ Ioo u w))
          (t := (s.filter (· ∈ Ioo a b)).erase c) fun r hr ↦ by
            rw [Finset.mem_filter] at hr
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
              ⟨hr.1, hau.trans_lt hr.2.1, hr.2.2.trans_le hwb⟩⟩
            rcases hor with hwc | hcu
            · exact (hr.2.2.trans_le hwc).ne
            · exact (hcu.trans_lt hr.2.1).ne'
        rw [Finset.card_erase_of_mem hmem_f] at h1; omega
      have hleft := ih hc.2.1.le (hγ_cont.mono (Icc_subset_Icc_right hc.2.2.le))
        (fun r hr ↦ hγX r ⟨hr.1, hr.2.trans hc.2.2.le⟩) hga s
        (hcard_sub le_rfl hc.2.2.le (Or.inl le_rfl))
        (fun r hr hrs ↦ hderiv r ⟨hr.1, hr.2.trans hc.2.2⟩ hrs)
      rcases le_total t c with htc | hct
      · exact hleft t ⟨ht.1, htc⟩
      · exact ih hc.2.2.le (hγ_cont.mono (Icc_subset_Icc_left hc.2.1.le))
          (fun r hr ↦ hγX r ⟨hc.2.1.le.trans hr.1, hr.2⟩) (hleft c ⟨hc.2.1.le, le_rfl⟩)
          s (hcard_sub hc.2.1.le le_rfl (Or.inr le_rfl))
          (fun r hr hrs ↦ hderiv r ⟨hc.2.1.trans hr.1, hr.2⟩ hrs) t ⟨hct, ht.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact ih hab hγ_cont hγX hga s (by rw [hemp]; simp) hderiv t ht

/-- **Piecewise-Smooth CBF Forward Invariance**: if `α` is extended class-$\mathcal{K}_\infty$,
`h` is differentiable on `X`, and `-α (h x) ≤ fderiv ℝ h x (v x + d t)` on `X`, then every
`IsPiecewiseODESolOn v d X x₀ 0 T γ` starting in `superlevelSet X h` remains there on `[0, T]`. -/
theorem isPiecewiseODESolOn_superlevelSet_of_extendedClassKInf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {h : E → ℝ} {X : Set E}
    (hh : ∀ x ∈ X, HasFDerivAt h (fderiv ℝ h x) x) {v : E → E} {d : ℝ → E}
    (hd : ∀ x ∈ X, ∀ t, -α (h x) ≤ fderiv ℝ h x (v x + d t)) {x₀ : E}
    (hx₀ : x₀ ∈ superlevelSet X h) {T : ℝ} {γ : ℝ → E}
    (hγ : IsPiecewiseODESolOn v d X x₀ 0 T γ) : ∀ t ∈ Icc 0 T, γ t ∈ superlevelSet X h := by
  classical
  rcases hγ with ⟨hT, hinit, hcont, hX, s, hderiv⟩
  have hnonneg := isPiecewiseODESolOn_nonneg_aux hα hh hd
    (s.filter (· ∈ Ioo 0 T)).card hT hcont hX (hinit ▸ hx₀.2) s le_rfl hderiv
  exact fun t ht ↦ ⟨hX t ht, hnonneg t ht⟩

end CBFInvariance

/-! ## 2. Pointwise `(CBF-QP)` Feasibility and Minimizer Existence/Uniqueness -/

section PointwiseCBFQP

/-- Convexity of the pointwise `(CBF-QP)` feasible set `cbfQPFeasibleSet f g h α U x`. -/
theorem convex_cbfQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : Convex ℝ U) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (cbfQPFeasibleSet f g h α U x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_cbfQPFeasibleSet_iff] at hu₁ hu₂ ⊢
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, ?_⟩
  have haff : affineField f g (a • u₁ + b • u₂) x =
      a • affineField f g u₁ x + b • affineField f g u₂ x := by
    simp only [affineField_apply, map_add, map_smul, smul_add]
    conv_lhs => rw [← one_smul ℝ (f x), ← hab, add_smul]
    abel
  rw [haff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ((by rw [← add_mul, hab, one_mul] : -α (h x) = a * (-α (h x)) + b * (-α (h x)))).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left hu₁.2 ha) (mul_le_mul_of_nonneg_left hu₂.2 hb))

/-- Closedness of the pointwise `(CBF-QP)` feasible set `cbfQPFeasibleSet f g h α U x`. -/
theorem isClosed_cbfQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsClosed U) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (cbfQPFeasibleSet f g h α U x) :=
  hU.inter (isClosed_le continuous_const ((fderiv ℝ h x).continuous.comp
    (continuous_const.add (g x).toEuclideanLin.continuous_of_finiteDimensional)))

/-- **Pointwise `(CBF-QP)` Existence and Uniqueness**: for convex closed `U`
with nonempty feasible set at `x`, there is a unique safe control minimizing
`(1 / 2) * ‖u_p - u‖ ^ 2` over `cbfQPFeasibleSet f g h α U x`. -/
theorem existsUnique_isCBFQPMinimizer {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_conv : Convex ℝ U) (hU_closed : IsClosed U) (u_p : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hne : (cbfQPFeasibleSet f g h α U x).Nonempty) :
    ∃! u_safe, IsCBFQPMinimizer f g h α U u_p x u_safe := by
  set K : Set (EuclideanSpace ℝ (Fin m)) := cbfQPFeasibleSet f g h α U x
  have hK_conv : Convex ℝ K := convex_cbfQPFeasibleSet f g h α hU_conv x
  let : Nonempty K := hne.to_subtype
  obtain ⟨u_safe, hu_safe_mem, hu_safe_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_cbfQPFeasibleSet f g h α hU_closed x).isComplete hK_conv u_p
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖u_p - (w : EuclideanSpace ℝ (Fin m))‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  refine ⟨u_safe, ⟨hu_safe_mem, fun u hu ↦ ?_⟩, fun v hv ↦ ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (hu_safe_inf ▸ ciInf_le hbdd ⟨u, hu⟩) 2; linarith
  · have hv_sq : ‖u_p - v‖ ^ 2 ≤ ‖u_p - u_safe‖ ^ 2 := by linarith [hv.2 u_safe hu_safe_mem]
    have hv_le : ‖u_p - v‖ ≤ ‖u_p - u_safe‖ := by
      nlinarith [norm_nonneg (u_p - v), norm_nonneg (u_p - u_safe)]
    have hv_inf : ‖u_p - v‖ = ⨅ w : K, ‖u_p - (w : EuclideanSpace ℝ (Fin m))‖ :=
      le_antisymm (hu_safe_inf ▸ hv_le) (ciInf_le hbdd ⟨v, hv.1⟩)
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hu_safe_mem).mp hu_safe_inf v hv.1
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv.1).mp hv_inf u_safe hu_safe_mem
    rw [show u_safe - v = -(v - u_safe) by abel, inner_neg_right] at h2
    have hinner_diff : ⟪(u_p - u_safe) - (u_p - v), v - u_safe⟫_ℝ ≤ 0 := by
      rw [inner_sub_left]; linarith
    rw [show (u_p - u_safe) - (u_p - v) = v - u_safe by abel, real_inner_self_nonpos] at hinner_diff
    exact sub_eq_zero.mp hinner_diff

end PointwiseCBFQP

/-! ## 3. Implicitly Defined Backup Invariant Sets and Discretization Safety -/
section BackupInvariantSets

/-- Containment $\mathcal{C}_{\mathrm{BI}} \subseteq \mathcal{C}_{\mathrm{S}}$ when
$\phi^n_{\mathrm{b}}(0, x) = x$ and `0 ≤ T`. -/
theorem nominalBackupSet_subset_superlevelSet {E : Type*} {X : Set E} {h h_b : E → ℝ} {T : ℝ}
    {φ_n : ℝ → E → E} (h0 : ∀ x ∈ X, φ_n 0 x = x) (hT : 0 ≤ T) :
    nominalBackupSet X h h_b T φ_n ⊆ superlevelSet X h := by
  intro x hx; rw [mem_nominalBackupSet_iff] at hx
  exact ⟨hx.1, by rw [← h0 x hx.1]; exact hx.2.1 0 ⟨le_rfl, hT⟩⟩

/-- Containment $\mathcal{C}_{\mathrm{b}} \subseteq \mathcal{C}_{\mathrm{BI}}$ when
$\mathcal{C}_{\mathrm{b}} \subseteq \mathcal{C}_{\mathrm{S}}$ is forward invariant on `[0, T]`. -/
theorem superlevelSet_subset_nominalBackupSet {E : Type*} {X : Set E} {h h_b : E → ℝ} {T : ℝ}
    {φ_n : ℝ → E → E} (hsub : superlevelSet X h_b ⊆ superlevelSet X h) (hT : 0 ≤ T)
    (hinv : ∀ x ∈ superlevelSet X h_b, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ superlevelSet X h_b) :
    superlevelSet X h_b ⊆ nominalBackupSet X h h_b T φ_n := by
  intro x hx; rw [mem_nominalBackupSet_iff]
  refine ⟨(hsub hx).1, fun τ hτ ↦ (hsub (hinv x hx τ hτ)).2, (hinv x hx T ⟨hT, le_rfl⟩).2⟩

/-- Initial condition $\Phi^n_{\mathrm{b}}(0, x) = I$. -/
theorem sensitivityMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f_cl : E → E) {T : ℝ} (hT : 0 ≤ T) (x : E) :
    sensitivityMap (fun τ y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y τ) 0 x =
      ContinuousLinearMap.id ℝ E := by
  rw [sensitivityMap_def, show (fun y : E ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y 0) = id from
    funext fun y ↦ ODE.nonautFlow_init (fun _ ↦ f_cl) ⟨le_rfl, hT⟩ y, fderiv_id]

private lemma const_uncurry_continuousOn {E : Type*} [TopologicalSpace E] {f_cl : E → E}
    (hf : Continuous f_cl) (T : ℝ) :
    ContinuousOn (Function.uncurry fun _ : ℝ ↦ f_cl) (Icc 0 T ×ˢ univ) :=
  (hf.comp continuous_snd).continuousOn

private noncomputable def nonautConstPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f_cl : E → E} (hf_smooth : ContDiff ℝ 2 f_cl)
    {K : ℝ} (hf_lip : ∀ y z, ‖f_cl y - f_cl z‖ ≤ K * ‖y - z‖) {T : ℝ} (hT : 0 ≤ T)
    (y : E) : C(Icc 0 T, E) :=
  ⟨fun r : Icc 0 T ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y r,
    (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ (const_uncurry_continuousOn hf_smooth.continuous T)
      (fun _ _ a b ↦ hf_lip a b) y).comp_continuous
      continuous_subtype_val fun r ↦ r.2⟩

private lemma contDiff_nonautConstPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f_cl : E → E} (hf_smooth : ContDiff ℝ 2 f_cl)
    {K : ℝ} (hf_lip : ∀ y z, ‖f_cl y - f_cl z‖ ≤ K * ‖y - z‖) {T : ℝ} (hT : 0 ≤ T) :
    ContDiff ℝ (1 + 1) (nonautConstPath hf_smooth hf_lip hT) := by
  have hF_iter : ∀ k : ℕ, (k : ℕ∞) ≤ (1 : ℕ∞) + 1 →
      ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k f_cl p.2) (Icc 0 T ×ˢ univ) := fun k hk ↦ by
    rw [one_add_one_eq_two] at hk
    exact ((hf_smooth.continuous_iteratedFDeriv (by exact_mod_cast hk)).comp
      continuous_snd).continuousOn
  exact ODE.contDiff_nonautFlow_path ⟨le_rfl, hT⟩
    (const_uncurry_continuousOn hf_smooth.continuous T)
    (fun _ _ ↦ by norm_num; exact hf_smooth) hF_iter (fun _ _ a b ↦ hf_lip a b)

private lemma sensitivityMap_eq_evalCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f_cl : E → E} (hf_smooth : ContDiff ℝ 2 f_cl)
    {K : ℝ} (hf_lip : ∀ y z, ‖f_cl y - f_cl z‖ ≤ K * ‖y - z‖) {T : ℝ} (hT : 0 ≤ T)
    (x : E) {r : ℝ} (hr : r ∈ Icc 0 T) :
    sensitivityMap (fun τ y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y τ) r x =
      (ContinuousMap.evalCLM (R := ℝ) (⟨r, hr⟩ : Icc 0 T)).comp
        (fderiv ℝ (nonautConstPath hf_smooth hf_lip hT) x) := by
  have h1 := ((ContinuousMap.evalCLM (R := ℝ) (⟨r, hr⟩ : Icc 0 T)).hasFDerivAt.comp x
    ((contDiff_nonautConstPath hf_smooth hf_lip hT).differentiable
      (by simp)).differentiableAt.hasFDerivAt).fderiv
  simpa only [sensitivityMap_def, Function.comp_def, nonautConstPath,
    ContinuousMap.evalCLM_apply, ContinuousMap.coe_mk] using h1

private lemma sensitivityMap_continuousOn_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f_cl : E → E} (hf_smooth : ContDiff ℝ 2 f_cl)
    {K : ℝ} (hf_lip : ∀ y z, ‖f_cl y - f_cl z‖ ≤ K * ‖y - z‖) {T : ℝ} (hT : 0 ≤ T)
    (x u : E) :
    ContinuousOn
      (fun r ↦ sensitivityMap (fun τ y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y τ) r x u)
      (Icc 0 T) := by
  set DΦ : E →L[ℝ] C(Icc 0 T, E) := fderiv ℝ (nonautConstPath hf_smooth hf_lip hT) x
  intro r hr
  have heq : EqOn
      (fun r' ↦ sensitivityMap (fun τ y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y τ) r' x u)
      (fun r' ↦ DΦ u (projIcc 0 T hT r')) (Icc 0 T) := fun r' hr' ↦ by
    dsimp only
    rw [sensitivityMap_eq_evalCLM hf_smooth hf_lip hT x hr', ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply, projIcc_of_mem hT hr']
  exact ((DΦ u).continuous.comp (continuous_projIcc (h := hT))).continuousWithinAt.congr
    heq (heq hr)

private lemma sensitivityMap_eq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f_cl : E → E} (hf_smooth : ContDiff ℝ 2 f_cl)
    {K : ℝ} (hf_lip : ∀ y z, ‖f_cl y - f_cl z‖ ≤ K * ‖y - z‖) {T : ℝ} (hT : 0 ≤ T)
    (x u : E) {s : ℝ} (hs : s ∈ Icc 0 T) :
    sensitivityMap (fun τ y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y τ) s x u =
      u + ∫ r in (0 : ℝ)..s, fderiv ℝ f_cl (ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 x r)
        (sensitivityMap (fun τ y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y τ) r x u) := by
  set F : ℝ → E → E := fun _ ↦ f_cl
  set φ_n : ℝ → E → E := fun τ y ↦ ODE.nonautFlow F 0 T 0 y τ
  have hF_cont := const_uncurry_continuousOn hf_smooth.continuous T
  have hF_lip : ∀ r ∈ Icc 0 T, ∀ y z, ‖F r y - F r z‖ ≤ K * ‖y - z‖ := fun _ _ y z ↦ hf_lip y z
  set Φ := nonautConstPath hf_smooth hf_lip hT
  set DΦ : E →L[ℝ] C(Icc 0 T, E) := fderiv ℝ Φ x
  have hΦ_deriv : HasFDerivAt Φ DΦ x :=
    ((contDiff_nonautConstPath hf_smooth hf_lip hT).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have hdf_cont : ContinuousOn (fun r ↦ fderiv ℝ f_cl (φ_n r x)) (Icc 0 T) :=
    (hf_smooth.continuous_fderiv (by simp)).comp_continuousOn
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hF_cont hF_lip x)
  have hint_cont : ContinuousOn (fun r ↦ fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u))
      (Icc 0 T) := hdf_cont.clm_apply (sensitivityMap_continuousOn_apply hf_smooth hf_lip hT x u)
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h1 : HasDerivAt (fun t : ℝ ↦ φ_n s (x + t • u)) (sensitivityMap φ_n s x u) 0 := by
    have hfder : HasFDerivAt (fun y ↦ φ_n s y) (sensitivityMap φ_n s x) (x + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero, sensitivityMap_eq_evalCLM hf_smooth hf_lip hT x hs]
      exact (ContinuousMap.evalCLM (R := ℝ) (⟨s, hs⟩ : Icc 0 T)).hasFDerivAt.comp x hΦ_deriv
    simpa only [Function.comp_def, zero_smul, add_zero] using hfder.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..s, f_cl (φ_n r (x + t • u)))
      (∫ r in (0 : ℝ)..s, fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u)) 0 := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M_df, hM_df⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf_cont.norm
    set M_df₀ : ℝ := max M_df 0
    have hM_df_bd : ∀ r ∈ Icc 0 T, ‖fderiv ℝ f_cl (φ_n r x)‖ ≤ M_df₀ := fun r hr ↦ by
      have hb := hM_df r hr; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
    set c₁ : ℝ := c / (2 * (T + 1) * (M_df₀ + 1))
    have hc₁ : 0 < c₁ := by positivity
    have hline_deriv : HasDerivAt (fun t : ℝ ↦ Φ (x + t • u)) (DΦ u) 0 := by
      have hΦ0 : HasFDerivAt Φ DΦ (x + (0 : ℝ) • u) := by
        simpa only [zero_smul, add_zero] using hΦ_deriv
      simpa only [Function.comp_def, zero_smul, add_zero] using hΦ0.comp_hasDerivAt 0 hline
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hline_deriv)) hc₁)
    set c₂ : ℝ := c / (2 * (T + 1) * (‖u‖ * Real.exp (max K 0 * T) + 1))
    have hc₂ : 0 < c₂ := by positivity
    have hK₀_comp : IsCompact ((fun r ↦ φ_n r x) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn
        (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hF_cont hF_lip x)
    obtain ⟨δ_u, _, hunif⟩ := Metric.mem_uniformity_dist.mp <|
      hK₀_comp.uniformContinuousAt_of_continuousAt (fun z ↦ fderiv ℝ f_cl z)
        (fun _ _ ↦ (hf_smooth.continuous_fderiv (by simp)).continuousAt)
        (Metric.dist_mem_uniformity hc₂)
    set δ₂ : ℝ := δ_u / (‖u‖ * Real.exp (max K 0 * T) + 1)
    have hδ₂ : 0 < δ₂ := by positivity
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁ hδ₂)) fun t ht ↦ ?_
    have ht_lt : |t| < min δ₁ δ₂ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    have ht_eq : (∫ r in (0 : ℝ)..s, f_cl (φ_n r (x + t • u))) -
        (∫ r in (0 : ℝ)..s, f_cl (φ_n r x)) -
        t • ∫ r in (0 : ℝ)..s, fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u) =
        ∫ r in (0 : ℝ)..s, (f_cl (φ_n r (x + t • u)) - f_cl (φ_n r x) -
          t • fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u)) := by
      have hfi : ∀ y, IntervalIntegrable (fun r ↦ f_cl (φ_n r y)) volume 0 s := fun y ↦
        ((hf_smooth.continuous.comp_continuousOn
          (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hF_cont hF_lip y)).mono
            (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hi3 : IntervalIntegrable
          (fun r ↦ fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u)) volume 0 s :=
        (hint_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      rw [← intervalIntegral.integral_sub (hfi _) (hfi _), ← intervalIntegral.integral_smul]
      exact (intervalIntegral.integral_sub ((hfi _).sub (hfi _)) (hi3.smul t)).symm
    change ‖((∫ r in (0 : ℝ)..s, f_cl (φ_n r (x + t • u))) -
        ∫ r in (0 : ℝ)..s, f_cl (φ_n r (x + 0 • u))) -
      (t - 0) • ∫ r in (0 : ℝ)..s, fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u)‖ ≤
      c * ‖t - 0‖
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
    rw [ht_eq]
    have hpt_bound : ∀ r ∈ Ioc 0 s,
        ‖f_cl (φ_n r (x + t • u)) - f_cl (φ_n r x) -
          t • fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u)‖ ≤ (c / (T + 1)) * |t| := by
      intro r hr
      have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
      have hdecomp : f_cl (φ_n r (x + t • u)) - f_cl (φ_n r x) -
          t • fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u) =
          (f_cl (φ_n r (x + t • u)) - f_cl (φ_n r x) -
            fderiv ℝ f_cl (φ_n r x) (φ_n r (x + t • u) - φ_n r x)) +
          fderiv ℝ f_cl (φ_n r x)
            (φ_n r (x + t • u) - φ_n r x - t • sensitivityMap φ_n r x u) := by
        simp only [map_sub, map_smul]; abel
      have hlip_r : ‖φ_n r (x + t • u) - φ_n r x‖ ≤ |t| * ‖u‖ * Real.exp (max K 0 * T) := by
        have hd := ODE.dist_nonautFlow_self_le ⟨le_rfl, hT⟩ hrT hF_cont hF_lip (x + t • u) x
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          sub_zero, abs_of_nonneg hrT.1] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right (le_max_left K 0) hrT.1).trans
            (mul_le_mul_of_nonneg_left hrT.2 (le_max_right K 0)))) (by positivity))
      have hB_pos : 0 < ‖u‖ * Real.exp (max K 0 * T) + 1 := by positivity
      have hterm1 : ‖f_cl (φ_n r (x + t • u)) - f_cl (φ_n r x) -
          fderiv ℝ f_cl (φ_n r x) (φ_n r (x + t • u) - φ_n r x)‖ ≤ (c / (2 * (T + 1))) * |t| := by
        have hseg_bd : ∀ z ∈ segment ℝ (φ_n r x) (φ_n r (x + t • u)),
            ‖fderiv ℝ f_cl z - fderiv ℝ f_cl (φ_n r x)‖ ≤ c₂ := fun z hz ↦ by
          have hdist : dist (φ_n r x) z < δ_u := by
            rw [dist_comm, dist_eq_norm]
            calc ‖z - φ_n r x‖ ≤ ‖φ_n r (x + t • u) - φ_n r x‖ := norm_sub_le_of_mem_segment hz
              _ ≤ |t| * ‖u‖ * Real.exp (max K 0 * T) := hlip_r
              _ ≤ |t| * (‖u‖ * Real.exp (max K 0 * T) + 1) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)
              _ < δ₂ * (‖u‖ * Real.exp (max K 0 * T) + 1) :=
                mul_lt_mul_of_pos_right (lt_of_lt_of_le ht_lt (min_le_right _ _)) hB_pos
              _ = δ_u := div_mul_cancel₀ _ hB_pos.ne'
          have hlt_c₂ := hunif hdist ⟨r, hrT, rfl⟩
          change dist (fderiv ℝ f_cl (φ_n r x)) (fderiv ℝ f_cl z) < c₂ at hlt_c₂
          rw [dist_comm, dist_eq_norm] at hlt_c₂; exact hlt_c₂.le
        have hmvt := (convex_segment (𝕜 := ℝ) (φ_n r x)
          (φ_n r (x + t • u))).norm_image_sub_le_of_norm_fderiv_le'
          (fun z _ ↦ (hf_smooth.differentiable (by simp)).differentiableAt) hseg_bd
          (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
        exact (hmvt.trans (mul_le_mul_of_nonneg_left hlip_r hc₂.le)).trans
          ((by simp only [c₂]; field_simp :
              c₂ * (|t| * ‖u‖ * Real.exp (max K 0 * T)) = ((c / (2 * (T + 1))) * |t|) *
                ((‖u‖ * Real.exp (max K 0 * T)) / (‖u‖ * Real.exp (max K 0 * T) + 1))) ▸
            mul_le_of_le_one_right (by positivity)
              ((div_le_one hB_pos).mpr (le_add_of_nonneg_right zero_le_one)))
      have hterm2 : ‖fderiv ℝ f_cl (φ_n r x)
          (φ_n r (x + t • u) - φ_n r x - t • sensitivityMap φ_n r x u)‖ ≤
          (c / (2 * (T + 1))) * |t| := by
        have hrem1 := hball₁ (Metric.mem_ball.mpr
          (by rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le ht_lt (min_le_left _ _)))
        change ‖Φ (x + t • u) - Φ (x + (0 : ℝ) • u) - (t - 0) • DΦ u‖ ≤ c₁ * ‖t - 0‖ at hrem1
        rw [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hrem1
        have hpt_eq : φ_n r (x + t • u) - φ_n r x - t • sensitivityMap φ_n r x u =
            (Φ (x + t • u) - Φ x - t • DΦ u) ⟨r, hrT⟩ := by
          dsimp only [φ_n, F]; rw [sensitivityMap_eq_evalCLM hf_smooth hf_lip hT x hrT]; rfl
        have hnorm_pt : ‖φ_n r (x + t • u) - φ_n r x - t • sensitivityMap φ_n r x u‖ ≤ c₁ * |t| :=
          by rw [hpt_eq]; exact (ContinuousMap.norm_coe_le_norm _ ⟨r, hrT⟩).trans hrem1
        exact (((fderiv ℝ f_cl (φ_n r x)).le_opNorm _).trans
          (mul_le_mul (hM_df_bd r hrT) hnorm_pt (norm_nonneg _) (le_max_right M_df 0))).trans
          ((by simp only [c₁]; field_simp :
              M_df₀ * (c₁ * |t|) = ((c / (2 * (T + 1))) * |t|) * (M_df₀ / (M_df₀ + 1))) ▸
            mul_le_of_le_one_right (by positivity)
              ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)))
      exact (hdecomp ▸ norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq
        (by field_simp; ring))
    calc ‖∫ r in (0 : ℝ)..s, (f_cl (φ_n r (x + t • u)) - f_cl (φ_n r x) -
          t • fderiv ℝ f_cl (φ_n r x) (sensitivityMap φ_n r x u))‖
        ≤ (c / (T + 1)) * |t| * |s - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun r hr ↦ hpt_bound r (uIoc_of_le hs.1 ▸ hr))
      _ ≤ (c / (T + 1)) * |t| * (T + 1) := by
          rw [sub_zero, abs_of_nonneg hs.1]
          exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
      _ = c * |t| := by field_simp
  rw [show (fun t : ℝ ↦ φ_n s (x + t • u)) =
      fun t : ℝ ↦ (x + t • u) + ∫ r in (0 : ℝ)..s, f_cl (φ_n r (x + t • u)) by
    ext t; exact ODE.nonautFlow_eq_integral ⟨le_rfl, hT⟩ hF_cont hF_lip (x + t • u) hs] at h1
  exact h1.unique (hline.add h2)

/-- **Variational ODE for the Sensitivity Map**: for a $C^2$ globally
Lipschitz closed-loop vector field `f_cl : E → E` on a Banach space `E`,
$\dot{\Phi}^n_{\mathrm{b}}(\tau, x) = D f_{\mathrm{cl}}(\phi^n_{\mathrm{b}}(\tau, x))
\Phi^n_{\mathrm{b}}(\tau, x)$ for all `τ ∈ Ioo 0 T`. -/
theorem hasDerivAt_sensitivityMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f_cl : E → E} (hf_smooth : ContDiff ℝ 2 f_cl)
    {K : ℝ} (hf_lip : ∀ y z, ‖f_cl y - f_cl z‖ ≤ K * ‖y - z‖) {T : ℝ} (x : E) {τ : ℝ}
    (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ sensitivityMap (fun r y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y r) s x)
      ((fderiv ℝ f_cl (ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 x τ)).comp
        (sensitivityMap (fun r y ↦ ODE.nonautFlow (fun _ ↦ f_cl) 0 T 0 y r) τ x)) τ := by
  have hT : 0 ≤ T := (hτ.1.trans hτ.2).le
  set F : ℝ → E → E := fun _ ↦ f_cl
  set φ_n : ℝ → E → E := fun r y ↦ ODE.nonautFlow F 0 T 0 y r
  have hF_cont := const_uncurry_continuousOn hf_smooth.continuous T
  have hF_lip : ∀ r ∈ Icc 0 T, ∀ y z, ‖F r y - F r z‖ ≤ K * ‖y - z‖ := fun _ _ y z ↦ hf_lip y z
  have hdf_cont : ContinuousOn (fun r ↦ fderiv ℝ f_cl (φ_n r x)) (Icc 0 T) :=
    (hf_smooth.continuous_fderiv (by simp)).comp_continuousOn
      (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hF_cont hF_lip x)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdf_cont.norm
  set M₀ : ℝ := max M 0
  have hM_bd : ∀ r ∈ Icc 0 T, ‖fderiv ℝ f_cl (φ_n r x)‖ ≤ M₀ := fun r hr ↦ by
    have hb := hM r hr; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.trans (le_max_left _ _)
  set A : ℝ → (E →L[ℝ] E) → (E →L[ℝ] E) := fun r P ↦ (fderiv ℝ f_cl (φ_n r x)).comp P
  have hA_cont : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ univ) :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn
      (hdf_cont.comp (continuousOn_fst (s := Icc 0 T ×ˢ univ)) fun p hp ↦ hp.1)).clm_apply
      (continuousOn_snd (s := Icc 0 T ×ˢ univ))
  have hA_lip : ∀ r ∈ Icc 0 T, ∀ P₁ P₂, ‖A r P₁ - A r P₂‖ ≤ M₀ * ‖P₁ - P₂‖ := fun r hr P₁ P₂ ↦ by
    simp only [A, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM_bd r hr) (norm_nonneg _))
  set Ψ : ℝ → (E →L[ℝ] E) := ODE.nonautFlow A 0 T 0 (ContinuousLinearMap.id ℝ E)
  have hsens_eq_Ψ : ∀ s ∈ Icc 0 T, sensitivityMap φ_n s x = Ψ s := by
    intro s hs; ext u
    set F_u : ℝ → E → E := fun r z ↦ fderiv ℝ f_cl (φ_n r x) z
    have hFu_cont : ContinuousOn (Function.uncurry F_u) (Icc 0 T ×ˢ univ) :=
      (hdf_cont.comp (continuousOn_fst (s := Icc 0 T ×ˢ univ)) fun p hp ↦ hp.1).clm_apply
        (continuousOn_snd (s := Icc 0 T ×ˢ univ))
    have hFu_lip : ∀ r ∈ Icc 0 T, ∀ z₁ z₂, ‖F_u r z₁ - F_u r z₂‖ ≤ M₀ * ‖z₁ - z₂‖ :=
      fun r hr z₁ z₂ ↦ by
        simp only [F_u, ← map_sub]
        exact ((fderiv ℝ f_cl (φ_n r x)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hM_bd r hr) (norm_nonneg _))
    have hw_cont := sensitivityMap_continuousOn_apply hf_smooth hf_lip hT x u
    have hw_deriv : ∀ r ∈ Ioo 0 T, HasDerivAt (fun q ↦ sensitivityMap φ_n q x u)
        (F_u r (sensitivityMap φ_n r x u)) r := fun r hr ↦ by
      have hproj_cont : Continuous (fun q : ℝ ↦ (projIcc 0 T hT q : ℝ)) :=
        continuous_subtype_val.comp (continuous_projIcc (h := hT))
      have hfc : Continuous fun q : ℝ ↦
          F_u (projIcc 0 T hT q) (sensitivityMap φ_n (projIcc 0 T hT q) x u) :=
        (hdf_cont.comp_continuous hproj_cont fun q ↦ (projIcc 0 T hT q).2).clm_apply
          (hw_cont.comp_continuous hproj_cont fun q ↦ (projIcc 0 T hT q).2)
      have hprim := ((hfc.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add u
      rw [projIcc_of_mem hT (Ioo_subset_Icc_self hr)] at hprim
      refine hprim.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds hr.1 hr.2) fun q hq ↦ ?_)
      dsimp only
      have hcongr : ∫ q' in (0 : ℝ)..q,
          F_u (projIcc 0 T hT q') (sensitivityMap φ_n (projIcc 0 T hT q') x u) =
          ∫ q' in (0 : ℝ)..q, F_u q' (sensitivityMap φ_n q' x u) :=
        intervalIntegral.integral_congr fun q' hq' ↦ by
          rw [projIcc_of_mem hT (uIcc_subset_Icc ⟨le_rfl, hT⟩ hq hq')]
      rw [hcongr, ← sensitivityMap_eq_integral hf_smooth hf_lip hT x u hq]
    have hΨu_cont : ContinuousOn (fun q ↦ Ψ q u) (Icc 0 T) :=
      (ContinuousLinearMap.apply ℝ E u).continuous.comp_continuousOn
        (ODE.continuousOn_nonautFlow ⟨le_rfl, hT⟩ hA_cont hA_lip (ContinuousLinearMap.id ℝ E))
    have hΨu0 : Ψ 0 u = u := by
      change ODE.nonautFlow A 0 T 0 (ContinuousLinearMap.id ℝ E) 0 u = u
      rw [ODE.nonautFlow_init A ⟨le_rfl, hT⟩, ContinuousLinearMap.id_apply]
    exact (ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩ hFu_cont hFu_lip hw_cont
      (by rw [sensitivityMap_zero f_cl hT x, ContinuousLinearMap.id_apply]) hw_deriv hs).trans
      (ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩ hFu_cont hFu_lip hΨu_cont hΨu0
        (fun r hr ↦ (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt r
          (ODE.hasDerivAt_nonautFlow ⟨le_rfl, hT⟩ hA_cont hA_lip (ContinuousLinearMap.id ℝ E) hr))
        hs).symm
  have hΨ_deriv : HasDerivAt Ψ (A τ (Ψ τ)) τ :=
    ODE.hasDerivAt_nonautFlow ⟨le_rfl, hT⟩ hA_cont hA_lip (ContinuousLinearMap.id ℝ E) hτ
  rw [← hsens_eq_Ψ τ (Ioo_subset_Icc_self hτ)] at hΨ_deriv
  dsimp only [φ_n, F] at hΨ_deriv hsens_eq_Ψ
  exact hΨ_deriv.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun s hs ↦ hsens_eq_Ψ s hs)

/-- **Chain Rule for Backup Barrier Along Closed-Loop Trajectories**:
chain rule derivative of `s ↦ h (φ_n τ (x s))` at `t` along `affineField f g u`. -/
theorem hasDerivAt_barrier_along_nominalFlow {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (τ t : ℝ)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : HasDerivAt x (affineField f g u (x t)) t)
    (hφ : DifferentiableAt ℝ (φ_n τ) (x t)) (hh : DifferentiableAt ℝ h (φ_n τ (x t))) :
    HasDerivAt (fun s ↦ h (φ_n τ (x s)))
      (fderiv ℝ h (φ_n τ (x t)) (sensitivityMap φ_n τ (x t) (affineField f g u (x t)))) t :=
  (hh.hasFDerivAt.comp (x t) hφ.hasFDerivAt).comp_hasDerivAt t hx

private lemma norm_sub_le_of_hasDerivAt_Ioo_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ γ' : ℝ → E} {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (hcont : ContinuousOn γ (Icc a b)) (hderiv : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s)
    (hbd : ∀ s ∈ Ioo a b, ‖γ' s‖ ≤ M) : ‖γ b - γ a‖ ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let ε : ℕ → ℝ := fun k ↦ (b - a) / ((k : ℝ) + 3)
    have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
    have hε_half : ∀ k, ε k < (b - a) / 2 := fun k ↦
      div_lt_div_of_pos_left (sub_pos.mpr hlt) two_pos
        (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
          fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
      simpa only [mul_zero] using (h1.const_mul (b - a)).congr fun k ↦ by dsimp [ε]; ring
    have hstep : ∀ k, ‖γ (b - ε k) - γ (a + ε k)‖ ≤ M * (b - a) := fun k ↦ by
      have hab1 : a + ε k ≤ b - ε k := by linarith [hε_half k]
      have hsub : Icc (a + ε k) (b - ε k) ⊆ Ioo a b := fun s hs ↦
        ⟨(lt_add_of_pos_right a (hε_pos k)).trans_le hs.1,
          hs.2.trans_lt (sub_lt_self b (hε_pos k))⟩
      have hmvt := (convex_Icc (a + ε k) (b - ε k)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hderiv s (hsub hs)).hasDerivWithinAt)
        (fun s hs ↦ hbd s (hsub hs)) ⟨hab1, le_rfl⟩ ⟨le_rfl, hab1⟩
      rw [norm_sub_rev, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab1)] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [hε_pos k]) hM)
    have hlim_a := (hcont a ⟨le_rfl, hab⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
        (Filter.Eventually.of_forall fun k ↦
          ⟨(lt_add_of_pos_right a (hε_pos k)).le, by linarith [hε_half k]⟩))
    have hlim_b := (hcont b ⟨hab, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [sub_zero] using tendsto_const_nhds.sub hε_lim)
        (Filter.Eventually.of_forall fun k ↦
          ⟨by linarith [hε_half k], (sub_lt_self b (hε_pos k)).le⟩))
    exact le_of_tendsto ((hlim_b.sub hlim_a).norm) (Filter.Eventually.of_forall hstep)

/-- **Discretized Backup Barrier Safety**: if `h` is `L_h`-Lipschitz on
`C_S`, `‖f_cl‖ ≤ M` on `C_S`, `(Δ / 2) * L_h * M ≤ ε_Δ` with `N * Δ = T`, and `ε_Δ ≤ h(φ_n(kΔ, x))`
for all `k ≤ N`, then `0 ≤ h (φ_n τ x)` for all `τ ∈ Icc 0 T`. -/
theorem nominal_discretization_safety {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {L_h : ℝ≥0} {C_S : Set E} (hh_lip : LipschitzOnWith L_h h C_S) {f_cl : E → E}
    {M : ℝ} (hf_bd : ∀ y ∈ C_S, ‖f_cl y‖ ≤ M) {Δ T ε_Δ : ℝ} {N : ℕ} (hNΔ : (N : ℝ) * Δ = T)
    (hΔ : 0 < Δ) (hε : (Δ / 2) * (L_h : ℝ) * M ≤ ε_Δ) {φ_n : ℝ → E → E} {x : E}
    (hφ_mem : ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S) (hφ_cont : ContinuousOn (fun τ ↦ φ_n τ x) (Icc 0 T))
    (hφ_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun s ↦ φ_n s x) (f_cl (φ_n τ x)) τ)
    (hgrid : ∀ k : ℕ, k ≤ N → ε_Δ ≤ h (φ_n ((k : ℝ) * Δ) x)) :
    ∀ τ ∈ Icc 0 T, 0 ≤ h (φ_n τ x) := by
  have hT : 0 ≤ T := hNΔ ▸ mul_nonneg (Nat.cast_nonneg N) hΔ.le
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hf_bd _ (hφ_mem 0 ⟨le_rfl, hT⟩))
  have hε_nn : 0 ≤ ε_Δ := (by positivity : 0 ≤ (Δ / 2) * (L_h : ℝ) * M).trans hε
  have hseg_abs : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ Δ / 2 →
      |h (φ_n a x) - h (φ_n b x)| ≤ ε_Δ := fun a b ha hab hbT hba ↦ by
    have hsub_Icc : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hbT⟩
    have hnorm_le := norm_sub_le_of_hasDerivAt_Ioo_le hab hM_nn (hφ_cont.mono hsub_Icc)
      (fun s hs ↦ hφ_deriv s ⟨ha.trans_lt hs.1, lt_of_lt_of_le hs.2 hbT⟩)
      (fun s hs ↦ hf_bd (φ_n s x) (hφ_mem s (hsub_Icc (Ioo_subset_Icc_self hs))))
    have hdist_h := hh_lip.dist_le_mul (φ_n a x) (hφ_mem a ⟨ha, hab.trans hbT⟩)
      (φ_n b x) (hφ_mem b ⟨ha.trans hab, hbT⟩)
    rw [Real.dist_eq, dist_comm, dist_eq_norm] at hdist_h
    exact (hdist_h.trans (mul_le_mul_of_nonneg_left hnorm_le (NNReal.coe_nonneg L_h))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hba hM_nn)
        (NNReal.coe_nonneg L_h)).trans ((by ring : (L_h : ℝ) * (M * (Δ / 2)) =
          (Δ / 2) * (L_h : ℝ) * M) ▸ hε))
  intro τ hτ
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have h0 := hgrid 0 le_rfl; simp only [Nat.cast_zero, zero_mul] at h0
    rw [le_antisymm ((by simpa using hNΔ.symm : T = 0) ▸ hτ.2) hτ.1]; linarith
  · set k : ℕ := min (Nat.floor (τ / Δ)) (N - 1)
    have hk_lt_N : k < N := Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos Nat.one_pos)
    have hk1_le_N : k + 1 ≤ N := Nat.succ_le_of_lt hk_lt_N
    set tk : ℝ := (k : ℝ) * Δ
    set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
    have htk_le_τ : tk ≤ τ := by
      rcases le_or_gt (Nat.floor (τ / Δ)) (N - 1) with hfl | hfl
      · rw [show tk = (Nat.floor (τ / Δ) : ℝ) * Δ by simp [tk, k, min_eq_left hfl]]
        exact (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hτ.1 hΔ.le))
      · rw [le_antisymm hτ.2 (hNΔ ▸ (le_div_iff₀ hΔ).mp
          ((Nat.cast_le.mpr (by omega : N ≤ Nat.floor (τ / Δ))).trans
            (Nat.floor_le (div_nonneg hτ.1 hΔ.le))))]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt_N.le) hΔ.le).trans hNΔ.le
    have hτ_le_tk1 : τ ≤ tk1 := by
      rcases le_or_gt (Nat.floor (τ / Δ)) (N - 1) with hfl | hfl
      · rw [show tk1 = ((Nat.floor (τ / Δ) : ℝ) + 1) * Δ by
          simp [tk1, k, min_eq_left hfl, Nat.cast_add, Nat.cast_one]]
        exact ((div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (τ / Δ))).le
      · rw [show tk1 = T by simp [tk1, (by have := min_eq_right hfl.le; omega : k + 1 = N), hNΔ]]
        exact hτ.2
    rcases le_total τ (tk + Δ / 2) with hhalf | hhalf
    · have h1 := (abs_le.mp (hseg_abs tk τ
        (mul_nonneg (Nat.cast_nonneg k) hΔ.le) htk_le_τ hτ.2 (by linarith))).2
      linarith [hgrid k hk_lt_N.le]
    · have h1 := (abs_le.mp (hseg_abs τ tk1 hτ.1 hτ_le_tk1
        (by rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_le_N) hΔ.le)
        (by have : tk1 = tk + Δ := by simp only [tk1, tk, Nat.cast_add, Nat.cast_one]; ring
            linarith))).1
      linarith [hgrid (k + 1) hk1_le_N]

end BackupInvariantSets

end Papers.arxiv_2409_07700
