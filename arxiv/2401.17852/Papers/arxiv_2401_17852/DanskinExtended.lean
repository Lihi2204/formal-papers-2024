module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.DanskinHullAndCompact
public import Papers.arxiv_2401_17852.LevelBoundedness
public import Papers.arxiv_2401_17852.PartialClarke

import Mathlib.Analysis.Convex.Continuous

/-!
# Extended Compact Danskin's Theorem and Smooth Non-Compact Danskin's Theorem

Extended compact Danskin's theorem for concave-in-`x` objectives,
compact local argmin-union localization (`exists_closedBall_isCompact_biUnion_bilevelArgminSet`),
and non-compact smooth Danskin's theorem.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2401_17852

/-! ### 3. Extended Compact Danskin's Theorem for Concave-in-`x` Objectives -/

section ExtendedCompactDanskinConcavity

/-- Pointwise infimum over a nonempty set `Y` preserves concavity on a convex set `Ω` whenever each
slice `y ↦ g (x, y)` is bounded below on `Y`. -/
theorem concaveOn_bilevelValueFun {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) {Y : Set F} (hY_ne : Y.Nonempty) {g : WithLp 2 (E × F) → ℝ}
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ Ω (fun x ↦ g (WithLp.toLp 2 (x, y))))
    (hbdd : ∀ x ∈ Ω, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    ConcaveOn ℝ Ω (bilevelValueFun Y g) := by
  refine ⟨hΩ, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ le_bilevelValueFun_of_forall hY_ne fun y hy ↦ ?_⟩
  have hc := (hconc y hy).2 hx₁ hx₂ ha hb hab; simp only [smul_eq_mul] at hc ⊢
  nlinarith [bilevelValueFun_le_of_mem (hbdd x₁ hx₁) hy,
    bilevelValueFun_le_of_mem (hbdd x₂ hx₂) hy]

/-- Global concavity of `bilevelValueFun Y g` on `Set.univ` when `Y` is nonempty and `g(·, y)` is
globally concave with `y ↦ g(x, y)` bounded below on `Y`. -/
theorem concaveOn_univ_bilevelValueFun {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    {Y : Set F} (hY_ne : Y.Nonempty) {g : WithLp 2 (E × F) → ℝ}
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ Set.univ (fun x ↦ g (WithLp.toLp 2 (x, y))))
    (hbdd : ∀ x : E, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    ConcaveOn ℝ Set.univ (bilevelValueFun Y g) :=
  concaveOn_bilevelValueFun convex_univ hY_ne hconc fun x _ ↦ hbdd x

end ExtendedCompactDanskinConcavity

section ExtendedCompactDanskinSubdiff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
private lemma secant_mono_forward_convexOn {Ω : Set E} {f : E → ℝ} (hf : ConvexOn ℝ Ω f)
    {x₀ v : E} (hx₀ : x₀ ∈ Ω) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hxt : x₀ + t • v ∈ Ω) :
    (f (x₀ + s • v) - f x₀) / s ≤ (f (x₀ + t • v) - f x₀) / t := by
  have ht : 0 < t := hs.trans_le hst
  have hcomb : x₀ + s • v = (1 - s / t) • x₀ + (s / t) • (x₀ + t • v) := by
    rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne']; abel
  have hcvx := hf.2 hx₀ hxt (sub_nonneg.2 ((div_le_one ht).2 hst)) (div_nonneg hs.le ht.le)
    (sub_add_cancel 1 (s / t))
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
  rw [div_le_iff₀ hs]
  calc f (x₀ + s • v) - f x₀ ≤ (s / t) * (f (x₀ + t • v) - f x₀) := by linarith
    _ = ((f (x₀ + t • v) - f x₀) / t) * s := by ring

private lemma convexOn_open_lipschitz_and_subgrad {Ω : Set E} (hΩ_open : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {φ : E → ℝ} (hφ : ConvexOn ℝ Ω φ) :
    (∃ K : ℝ, VariationalAnalysis.IsLocallyLipschitzWithAt K φ x₀) ∧
      ∀ u : E, u ∈ VariationalAnalysis.clarkeGradSubdiff φ x₀ ↔
        ∀ x' ∈ Ω, φ x₀ + ⟪u, x' - x₀⟫_ℝ ≤ φ x' := by
  have hc_on : ContinuousOn φ Ω := hΩ_open.interior_eq ▸ hφ.continuousOn_interior
  have hlipOn : LocallyLipschitzOn Ω φ :=
    ((hφ.continuousOn_tfae hΩ_open ⟨x₀, hx₀⟩).out 2 1).mp hc_on
  obtain ⟨K₀, U₀, hU₀_nhds, hK₀⟩ := hlipOn hx₀
  rw [nhdsWithin_eq_nhds.2 (hΩ_open.mem_nhds hx₀)] at hU₀_nhds
  have hlipAt : VariationalAnalysis.IsLocallyLipschitzWithAt (K₀ : ℝ) φ x₀ :=
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
      ⟨U₀, hU₀_nhds, hK₀⟩
  refine ⟨⟨K₀, hlipAt⟩, fun u ↦ ⟨fun hu x' hx' ↦ ?_, fun hall ↦ ?_⟩⟩
  · have hsec := toReal_clarkeDirDeriv_le_secant_of_convexOn_open hΩ_open hx₀ hlipAt hφ hc_on
      zero_lt_one (by rw [one_smul, add_sub_cancel]; exact hx')
    rw [one_smul, add_sub_cancel, div_one] at hsec
    have hin : ⟪u, x' - x₀⟫_ℝ ≤ (VariationalAnalysis.clarkeDirDeriv φ x₀ (x' - x₀)).toReal := by
      have h1 := VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.1 hu (x' - x₀)
      rwa [← hlipAt.coe_toReal_clarkeDirDeriv (x' - x₀), EReal.coe_le_coe_iff] at h1
    linarith
  · rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le]; intro d
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (⟪u, d⟫_ℝ : EReal) ≤ (((φ (x₀ + t • d) - φ x₀) / t : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_line_nhdsGT x₀ d).eventually (hΩ_open.mem_nhds hx₀)] with t ht hxt
      rw [EReal.coe_le_coe_iff, le_div_iff₀ ht]
      have h := hall (x₀ + t • d) hxt
      rw [add_sub_cancel_left, real_inner_smul_right, mul_comm] at h; linarith
    exact (ereal_le_limsup_of_eventually_le hev).trans (slice_limsup_le_clarkeDirDeriv φ x₀ d)

/-- **Extended Compact Danskin's Theorem** on an open convex set `Ω`: for nonempty compact
`Y : Set F`, `x₀ ∈ Ω`, `g` continuous on `Ω ×ˢ Y`, and `g(·, y)` concave on `Ω` for every `y ∈ Y`,
`bilevelValueFun Y g` is concave on `Ω` and its Clarke subdifferential at `x₀` equals
`danskinSubdiffHull Y g x₀`. -/
theorem concaveOn_and_clarkeGradSubdiff_bilevelValueFun_eq_of_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ Ω (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    ConcaveOn ℝ Ω (bilevelValueFun Y g) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  have hS_Ω : ∀ x ∈ Ω, (bilevelArgminSet Y g x).Nonempty ∧ IsCompact (bilevelArgminSet Y g x) :=
    fun x hx ↦ nonempty_and_isCompact_bilevelArgminSet_of_isCompact hY_ne hY_comp
      (continuousOn_slice_y hg_cont hx)
  have hv_conc := concaveOn_bilevelValueFun hΩ_conv hY_ne hconc
    fun x hx ↦ bddBelow_image_of_nonempty_bilevelArgminSet (hS_Ω x hx).1
  refine ⟨hv_conc, ?_⟩
  let V : E → ℝ := -bilevelValueFun Y g; let h : F → E → ℝ := fun y x ↦ -g (WithLp.toLp 2 (x, y))
  have hV_conv : ConvexOn ℝ Ω V := hv_conc.neg
  have hh_conv : ∀ y ∈ Y, ConvexOn ℝ Ω (h y) := fun y hy ↦ (hconc y hy).neg
  obtain ⟨⟨KV, hKV_lip⟩, hV_sub⟩ := convexOn_open_lipschitz_and_subgrad hΩ_open hx₀ hV_conv
  have husc := isSetUpperSemicontinuousOn_partialClarkeGradX_of_isWeaklyConcaveOn (ρ := 0) hΩ_open
    hg_cont fun y hy ↦ by rw [NonsmoothOptimization.isWeaklyConcaveOn_iff]; simpa using hh_conv y hy
  have hslice_lip : ∀ y ∈ bilevelArgminSet Y g x₀,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x₀ :=
    fun y hy ↦ by
      obtain ⟨⟨Ky, hKy⟩, _⟩ := convexOn_open_lipschitz_and_subgrad hΩ_open hx₀
        (hh_conv y (mem_bilevelArgminSet_iff.1 hy).1)
      exact (show (fun x' ↦ g (WithLp.toLp 2 (x', y))) = -h y from
        funext fun _ ↦ (neg_neg _).symm) ▸ ⟨Ky, hKy.neg⟩
  have hclosed := isClosed_danskinSubdiffHull hx₀ (hS_Ω x₀ hx₀).2 husc hslice_lip
  refine Subset.antisymm (fun ξ₀ hξ₀ ↦ ?_) ?_
  · refine mem_danskinSubdiffHull_of_forall_inner_le hclosed fun d ↦ ?_; set w : E := -d
    have hneg_mem : -ξ₀ ∈ VariationalAnalysis.clarkeGradSubdiff V x₀ := by
      dsimp only [V]; rwa [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]
    have hξ_le_V : ⟪ξ₀, d⟫_ℝ ≤ (VariationalAnalysis.clarkeDirDeriv V x₀ w).toReal := by
      have h1 := VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.1 hneg_mem w
      rw [← hKV_lip.coe_toReal_clarkeDirDeriv w, EReal.coe_le_coe_iff] at h1; simpa [w] using h1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hΩ_open x₀ hx₀
    let δ : ℝ := r / (2 * (‖w‖ + 1)); have hδ_pos : 0 < δ := by positivity
    have hstep_Ω : ∀ s : ℝ, 0 ≤ s → s ≤ δ → x₀ + s • w ∈ Ω := fun s hs0 hsδ ↦ hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
      have h1 : δ * ‖w‖ < r := by
        dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg w]
      exact (mul_le_mul_of_nonneg_right hsδ (norm_nonneg w)).trans_lt h1
    let t : ℕ → ℝ := fun k ↦ δ / ((k : ℝ) + 1)
    have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
    have ht_lim_gt : Tendsto t atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall ht_pos⟩
      rw [show t = fun k : ℕ ↦ δ * (1 / ((k : ℝ) + 1)) from funext fun _ ↦ div_eq_mul_one_div _ _]
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hV_seq : Tendsto (fun k ↦ (V (x₀ + t k • w) - V x₀) / t k) atTop
        (𝓝 ((VariationalAnalysis.clarkeDirDeriv V x₀ w).toReal)) :=
      (VariationalAnalysis.hasRightDirDerivAt_iff.1
        ((isClarkeRegularAt_of_convexOn hΩ_open hx₀ hV_conv).hasRightDirDerivAt_toReal w)).comp
          ht_lim_gt
    choose y hy_min using fun k ↦ (hS_Ω (x₀ + t k • w) (hstep_Ω (t k) (ht_pos k).le
      (div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])))).1
    obtain ⟨y₀, hy₀Y, φ, hφ, hy_lim⟩ := hY_comp.tendsto_subseq
      fun k ↦ (mem_bilevelArgminSet_iff.1 (hy_min k)).1
    have hy₀_min : y₀ ∈ bilevelArgminSet Y g x₀ :=
      mem_bilevelArgminSet_of_tendsto_isCompact hg_cont hx₀ hy₀Y
        (fun j ↦ hstep_Ω (t (φ j)) (ht_pos (φ j)).le
          (div_le_self hδ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (φ j)])))
        ((tendsto_line_nhdsGT x₀ w).comp (ht_lim_gt.comp hφ.tendsto_atTop))
        hy_lim (fun j ↦ hy_min (φ j))
    have hsec_bound : ∀ t₀ ∈ Ioo (0 : ℝ) δ, (VariationalAnalysis.clarkeDirDeriv V x₀ w).toReal ≤
        (h y₀ (x₀ + t₀ • w) - h y₀ x₀) / t₀ := fun t₀ ⟨ht₀_pos, ht₀_lt⟩ ↦ by
      have hxt₀_Ω : x₀ + t₀ • w ∈ Ω := hstep_Ω t₀ ht₀_pos.le ht₀_lt.le
      have hc1 := (tendsto_uncurry_within hg_cont hxt₀_Ω hy₀Y (fun _ ↦ hxt₀_Ω)
        (fun j ↦ (mem_bilevelArgminSet_iff.1 (hy_min (φ j))).1) tendsto_const_nhds hy_lim).neg
      have hc2 := (tendsto_uncurry_within hg_cont hx₀ hy₀Y (fun _ ↦ hx₀)
        (fun j ↦ (mem_bilevelArgminSet_iff.1 (hy_min (φ j))).1) tendsto_const_nhds hy_lim).neg
      refine le_of_tendsto_of_tendsto (hV_seq.comp hφ.tendsto_atTop) ((hc1.sub hc2).div_const t₀) ?_
      filter_upwards [((ht_lim_gt.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop).eventually
        (Iic_mem_nhds ht₀_pos)] with j hj_le
      have hv_step := bilevelValueFun_eq_of_mem_bilevelArgminSet (hy_min (φ j))
      have hv_x₀ := bilevelValueFun_le_of_mem
        (bddBelow_image_of_nonempty_bilevelArgminSet (hS_Ω x₀ hx₀).1)
        (mem_bilevelArgminSet_iff.1 (hy_min (φ j))).1
      have h1 : (V (x₀ + t (φ j) • w) - V x₀) / t (φ j) ≤
          (h (y (φ j)) (x₀ + t (φ j) • w) - h (y (φ j)) x₀) / t (φ j) := by
        dsimp only [V, h, Pi.neg_apply]
        exact div_le_div_of_nonneg_right (by linarith) (ht_pos (φ j)).le
      exact h1.trans (secant_mono_forward_convexOn
        (hh_conv _ (mem_bilevelArgminSet_iff.1 (hy_min (φ j))).1) hx₀
        (ht_pos (φ j)) hj_le hxt₀_Ω)
    have hV_le_h : (VariationalAnalysis.clarkeDirDeriv V x₀ w).toReal ≤
        (VariationalAnalysis.clarkeDirDeriv (h y₀) x₀ w).toReal := by
      refine ge_of_tendsto (VariationalAnalysis.hasRightDirDerivAt_iff.1
        ((isClarkeRegularAt_of_convexOn hΩ_open hx₀
          (hh_conv y₀ hy₀Y)).hasRightDirDerivAt_toReal w)) ?_
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t₀ ht₀
      exact hsec_bound t₀ ht₀
    obtain ⟨⟨Ky₀, hKy₀⟩, _⟩ := convexOn_open_lipschitz_and_subgrad hΩ_open hx₀ (hh_conv y₀ hy₀Y)
    obtain ⟨u, hu_mem, hu_eq⟩ := hKy₀.exists_mem_clarkeGradSubdiff_inner_eq w
    have hζ_mem : -u ∈ partialClarkeGradX g x₀ y₀ := by
      rw [mem_partialClarkeGradX_iff, show (fun x' ↦ g (WithLp.toLp 2 (x', y₀))) = -h y₀ from
        funext fun _ ↦ (neg_neg _).symm, VariationalAnalysis.clarkeGradSubdiff_neg,
        Set.mem_neg, neg_neg]; exact hu_mem
    refine ⟨y₀, hy₀_min, -u, hζ_mem, ?_⟩
    have hneg_inner : ⟪-u, d⟫_ℝ = ⟪u, w⟫_ℝ := by simp [w]
    linarith [show ⟪u, w⟫_ℝ = (VariationalAnalysis.clarkeDirDeriv (h y₀) x₀ w).toReal by
      rw [← hu_eq, EReal.toReal_coe]]
  · rw [danskinSubdiffHull_subset_iff (VariationalAnalysis.convex_clarkeGradSubdiff _ x₀)]
    intro y hy ξ hξ
    obtain ⟨_, hh_sub⟩ := convexOn_open_lipschitz_and_subgrad hΩ_open hx₀
      (hh_conv y (mem_bilevelArgminSet_iff.1 hy).1)
    have hneg_h : -ξ ∈ VariationalAnalysis.clarkeGradSubdiff (h y) x₀ := by
      rw [show h y = -fun x' ↦ g (WithLp.toLp 2 (x', y)) from rfl,
        VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]
      exact mem_partialClarkeGradX_iff.1 hξ
    have hneg_V : -ξ ∈ VariationalAnalysis.clarkeGradSubdiff V x₀ :=
      (hV_sub (-ξ)).2 fun x' hx' ↦ by
        have hv₀ := bilevelValueFun_eq_of_mem_bilevelArgminSet hy
        have hv' := bilevelValueFun_le_of_mem
          (bddBelow_image_of_nonempty_bilevelArgminSet (hS_Ω x' hx').1)
          (mem_bilevelArgminSet_iff.1 hy).1
        have h1 := (hh_sub (-ξ)).1 hneg_h x' hx'
        dsimp only [V, h, Pi.neg_apply] at h1 ⊢; linarith
    dsimp only [V] at hneg_V
    rwa [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg, neg_neg] at hneg_V

/-- Direct Clarke subdifferential equality for `bilevelValueFun Y g` under compact `Y` and
concavity in `x` on open convex `Ω`. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_of_concaveOn_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ Ω (fun x ↦ g (WithLp.toLp 2 (x, y)))) :
    VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ = danskinSubdiffHull Y g x₀ :=
  (concaveOn_and_clarkeGradSubdiff_bilevelValueFun_eq_of_isCompact
    hY_ne hY_comp hΩ_open hΩ_conv hx₀ hg_cont hconc).2

/-- Global-concavity Extended Compact Danskin's Theorem: if `Y` is nonempty and compact, `g` is
continuous on `Ω ×ˢ Y` for a neighborhood `Ω ∈ 𝓝 x₀`, `g(·, y)` is globally concave on `E`, and
`y ↦ g(x, y)` is bounded below on `Y` for every `x : E`, then `bilevelValueFun Y g` is globally
concave on `E` and `clarkeGradSubdiff (bilevelValueFun Y g) x₀ = danskinSubdiffHull Y g x₀`. -/
theorem concaveOn_univ_and_clarkeGradSubdiff_bilevelValueFun_eq_of_isCompact
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y) {Ω : Set E} {x₀ : E} (hΩ : Ω ∈ 𝓝 x₀)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    (hconc : ∀ y ∈ Y, ConcaveOn ℝ Set.univ (fun x ↦ g (WithLp.toLp 2 (x, y))))
    (hbdd : ∀ x : E, BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    ConcaveOn ℝ Set.univ (bilevelValueFun Y g) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hΩ
  exact ⟨concaveOn_univ_bilevelValueFun hY_ne hconc hbdd,
    clarkeGradSubdiff_bilevelValueFun_eq_of_concaveOn_isCompact hY_ne hY_comp Metric.isOpen_ball
      (convex_ball x₀ r) (Metric.mem_ball_self hr_pos)
      (hg_cont.mono (image_mono (prod_mono hr_sub Subset.rfl)))
      fun y hy ↦ (hconc y hy).subset (subset_univ _) (convex_ball x₀ r)⟩

end ExtendedCompactDanskinSubdiff

/-! ### 4. Compact Local Argmin-Union Reduction and Non-Compact Smooth Danskin -/

section NoncompactReductionAndSmoothDanskin

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Compact local argmin-union localization**: for nonempty closed `Y : Set F`, open `Ω : Set E`
with `x₀ ∈ Ω`, `g` continuous on `Ω ×ˢ Y`, and `IsLevelBoundedOn Y g`, there exists `α > 0` with
`Metric.closedBall x₀ α ⊆ Ω` such that `Ŷ = ⋃ x ∈ Metric.closedBall x₀ α, bilevelArgminSet Y g x`
is nonempty, contained in `Y`, and compact, with `bilevelArgminSet Ŷ g x = bilevelArgminSet Y g x`
and `bilevelValueFun Ŷ g x = bilevelValueFun Y g x` for all `x ∈ Metric.closedBall x₀ α`. -/
theorem exists_closedBall_isCompact_biUnion_bilevelArgminSet
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {g : WithLp 2 (E × F) → ℝ}
    (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y))) (hlb : IsLevelBoundedOn Y g) :
    ∃ α > 0, Metric.closedBall x₀ α ⊆ Ω ∧
      let Yhat : Set F := ⋃ x ∈ Metric.closedBall x₀ α, bilevelArgminSet Y g x
      Yhat.Nonempty ∧ Yhat ⊆ Y ∧ IsCompact Yhat ∧ ∀ x ∈ Metric.closedBall x₀ α,
        bilevelArgminSet Yhat g x = bilevelArgminSet Y g x ∧
          bilevelValueFun Yhat g x = bilevelValueFun Y g x := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  let r₁ : ℝ := r₀ / 2; have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hcball₁_Ω : Metric.closedBall x₀ r₁ ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have ⟨y_ref, hy_ref⟩ := hY_ne
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall x₀ r₁).exists_isMaxOn
    ⟨x₀, Metric.mem_closedBall_self hr₁_pos.le⟩
    (hg_cont.comp (continuous_toLp_prod.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun x hx ↦ ⟨(x, y_ref), ⟨hcball₁_Ω hx, hy_ref⟩, rfl⟩)
  obtain ⟨V, hV, R, hR⟩ := isLevelBoundedOn_iff_exists_norm_le.1 hlb x₀
    (g (WithLp.toLp 2 (x_max, y_ref)))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.1 hV
  let α : ℝ := min r₁ (r₂ / 2); have hα_pos : 0 < α := lt_min hr₁_pos (half_pos hr₂_pos)
  have hcball_r₁ : Metric.closedBall x₀ α ⊆ Metric.closedBall x₀ r₁ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hcball_Ω : Metric.closedBall x₀ α ⊆ Ω := hcball_r₁.trans hcball₁_Ω
  have hcball_V : Metric.closedBall x₀ α ⊆ V :=
    ((Metric.closedBall_subset_closedBall (min_le_right _ _)).trans
      (Metric.closedBall_subset_ball (half_lt_self hr₂_pos))).trans hr₂_sub
  refine ⟨α, hα_pos, hcball_Ω, ?_⟩; dsimp only
  set B := Metric.closedBall x₀ α; set Yhat : Set F := ⋃ x ∈ B, bilevelArgminSet Y g x
  have hS_ne : ∀ x ∈ B, (bilevelArgminSet Y g x).Nonempty := fun x hx ↦
    (nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn
      hY_ne hY_closed hg_cont hlb (hcball_Ω hx)).1
  have hYhat_ne : Yhat.Nonempty :=
    let ⟨y₀, hy₀⟩ := hS_ne x₀ (Metric.mem_closedBall_self hα_pos.le)
    ⟨y₀, mem_iUnion₂.2 ⟨x₀, Metric.mem_closedBall_self hα_pos.le, hy₀⟩⟩
  have hYhat_sub : Yhat ⊆ Y := iUnion₂_subset fun _ _ ↦ bilevelArgminSet_subset Y g _
  have hYhat_ball : Yhat ⊆ Metric.closedBall (0 : F) R := fun y hy ↦ by
    obtain ⟨x, hxB, hy_min⟩ := mem_iUnion₂.1 hy; rw [Metric.mem_closedBall, dist_zero_right]
    have hy_mem := mem_bilevelArgminSet_iff.1 hy_min
    exact hR x (hcball_V hxB) y hy_mem.1 ((hy_mem.2 hy_ref).trans (hx_max (hcball_r₁ hxB)))
  have hYhat_closed : IsClosed Yhat := by
    rw [← isSeqClosed_iff_isClosed]; intro y y_lim hy_mem hy_tend
    choose x hxB hyx using fun k ↦ mem_iUnion₂.1 (hy_mem k)
    obtain ⟨x_lim, hx_limB, φ, hφ, hx_tend⟩ := (isCompact_closedBall x₀ α).tendsto_subseq hxB
    exact mem_iUnion₂.2 ⟨x_lim, hx_limB, mem_bilevelArgminSet_of_tendsto_isCompact hg_cont
      (hcball_Ω hx_limB) (hY_closed.mem_of_tendsto hy_tend
        (Eventually.of_forall fun k ↦ (mem_bilevelArgminSet_iff.1 (hyx k)).1))
      (fun j ↦ hcball_Ω (hxB (φ j))) hx_tend (hy_tend.comp hφ.tendsto_atTop) fun j ↦ hyx (φ j)⟩
  refine ⟨hYhat_ne, hYhat_sub,
    (isCompact_closedBall (0 : F) R).of_isClosed_subset hYhat_closed hYhat_ball, fun x hxB ↦ ?_⟩
  obtain ⟨y_opt, hy_opt⟩ := hS_ne x hxB
  have hy_opt_hat : y_opt ∈ Yhat := mem_iUnion₂.2 ⟨x, hxB, hy_opt⟩
  have harg_eq : bilevelArgminSet Yhat g x = bilevelArgminSet Y g x := by
    ext y; simp only [mem_bilevelArgminSet_iff]
    exact ⟨fun ⟨hy_hat, hmin_hat⟩ ↦ ⟨hYhat_sub hy_hat, fun y' hy' ↦
        (hmin_hat hy_opt_hat).trans ((mem_bilevelArgminSet_iff.1 hy_opt).2 hy')⟩,
      fun ⟨hyY, hminY⟩ ↦ ⟨mem_iUnion₂.2 ⟨x, hxB, mem_bilevelArgminSet_iff.2 ⟨hyY, hminY⟩⟩,
        fun y' hy' ↦ hminY (hYhat_sub hy')⟩⟩
  exact ⟨harg_eq, (bilevelValueFun_eq_of_mem_bilevelArgminSet (harg_eq.symm ▸ hy_opt)).trans
    (bilevelValueFun_eq_of_mem_bilevelArgminSet hy_opt).symm⟩

/-- **Non-Compact Danskin's Theorem**: for nonempty closed `Y : Set F`, `IsLevelBoundedOn Y g`,
open `Ω : Set E` with `x₀ ∈ Ω`, `g` continuous on `Ω ×ˢ Y`, and jointly continuous partial
`x`-gradient `gx` on `Ω ×ˢ Y`, `bilevelValueFun Y g` is locally Lipschitz at `x₀`,
`-bilevelValueFun Y g` is Clarke regular near `x₀` with right directional derivative
`sInf_{y ∈ S(x₀)} ⟪gx x₀ y, d⟫_ℝ`, and its Clarke subdifferential at `x₀` equals
`convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀)` and `danskinSubdiffHull Y g x₀`. -/
theorem danskin_noncompact_of_hasGradientAt
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {g : WithLp 2 (E × F) → ℝ}
    (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y))) (hlb : IsLevelBoundedOn Y g)
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) :
    VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) x₀ ∧
      (∀ᶠ x in 𝓝 x₀, IsClarkeRegularAt (-bilevelValueFun Y g) x) ∧
      (∀ d : E, VariationalAnalysis.HasRightDirDerivAt (bilevelValueFun Y g) x₀ d
        (sInf ((fun y ↦ ⟪gx x₀ y, d⟫_ℝ) '' bilevelArgminSet Y g x₀))) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀) ∧
      VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
        danskinSubdiffHull Y g x₀ := by
  obtain ⟨α, hα_pos, hcball_Ω, hYhat_ne, hYhat_sub, hYhat_comp, hloc⟩ :=
    exists_closedBall_isCompact_biUnion_bilevelArgminSet hY_ne hY_closed hΩ hx₀ hg_cont hlb
  set Yhat : Set F := ⋃ x ∈ Metric.closedBall x₀ α, bilevelArgminSet Y g x
  set U : Set E := Metric.ball x₀ α; have hU_open : IsOpen U := Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := Metric.mem_ball_self hα_pos
  have hU_cball : U ⊆ Metric.closedBall x₀ α := Metric.ball_subset_closedBall
  have hU_Ω : U ⊆ Ω := hU_cball.trans hcball_Ω
  have hg_cont' := hg_cont.mono (image_mono (prod_mono hU_Ω hYhat_sub))
  have hgx_cont' := hgx_cont.mono (prod_mono hU_Ω hYhat_sub)
  obtain ⟨hlip_hat, hR_hat, _, hsub_conv_hat, hsub_hull_hat⟩ :=
    danskin_compact_of_hasGradientAt hYhat_ne hYhat_comp hU_open hg_cont'
      (fun x hx y hy ↦ hgrad x (hU_Ω hx) y (hYhat_sub hy)) hgx_cont' hx₀U
  have hev_eq : bilevelValueFun Yhat g =ᶠ[𝓝 x₀] bilevelValueFun Y g :=
    Filter.Eventually.mono (hU_open.mem_nhds hx₀U) fun x hx ↦ (hloc x (hU_cball hx)).2
  have harg_x₀ := (hloc x₀ (hU_cball hx₀U)).1
  have hhull_x₀ : danskinSubdiffHull Yhat g x₀ = danskinSubdiffHull Y g x₀ :=
    danskinSubdiffHull_eq_of_bilevelArgminSet_eq harg_x₀
  have hev_reg : ∀ᶠ x in 𝓝 x₀, IsClarkeRegularAt (-bilevelValueFun Y g) x := by
    filter_upwards [hU_open.mem_nhds hx₀U] with x hx
    have hev_x : (-bilevelValueFun Yhat g) =ᶠ[𝓝 x] (-bilevelValueFun Y g) :=
      Filter.Eventually.mono (hU_open.mem_nhds hx) fun z hz ↦
        congrArg Neg.neg (hloc z (hU_cball hz)).2
    exact (isClarkeRegularAt_congr_nhds hev_x).1
      (hasRightDirDerivAt_and_isClarkeRegularAt_neg_bilevelValueFun_of_isCompact
        hYhat_ne hYhat_comp hU_open hg_cont'
        (fun x hx y hy ↦ hgrad x (hU_Ω hx) y (hYhat_sub hy)) hgx_cont' hx).2
  refine ⟨isLocallyLipschitzAt_congr_nhds hev_eq (hlip_hat x₀ hx₀U), hev_reg, fun d ↦ ?_, ?_, ?_⟩
  · rw [← harg_x₀]; exact (hasRightDirDerivAt_congr_nhds hev_eq).1 (hR_hat x₀ hx₀U d)
  · rw [← clarkeGradSubdiff_congr_nhds hev_eq, hsub_conv_hat, harg_x₀]
  · rw [← clarkeGradSubdiff_congr_nhds hev_eq, hsub_hull_hat, hhull_x₀]

/-- Standalone Clarke subdifferential formula for `bilevelValueFun Y g` in the non-compact smooth
setting under `IsLevelBoundedOn Y g`. -/
theorem clarkeGradSubdiff_bilevelValueFun_eq_of_hasGradientAt_isLevelBoundedOn
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {g : WithLp 2 (E × F) → ℝ}
    (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y))) (hlb : IsLevelBoundedOn Y g)
    {gx : E → F → E}
    (hgrad : ∀ x ∈ Ω, ∀ y ∈ Y, HasGradientAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) (gx x y) x)
    (hgx_cont : ContinuousOn (fun p : E × F ↦ gx p.1 p.2) (Ω ×ˢ Y)) :
    VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) x₀ =
      convexHull ℝ ((fun y ↦ gx x₀ y) '' bilevelArgminSet Y g x₀) :=
  (danskin_noncompact_of_hasGradientAt hY_ne hY_closed hΩ hx₀ hg_cont hlb hgrad hgx_cont).2.2.2.1

end NoncompactReductionAndSmoothDanskin

end Papers.arxiv_2401_17852
