module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Zappala, "Projection Methods for Operator Learning and Universal Approximation",
arXiv:2406.12264 (arXiv:2406.12264v5), https://arxiv.org/abs/2406.12264.
Original paper copyright (c) 2026 Emanuele Zappala, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2406_12264.GalerkinFixedPoint

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Galerkin Fixed-Point Convergence and Legendre `L²([-1, 1])` Witness

Formalizes Section 5 (`\label{sec:Fixed_Point}`, lines 487–513) of `arXiv:2406.12264v5` on
`Papers.arxiv_2406_12264.GalerkinFixedPoint`:

- **Theorem 5.3, Part 1** (`PaperGalerkinDegHypothesis`, lines 493–499):
  `eventually_norm_proj_sub_lt_of_isCompact`,
  `eventually_exists_galerkinFixedPoint_in_closedBall_of_degHypothesis`,
  `tendsto_galerkinFixedPoint_of_degHypothesis`,
  `exists_galerkinFixedPoint_and_tendsto_of_degHypothesis`.
- **Theorem 5.3, Part 2** (`LocalGalerkinHypothesis`, lines 498–509):
  `existsUnique_galerkinFixedPoint_nhds_and_tendsto` (Banach quasi-optimal rate),
  `isCompactOperator_adjoint_of_isCompactOperator`,
  `tendsto_opNorm_proj_comp_sub_proj_comp_proj_of_isSelfAdjoint`,
  `existsUnique_galerkinFixedPoint_hilbert_one_add_eps` (Hilbert `(1 + ε n)` rate).
- **Legendre `L²([-1, 1])` & Hammerstein (`Remark 5.2`, lines 487–491, 511–513)**:
  `legendreUnitL2`, `legendreUnitL2_inner_eq`, `orthonormal_legendreUnitL2`,
  `norm_legendreUnitL2`, `legendreGalerkinScheme`, `isSelfAdjoint_legendreGalerkinScheme_proj`,
  `hammersteinOp`, `hammersteinOp_def`, `hammersteinOp_apply`,
  `exists_hammerstein_nonlinear_galerkin_witness`.
-/

public section

open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace
open Filter MeasureTheory PaperLib Topology

namespace Papers.arxiv_2406_12264

section DegreeGalerkinConvergence

/-- Uniform convergence `S.proj n y → y` on compact subsets (`Theorem 5.3`, Part 1). -/
theorem eventually_norm_proj_sub_lt_of_isCompact {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (S : GalerkinProjectionScheme X) {K : Set X} (hK : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y ∈ K, ‖S.proj n y - y‖ < δ := by
  set η : ℝ := δ / (2 * (S.bound + 1))
  have hB1 : 0 < S.bound + 1 := by linarith [S.bound_pos]
  have hη : 0 < η := by positivity
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded η hη
  have hev : ∀ᶠ n : ℕ in atTop, ∀ a ∈ t, dist (S.proj n a) a < δ / 2 :=
    ht_fin.eventually_all.mpr fun a _ ↦
      (S.tendsto_proj a).eventually (Metric.ball_mem_nhds a (half_pos hδ))
  filter_upwards [hev] with n hn y hyK
  obtain ⟨a, ha_mem⟩ := Set.mem_iUnion.mp (ht hyK)
  obtain ⟨hat, ha_ball⟩ := Set.mem_iUnion.mp ha_mem
  have hya : ‖y - a‖ < η := by simpa only [Metric.mem_ball, dist_eq_norm] using ha_ball
  have hpa : ‖S.proj n a - a‖ < δ / 2 := by simpa only [dist_eq_norm] using hn a hat
  have hdecomp : S.proj n y - y = S.proj n (y - a) + (S.proj n a - a) + (a - y) := by
    rw [map_sub]
    abel
  have hp_ya : ‖S.proj n (y - a)‖ ≤ S.bound * ‖y - a‖ :=
    ((S.proj n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.norm_proj_le n) (norm_nonneg _))
  have hlt1 : (S.bound + 1) * ‖y - a‖ < (S.bound + 1) * η := mul_lt_mul_of_pos_left hya hB1
  have heq : (S.bound + 1) * η + δ / 2 = δ := by
    dsimp [η]
    field_simp [hB1.ne']
    ring
  calc
    ‖S.proj n y - y‖
      = ‖S.proj n (y - a) + (S.proj n a - a) + (a - y)‖ := by rw [hdecomp]
    _ ≤ ‖S.proj n (y - a) + (S.proj n a - a)‖ + ‖a - y‖ := norm_add_le _ _
    _ ≤ ‖S.proj n (y - a)‖ + ‖S.proj n a - a‖ + ‖y - a‖ := by
        rw [norm_sub_rev a y]
        gcongr
        exact norm_add_le _ _
    _ ≤ S.bound * ‖y - a‖ + ‖S.proj n a - a‖ + ‖y - a‖ := by gcongr
    _ = (S.bound + 1) * ‖y - a‖ + ‖S.proj n a - a‖ := by ring
    _ < (S.bound + 1) * η + δ / 2 := add_lt_add hlt1 hpa
    _ = δ := heq

private lemma isCompact_closure_add_image_closedBall {X : Type*} [NormedAddCommGroup X]
    {T : X → X} (hT : IsCompletelyContinuousOp T) (f xStar : X) (r : ℝ) :
    IsCompact (closure ((fun x ↦ T x + f) '' Metric.closedBall xStar r)) := by
  have hK0 : IsCompact (closure (T '' Metric.closedBall xStar r)) :=
    ((isCompletelyContinuousOp_iff T).mp hT).2 _ Metric.isBounded_closedBall
  let shift : X → X := fun y ↦ y + f
  have hshift_cont : Continuous shift := continuous_id.add continuous_const
  have hK1 : IsCompact (shift '' closure (T '' Metric.closedBall xStar r)) :=
    hK0.image hshift_cont
  refine hK1.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK1.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨T x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

/-- **Theorem 5.3, Part 1 (existence in small balls)**: under
`PaperGalerkinDegHypothesis` alone, for any closed ball around `xStar` inside `U`, the projected
Galerkin equation admits a solution in `Metric.ball xStar r` for large `n`. -/
theorem eventually_exists_galerkinFixedPoint_in_closedBall_of_degHypothesis {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X → X} {f : X} {U : Set X}
    (S : GalerkinProjectionScheme X) (hdeg : PaperGalerkinDegHypothesis T f U)
    {xStar : X} (hxStar : xStar ∈ U ∧ IsOperatorFixedPoint T f xStar)
    {r : ℝ} (hr : 0 < r) (hrU : Metric.closedBall xStar r ⊆ U) :
    ∀ᶠ n in atTop, ∃ x_n ∈ Metric.ball xStar r, IsProjectedFixedPoint (S.proj n) T f x_n := by
  let g : X → X := fun x ↦ T x + f
  let B : Set X := Metric.ball xStar r
  obtain ⟨hTcc, _, _, ⟨w, _, hw_uniq⟩, hidxU⟩ := (paperGalerkinDegHypothesis_iff T f U).mp hdeg
  have hadmU : Dynamics.IsCompactAdmissibleOn g U := by
    by_contra hnot
    exact hidxU (Dynamics.leraySchauderIndex_of_not_isCompactAdmissibleOn hnot)
  have huniq : ∀ y ∈ U, IsOperatorFixedPoint T f y → y = xStar := by
    have hwx : xStar = w := hw_uniq xStar hxStar
    intro y hyU hyfix
    exact (hw_uniq y ⟨hyU, hyfix⟩).trans hwx.symm
  have hBU : B ⊆ U := Metric.ball_subset_closedBall.trans hrU
  have hfixB : {x ∈ U | g x = x} ⊆ B := fun x ⟨hxU, hgx⟩ ↦ by
    have hxeq : x = xStar := huniq x hxU ((isOperatorFixedPoint_iff T f x).mpr hgx)
    rw [hxeq]
    exact Metric.mem_ball_self hr
  have hidxB_ne : Dynamics.leraySchauderIndex g B ≠ 0 := by
    rw [← Dynamics.leraySchauderIndex_excision hadmU Metric.isOpen_ball hBU hfixB]
    exact hidxU
  have hS_sub : Metric.sphere xStar r ⊆ U := Metric.sphere_subset_closedBall.trans hrU
  have hS_ne : ∀ x ∈ Metric.sphere xStar r, g x ≠ x := fun x hx_sph hgx ↦ by
    have hxeq : x = xStar := huniq x (hS_sub hx_sph) ((isOperatorFixedPoint_iff T f x).mpr hgx)
    rw [hxeq, Metric.mem_sphere, dist_self] at hx_sph
    exact hr.ne hx_sph
  obtain ⟨ε, hε, hε_low⟩ :=
    Dynamics.exists_displacement_lower_bound hadmU Metric.isClosed_sphere hS_sub hS_ne
  let K : Set X := closure (g '' Metric.closedBall xStar r)
  have hK : IsCompact K := isCompact_closure_add_image_closedBall hTcc f xStar r
  have hg_cont : Continuous g := ((isCompletelyContinuousOp_iff T).mp hTcc).1.add continuous_const
  filter_upwards [eventually_norm_proj_sub_lt_of_isCompact S hK hε] with n hn
  let H_n : ℝ → X → X := fun t x ↦ (1 - t) • g x + t • S.proj n (g x)
  let φ : ℝ × X → X := fun p ↦ (1 - p.1) • p.2 + p.1 • S.proj n p.2
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub continuous_fst).smul continuous_snd).add
      (continuous_fst.smul ((S.proj n).continuous.comp continuous_snd))
  let K_img : Set X := φ '' (Set.Icc (0 : ℝ) 1 ×ˢ K)
  have hK_img : IsCompact K_img := (isCompact_Icc.prod hK).image hφ_cont
  have hHn_cont : Continuous (fun p : ℝ × X ↦ H_n p.1 p.2) :=
    ((continuous_const.sub continuous_fst).smul (hg_cont.comp continuous_snd)).add
      (continuous_fst.smul ((S.proj n).continuous.comp (hg_cont.comp continuous_snd)))
  have hnot_sph : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.sphere xStar r, H_n t x ≠ x := by
    intro t ht x hx_sph htx
    have hx_cb : x ∈ Metric.closedBall xStar r := Metric.sphere_subset_closedBall hx_sph
    have hgx_K : g x ∈ K := subset_closure ⟨x, hx_cb, rfl⟩
    have hdiff : x - g x = t • (S.proj n (g x) - g x) := by
      nth_rw 1 [← htx]
      dsimp [H_n]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hnorm_lt : ‖x - g x‖ < ε := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1]
      have hproj_lt : ‖S.proj n (g x) - g x‖ < ε := hn (g x) hgx_K
      have hmul : t * ‖S.proj n (g x) - g x‖ ≤ 1 * ‖S.proj n (g x) - g x‖ :=
        mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      linarith
    have hnorm_ge : ε ≤ ‖x - g x‖ := hε_low x hx_sph
    linarith
  have hadmH : Dynamics.IsCompactAdmissibleHomotopyOn H_n B := by
    refine ⟨Metric.isOpen_ball, hHn_cont.continuousOn,
      hK_img.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_img.isClosed), ?_⟩
    · rintro _ ⟨⟨t, x⟩, ⟨ht, hxB⟩, rfl⟩
      exact ⟨(t, g x), ⟨ht, subset_closure ⟨x, Metric.ball_subset_closedBall hxB, rfl⟩⟩, rfl⟩
    · let C : Set X := Metric.closedBall xStar r ∩ K_img
      have hC_comp : IsCompact C := hK_img.inter_left Metric.isClosed_closedBall
      let Z : Set (ℝ × X) :=
        (Set.Icc (0 : ℝ) 1 ×ˢ C) ∩ (fun p : ℝ × X ↦ H_n p.1 p.2 - p.2) ⁻¹' {(0 : X)}
      have hZ_closed : IsClosed Z :=
        (isClosed_Icc.prod hC_comp.isClosed).inter
          (isClosed_singleton.preimage (hHn_cont.sub continuous_snd))
      have hZ_comp : IsCompact Z :=
        (isCompact_Icc.prod hC_comp).of_isClosed_subset hZ_closed Set.inter_subset_left
      have hEq : {x ∈ B | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_n t x = x} = Prod.snd '' Z := by
        ext x
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage,
          Set.mem_singleton_iff, sub_eq_zero, Prod.exists, Z, C]
        refine ⟨fun ⟨hxB, t, ht, htx⟩ ↦ ⟨t, x, ⟨⟨ht, Metric.ball_subset_closedBall hxB,
          ⟨(t, g x), ⟨ht, subset_closure ⟨x, Metric.ball_subset_closedBall hxB, rfl⟩⟩, htx⟩⟩,
          htx⟩, rfl⟩, ?_⟩
        rintro ⟨t, y, ⟨⟨ht, hy_cb, _⟩, hty⟩, hyx⟩
        rw [hyx] at hy_cb hty
        have hx_not_sph : x ∉ Metric.sphere xStar r := fun hx_sph ↦ hnot_sph t ht x hx_sph hty
        have hx_ball : x ∈ B :=
          lt_of_le_of_ne (Metric.mem_closedBall.mp hy_cb) (mt Metric.mem_sphere.mp hx_not_sph)
        exact ⟨hx_ball, t, ht, hty⟩
      rw [hEq]
      exact hZ_comp.image continuous_snd
  have hhom := Dynamics.leraySchauderIndex_homotopy hadmH
  have hH0 : H_n 0 = g := by
    funext x
    simp [H_n]
  have hH1 : H_n 1 = fun x ↦ S.proj n (T x) + S.proj n f := by
    funext x
    simp [H_n, g, map_add]
  have hidx1_ne : Dynamics.leraySchauderIndex (H_n 1) B ≠ 0 := by
    rw [← hhom, hH0]
    exact hidxB_ne
  obtain ⟨x_n, hx_nB, hx_nfix⟩ := Dynamics.exists_fixedPoint_of_leraySchauderIndex_ne_zero
    (hadmH.at_mem ⟨zero_le_one, le_rfl⟩) hidx1_ne
  rw [hH1] at hx_nfix
  exact ⟨x_n, hx_nB, (isProjectedFixedPoint_iff (S.proj n) T f x_n).mpr hx_nfix⟩

/-- **Theorem 5.3, Part 1 (convergence)**: any sequence of projected
Galerkin fixed points eventually in `closedBall xStar r ⊆ U` converges to `xStar`. -/
theorem tendsto_galerkinFixedPoint_of_degHypothesis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} {f : X} {U : Set X} (S : GalerkinProjectionScheme X)
    (hdeg : PaperGalerkinDegHypothesis T f U) {xStar : X}
    (hxStar : xStar ∈ U ∧ IsOperatorFixedPoint T f xStar) {r : ℝ} (_hr : 0 < r)
    (hrU : Metric.closedBall xStar r ⊆ U) {x : ℕ → X}
    (hx : ∀ᶠ n in atTop, x n ∈ Metric.closedBall xStar r ∧
      IsProjectedFixedPoint (S.proj n) T f (x n)) :
    Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hTcc, _, _, ⟨w, _, hw_uniq⟩, _⟩ := (paperGalerkinDegHypothesis_iff T f U).mp hdeg
  have huniq : ∀ y ∈ U, IsOperatorFixedPoint T f y → y = xStar := by
    have hwx : xStar = w := hw_uniq xStar hxStar
    intro y hyU hyfix
    exact (hw_uniq y ⟨hyU, hyfix⟩).trans hwx.symm
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₀, hε₀, hfreq0⟩ := hnot
  have hfreq : ∃ᶠ n in atTop,
      (x n ∈ Metric.closedBall xStar r ∧ IsProjectedFixedPoint (S.proj n) T f (x n)) ∧
        ε₀ ≤ dist (x n) xStar :=
    hx.and_frequently (Filter.frequently_atTop.mpr hfreq0)
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  let g : X → X := fun u ↦ T u + f
  let K : Set X := closure (g '' Metric.closedBall xStar r)
  have hK : IsCompact K := isCompact_closure_add_image_closedBall hTcc f xStar r
  obtain ⟨y, _, ψ, hψ_mono, hg_lim⟩ :=
    hK.tendsto_subseq (x := fun k ↦ g (x (φ k))) fun k ↦ subset_closure ⟨x (φ k), (hφ k).1.1, rfl⟩
  have hφψ_top : Tendsto (φ ∘ ψ) atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hx_sub_lim : Tendsto (fun k ↦ x (φ (ψ k))) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hev_proj : ∀ᶠ k in atTop,
        ‖S.proj (φ (ψ k)) (g (x (φ (ψ k)))) - g (x (φ (ψ k)))‖ < η / 2 := by
      filter_upwards [hφψ_top.eventually (eventually_norm_proj_sub_lt_of_isCompact S hK
        (half_pos hη))] with k hk
      exact hk (g (x (φ (ψ k)))) (subset_closure ⟨x (φ (ψ k)), (hφ (ψ k)).1.1, rfl⟩)
    have hev_g : ∀ᶠ k in atTop, dist (g (x (φ (ψ k)))) y < η / 2 :=
      Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hg_lim (η / 2) (half_pos hη))
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hev_proj.and hev_g)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hpx : S.proj (φ (ψ k)) (g (x (φ (ψ k)))) = x (φ (ψ k)) := by
      dsimp [g]
      rw [map_add]
      exact (isProjectedFixedPoint_iff (S.proj (φ (ψ k))) T f (x (φ (ψ k)))).mp (hφ (ψ k)).1.2
    have htri : dist (x (φ (ψ k))) y ≤
        ‖S.proj (φ (ψ k)) (g (x (φ (ψ k)))) - g (x (φ (ψ k)))‖ + dist (g (x (φ (ψ k)))) y := by
      rw [dist_eq_norm, dist_eq_norm]
      nth_rw 1 [← hpx]
      simpa only [sub_add_sub_cancel] using norm_add_le
        (S.proj (φ (ψ k)) (g (x (φ (ψ k)))) - g (x (φ (ψ k)))) (g (x (φ (ψ k))) - y)
    linarith [(hK₀ k hk).1, (hK₀ k hk).2]
  have hy_cb : y ∈ Metric.closedBall xStar r :=
    Metric.isClosed_closedBall.mem_of_tendsto hx_sub_lim
      (Filter.Eventually.of_forall fun k ↦ (hφ (ψ k)).1.1)
  have hg_cont : Continuous g := ((isCompletelyContinuousOp_iff T).mp hTcc).1.add continuous_const
  have hg_lim2 : Tendsto (fun k ↦ g (x (φ (ψ k)))) atTop (𝓝 (g y)) :=
    (hg_cont.tendsto y).comp hx_sub_lim
  have hgy : g y = y := tendsto_nhds_unique hg_lim2 hg_lim
  have hy_eq : y = xStar :=
    huniq y (hrU hy_cb) ((isOperatorFixedPoint_iff T f y).mpr hgy)
  rw [hy_eq] at hx_sub_lim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hx_sub_lim ε₀ hε₀
  linarith [hk k le_rfl, (hφ (ψ k)).2]

/-- **Theorem 5.3, Part 1** (`\label{thm:Galerkin}`, lines 493–499): under
`PaperGalerkinDegHypothesis T f U` alone (`Hypothesis 5.1 (1)–(2)`), for large `n` the projected
Galerkin equation admits a solution `x n ∈ U`, and `x n → xStar`. -/
theorem exists_galerkinFixedPoint_and_tendsto_of_degHypothesis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} {f : X} {U : Set X} (S : GalerkinProjectionScheme X)
    (hdeg : PaperGalerkinDegHypothesis T f U) :
    ∃ (xStar : X) (N : ℕ) (x : ℕ → X),
      xStar ∈ U ∧ IsOperatorFixedPoint T f xStar ∧
      (∀ y ∈ U, IsOperatorFixedPoint T f y → y = xStar) ∧
      (∀ n ≥ N, x n ∈ U ∧ IsProjectedFixedPoint (S.proj n) T f (x n)) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨_, hU_open, _, ⟨xStar, hxStar, hxStar_uniq⟩, _⟩ :=
    (paperGalerkinDegHypothesis_iff T f U).mp hdeg
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open xStar hxStar.1
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrU : Metric.closedBall xStar r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hδ_sub
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_exists_galerkinFixedPoint_in_closedBall_of_degHypothesis S hdeg hxStar hr hrU)
  let x : ℕ → X := fun n ↦ if hn : N ≤ n then Classical.choose (hN n hn) else xStar
  refine ⟨xStar, N, x, hxStar.1, hxStar.2, fun y hyU hyfix ↦ hxStar_uniq y ⟨hyU, hyfix⟩,
    fun n hn ↦ ?_, ?_⟩
  · simp only [x, hn, ↓reduceDIte]
    have hspec := Classical.choose_spec (hN n hn)
    exact ⟨hrU (Metric.ball_subset_closedBall hspec.1), hspec.2⟩
  · refine tendsto_galerkinFixedPoint_of_degHypothesis S hdeg hxStar hr hrU ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    simp only [x, hn, ↓reduceDIte]
    have hspec := Classical.choose_spec (hN n hn)
    exact ⟨Metric.ball_subset_closedBall hspec.1, hspec.2⟩

end DegreeGalerkinConvergence

section KrasnoselskiiGalerkinConvergence

private lemma exists_nearby_cle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (E : X ≃L[ℝ] X) (A : X →L[ℝ] X)
    (hA : ‖(E.symm : X →L[ℝ] X)‖ * ‖A - (E : X →L[ℝ] X)‖ ≤ 1 / 2) :
    ∃ E_A : X ≃L[ℝ] X,
      (E_A : X →L[ℝ] X) = A ∧ ‖(E_A.symm : X →L[ℝ] X)‖ ≤ 2 * ‖(E.symm : X →L[ℝ] X)‖ := by
  let u₀ : (X →L[ℝ] X)ˣ := ContinuousLinearEquiv.toUnit E
  let R : X →L[ℝ] X := (E.symm : X →L[ℝ] X) * ((E : X →L[ℝ] X) - A)
  have hR : ‖R‖ < 1 := by
    have h1 : ‖R‖ ≤ ‖(E.symm : X →L[ℝ] X)‖ * ‖A - (E : X →L[ℝ] X)‖ := by
      simpa only [norm_sub_rev] using norm_mul_le (E.symm : X →L[ℝ] X) ((E : X →L[ℝ] X) - A)
    linarith
  let E_A : X ≃L[ℝ] X := ContinuousLinearEquiv.ofUnit (u₀ * Units.oneSub R hR)
  have hEA_val : (E_A : X →L[ℝ] X) = A := by
    ext x
    change (u₀ * Units.oneSub R hR).val x = A x
    simp only [Units.val_mul, u₀, ContinuousLinearEquiv.toUnit, Units.val_oneSub,
      mul_apply_eq_comp, sub_apply, one_apply_eq_self, R,
      ContinuousLinearEquiv.coe_coe]
    simp only [map_sub, E.apply_symm_apply]
    abel
  refine ⟨E_A, hEA_val, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  let y : X := E_A.symm x
  have hAy : A y = x := by
    have h1 : E_A y = x := E_A.apply_symm_apply x
    have h2 : (E_A : X →L[ℝ] X) y = A y := by rw [hEA_val]
    exact h2.symm.trans h1
  have hy_decomp : y = E.symm (((E : X →L[ℝ] X) - A) y + x) := by
    rw [← hAy, sub_apply, ContinuousLinearEquiv.coe_coe, sub_add_cancel, E.symm_apply_apply]
  have h1 : ‖y‖ ≤ ‖(E.symm : X →L[ℝ] X)‖ * ‖((E : X →L[ℝ] X) - A) y + x‖ := by
    conv_lhs => rw [hy_decomp]
    exact (E.symm : X →L[ℝ] X).le_opNorm _
  have h2 := norm_add_le (((E : X →L[ℝ] X) - A) y) x
  have h3 := ((E : X →L[ℝ] X) - A).le_opNorm y
  have h4 : ‖(E : X →L[ℝ] X) - A‖ = ‖A - (E : X →L[ℝ] X)‖ := norm_sub_rev _ _
  have h5 : ‖(E.symm : X →L[ℝ] X)‖ * (‖(E : X →L[ℝ] X) - A‖ * ‖y‖) ≤ (1 / 2) * ‖y‖ := by
    rw [h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA (norm_nonneg y)
  have h6 : ‖y‖ ≤ (1 / 2) * ‖y‖ + ‖(E.symm : X →L[ℝ] X)‖ * ‖x‖ := by
    nlinarith [norm_nonneg (E.symm : X →L[ℝ] X)]
  change ‖y‖ ≤ 2 * ‖(E.symm : X →L[ℝ] X)‖ * ‖x‖
  linarith

private lemma exists_uniform_inv_one_sub_proj_comp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {L : X →L[ℝ] X} (hL : IsCompactOperator L)
    (heig : ∀ v : X, L v = v → v = 0) (S : GalerkinProjectionScheme X) :
    ∃ (N₀ : ℕ) (M : ℝ), 0 < M ∧
      ∀ n ≥ N₀, ∃ E_n : X ≃L[ℝ] X,
        (E_n : X →L[ℝ] X) = 1 - (S.proj n).comp L ∧ ‖(E_n.symm : X →L[ℝ] X)‖ ≤ M := by
  obtain ⟨E, hE⟩ := isInvertible_one_sub_of_isCompactOperator hL heig
  set c : ℝ := ‖(E.symm : X →L[ℝ] X)‖
  set M : ℝ := 2 * c + 1
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_opNorm_sub_proj_comp hL S)
    (1 / (2 * (c + 1))) (by positivity)
  refine ⟨N₀, M, by positivity, fun n hn ↦ ?_⟩
  have hdist : ‖L - (S.proj n).comp L‖ < 1 / (2 * (c + 1)) := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN₀ n hn
  have hdiff : (1 - (S.proj n).comp L) - (E : X →L[ℝ] X) = L - (S.proj n).comp L := by
    rw [hE]; abel
  have hsmall : c * ‖(1 - (S.proj n).comp L) - (E : X →L[ℝ] X)‖ ≤ 1 / 2 := by
    rw [hdiff]
    have hc1 : c + 1 ≠ 0 := by positivity
    calc
      c * ‖L - (S.proj n).comp L‖
        ≤ (c + 1) * (1 / (2 * (c + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hdist.le (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hc1]
  obtain ⟨E_n, hEn_eq, hEn_norm⟩ := exists_nearby_cle E (1 - (S.proj n).comp L) hsmall
  exact ⟨E_n, hEn_eq, hEn_norm.trans (by dsimp [M]; linarith)⟩

private lemma exists_closedBall_strict_remainder_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → X} {L : X →L[ℝ] X} {xStar : X}
    (hstrict : HasStrictFDerivAt T L xStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖T x - T y - L (x - y)‖ ≤ ε * ‖x - y‖ := by
  have hnhds := (hasStrictFDerivAt_iff_isLittleO.mp hstrict).def hε
  rw [nhds_prod_eq] at hnhds
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hV)
  refine ⟨δ / 2, half_pos hδ_pos, fun x hx y hy ↦ ?_⟩
  have hxy : (x, y) ∈ U ×ˢ V :=
    ⟨(hδ ((Metric.closedBall_subset_ball (half_lt_self hδ_pos)) hx)).1,
      (hδ ((Metric.closedBall_subset_ball (half_lt_self hδ_pos)) hy)).2⟩
  exact @hUV (x, y) hxy

private lemma existsUnique_local_galerkin_step {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : X → X} {f xStar : X} {L : X →L[ℝ] X}
    (hfix : IsOperatorFixedPoint T f xStar) (S : GalerkinProjectionScheme X) {n : ℕ}
    {E_n : X ≃L[ℝ] X} (hEn : (E_n : X →L[ℝ] X) = 1 - (S.proj n).comp L)
    {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (hEn_norm : ‖(E_n.symm : X →L[ℝ] X)‖ ≤ M)
    (hrem : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖T x - T y - L (x - y)‖ ≤ (1 / (2 * M * S.bound)) * ‖x - y‖)
    (hproj_small : M * ‖xStar - S.proj n xStar‖ ≤ r / 2) :
    ∃ x_n ∈ Metric.closedBall xStar r,
      IsProjectedFixedPoint (S.proj n) T f x_n ∧
      (∀ y ∈ Metric.closedBall xStar r, IsProjectedFixedPoint (S.proj n) T f y → y = x_n) ∧
      ‖x_n - xStar‖ ≤ (2 * M) * ‖xStar - S.proj n xStar‖ := by
  have hB : 0 < S.bound := S.bound_pos
  let G : X → X := fun x ↦ x - E_n.symm (x - (S.proj n (T x) + S.proj n f))
  have hG_fix_iff : ∀ x : X, G x = x ↔ IsProjectedFixedPoint (S.proj n) T f x := fun x ↦ by
    dsimp [G]
    rw [sub_eq_self, E_n.symm.map_eq_zero_iff, sub_eq_zero, isProjectedFixedPoint_iff, eq_comm]
  have hG_sub : ∀ x y : X, G x - G y = E_n.symm (S.proj n (T x - T y - L (x - y))) := by
    intro x y
    have hxy : x - y = E_n.symm ((x - y) - S.proj n (L (x - y))) := by
      have h1 : E_n (x - y) = (x - y) - S.proj n (L (x - y)) := by
        change (E_n : X →L[ℝ] X) (x - y) = _
        rw [hEn, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply]
      rw [← h1, E_n.symm_apply_apply]
    have hdiff : G x - G y = (x - y) - E_n.symm ((x - y) - (S.proj n (T x) - S.proj n (T y))) := by
      dsimp [G]
      rw [sub_sub_sub_comm]
      congr 1
      rw [← map_sub E_n.symm]
      congr 1
      abel
    rw [hdiff]
    nth_rw 1 [hxy]
    rw [← map_sub E_n.symm]
    congr 1
    rw [sub_sub_sub_cancel_left, ← map_sub (S.proj n), ← map_sub (S.proj n)]
  have hG_lip : ∀ x ∈ Metric.closedBall xStar r, ∀ y ∈ Metric.closedBall xStar r,
      ‖G x - G y‖ ≤ (1 / 2) * ‖x - y‖ := by
    intro x hx y hy
    rw [hG_sub]
    calc
      ‖E_n.symm (S.proj n (T x - T y - L (x - y)))‖
        ≤ M * (S.bound * ((1 / (2 * M * S.bound)) * ‖x - y‖)) := by
          refine ((E_n.symm : X →L[ℝ] X).le_opNorm _).trans ?_
          gcongr
          exact ((S.proj n).le_opNorm _).trans (mul_le_mul (S.norm_proj_le n)
            (hrem x hx y hy) (norm_nonneg _) (by positivity))
      _ = (1 / 2) * ‖x - y‖ := by field_simp [hM.ne', hB.ne']
  have hGxStar : ‖G xStar - xStar‖ ≤ M * ‖xStar - S.proj n xStar‖ := by
    have h1 : S.proj n (T xStar) + S.proj n f = S.proj n xStar := by
      rw [← map_add (S.proj n), (isOperatorFixedPoint_iff T f xStar).mp hfix]
    have h2 : G xStar - xStar = -E_n.symm (xStar - S.proj n xStar) := by
      dsimp [G]; rw [h1]; abel
    rw [h2, norm_neg]
    exact ((E_n.symm : X →L[ℝ] X).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hEn_norm (norm_nonneg _))
  have hmaps : Set.MapsTo G (Metric.closedBall xStar r) (Metric.closedBall xStar r) := by
    intro x hx
    have hx' : x ∈ Metric.closedBall xStar r := hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    have htri : ‖G x - xStar‖ ≤ ‖G x - G xStar‖ + ‖G xStar - xStar‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (G x - G xStar) (G xStar - xStar)
    have hlip0 := hG_lip x hx' xStar (Metric.mem_closedBall_self hr.le)
    linarith
  let s : Set X := Metric.closedBall xStar r
  have hsc : IsComplete s := (Metric.isClosed_closedBall (x := xStar) (ε := r)).isComplete
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict G s s) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Subtype.dist_eq, dist_eq_norm] using hG_lip a.1 a.2 b.1 b.2⟩
  let z : X := hcontr.efixedPoint' G hsc hmaps xStar (Metric.mem_closedBall_self hr.le)
    (edist_ne_top _ _)
  have hz_mem : z ∈ Metric.closedBall xStar r :=
    hcontr.efixedPoint_mem' hsc hmaps (Metric.mem_closedBall_self hr.le) (edist_ne_top _ _)
  have hGz : G z = z :=
    hcontr.efixedPoint_isFixedPt' hsc hmaps (Metric.mem_closedBall_self hr.le) (edist_ne_top _ _)
  refine ⟨z, hz_mem, (hG_fix_iff z).mp hGz, fun y hy hpy ↦ ?_, ?_⟩
  · have hGy : G y = y := (hG_fix_iff y).mpr hpy
    have hle : ‖y - z‖ ≤ (1 / 2) * ‖y - z‖ := by
      simpa only [hGy, hGz] using hG_lip y hy z hz_mem
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · have htri : ‖z - xStar‖ ≤ ‖G z - G xStar‖ + ‖G xStar - xStar‖ := by
      nth_rw 1 [← hGz]
      simpa only [sub_add_sub_cancel] using norm_add_le (G z - G xStar) (G xStar - xStar)
    have hlip0 := hG_lip z hz_mem xStar (Metric.mem_closedBall_self hr.le)
    linarith

/-- **Local Krasnosel'skii–Galerkin Convergence (`Theorem 5.3`)**:
if `T : X → X` on a real Banach space `X` satisfies `LocalGalerkinHypothesis T f xStar L`
at a fixed point `xStar` (`T xStar + f = xStar`, `T` completely continuous,
`HasStrictFDerivAt T L xStar`, and `1` not an eigenvalue of `L`), and `S` is a
`GalerkinProjectionScheme X`, then there exist `N : ℕ`, `r > 0`, `C > 0`, and a sequence
`x : ℕ → X` such that for all `n ≥ N`:
1. `x n ∈ Metric.closedBall xStar r` is the unique Galerkin fixed point of
   `S.proj n (T y) + S.proj n f = y` in `Metric.closedBall xStar r`;
2. `x n` satisfies the quasi-optimal error estimate `‖x n - xStar‖ ≤ C * ‖xStar - S.proj n xStar‖`;
3. `x n → xStar` as `n → ∞`. -/
theorem existsUnique_galerkinFixedPoint_nhds_and_tendsto {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : X → X} {f xStar : X} {L : X →L[ℝ] X}
    (S : GalerkinProjectionScheme X) (hloc : LocalGalerkinHypothesis T f xStar L) :
    ∃ (N : ℕ) (r C : ℝ) (x : ℕ → X),
      0 < r ∧ 0 < C ∧
      (∀ n ≥ N, x n ∈ Metric.closedBall xStar r ∧
        IsProjectedFixedPoint (S.proj n) T f (x n) ∧
        (∀ y ∈ Metric.closedBall xStar r,
          IsProjectedFixedPoint (S.proj n) T f y → y = x n) ∧
        ‖x n - xStar‖ ≤ C * ‖xStar - S.proj n xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hfix, hcc, hstrict, heig⟩ := (localGalerkinHypothesis_iff T f xStar L).mp hloc
  obtain ⟨N₀, M, hM, hinv⟩ :=
    exists_uniform_inv_one_sub_proj_comp (hcc.isCompactOperator_fderiv hstrict.hasFDerivAt) heig S
  have hB : 0 < S.bound := S.bound_pos
  obtain ⟨r, hr, hrem⟩ :=
    exists_closedBall_strict_remainder_bound hstrict (show 0 < 1 / (2 * M * S.bound) by positivity)
  obtain ⟨N₁, hN₁⟩ :=
    Metric.tendsto_atTop.mp (S.tendsto_proj xStar) ((r / 2) / M) (by positivity)
  set N : ℕ := max N₀ N₁
  have hex : ∀ n ≥ N, ∃ x_n ∈ Metric.closedBall xStar r,
      IsProjectedFixedPoint (S.proj n) T f x_n ∧
      (∀ y ∈ Metric.closedBall xStar r, IsProjectedFixedPoint (S.proj n) T f y → y = x_n) ∧
      ‖x_n - xStar‖ ≤ (2 * M) * ‖xStar - S.proj n xStar‖ := by
    intro n hn
    obtain ⟨E_n, hEn, hEn_norm⟩ := hinv n ((le_max_left N₀ N₁).trans hn)
    have hdist : ‖xStar - S.proj n xStar‖ < (r / 2) / M := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hN₁ n ((le_max_right N₀ N₁).trans hn)
    have hproj_small : M * ‖xStar - S.proj n xStar‖ ≤ r / 2 :=
      (mul_le_mul_of_nonneg_left hdist.le hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
    exact existsUnique_local_galerkin_step hfix S hEn hM hr hEn_norm hrem hproj_small
  let x : ℕ → X := fun n ↦ if hn : N ≤ n then Classical.choose (hex n hn) else xStar
  refine ⟨N, r, 2 * M, x, hr, by positivity, fun n hn ↦ ?_, ?_⟩
  · simp only [x, hn, ↓reduceDIte]
    exact Classical.choose_spec (hex n hn)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hproj0 : Tendsto (fun n ↦ ‖xStar - S.proj n xStar‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp (S.tendsto_proj xStar)
    refine squeeze_zero_norm' ?_ (by simpa using hproj0.const_mul (2 * M))
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), x, hn, ↓reduceDIte]
    exact (Classical.choose_spec (hex n hn)).2.2.2

/-- The Hilbert-space adjoint `L.adjoint` of a compact linear operator `L` is compact. -/
theorem isCompactOperator_adjoint_of_isCompactOperator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →L[ℝ] H} (hL : IsCompactOperator L) :
    IsCompactOperator L.adjoint := by
  change IsCompactOperator L.adjoint.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall L.adjoint.toLinearMap zero_lt_one]
  suffices htb : TotallyBounded (L.adjoint '' Metric.closedBall 0 1) from
    htb.closure.isCompact_of_isClosed isClosed_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set R : ℝ := 2 * ‖L‖ + 1
  set δ : ℝ := ε ^ 2 / 4
  have hδ : 0 < δ := by positivity
  have hK : IsCompact (closure (L '' Metric.closedBall 0 R)) :=
    hL.isCompact_closure_image_closedBall R
  obtain ⟨t, ht_fin, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded δ hδ
  have : Fintype t := ht_fin.fintype
  let Φ : H → (t → ℝ) := fun u z ↦ ⟪u, z.1⟫
  let box : Set (t → ℝ) := Set.univ.pi fun z : t ↦ Metric.closedBall (0 : ℝ) ‖z.1‖
  have hbox : IsCompact box := isCompact_univ_pi fun z ↦ isCompact_closedBall (0 : ℝ) ‖z.1‖
  obtain ⟨s, hs_fin, hs⟩ := Metric.totallyBounded_iff.mp hbox.totallyBounded (δ / 2) (half_pos hδ)
  let s' : Set (t → ℝ) := {b ∈ s | ∃ u ∈ Metric.closedBall (0 : H) 1, Φ u ∈ Metric.ball b (δ / 2)}
  have hs'_fin : s'.Finite := hs_fin.subset fun _ h ↦ h.1
  have : Finite s' := hs'_fin
  let pick : s' → H := fun b ↦ Classical.choose b.2.2
  let F : Set H := Set.range fun b : s' ↦ L.adjoint (pick b)
  refine ⟨F, Set.finite_range _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have hΦu_box : Φ u ∈ box := fun z _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have hcs : |⟪u, z.1⟫| ≤ ‖u‖ * ‖z.1‖ := abs_real_inner_le_norm u z.1
    nlinarith [norm_nonneg z.1]
  obtain ⟨b, hb_mem⟩ := Set.mem_iUnion.mp (hs hΦu_box)
  obtain ⟨hbs, hb_ball⟩ := Set.mem_iUnion.mp hb_mem
  have hbs' : b ∈ s' := ⟨hbs, u, hu, hb_ball⟩
  let u' : H := pick ⟨b, hbs'⟩
  have hu' : u' ∈ Metric.closedBall (0 : H) 1 := (Classical.choose_spec hbs'.2).1
  have hu'_ball : Φ u' ∈ Metric.ball b (δ / 2) := (Classical.choose_spec hbs'.2).2
  have hu'1 : ‖u'‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu'
  refine Set.mem_iUnion.mpr ⟨L.adjoint u', Set.mem_iUnion.mpr ⟨⟨⟨b, hbs'⟩, rfl⟩, ?_⟩⟩
  let w : H := L.adjoint (u - u')
  have hu_sub : ‖u - u'‖ ≤ 2 := (norm_sub_le u u').trans (by linarith)
  have hLadj_norm : ‖L.adjoint‖ = ‖L‖ := ContinuousLinearMap.adjoint.norm_map L
  have hw_norm : ‖w‖ ≤ R := by
    calc
      ‖w‖ ≤ ‖L.adjoint‖ * ‖u - u'‖ := L.adjoint.le_opNorm _
      _ = ‖L‖ * ‖u - u'‖ := by rw [hLadj_norm]
      _ ≤ ‖L‖ * 2 := mul_le_mul_of_nonneg_left hu_sub (norm_nonneg _)
      _ ≤ R := by dsimp [R]; linarith
  have hw_mem : w ∈ Metric.closedBall (0 : H) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw_norm
  obtain ⟨z, hz_mem⟩ := Set.mem_iUnion.mp (ht (subset_closure ⟨w, hw_mem, rfl⟩))
  obtain ⟨hzt, hz_ball⟩ := Set.mem_iUnion.mp hz_mem
  have hz_dist : ‖L w - z‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hΦ_dist : dist (Φ u) (Φ u') < δ :=
    (dist_triangle_right (Φ u) (Φ u') b).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hb_ball) (Metric.mem_ball.mp hu'_ball)).trans_eq
        (add_halves δ))
  have hinner_z : |⟪u - u', z⟫| < δ := by
    have h1 : |⟪u - u', z⟫| = ‖(Φ u - Φ u') ⟨z, hzt⟩‖ := by
      simp only [Pi.sub_apply, Real.norm_eq_abs, Φ, inner_sub_left]
    rw [h1]
    exact (norm_le_pi_norm (Φ u - Φ u') ⟨z, hzt⟩).trans_lt
      (by simpa only [dist_eq_norm] using hΦ_dist)
  have hinner_rem : |⟪u - u', L w - z⟫| ≤ 2 * ‖L w - z‖ := by
    have hcs := abs_real_inner_le_norm (u - u') (L w - z)
    nlinarith [norm_nonneg (L w - z)]
  have hw_sq : ‖w‖ ^ 2 = ⟪u - u', L w - z⟫ + ⟪u - u', z⟫ := by
    rw [← inner_add_right, sub_add_cancel, ← ContinuousLinearMap.adjoint_inner_left]
    dsimp [w]
    rw [real_inner_self_eq_norm_sq]
  have hw_sq_lt : ‖w‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ |⟪u - u', L w - z⟫| + |⟪u - u', z⟫| := by
      rw [hw_sq]
      exact (le_abs_self _).trans (abs_add_le _ _)
    have h3 : 2 * δ + δ < ε ^ 2 := by
      dsimp [δ]
      nlinarith [sq_pos_of_pos hε]
    linarith
  have hw_lt : ‖w‖ < ε := by nlinarith [norm_nonneg w]
  simpa only [Metric.mem_ball, dist_eq_norm, ← map_sub] using hw_lt

/-- For self-adjoint projections `P_n` and a compact operator `L`, `‖P_n L - P_n L P_n‖ → 0`. -/
theorem tendsto_opNorm_proj_comp_sub_proj_comp_proj_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {L : H →L[ℝ] H}
    (hL : IsCompactOperator L) (S : GalerkinProjectionScheme H)
    (hsymm : ∀ n : ℕ, IsSelfAdjoint (S.proj n)) :
    Tendsto (fun n ↦ ‖(S.proj n).comp L - (S.proj n).comp (L.comp (S.proj n))‖)
      atTop (𝓝 0) := by
  let A : ℕ → H →L[ℝ] H := fun n ↦ (S.proj n).comp L - (S.proj n).comp (L.comp (S.proj n))
  have hAdj : ∀ n : ℕ, (A n).adjoint = (L.adjoint - (S.proj n).comp L.adjoint).comp (S.proj n) := by
    intro n
    have hP : (S.proj n).adjoint = S.proj n := (hsymm n).adjoint_eq
    dsimp [A]
    rw [map_sub ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hP,
      ContinuousLinearMap.sub_comp]
  have hle : ∀ n : ℕ, ‖A n‖ ≤ ‖L.adjoint - (S.proj n).comp L.adjoint‖ * S.bound := fun n ↦ by
    calc
      ‖A n‖ = ‖(A n).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map (A n)).symm
      _ = ‖(L.adjoint - (S.proj n).comp L.adjoint).comp (S.proj n)‖ := by rw [hAdj n]
      _ ≤ ‖L.adjoint - (S.proj n).comp L.adjoint‖ * ‖S.proj n‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L.adjoint - (S.proj n).comp L.adjoint‖ * S.bound :=
          mul_le_mul_of_nonneg_left (S.norm_proj_le n) (norm_nonneg _)
  have hlim : Tendsto (fun n ↦ ‖L.adjoint - (S.proj n).comp L.adjoint‖ * S.bound) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_opNorm_sub_proj_comp (isCompactOperator_adjoint_of_isCompactOperator hL) S).mul_const
        S.bound
  exact squeeze_zero (fun n ↦ norm_nonneg _) hle hlim

/-- **Theorem 5.3, Part 2 (sharp Hilbert `(1 + ε_n)` rate)**: in a real
Hilbert space `H` with self-adjoint projections `S.proj n`, `‖x n - xStar‖ ≤ (1 + ε n) *
‖xStar - S.proj n xStar‖` for a sequence `ε n → 0`. -/
theorem existsUnique_galerkinFixedPoint_hilbert_one_add_eps {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H → H} {f xStar : H} {L : H →L[ℝ] H}
    (S : GalerkinProjectionScheme H) (hsymm : ∀ n : ℕ, IsSelfAdjoint (S.proj n))
    (hloc : LocalGalerkinHypothesis T f xStar L) :
    ∃ (N : ℕ) (r : ℝ) (ε : ℕ → ℝ) (x : ℕ → H),
      0 < r ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n ≥ N, x n ∈ Metric.closedBall xStar r ∧
        IsProjectedFixedPoint (S.proj n) T f (x n) ∧
        (∀ y ∈ Metric.closedBall xStar r,
          IsProjectedFixedPoint (S.proj n) T f y → y = x n) ∧
        ‖x n - xStar‖ ≤ (1 + ε n) * ‖xStar - S.proj n xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨hfix, hcc, hstrict, heig⟩ := (localGalerkinHypothesis_iff T f xStar L).mp hloc
  have hL_comp : IsCompactOperator L := hcc.isCompactOperator_fderiv hstrict.hasFDerivAt
  obtain ⟨N₁, r, C, x, hr, hC, hx_spec, hx_lim⟩ :=
    existsUnique_galerkinFixedPoint_nhds_and_tendsto S hloc
  obtain ⟨N₀, M, hM, hinv⟩ := exists_uniform_inv_one_sub_proj_comp hL_comp heig S
  let d : ℕ → ℝ := fun n ↦ ‖(S.proj n).comp L - (S.proj n).comp (L.comp (S.proj n))‖
  have hd_lim : Tendsto d atTop (𝓝 0) :=
    tendsto_opNorm_proj_comp_sub_proj_comp_proj_of_isSelfAdjoint hL_comp S hsymm
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hd_lim (1 / (2 * M)) (by positivity)
  classical
  let δ : ℕ → ℝ := fun n ↦
    if x n = xStar then 0 else ‖T (x n) - T xStar - L (x n - xStar)‖ / ‖x n - xStar‖
  have hδ_nonneg : ∀ n : ℕ, 0 ≤ δ n := fun n ↦ by
    dsimp [δ]
    split_ifs <;> positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨r₀, hr₀, hrem₀⟩ := exists_closedBall_strict_remainder_bound hstrict (half_pos hη)
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hx_lim r₀ hr₀
    refine ⟨K₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nonneg n)]
    dsimp [δ]
    split_ifs with hxn
    · exact hη
    · have hx_cb : x n ∈ Metric.closedBall xStar r₀ :=
        Metric.ball_subset_closedBall (hK₀ n hn)
      have hx_norm_pos : 0 < ‖x n - xStar‖ := norm_sub_pos_iff.mpr hxn
      have hbound := hrem₀ (x n) hx_cb xStar (Metric.mem_closedBall_self hr₀.le)
      have hdiv : ‖T (x n) - T xStar - L (x n - xStar)‖ / ‖x n - xStar‖ ≤ η / 2 :=
        (div_le_iff₀ hx_norm_pos).mpr hbound
      linarith
  let ε : ℕ → ℝ := fun n ↦ 2 * M * d n + 2 * M * S.bound * C * δ n
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 2 * M * d n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hd_lim.const_mul (2 * M)
    have h2 : Tendsto (fun n ↦ 2 * M * S.bound * C * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδ_lim.const_mul (2 * M * S.bound * C)
    simpa only [add_zero] using h1.add h2
  set N : ℕ := max (max N₀ N₁) N₂
  refine ⟨N, r, ε, x, hr, hε_lim, fun n hn ↦ ?_, hx_lim⟩
  have hn₀ : N₀ ≤ n := ((le_max_left N₀ N₁).trans (le_max_left _ N₂)).trans hn
  have hn₁ : N₁ ≤ n := ((le_max_right N₀ N₁).trans (le_max_left _ N₂)).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right _ N₂).trans hn
  obtain ⟨hx_mem, hx_fp, hx_uniq, hx_err⟩ := hx_spec n hn₁
  refine ⟨hx_mem, hx_fp, hx_uniq, ?_⟩
  obtain ⟨E_n, hEn, hEn_norm⟩ := hinv n hn₀
  let P : H →L[ℝ] H := S.proj n
  let A_n : H →L[ℝ] H := 1 - P.comp (L.comp P)
  have hd_le : d n ≤ 1 / (2 * M) := by
    have hdist : dist (d n) 0 < 1 / (2 * M) := hN₂ n hn₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact hdist.le
  have hdiff_eq : A_n - (E_n : H →L[ℝ] H) = P.comp L - P.comp (L.comp P) := by
    dsimp [A_n]
    rw [hEn]
    abel
  have hsmall : ‖(E_n.symm : H →L[ℝ] H)‖ * ‖A_n - (E_n : H →L[ℝ] H)‖ ≤ 1 / 2 := by
    rw [hdiff_eq]
    calc
      ‖(E_n.symm : H →L[ℝ] H)‖ * d n ≤ M * (1 / (2 * M)) :=
        mul_le_mul hEn_norm hd_le (norm_nonneg _) hM.le
      _ = 1 / 2 := by field_simp [hM.ne']
  obtain ⟨F_n, hFn_eq, hFn_norm⟩ := exists_nearby_cle E_n A_n hsmall
  let R : H := T (x n) - T xStar - L (x n - xStar)
  have hPxn : P (x n) = x n := by
    have hfp_eq : P (T (x n)) + P f = x n := (isProjectedFixedPoint_iff P T f (x n)).mp hx_fp
    calc
      P (x n) = P (P (T (x n) + f)) := by rw [map_add P, hfp_eq]
      _ = P (T (x n) + f) := S.proj_idem n _ (S.proj_mem n _)
      _ = x n := by rw [map_add P, hfp_eq]
  have hPPxStar : P (P xStar) = P xStar := S.proj_idem n _ (S.proj_mem n _)
  have hx_sub_P : x n - P xStar = P (T (x n) - T xStar) := by
    have hfp_eq : P (T (x n)) + P f = x n := (isProjectedFixedPoint_iff P T f (x n)).mp hx_fp
    have hfix_eq : T xStar + f = xStar := (isOperatorFixedPoint_iff T f xStar).mp hfix
    calc
      x n - P xStar = (P (T (x n)) + P f) - P (T xStar + f) := by rw [hfp_eq, hfix_eq]
      _ = P (T (x n) - T xStar) := by rw [map_add P, map_sub P]; abel
  have hFn_id :
      F_n (x n - P xStar) = -(P.comp L - P.comp (L.comp P)) (xStar - P xStar) + P R := by
    have h1 : (F_n : H →L[ℝ] H) (x n - P xStar) =
        (x n - P xStar) - P (L (P (x n - P xStar))) := by
      rw [hFn_eq]
      simp [A_n]
    change (F_n : H →L[ℝ] H) (x n - P xStar) = _
    rw [h1, map_sub P (x n) (P xStar), hPxn, hPPxStar]
    have hL_split : L (x n - P xStar) = L (x n - xStar) + L (xStar - P xStar) := by
      rw [← map_add L, sub_add_sub_cancel]
    rw [hL_split, hx_sub_P]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub P, map_add P, hPPxStar,
      sub_self, map_zero, sub_zero, R]
    abel
  have hx_sub_P_eq :
      x n - P xStar = F_n.symm (-(P.comp L - P.comp (L.comp P)) (xStar - P xStar) + P R) := by
    rw [← hFn_id, F_n.symm_apply_apply]
  have hR_bound : ‖R‖ ≤ C * δ n * ‖xStar - P xStar‖ := by
    by_cases hxn : x n = xStar
    · have hR0 : R = 0 := by simp [R, hxn]
      rw [hR0, norm_zero]
      exact mul_nonneg (mul_nonneg hC.le (hδ_nonneg n)) (norm_nonneg _)
    · have hR_eq : ‖R‖ = δ n * ‖x n - xStar‖ := by
        dsimp [δ, R]
        split_ifs
        exact (div_mul_cancel₀ _ (norm_sub_pos_iff.mpr hxn).ne').symm
      calc
        ‖R‖ = δ n * ‖x n - xStar‖ := hR_eq
        _ ≤ δ n * (C * ‖xStar - P xStar‖) := mul_le_mul_of_nonneg_left hx_err (hδ_nonneg n)
        _ = C * δ n * ‖xStar - P xStar‖ := by ring
  have hPR_bound : ‖P R‖ ≤ S.bound * (C * δ n * ‖xStar - P xStar‖) :=
    (P.le_opNorm R).trans (mul_le_mul (S.norm_proj_le n) hR_bound (norm_nonneg R) S.bound_pos.le)
  have hd_bound :
      ‖-(P.comp L - P.comp (L.comp P)) (xStar - P xStar)‖ ≤ d n * ‖xStar - P xStar‖ := by
    rw [norm_neg]
    exact (P.comp L - P.comp (L.comp P)).le_opNorm _
  have hnorm_sub_P : ‖x n - P xStar‖ ≤ ε n * ‖xStar - P xStar‖ := by
    rw [hx_sub_P_eq]
    calc
      ‖F_n.symm (-(P.comp L - P.comp (L.comp P)) (xStar - P xStar) + P R)‖
        ≤ ‖(F_n.symm : H →L[ℝ] H)‖ *
            ‖-(P.comp L - P.comp (L.comp P)) (xStar - P xStar) + P R‖ :=
          (F_n.symm : H →L[ℝ] H).le_opNorm _
      _ ≤ (2 * M) * (d n * ‖xStar - P xStar‖ + S.bound * (C * δ n * ‖xStar - P xStar‖)) := by
          refine mul_le_mul
            (hFn_norm.trans (mul_le_mul_of_nonneg_left hEn_norm (by norm_num)))
            ((norm_add_le _ _).trans (add_le_add hd_bound hPR_bound))
            (norm_nonneg _) (by positivity)
      _ = ε n * ‖xStar - P xStar‖ := by dsimp [ε]; ring
  have htri : ‖x n - xStar‖ ≤ ‖x n - P xStar‖ + ‖xStar - P xStar‖ := by
    rw [norm_sub_rev xStar (P xStar)]
    simpa only [sub_add_sub_cancel] using norm_add_le (x n - P xStar) (P xStar - xStar)
  calc
    ‖x n - xStar‖ ≤ ‖x n - P xStar‖ + ‖xStar - P xStar‖ := htri
    _ ≤ ε n * ‖xStar - P xStar‖ + ‖xStar - P xStar‖ := add_le_add hnorm_sub_P le_rfl
    _ = (1 + ε n) * ‖xStar - P xStar‖ := by ring

end KrasnoselskiiGalerkinConvergence

section LegendreL2Galerkin

private noncomputable def legendreUnitFun (k : ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Polynomial.probLegendreFun (-1) 1 k x

private lemma memLp_of_continuous_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))

/-- The `k`-th `L²([-1, 1])`-orthonormal Legendre basis element
`e_k(x) = (1 / √2) ψ_k(x) = √((2k + 1) / 2) P_k(x)`. -/
noncomputable def legendreUnitL2 (k : ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  (memLp_of_continuous_Icc
    (continuous_const.mul (Polynomial.continuous_probLegendreFun (-1) 1 k))).toLp
      (legendreUnitFun k)

private lemma legendreUnitL2_ae_eq (k : ℕ) :
    (legendreUnitL2 k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] legendreUnitFun k :=
  MemLp.coeFn_toLp
    (memLp_of_continuous_Icc
      (continuous_const.mul (Polynomial.continuous_probLegendreFun (-1) 1 k)))

private lemma integral_legendreUnitFun_mul (m n : ℕ) :
    ∫ x in Set.Icc (-1 : ℝ) 1, legendreUnitFun m x * legendreUnitFun n x =
      if m = n then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hfun : (fun x : ℝ ↦ legendreUnitFun m x * legendreUnitFun n x) =
      fun x ↦ (((1 / Real.sqrt 2) * Real.sqrt (2 * m + 1 : ℝ)) *
        ((1 / Real.sqrt 2) * Real.sqrt (2 * n + 1 : ℝ))) *
        (Polynomial.aeval x (Polynomial.legendre m) *
          Polynomial.aeval x (Polynomial.legendre n)) := by
    ext x
    simp only [legendreUnitFun, Polynomial.probLegendreFun_symm_eq 1, div_one]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_aeval_legendre_mul]
  split_ifs with hmn
  · subst hmn
    have h2m : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqm : Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1) =
        2 * (m : ℝ) + 1 := Real.mul_self_sqrt h2m.le
    calc
      ((1 / Real.sqrt 2) * Real.sqrt (2 * (m : ℝ) + 1)) *
          ((1 / Real.sqrt 2) * Real.sqrt (2 * (m : ℝ) + 1)) * (2 / (2 * (m : ℝ) + 1))
        = (1 / (Real.sqrt 2 * Real.sqrt 2)) *
            (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) + 1)) *
            (2 / (2 * (m : ℝ) + 1)) := by ring
      _ = (1 / 2) * (2 * (m : ℝ) + 1) * (2 / (2 * (m : ℝ) + 1)) := by rw [hsq2, hsqm]
      _ = 1 := by field_simp [h2m.ne']
  · simp

/-- Exact `L²([-1, 1])` inner product of `legendreUnitL2 m` and `legendreUnitL2 n`. -/
theorem legendreUnitL2_inner_eq (m n : ℕ) :
    ⟪legendreUnitL2 m, legendreUnitL2 n⟫ = if m = n then 1 else 0 := by
  rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ inner ℝ ((legendreUnitL2 m) x) ((legendreUnitL2 n) x)) =ᵐ[
      volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun x ↦ legendreUnitFun m x * legendreUnitFun n x := by
    filter_upwards [legendreUnitL2_ae_eq m, legendreUnitL2_ae_eq n] with x hxm hxn
    simp only [RCLike.inner_apply, conj_trivial, hxm, hxn, mul_comm]
  rw [integral_congr_ae hae, integral_legendreUnitFun_mul]

/-- The sequence `legendreUnitL2` is orthonormal in `Lp ℝ 2 (volume.restrict (Set.Icc (-1) 1))`. -/
theorem orthonormal_legendreUnitL2 : Orthonormal ℝ legendreUnitL2 :=
  orthonormal_iff_ite.mpr legendreUnitL2_inner_eq

@[simp]
theorem norm_legendreUnitL2 (k : ℕ) : ‖legendreUnitL2 k‖ = 1 :=
  orthonormal_legendreUnitL2.1 k

private lemma exists_legendre_coeffs : ∀ (d : ℕ) (p : ℝ[X]), p.natDegree ≤ d →
    ∃ a : Fin (d + 1) → ℝ,
      p = ∑ k : Fin (d + 1), Polynomial.C (a k) * (Polynomial.legendre k).map (algebraMap ℚ ℝ)
  | 0, p, hp =>
      ⟨fun _ ↦ p.coeff 0, by simpa using Polynomial.eq_C_of_natDegree_le_zero hp⟩
  | d + 1, p, hp => by
      let L : ℝ[X] := (Polynomial.legendre (d + 1)).map (algebraMap ℚ ℝ)
      have hL_deg : L.natDegree = d + 1 := by
        rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective,
          Polynomial.natDegree_legendre]
      have hL_lc : L.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hL_deg; omega
      let c : ℝ := p.coeff (d + 1) / L.leadingCoeff
      let q : ℝ[X] := p - Polynomial.C c * L
      have hq_deg : q.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
        · simp only [q, c, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hLc : L.coeff (d + 1) = L.leadingCoeff := by
            rw [← hL_deg, Polynomial.coeff_natDegree]
          rw [hLc, div_mul_cancel₀ _ hL_lc, sub_self]
        · simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hL_deg.le.trans_lt hgt)]
      obtain ⟨b, hb⟩ := exists_legendre_coeffs d q hq_deg
      refine ⟨Fin.lastCases c b, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last]
      rw [← hb]; dsimp [q, L]; abel

private lemma mem_span_legendreUnitL2_of_poly (p : ℝ[X]) :
    (memLp_of_continuous_Icc p.continuous).toLp (fun x ↦ p.eval x) ∈
      Submodule.span ℝ (Set.range fun k : Fin (p.natDegree + 1) ↦ legendreUnitL2 k) := by
  let V := Submodule.span ℝ (Set.range fun k : Fin (p.natDegree + 1) ↦ legendreUnitL2 k)
  obtain ⟨a, ha⟩ := exists_legendre_coeffs p.natDegree p le_rfl
  let scale : Fin (p.natDegree + 1) → ℝ :=
    fun k ↦ a k * Real.sqrt 2 / Real.sqrt (2 * (k : ℝ) + 1)
  have hcoe_sum :
      ((∑ k : Fin (p.natDegree + 1), scale k • legendreUnitL2 k :
        Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun x ↦ ∑ k : Fin (p.natDegree + 1), scale k * legendreUnitFun k x := by
    induction (Finset.univ : Finset (Fin (p.natDegree + 1))) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero _ _ _
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        filter_upwards [Lp.coeFn_add (scale i • legendreUnitL2 i)
          (∑ k ∈ s, scale k • legendreUnitL2 k),
          Lp.coeFn_smul (scale i) (legendreUnitL2 i), legendreUnitL2_ae_eq i, ih] with
          x hadd hsmul hleg hih
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hadd, hsmul, hleg, hih]
  have heq : (memLp_of_continuous_Icc p.continuous).toLp (fun x ↦ p.eval x) =
      ∑ k : Fin (p.natDegree + 1), scale k • legendreUnitL2 k := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuous_Icc p.continuous), hcoe_sum] with
      x hxp hxs
    rw [hxp, hxs, congrArg (Polynomial.eval x) ha, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, ← Polynomial.aeval_def, legendreUnitFun,
      Polynomial.probLegendreFun_symm_eq 1, div_one, scale]
    have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hk_ne : Real.sqrt (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2_ne, hk_ne]
  rw [heq]
  exact V.sum_mem fun k _ ↦ V.smul_mem (scale k) (Submodule.subset_span ⟨k, rfl⟩)

private lemma dense_union_span_legendreUnitL2 :
    Dense (⋃ n : ℕ,
      ((Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ legendreUnitL2 k) :
        Submodule ℝ (Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))) :
        Set (Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) := ⟨by simp⟩
  rw [Metric.dense_iff]
  intro u ε hε
  rcases Metric.dense_iff.mp
    (BoundedContinuousFunction.toLp_denseRange ℝ (volume.restrict (Set.Icc (-1 : ℝ) 1)) ℝ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    u (ε / 2) (half_pos hε) with ⟨_, hg_ball, ⟨g, rfl⟩⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 g
    g.continuous.continuousOn (ε / 4) (by positivity)
  let pLp : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    (memLp_of_continuous_Icc p.continuous).toLp (fun x ↦ p.eval x)
  let gLp : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    BoundedContinuousFunction.toLp 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) ℝ g
  refine ⟨pLp, ?_, Set.mem_iUnion.mpr ⟨p.natDegree, mem_span_legendreUnitL2_of_poly p⟩⟩
  have hpg_sq : ‖pLp - gLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [sq, ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
    have hae : (fun x : ℝ ↦ inner ℝ ((pLp - gLp) x) ((pLp - gLp) x)) =ᵐ[
        volume.restrict (Set.Icc (-1 : ℝ) 1)]
        fun x ↦ (p.eval x - g x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub pLp gLp, MemLp.coeFn_toLp (memLp_of_continuous_Icc p.continuous),
        BoundedContinuousFunction.coeFn_toLp
          (p := 2) (μ := volume.restrict (Set.Icc (-1 : ℝ) 1)) (𝕜 := ℝ) g] with x hsub hxp hxg
      rw [hsub, Pi.sub_apply, hxp, hxg, RCLike.inner_apply, conj_trivial]
      ring
    rw [integral_congr_ae hae]
    have hint_le : ∫ x in Set.Icc (-1 : ℝ) 1, (p.eval x - g x) ^ 2 ≤
        ∫ _ in Set.Icc (-1 : ℝ) 1, (ε / 4) ^ 2 :=
      setIntegral_mono_on ((p.continuous.sub g.continuous).pow 2).integrableOn_Icc
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x hx ↦ by
          have h1 : |p.eval x - g x| ≤ ε / 4 := (hp x hx).le
          nlinarith [abs_nonneg (p.eval x - g x), sq_abs (p.eval x - g x)]
    have hconst : ∫ _ in Set.Icc (-1 : ℝ) 1, (ε / 4) ^ 2 = 2 * (ε / 4) ^ 2 := by
      simp; norm_num
    nlinarith [sq_nonneg ε]
  have hpg : ‖pLp - gLp‖ ≤ ε / 2 := by nlinarith [norm_nonneg (pLp - gLp), half_pos hε]
  rw [Metric.mem_ball, dist_eq_norm] at hg_ball ⊢
  have htri : ‖pLp - u‖ ≤ ‖pLp - gLp‖ + ‖gLp - u‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (pLp - gLp) (gLp - u)
  linarith

/-- The classical Legendre polynomial `L²([-1, 1])` Galerkin projection scheme (`lines 511–513`
of `arXiv:2406.12264v5`), projecting orthogonally onto `span {e_0, ..., e_n}` with uniform
operator-norm bound `1`. -/
noncomputable def legendreGalerkinScheme :
    GalerkinProjectionScheme (Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :=
  GalerkinProjectionScheme.ofNestedDense
    (fun n ↦ Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ legendreUnitL2 k))
    (fun _ ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    (fun _ _ hmn ↦ Submodule.span_mono <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩, rfl⟩)
    (fun n ↦ ∑ k : Fin (n + 1), (innerSL ℝ (legendreUnitL2 k)).smulRight (legendreUnitL2 k))
    (fun n u ↦ by
      rw [sum_apply]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    (fun n y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
          rcases hmem with ⟨j, rfl⟩
          rw [sum_apply]
          simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
            legendreUnitL2_inner_eq, Fin.val_eq_val, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2]
      | smul c _ _ ih => rw [map_smul, ih])
    1 zero_lt_one
    (fun n ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]
      set Pu := (∑ k : Fin (n + 1),
        (innerSL ℝ (legendreUnitL2 k)).smulRight (legendreUnitL2 k)) u
      have hPu_eq : Pu = ∑ k : Fin (n + 1), ⟪legendreUnitL2 k, u⟫ • legendreUnitL2 k := by
        simp [Pu, sum_apply]
      have horth : ⟪Pu, u - Pu⟫ = 0 := by
        rw [hPu_eq, sum_inner]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [real_inner_smul_left, inner_sub_right, inner_sum]
        simp only [real_inner_smul_right, legendreUnitL2_inner_eq, Fin.val_eq_val,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          sub_self, mul_zero]
      have hpyth : ‖u‖ ^ 2 = ‖Pu‖ ^ 2 + ‖u - Pu‖ ^ 2 := by
        have h1 := norm_add_sq_real Pu (u - Pu)
        rw [add_sub_cancel, horth] at h1
        linarith
      nlinarith [norm_nonneg Pu, norm_nonneg u, sq_nonneg ‖u - Pu‖])
    dense_union_span_legendreUnitL2

@[simp]
theorem legendreGalerkinScheme_subspace (n : ℕ) :
    legendreGalerkinScheme.subspace n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ legendreUnitL2 k) := by
  unfold legendreGalerkinScheme
  exact GalerkinProjectionScheme.ofNestedDense_subspace _ _ _ _ _ _ _ _ _ _ n

@[simp]
theorem legendreGalerkinScheme_proj (n : ℕ)
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    legendreGalerkinScheme.proj n u =
      ∑ k : Fin (n + 1), ⟪legendreUnitL2 k, u⟫ • legendreUnitL2 k := by
  unfold legendreGalerkinScheme
  exact (congrArg (fun P : _ →L[ℝ] _ ↦ P u)
    (GalerkinProjectionScheme.ofNestedDense_proj _ _ _ _ _ _ _ _ _ _ n)).trans (by simp [sum_apply])

/-- Every Legendre Galerkin projection `legendreGalerkinScheme.proj n` is self-adjoint. -/
theorem isSelfAdjoint_legendreGalerkinScheme_proj (n : ℕ) :
    IsSelfAdjoint (legendreGalerkinScheme.proj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, legendreGalerkinScheme_proj, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm u (legendreUnitL2 k), mul_comm]

end LegendreL2Galerkin

section HammersteinNonlinearWitness

/-- Rank-1 nonlinear Hammerstein / Nemytskii operator on `L²([-1, 1])`:
`T(u) = ((1 / 4) sin ⟪e₀, u⟫) e₀` (Remark 5.2 of `arXiv:2406.12264v5`). -/
noncomputable def hammersteinOp
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  ((1 / 4 : ℝ) * Real.sin (⟪legendreUnitL2 0, u⟫)) • legendreUnitL2 0

theorem hammersteinOp_def
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    hammersteinOp u =
      ((1 / 4 : ℝ) * Real.sin (⟪legendreUnitL2 0, u⟫)) • legendreUnitL2 0 := by
  unfold hammersteinOp; rfl

theorem hammersteinOp_apply
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    hammersteinOp u =
      ((1 / 4 : ℝ) * Real.sin (⟪legendreUnitL2 0, u⟫)) • legendreUnitL2 0 := by
  unfold hammersteinOp; rfl

private lemma norm_hammersteinOp_le
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    ‖hammersteinOp u‖ ≤ 1 / 4 := by
  rw [hammersteinOp_apply, norm_smul, norm_legendreUnitL2, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)

private lemma continuous_hammersteinOp : Continuous hammersteinOp := by
  unfold hammersteinOp
  exact (continuous_const.mul (Real.continuous_sin.comp
    (innerSL ℝ (legendreUnitL2 0)).continuous)).smul continuous_const

private lemma isCompletelyContinuousOp_hammersteinOp :
    IsCompletelyContinuousOp hammersteinOp := by
  refine IsCompletelyContinuousOp.of_finiteDimensional_range continuous_hammersteinOp
    (V := Submodule.span ℝ ({legendreUnitL2 0} :
      Set (Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))))
    (fun u ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_singleton (legendreUnitL2 0))))
    fun S _ ↦ (Metric.isBounded_closedBall (x := (0 :
      Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))) (r := 1 / 4)).subset ?_
  rintro _ ⟨u, _, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using norm_hammersteinOp_le u

private lemma hasStrictFDerivAt_hammersteinOp_zero :
    HasStrictFDerivAt hammersteinOp
      ((1 / 4 : ℝ) • (innerSL ℝ (legendreUnitL2 0)).smulRight (legendreUnitL2 0)) 0 := by
  let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let φ : H →L[ℝ] ℝ := innerSL ℝ (legendreUnitL2 0)
  let ψ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.sin t
  let ι : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight (legendreUnitL2 0)
  have hψ : HasStrictFDerivAt ψ ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (φ 0) := by
    have h1 : HasStrictDerivAt ψ ((1 / 4 : ℝ) * Real.cos (φ 0)) (φ 0) :=
      (Real.hasStrictDerivAt_sin (φ 0)).const_mul (1 / 4 : ℝ)
    have hcos0 : Real.cos (φ 0) = 1 := by simp [φ]
    rw [hcos0, mul_one] at h1
    have h2 : ContinuousLinearMap.toSpanSingleton ℝ (1 / 4 : ℝ) =
        (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by ext; simp
    rw [← h2]
    exact h1.hasStrictFDerivAt
  have hcomp : HasStrictFDerivAt (ι ∘ ψ ∘ φ)
      (ι.comp (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp φ)) 0 :=
    ι.hasStrictFDerivAt.comp 0 (hψ.comp 0 φ.hasStrictFDerivAt)
  have heq_fun : (ι ∘ ψ ∘ φ) = hammersteinOp := by funext u; simp [ι, ψ, φ, hammersteinOp]
  have heq_deriv :
      ι.comp (((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp φ) =
        (1 / 4 : ℝ) • φ.smulRight (legendreUnitL2 0) := by ext u; simp [ι, φ]
  rwa [heq_fun, heq_deriv] at hcomp

private lemma leraySchauderIndex_hammersteinOp_ball :
    Dynamics.leraySchauderIndex (fun u ↦ hammersteinOp u + 0)
      (Metric.ball (0 : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) 1) ≠ 0 := by
  let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let U : Set H := Metric.ball 0 1
  let H_hom : ℝ → H → H := fun t u ↦ t • hammersteinOp u
  let K_img : Set H :=
    (fun c : ℝ ↦ c • legendreUnitL2 0) '' Set.Icc (-(1 / 4 : ℝ)) (1 / 4)
  have hK_comp : IsCompact K_img := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hadm : Dynamics.IsCompactAdmissibleHomotopyOn H_hom U := by
    refine ⟨Metric.isOpen_ball,
      (continuous_fst.smul (continuous_hammersteinOp.comp continuous_snd)).continuousOn,
      hK_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK_comp.isClosed), ?_⟩
    · rintro _ ⟨⟨t, u⟩, ⟨ht, _⟩, rfl⟩
      refine ⟨t * ((1 / 4 : ℝ) * Real.sin (⟪legendreUnitL2 0, u⟫)), ⟨?_, ?_⟩, ?_⟩
      · have h1 := Real.neg_one_le_sin (⟪legendreUnitL2 0, u⟫)
        nlinarith [ht.1, ht.2]
      · have h1 := Real.sin_le_one (⟪legendreUnitL2 0, u⟫)
        nlinarith [ht.1, ht.2]
      · simp [H_hom, hammersteinOp, mul_smul]
    · have hfix_set : {u ∈ U | ∃ t ∈ Set.Icc (0 : ℝ) 1, H_hom t u = u} = ({0} : Set H) := by
        ext u
        simp only [Set.mem_singleton_iff]
        refine ⟨?_, fun h ↦ h ▸ ⟨Metric.mem_ball_self zero_lt_one, 0, ⟨le_rfl, zero_le_one⟩,
          by simp [H_hom]⟩⟩
        rintro ⟨_, t, ht, htu⟩
        have hinner : ⟪legendreUnitL2 0, u⟫ =
            t * ((1 / 4 : ℝ) * Real.sin (⟪legendreUnitL2 0, u⟫)) := by
          conv_lhs => rw [← htu]
          simp [H_hom, hammersteinOp, real_inner_smul_right]
        have habs : |⟪legendreUnitL2 0, u⟫| ≤ (1 / 4) * |⟪legendreUnitL2 0, u⟫| := by
          conv_lhs => rw [hinner]
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have hsin_abs := Real.abs_sin_le_abs (x := ⟪legendreUnitL2 0, u⟫)
          nlinarith [abs_nonneg t, abs_nonneg (Real.sin (⟪legendreUnitL2 0, u⟫)),
            abs_nonneg ⟪legendreUnitL2 0, u⟫]
        have hs0 : ⟪legendreUnitL2 0, u⟫ = 0 :=
          abs_nonpos_iff.mp (by linarith [abs_nonneg ⟪legendreUnitL2 0, u⟫])
        rw [← htu]; simp [H_hom, hammersteinOp, hs0]
      rw [hfix_set]; exact isCompact_singleton
  have hhom := Dynamics.leraySchauderIndex_homotopy hadm
  have h0 : H_hom 0 = fun _ : H ↦ (0 : H) := by funext u; simp [H_hom]
  have h1 : H_hom 1 = fun u : H ↦ hammersteinOp u + 0 := by funext u; simp [H_hom]
  rw [h0, h1, Dynamics.leraySchauderIndex_const_of_mem Metric.isOpen_ball
    (Metric.mem_ball_self zero_lt_one)] at hhom
  rw [← hhom]
  exact one_ne_zero

/-- **Nonlinear Hammerstein / Nemytskii Witness (`Remark 5.2` & `Theorem 5.3`)**:
on the Hilbert space `L²([-1, 1])` equipped with `legendreGalerkinScheme`, the rank-1 Hammerstein
operator `hammersteinOp` is genuinely nonlinear, satisfies both `PaperGalerkinHypothesis` on
`Metric.ball 0 1` (with `0 ∈ Metric.ball 0 1`, unique solution `0`, and Leray–Schauder index
`1 ≠ 0`) and `LocalGalerkinHypothesis` at `x* = 0`, and admits unique local Galerkin fixed points
converging to `0` (where `existsUnique_galerkinFixedPoint_hilbert_one_add_eps` also applies via
`isSelfAdjoint_legendreGalerkinScheme_proj`). -/
theorem exists_hammerstein_nonlinear_galerkin_witness :
    let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
    let L : H →L[ℝ] H :=
      (1 / 4 : ℝ) • (innerSL ℝ (legendreUnitL2 0)).smulRight (legendreUnitL2 0)
    hammersteinOp (2 • legendreUnitL2 0) ≠ 2 • hammersteinOp (legendreUnitL2 0) ∧
      PaperGalerkinHypothesis hammersteinOp 0 (Metric.ball 0 1) ∧
      LocalGalerkinHypothesis hammersteinOp 0 0 L ∧
      ∃ (N : ℕ) (r C : ℝ) (x : ℕ → H),
        0 < r ∧ 0 < C ∧
        (∀ n ≥ N, x n ∈ Metric.closedBall 0 r ∧
          IsProjectedFixedPoint (legendreGalerkinScheme.proj n) hammersteinOp 0 (x n) ∧
          (∀ y ∈ Metric.closedBall 0 r,
            IsProjectedFixedPoint (legendreGalerkinScheme.proj n) hammersteinOp 0 y → y = x n) ∧
          ‖x n‖ ≤ C * ‖legendreGalerkinScheme.proj n 0‖) ∧
        Tendsto x atTop (𝓝 0) := by
  intro H L
  have hstrict := hasStrictFDerivAt_hammersteinOp_zero
  have hdiff : Differentiable ℝ hammersteinOp := by
    let φ : H →L[ℝ] ℝ := innerSL ℝ (legendreUnitL2 0)
    let ψ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * Real.sin t
    let ι : ℝ →L[ℝ] H := (ContinuousLinearMap.id ℝ ℝ).smulRight (legendreUnitL2 0)
    have hcd : ContDiff ℝ ⊤ (ι ∘ ψ ∘ φ) :=
      ι.contDiff.comp ((contDiff_const.mul Real.contDiff_sin).comp φ.contDiff)
    have heq : (ι ∘ ψ ∘ φ) = hammersteinOp := by funext u; simp [ι, ψ, φ, hammersteinOp]
    rw [← heq]; exact hcd.differentiable (by decide)
  have heig : ∀ v : H, L v = v → v = 0 := by
    intro v hv
    have hnorm : ‖v‖ ≤ (1 / 4) * ‖v‖ := by
      conv_lhs => rw [← hv]
      simp only [L, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      rw [norm_legendreUnitL2, mul_one]
      have hcs : |⟪legendreUnitL2 0, v⟫| ≤ ‖v‖ := by
        simpa [norm_legendreUnitL2] using abs_real_inner_le_norm (legendreUnitL2 0) v
      linarith
    exact norm_le_zero_iff.mp (by linarith [norm_nonneg v])
  have hnonlin : hammersteinOp (2 • legendreUnitL2 0) ≠ 2 • hammersteinOp (legendreUnitL2 0) := by
    intro heq
    have hinner := congrArg (fun u : H ↦ ⟪legendreUnitL2 0, u⟫) heq
    simp only [hammersteinOp_apply, real_inner_smul_right, legendreUnitL2_inner_eq, ↓reduceIte,
      mul_one, two_smul, inner_add_right] at hinner
    have hsin2 : Real.sin 2 = 2 * Real.sin 1 * Real.cos 1 := by
      simpa [two_mul] using Real.sin_two_mul 1
    have hsin1_pos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    have hcos1_lt : Real.cos 1 < 1 := by
      have hsq : Real.cos 1 ^ 2 + Real.sin 1 ^ 2 = 1 := Real.cos_sq_add_sin_sq 1
      nlinarith [sq_nonneg (Real.cos 1 - 1)]
    nlinarith
  have hfix0 : IsOperatorFixedPoint hammersteinOp 0 (0 : H) :=
    (isOperatorFixedPoint_iff hammersteinOp 0 0).mpr (by simp [hammersteinOp])
  have huniq0 : ∃! xStar : H,
      xStar ∈ Metric.ball (0 : H) 1 ∧ IsOperatorFixedPoint hammersteinOp 0 xStar := by
    refine ⟨0, ⟨Metric.mem_ball_self zero_lt_one, hfix0⟩, fun u ⟨_, hu⟩ ↦ ?_⟩
    rw [isOperatorFixedPoint_iff, add_zero] at hu
    have hinner : ⟪legendreUnitL2 0, u⟫ =
        (1 / 4 : ℝ) * Real.sin (⟪legendreUnitL2 0, u⟫) := by
      conv_lhs => rw [← hu]
      simp [hammersteinOp, real_inner_smul_right]
    have habs : |⟪legendreUnitL2 0, u⟫| ≤ (1 / 4) * |⟪legendreUnitL2 0, u⟫| := by
      conv_lhs => rw [hinner]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := ⟪legendreUnitL2 0, u⟫))
        (by norm_num)
    have hs0 : ⟪legendreUnitL2 0, u⟫ = 0 :=
      abs_nonpos_iff.mp (by linarith [abs_nonneg ⟪legendreUnitL2 0, u⟫])
    rw [← hu]; simp [hammersteinOp, hs0]
  have hloc : LocalGalerkinHypothesis hammersteinOp 0 0 L :=
    (localGalerkinHypothesis_iff hammersteinOp 0 0 L).mpr
      ⟨hfix0, isCompletelyContinuousOp_hammersteinOp, hstrict, heig⟩
  have hpaper : PaperGalerkinHypothesis hammersteinOp 0 (Metric.ball 0 1) :=
    (paperGalerkinHypothesis_iff hammersteinOp 0 (Metric.ball 0 1)).mpr
      ⟨isCompletelyContinuousOp_hammersteinOp, Metric.isOpen_ball,
        Metric.mem_ball_self zero_lt_one, huniq0, leraySchauderIndex_hammersteinOp_ball, hdiff,
        fun v hv ↦ heig v (by rwa [hstrict.hasFDerivAt.fderiv] at hv)⟩
  obtain ⟨N, r, C, x, hr, hC, hx_bound, hx_lim⟩ :=
    existsUnique_galerkinFixedPoint_nhds_and_tendsto legendreGalerkinScheme hloc
  refine ⟨hnonlin, hpaper, hloc, N, r, C, x, hr, hC, fun n hn ↦ ?_, hx_lim⟩
  obtain ⟨hmem, hfp, huniq, herr⟩ := hx_bound n hn
  exact ⟨hmem, hfp, huniq, by simpa only [sub_zero, zero_sub, norm_neg] using herr⟩

end HammersteinNonlinearWitness

end Papers.arxiv_2406_12264

