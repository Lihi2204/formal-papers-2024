module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2407_18182.Assumptions

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# State and Adjoint Trajectories, Well-Posedness, and Stability Bounds

Existence, global uniqueness on `[0, 1]`, absolute continuity, stability bounds, and reduced cost
and gradient carriers for the uncertain affine-control dynamical system of Melnikov and Milz
(`arXiv:2407.18182v2`, Section 4), formalized under standard Lean axioms. Perturbation sensitivity,
directional differentiability, gradient time-derivative bounds, and parameter measurability are
developed in `Papers.arxiv_2407_18182.StateAdjoint`, which publicly re-exports this module.

## Main declarations

- State trajectory (`\label{lem:stateadjointestimates}`(a)): `stateTraj`, `stateTraj_eq_projIcc`,
  `isStateSolution_stateTraj`, `continuousOn_stateTraj`, `stateTraj_eq_add_intervalIntegral`,
  `stateTraj_initial`, `stateTraj_mem_tube_all`, `stateTraj_mem_tube`,
  `eqOn_stateTraj_of_isStateSolution`, `absolutelyContinuousOnInterval_stateTraj`,
  `ae_hasDerivAt_stateTraj`, `norm_stateTraj_le`, `ae_norm_deriv_stateTraj_le`.
- Adjoint system (`\label{eq:adjoint-equation}`, `\label{lem:stateadjointestimates}`(b)):
  `gradXF`, `norm_gradXF_le`, `norm_gradXF_sub_le`, `lipschitzOnWith_gradXF`, `stateLinearOp`,
  `IsAdjointSolution`, `adjointTraj`, `isAdjointSolution_adjointTraj`,
  `continuousOn_adjointTraj`, `adjointTraj_terminal`, `eqOn_adjointTraj_of_isAdjointSolution`,
  `absolutelyContinuousOnInterval_adjointTraj`, `ae_hasDerivAt_adjointTraj`,
  `norm_adjointTraj_le_tight`, `norm_adjointTraj_le`, `ae_norm_deriv_adjointTraj_le`.
- Reduced cost & gradient carriers:
  `reducedCost`, `reducedGradCurve`, `reducedGradL2`, `reducedCostLipschitzConst`,
  `reducedGradLipschitzConst`, `reducedCost_nonneg`, `continuousOn_reducedGradCurve`,
  `reducedGradL2_coeFn_ae`, `inner_reducedGradL2`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`),
Section 4: `\label{eq:gradient-T}`,
`\label{lem:stateadjointestimates}`(a)–(b),
`\label{eq:adjointstabilityestimates}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### Private Measure Helpers -/

section PrivateHelpers

private lemma volume_restrict_Ioo_univ_one : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨volume_restrict_Ioo_univ_one⟩

private lemma restrict_Ioo_eq_restrict_Icc :
    volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

end PrivateHelpers

/-! ### 1. Canonical State Trajectory `stateTraj` and Global Well-Posedness -/

/-- Canonical trajectory on `ℝ` (constant outside `[0, 1]` via `Set.projIcc`) of the parameterized
initial value problem $\dot{x} = f_0(x, \xi) + f_1(x, \xi) u$, $x(0) = x_0(\xi)$, defaulting to `0`
when no Carathéodory solution exists. -/
noncomputable def stateTraj {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) : ℝ → StateSpace n :=
  @dite _ (∃ x, IsStateSolution f₀ f₁ x₀ u ξ x) (Classical.propDecidable _)
    (fun h ↦ fun t ↦ h.choose (Set.projIcc 0 1 zero_le_one t)) (fun _ ↦ 0)

theorem stateTraj_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    stateTraj f₀ f₁ x₀ u ξ =
      @dite _ (∃ x, IsStateSolution f₀ f₁ x₀ u ξ x) (Classical.propDecidable _)
        (fun h ↦ fun t ↦ h.choose (Set.projIcc 0 1 zero_le_one t)) (fun _ ↦ 0) := rfl

section StateWellPosedness

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- Tube-projected affine-control right-hand side $f(\mathrm{proj}_{X_0}(x), v, \xi)$. -/
noncomputable def projectedRHS
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (X₀ : Set (StateSpace n)) (x : StateSpace n) (v : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    StateSpace n :=
  affineControlRHS f₀ f₁ (Optimization.metricProj X₀ x) v ξ

omit [MeasurableSpace Ξ] in
theorem projectedRHS_def
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (X₀ : Set (StateSpace n)) (x : StateSpace n) (v : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    projectedRHS f₀ f₁ X₀ x v ξ = affineControlRHS f₀ f₁ (Optimization.metricProj X₀ x) v ξ := rfl

omit [MeasurableSpace Ξ] in
@[simp, grind =]
theorem projectedRHS_apply
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (X₀ : Set (StateSpace n)) (x : StateSpace n) (v : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    projectedRHS f₀ f₁ X₀ x v ξ = affineControlRHS f₀ f₁ (Optimization.metricProj X₀ x) v ξ := rfl

/-- Carathéodory Lipschitz regularity on `[0, 1]` of `projectedRHS` with constant
`rhsLipschitzConst Lf rψ`. -/
theorem isCaratheodoryLipschitzOn_projectedRHS
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ projectedRHS f₀ f₁ X₀ x (u t) ξ) 0 1 (fun _ ↦ rhsLipschitzConst Lf rψ) := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu]
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  have hu_asm : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.aestronglyMeasurable u
  refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hLf'.le, fun x ↦
      aestronglyMeasurable_const.add
        ((f₁ (Optimization.metricProj X₀ x) ξ).continuous.comp_aestronglyMeasurable hu_asm), ?_, ?_⟩
  · rw [show (fun t ↦ projectedRHS f₀ f₁ X₀ 0 (u t) ξ) = fun t ↦ f₀ 0 ξ + f₁ 0 ξ (u t) by
      ext t; simp [projectedRHS_apply, Optimization.metricProj_eq_self hX.zero_mem]]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((f₁ 0 ξ).integrable_comp (integrableOn_Icc_of_control u).1)
  · filter_upwards [ae_Icc_norm_le_of_mem_lInftyOpenBall hu] with t hut x y
    have h1 := norm_affineControlRHS_sub_le hR hrψ.le
      (Optimization.metricProj_mem hX.nonempty hX.isClosed hX.convex x)
      (Optimization.metricProj_mem hX.nonempty hX.isClosed hX.convex y) hut (u₂ := u t) ξ
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq (norm_nonneg _)] at h1
    have hproj : ‖Optimization.metricProj X₀ x - Optimization.metricProj X₀ y‖ ≤ ‖x - y‖ := by
      simpa only [NNReal.coe_one, one_mul] using
        (Optimization.lipschitzWith_one_metricProj X₀).norm_sub_le x y
    exact h1.trans (mul_le_mul_of_nonneg_left hproj hLf'.le)

/-- $L^1$-integrability on `[0, 1]` of `s ↦ affineControlRHS f₀ f₁ (y s) (u s) ξ` for any curve `y`
continuous on `[0, 1]`. -/
theorem integrableOn_rhs_of_continuousOn
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {y : ℝ → StateSpace n} (hy : ContinuousOn y (Set.Icc 0 1)) (u : ControlSpace m) (ξ : Ξ) :
    IntegrableOn (fun s ↦ affineControlRHS f₀ f₁ (y s) (u s) ξ) (Set.Icc 0 1) := by
  have hf₀_cont := (hR.contDiff_f₀ ξ).continuous.comp_continuousOn hy
  have hf₁_cont := (hR.contDiff_f₁ ξ).continuous.comp_continuousOn hy
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁_cont
  have hu_asm : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.aestronglyMeasurable u
  refine hf₀_cont.integrableOn_Icc.add
    (((integrableOn_Icc_of_control u).1.norm.const_mul (max M 0)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hf₁_cont.aestronglyMeasurable measurableSet_Icc).prodMk hu_asm)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact ((f₁ (y s) ξ).le_opNorm (u s)).trans
    (mul_le_mul_of_nonneg_right ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

private lemma eqOn_of_isStateSolution_of_mem_tube
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) {ξ : Ξ}
    {x y : ℝ → StateSpace n} (hx : IsStateSolution f₀ f₁ x₀ u ξ x)
    (hxX : ∀ t ∈ Icc (0 : ℝ) 1, x t ∈ X₀) (hy : IsStateSolution f₀ f₁ x₀ u ξ y) :
    EqOn y x (Icc 0 1) := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu]
  obtain ⟨U₀, hU₀_open, hsub, hlip0, hlip1, -⟩ := hR.exists_open_dyn_lipschitz ξ
  let S : Set ℝ := {T ∈ Icc (0 : ℝ) 1 | EqOn y x (Icc 0 T)}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun t ht ↦ by
    rw [le_antisymm ht.2 ht.1, hy.initial, hx.initial]⟩
  have hbdd : BddAbove S := ⟨1, fun _ hT ↦ hT.1.2⟩
  set Tstar := sSup S
  have hTstar_Icc : Tstar ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hT ↦ hT.1.2⟩
  have hTstar_mem : Tstar ∈ S := by
    refine ⟨hTstar_Icc, fun t ht ↦ ?_⟩
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · obtain ⟨T, hTS, htT⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp hlt; exact hTS.2 ⟨ht.1, htT.le⟩
    · rcases eq_or_lt_of_le hTstar_Icc.1 with h0 | hpos
      · rw [← h0, hy.initial, hx.initial]
      · let seq : ℕ → ℝ := fun k ↦ Tstar - Tstar / ((k : ℝ) + 1)
        have hseq_mem : ∀ k : ℕ, seq k ∈ Ico (0 : ℝ) Tstar := fun k ↦ by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          exact ⟨by dsimp only [seq]; linarith [div_le_self hpos.le hk1],
            by dsimp only [seq]; linarith [div_pos hpos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]⟩
        have hseq_eq : ∀ k : ℕ, y (seq k) = x (seq k) := fun k ↦ by
          obtain ⟨T, hTS, hkT⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).mp (hseq_mem k).2
          exact hTS.2 ⟨(hseq_mem k).1, hkT.le⟩
        have hseq_tend : Tendsto seq atTop (𝓝 Tstar) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_add tendsto_const_nhds))
        have hseq_nhds : Tendsto seq atTop (𝓝[Icc 0 1] Tstar) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Eventually.of_forall fun k ↦ ⟨(hseq_mem k).1, (hseq_mem k).2.le.trans hTstar_Icc.2⟩)
        exact tendsto_nhds_unique ((hy.continuousOn Tstar hTstar_Icc).tendsto.comp hseq_nhds)
          (((hx.continuousOn Tstar hTstar_Icc).tendsto.comp hseq_nhds).congr
            fun k ↦ (hseq_eq k).symm)
  suffices hT1 : Tstar = 1 by simpa only [hT1] using hTstar_mem.2
  by_contra hne1
  have hlt1 : Tstar < 1 := lt_of_le_of_ne hTstar_Icc.2 hne1
  have hyT_mem : y Tstar ∈ U₀ := by
    rw [hTstar_mem.2 (right_mem_Icc.mpr hTstar_Icc.1)]; exact hsub (hxX Tstar hTstar_Icc)
  obtain ⟨V, hV_open, hV_eq⟩ := continuousOn_iff'.mp hy.continuousOn U₀ hU₀_open
  have hTV : Tstar ∈ V := by
    have hm : Tstar ∈ y ⁻¹' U₀ ∩ Icc 0 1 := ⟨hyT_mem, hTstar_Icc⟩; rw [hV_eq] at hm; exact hm.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open Tstar hTV
  set T₁ : ℝ := min 1 (Tstar + δ / 2)
  have hT₁_gt : Tstar < T₁ := lt_min hlt1 (by linarith)
  have hT₁_Icc : T₁ ∈ Icc (0 : ℝ) 1 := ⟨hTstar_Icc.1.trans hT₁_gt.le, min_le_left _ _⟩
  have hy_U₀ : ∀ s ∈ Icc (0 : ℝ) T₁, y s ∈ U₀ := fun s hs ↦ by
    rcases le_or_gt s Tstar with hle | hgt
    · rw [hTstar_mem.2 ⟨hs.1, hle⟩]; exact hsub (hxX s ⟨hs.1, hle.trans hTstar_Icc.2⟩)
    · have hsV : s ∈ V ∩ Icc 0 1 := by
        refine ⟨hball ?_, hs.1, hs.2.trans hT₁_Icc.2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith [min_le_right 1 (Tstar + δ / 2), hs.2]⟩
      rw [← hV_eq] at hsV; exact hsV.1
  set K : ℝ := Lf * (1 + 2 * rψ)
  have hK : 0 < K := mul_pos hR.lf_pos (by linarith)
  have hy_int := integrableOn_rhs_of_continuousOn hR hy.continuousOn u ξ
  have hx_int := integrableOn_rhs_of_continuousOn hR hx.continuousOn u ξ
  have hdiff_cont : ContinuousOn (fun r ↦ ‖y r - x r‖) (Icc 0 T₁) :=
    (hy.continuousOn.sub hx.continuousOn).norm.mono (Icc_subset_Icc_right hT₁_Icc.2)
  have hgr : ∀ r ∈ Icc (0 : ℝ) T₁, ‖y r - x r‖ ≤ 0 + ∫ s in (0 : ℝ)..r, K * ‖y s - x s‖ := by
    intro r hr
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hT₁_Icc.2⟩
    have hy_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hy_int.mono_set (Icc_subset_Icc_right hr1.2))
    have hx_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hx_int.mono_set (Icc_subset_Icc_right hr1.2))
    have hdom_i : IntervalIntegrable (fun s ↦ K * ‖y s - x s‖) volume 0 r :=
      ((hdiff_cont.const_mul K).mono
        (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable
    have hpt : ∀ᵐ s, s ∈ Ioc (0 : ℝ) r →
        ‖affineControlRHS f₀ f₁ (y s) (u s) ξ - affineControlRHS f₀ f₁ (x s) (u s) ξ‖ ≤
          K * ‖y s - x s‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_Icc_norm_le_of_mem_lInftyOpenBall hu)] with s hsu hsr
      have hsT₁ : s ∈ Icc (0 : ℝ) T₁ := ⟨hsr.1.le, hsr.2.trans hr.2⟩
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hsT₁.1, hsT₁.2.trans hT₁_Icc.2⟩
      have h0 : ‖f₀ (y s) ξ - f₀ (x s) ξ‖ ≤ Lf * ‖y s - x s‖ := by
        simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
          hlip0.norm_sub_le (hy_U₀ s hsT₁) (hsub (hxX s hs1))
      have hd1 : ‖f₁ (y s) ξ - f₁ (x s) ξ‖ ≤ Lf * ‖y s - x s‖ := by
        simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
          hlip1.norm_sub_le (hy_U₀ s hsT₁) (hsub (hxX s hs1))
      have h1 : ‖(f₁ (y s) ξ - f₁ (x s) ξ) (u s)‖ ≤ Lf * (2 * rψ) * ‖y s - x s‖ :=
        ((f₁ (y s) ξ - f₁ (x s) ξ).le_opNorm _).trans
          ((mul_le_mul hd1 (hsu hs1) (norm_nonneg _) (mul_nonneg hR.lf_pos.le (norm_nonneg _))
            ).trans_eq (by ring))
      calc ‖affineControlRHS f₀ f₁ (y s) (u s) ξ - affineControlRHS f₀ f₁ (x s) (u s) ξ‖
        _ = ‖(f₀ (y s) ξ - f₀ (x s) ξ) + (f₁ (y s) ξ - f₁ (x s) ξ) (u s)‖ := by
            simp only [affineControlRHS_apply, sub_apply]; abel_nf
        _ ≤ ‖f₀ (y s) ξ - f₀ (x s) ξ‖ + ‖(f₁ (y s) ξ - f₁ (x s) ξ) (u s)‖ := norm_add_le _ _
        _ ≤ K * ‖y s - x s‖ := by dsimp only [K]; linarith
    have hsub_eq : y r - x r = ∫ s in (0 : ℝ)..r,
        (affineControlRHS f₀ f₁ (y s) (u s) ξ - affineControlRHS f₀ f₁ (x s) (u s) ξ) := by
      rw [hy.2 r hr1, hx.2 r hr1, intervalIntegral.integral_sub hy_i hx_i]; abel
    rw [zero_add, hsub_eq]; exact intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt hdom_i
  have hzero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hdiff_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hK.le) hgr
  exact not_le_of_gt hT₁_gt (le_csSup hbdd ⟨hT₁_Icc, fun r hr ↦ by
    have hb := hzero r hr; rw [zero_mul] at hb; exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)⟩)

omit [MeasurableSpace Ξ] in
/-- Outside `[0, 1]`, `stateTraj` agrees with its value at `Set.projIcc 0 1 zero_le_one t`. -/
theorem stateTraj_eq_projIcc (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) (t : ℝ) :
    stateTraj f₀ f₁ x₀ u ξ t = stateTraj f₀ f₁ x₀ u ξ (Set.projIcc 0 1 zero_le_one t) := by
  obtain ⟨x, hx, -⟩ := hX.exists_stateSolution_forall_mem ξ hu
  have hex : ∃ z, IsStateSolution f₀ f₁ x₀ u ξ z := ⟨x, hx⟩
  have hdef := stateTraj_def f₀ f₁ x₀ u ξ
  rw [dite_eq_left hex] at hdef
  rw [congrFun hdef t, congrFun hdef (Set.projIcc 0 1 zero_le_one t : ℝ)]
  simp [Set.projIcc_of_mem zero_le_one (Set.projIcc 0 1 zero_le_one t).2]

/-- Agreement on `[0, 1]` between `stateTraj` and the forward Carathéodory solution of
`projectedRHS`. -/
theorem stateTraj_eqOn_projected_forwardSol
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    Set.EqOn (stateTraj f₀ f₁ x₀ u ξ)
      ((isCaratheodoryLipschitzOn_projectedRHS hX hR hu ξ).forwardSol (x₀ ξ)) (Set.Icc 0 1) := by
  obtain ⟨x, hx, hxX⟩ := hX.exists_stateSolution_forall_mem ξ hu
  have hex : ∃ z, IsStateSolution f₀ f₁ x₀ u ξ z := ⟨x, hx⟩
  set hf_proj := isCaratheodoryLipschitzOn_projectedRHS hX hR hu ξ
  have hx_eq_fwd : EqOn x (hf_proj.forwardSol (x₀ ξ)) (Icc 0 1) :=
    hf_proj.eqOn_forwardSol_of_eq_add_intervalIntegral hx.continuousOn fun t ht ↦ by
      rw [hx.2 t ht]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs1 : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le ht.1 ▸ hs) |> fun h ↦ ⟨h.1, h.2.trans ht.2⟩
      simp [projectedRHS_apply, Optimization.metricProj_eq_self (hxX s hs1)]
  intro t ht
  have hdef := congrFun (stateTraj_def f₀ f₁ x₀ u ξ) t
  rw [dite_eq_left hex] at hdef
  rw [hdef, Set.projIcc_of_mem zero_le_one ht]
  exact (eqOn_of_isStateSolution_of_mem_tube hR hu hx hxX hex.choose_spec ht).trans (hx_eq_fwd ht)

/-- Every control `u ∈ lInftyOpenBall m (2 * rψ)` yields a genuine Carathéodory state solution
`stateTraj f₀ f₁ x₀ u ξ` on `[0, 1]`. -/
theorem isStateSolution_stateTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    IsStateSolution f₀ f₁ x₀ u ξ (stateTraj f₀ f₁ x₀ u ξ) := by
  obtain ⟨x, hx, hxX⟩ := hX.exists_stateSolution_forall_mem ξ hu
  have hex : ∃ z, IsStateSolution f₀ f₁ x₀ u ξ z := ⟨x, hx⟩
  have heq : EqOn (stateTraj f₀ f₁ x₀ u ξ) x (Icc 0 1) := fun t ht ↦ by
    have hdef := congrFun (stateTraj_def f₀ f₁ x₀ u ξ) t
    rw [dite_eq_left hex] at hdef
    rw [hdef, Set.projIcc_of_mem zero_le_one ht]
    exact eqOn_of_isStateSolution_of_mem_tube hR hu hx hxX hex.choose_spec ht
  refine ⟨hx.continuousOn.congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, hx.2 t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs1 : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le ht.1 ▸ hs) |> fun h ↦ ⟨h.1, h.2.trans ht.2⟩
  rw [heq hs1]

/-- Continuity of `stateTraj f₀ f₁ x₀ u ξ` on `[0, 1]`. -/
theorem continuousOn_stateTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ContinuousOn (stateTraj f₀ f₁ x₀ u ξ) (Set.Icc 0 1) :=
  (isStateSolution_stateTraj hX hR hu ξ).continuousOn

/-- Integral equation satisfied by `stateTraj f₀ f₁ x₀ u ξ` on `[0, 1]`. -/
theorem stateTraj_eq_add_intervalIntegral (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, stateTraj f₀ f₁ x₀ u ξ t = x₀ ξ +
      ∫ s in (0 : ℝ)..t, affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ s) (u s) ξ :=
  (isStateSolution_stateTraj hX hR hu ξ).eq_add_intervalIntegral

/-- Initial value `stateTraj f₀ f₁ x₀ u ξ 0 = x₀ ξ`. -/
theorem stateTraj_initial (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    stateTraj f₀ f₁ x₀ u ξ 0 = x₀ ξ :=
  (isStateSolution_stateTraj hX hR hu ξ).initial

/-- Every value of `stateTraj f₀ f₁ x₀ u ξ` lies in the compact convex tube `X₀` at all `t : ℝ`. -/
theorem stateTraj_mem_tube_all (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) (t : ℝ) :
    stateTraj f₀ f₁ x₀ u ξ t ∈ X₀ := by
  obtain ⟨x, hx, hxX⟩ := hX.exists_stateSolution_forall_mem ξ hu
  have hex : ∃ z, IsStateSolution f₀ f₁ x₀ u ξ z := ⟨x, hx⟩
  have hdef := congrFun (stateTraj_def f₀ f₁ x₀ u ξ) t
  rw [dite_eq_left hex] at hdef; rw [hdef]
  have hp := (Set.projIcc 0 1 zero_le_one t).2
  rw [eqOn_of_isStateSolution_of_mem_tube hR hu hx hxX hex.choose_spec hp]; exact hxX _ hp

/-- Pointwise tube invariance `stateTraj f₀ f₁ x₀ u ξ t ∈ X₀` for all `t ∈ [0, 1]`. -/
theorem stateTraj_mem_tube (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, stateTraj f₀ f₁ x₀ u ξ t ∈ X₀ :=
  fun t _ ↦ stateTraj_mem_tube_all hX hR hu ξ t

/-- **Global uniqueness on `[0, 1]`**: any Carathéodory solution `y` of the state ODE agrees on
`[0, 1]` with `stateTraj f₀ f₁ x₀ u ξ`. -/
theorem eqOn_stateTraj_of_isStateSolution (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) {ξ : Ξ}
    {y : ℝ → StateSpace n} (hy : IsStateSolution f₀ f₁ x₀ u ξ y) :
    Set.EqOn y (stateTraj f₀ f₁ x₀ u ξ) (Set.Icc 0 1) :=
  eqOn_of_isStateSolution_of_mem_tube hR hu
    (isStateSolution_stateTraj hX hR hu ξ) (stateTraj_mem_tube hX hR hu ξ) hy

/-- Absolute continuity of `stateTraj f₀ f₁ x₀ u ξ` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_stateTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    AbsolutelyContinuousOnInterval (stateTraj f₀ f₁ x₀ u ξ) 0 1 :=
  ((isCaratheodoryLipschitzOn_projectedRHS hX hR hu ξ
    ).absolutelyContinuousOnInterval_forwardSol (x₀ ξ)).congr fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (stateTraj_eqOn_projected_forwardSol hX hR hu ξ ht).symm

/-- Almost-everywhere differential equation satisfied by `stateTraj f₀ f₁ x₀ u ξ` on `(0, 1)`. -/
theorem ae_hasDerivAt_stateTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (stateTraj f₀ f₁ x₀ u ξ)
        (affineControlRHS f₀ f₁ (stateTraj f₀ f₁ x₀ u ξ t) (u t) ξ) t := by
  have hac_iff := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := stateTraj f₀ f₁ x₀ u ξ) zero_le_one
    (integrableOn_rhs_of_continuousOn hR (continuousOn_stateTraj hX hR hu ξ) u ξ)
  rw [← restrict_Ioo_eq_restrict_Icc] at hac_iff
  refine (hac_iff.mpr fun t ht ↦ ?_).2
  rw [stateTraj_initial hX hR hu ξ]; exact stateTraj_eq_add_intervalIntegral hX hR hu ξ t ht

/-- **State trajectory stability bound**: if `‖x₀ ξ‖ ≤ V₀`, then for all `t ∈ [0, 1]`,
`‖stateTraj f₀ f₁ x₀ u ξ t‖ ≤ (1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ)`. -/
theorem norm_stateTraj_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {V₀ : ℝ} (hV₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀)
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖stateTraj f₀ f₁ x₀ u ξ t‖ ≤ (1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ) := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu]
  have hV₀_nn : 0 ≤ V₀ := (norm_nonneg (x₀ ξ)).trans (hV₀ ξ)
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  set x := stateTraj f₀ f₁ x₀ u ξ
  have hy_cont : ContinuousOn (fun t ↦ ‖x t‖ + 2 * rψ + 1) (Icc 0 1) :=
    ((continuousOn_stateTraj hX hR hu ξ).norm.add continuousOn_const).add continuousOn_const
  have hgr : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ + 2 * rψ + 1 ≤
      (1 + 2 * rψ + V₀) + ∫ s in (0 : ℝ)..t, Lf' * (‖x s‖ + 2 * rψ + 1) := by
    intro t ht
    have hdom_i : IntervalIntegrable (fun s ↦ Lf' * (‖x s‖ + 2 * rψ + 1)) volume 0 t :=
      ((hy_cont.const_mul Lf').mono
        (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hpt : ∀ᵐ s, s ∈ Ioc (0 : ℝ) t →
        ‖affineControlRHS f₀ f₁ (x s) (u s) ξ‖ ≤ Lf' * (‖x s‖ + 2 * rψ + 1) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_Icc_norm_le_of_mem_lInftyOpenBall hu)] with s hsu hst
      have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1.le, hst.2.trans ht.2⟩
      exact norm_affineControlRHS_le hR hX.zero_mem hrψ.le
        (stateTraj_mem_tube hX hR hu ξ s hs1) (hsu hs1) ξ
    have hnorm_xt : ‖x t‖ ≤ V₀ + ∫ s in (0 : ℝ)..t, Lf' * (‖x s‖ + 2 * rψ + 1) := by
      rw [show x t = x₀ ξ + ∫ s in (0 : ℝ)..t, affineControlRHS f₀ f₁ (x s) (u s) ξ from
        stateTraj_eq_add_intervalIntegral hX hR hu ξ t ht]
      exact (norm_add_le _ _).trans (add_le_add (hV₀ ξ)
        (intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom_i))
    linarith
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hLf'.le) hgr
  intro t ht
  have hb := hres t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  have h1 := hb.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hLf'.le ht.2)) (by positivity))
  linarith

/-- **State time-derivative stability bound**: for a.e. `t ∈ (0, 1)`,
`‖deriv (stateTraj ... t)‖ ≤ rhsLipschitzConst Lf rψ * (‖stateTraj ... t‖ + 2 * rψ + 1)`. -/
theorem ae_norm_deriv_stateTraj_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (stateTraj f₀ f₁ x₀ u ξ) t‖ ≤
        rhsLipschitzConst Lf rψ * (‖stateTraj f₀ f₁ x₀ u ξ t‖ + 2 * rψ + 1) := by
  have hrψ : 0 < rψ := by linarith [pos_of_mem_lInftyOpenBall hu]
  filter_upwards [ae_hasDerivAt_stateTraj hX hR hu ξ,
    ae_norm_le_of_mem_lInftyOpenBall hu] with t hderiv hut
  rw [hderiv.deriv]
  exact norm_affineControlRHS_le hR hX.zero_mem hrψ.le
    (stateTraj_mem_tube_all hX hR hu ξ t) hut ξ

end StateWellPosedness

/-! ### 2. Terminal Gradient `gradXF`, Adjoint System, and Stability Bounds -/

/-- Riesz Euclidean gradient $\nabla_x F(x, \xi) \in \mathbb{R}^n$ of the terminal cost
$F(\cdot, \xi)$. -/
noncomputable def gradXF {n : ℕ} {Ξ : Type*} (F : StateSpace n → Ξ → ℝ)
    (x : StateSpace n) (ξ : Ξ) : StateSpace n :=
  (InnerProductSpace.toDual ℝ (StateSpace n)).symm (fderiv ℝ (fun y ↦ F y ξ) x)

theorem gradXF_def {n : ℕ} {Ξ : Type*} (F : StateSpace n → Ξ → ℝ)
    (x : StateSpace n) (ξ : Ξ) :
    gradXF F x ξ =
      (InnerProductSpace.toDual ℝ (StateSpace n)).symm (fderiv ℝ (fun y ↦ F y ξ) x) := rfl

@[simp, grind =]
theorem inner_gradXF_left {n : ℕ} {Ξ : Type*} (F : StateSpace n → Ξ → ℝ)
    (x v : StateSpace n) (ξ : Ξ) :
    ⟪gradXF F x ξ, v⟫_ℝ = fderiv ℝ (fun y ↦ F y ξ) x v := by
  rw [gradXF_def, InnerProductSpace.toDual_symm_apply]

@[simp, grind =]
theorem inner_gradXF_right {n : ℕ} {Ξ : Type*} (F : StateSpace n → Ξ → ℝ)
    (x v : StateSpace n) (ξ : Ξ) :
    ⟪v, gradXF F x ξ⟫_ℝ = fderiv ℝ (fun y ↦ F y ξ) x v := by
  rw [real_inner_comm, inner_gradXF_left]

section AdjointSystem

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- Uniform Euclidean norm bound `‖gradXF F x ξ‖ ≤ LF'` on `X₀`. -/
theorem norm_gradXF_le (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {x : StateSpace n} (hx : x ∈ X₀) (ξ : Ξ) : ‖gradXF F x ξ‖ ≤ LF' := by
  rw [gradXF_def, LinearIsometryEquiv.norm_map]; exact hR.norm_fderiv_cost_le hx ξ

/-- Pointwise Lipschitz bound `‖gradXF F x₁ ξ - gradXF F x₂ ξ‖ ≤ LF' * ‖x₁ - x₂‖` on `X₀`. -/
theorem norm_gradXF_sub_le (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {x₁ x₂ : StateSpace n} (hx₁ : x₁ ∈ X₀) (hx₂ : x₂ ∈ X₀) (ξ : Ξ) :
    ‖gradXF F x₁ ξ - gradXF F x₂ ξ‖ ≤ LF' * ‖x₁ - x₂‖ := by
  rw [gradXF_def, gradXF_def, ← map_sub, LinearIsometryEquiv.norm_map]
  simpa only [Real.coe_toNNReal _ hR.lf'_pos.le] using
    (hR.lipschitzOnWith_fderiv_cost ξ).norm_sub_le hx₁ hx₂

/-- `LF'`-Lipschitzness of `x ↦ gradXF F x ξ` on `X₀`. -/
theorem lipschitzOnWith_gradXF (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal LF') (fun x ↦ gradXF F x ξ) X₀ :=
  LipschitzOnWith.of_dist_le_mul fun _ hx₁ _ hx₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hR.lf'_pos.le]
    exact norm_gradXF_sub_le hR hx₁ hx₂ ξ

/-- Linearized state operator $A^{u, \xi}(t) := D_x f(x^u(t, \xi), u(t), \xi)$. -/
noncomputable def stateLinearOp {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (t : ℝ) :
    StateSpace n →L[ℝ] StateSpace n :=
  fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y (u t) ξ) (stateTraj f₀ f₁ x₀ u ξ t)

theorem stateLinearOp_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (t : ℝ) :
    stateLinearOp f₀ f₁ x₀ u ξ t =
      fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y (u t) ξ) (stateTraj f₀ f₁ x₀ u ξ t) := rfl

/-- Backward Carathéodory integral solution on `[0, 1]` to the adjoint terminal-value problem
$\dot{p}(t) = -D_x f(x^u(t, \xi), u(t), \xi)^* p(t)$, $p(1) = \nabla_x F(x^u(1, \xi), \xi)$. -/
def IsAdjointSolution {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (p : ℝ → StateSpace n) : Prop :=
  ContinuousOn p (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, p t = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ +
      ∫ s in t..(1 : ℝ), (stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s)

theorem isAdjointSolution_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (p : ℝ → StateSpace n) :
    IsAdjointSolution f₀ f₁ F x₀ u ξ p =
      (ContinuousOn p (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, p t = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ +
          ∫ s in t..(1 : ℝ), (stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s)) := rfl

@[simp, grind =]
theorem isAdjointSolution_iff {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ}
    {p : ℝ → StateSpace n} :
    IsAdjointSolution f₀ f₁ F x₀ u ξ p ↔
      ContinuousOn p (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, p t = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ +
          ∫ s in t..(1 : ℝ), (stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s) := Iff.rfl

/-- Continuity on `[0, 1]` of any `IsAdjointSolution`. -/
theorem IsAdjointSolution.continuousOn {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ}
    {p : ℝ → StateSpace n} (hp : IsAdjointSolution f₀ f₁ F x₀ u ξ p) :
    ContinuousOn p (Set.Icc 0 1) := hp.1

/-- Terminal condition `p 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ` of any `IsAdjointSolution`. -/
theorem IsAdjointSolution.terminal {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ}
    {p : ℝ → StateSpace n} (hp : IsAdjointSolution f₀ f₁ F x₀ u ξ p) :
    p 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hp.2 1 (right_mem_Icc.mpr zero_le_one)

/-- Canonical adjoint trajectory on `ℝ` (constant outside `[0, 1]` via `Set.projIcc`) solving
`IsAdjointSolution` on `[0, 1]`, defaulting to `0` when no solution exists. -/
noncomputable def adjointTraj {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    ℝ → StateSpace n :=
  @dite _ (∃ p, IsAdjointSolution f₀ f₁ F x₀ u ξ p) (Classical.propDecidable _)
    (fun h ↦ fun t ↦ h.choose (Set.projIcc 0 1 zero_le_one t)) (fun _ ↦ 0)

theorem adjointTraj_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    adjointTraj f₀ f₁ F x₀ u ξ =
      @dite _ (∃ p, IsAdjointSolution f₀ f₁ F x₀ u ξ p) (Classical.propDecidable _)
        (fun h ↦ fun t ↦ h.choose (Set.projIcc 0 1 zero_le_one t)) (fun _ ↦ 0) := rfl

/-- Strong measurability on `[0, 1]` of the linearized state operator `stateLinearOp`. -/
theorem aestronglyMeasurable_stateLinearOp
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    AEStronglyMeasurable (stateLinearOp f₀ f₁ x₀ u ξ) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hdf₀ := hR.contDiff_f₀ ξ; have hdf₁ := hR.contDiff_f₁ ξ
  have hx_cont := continuousOn_stateTraj hX hR hu ξ
  have hD0_cont := (hdf₀.continuous_fderiv one_ne_zero).comp_continuousOn hx_cont
  have hD1_cont := (hdf₁.continuous_fderiv one_ne_zero).comp_continuousOn hx_cont
  have hu_asm : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.aestronglyMeasurable u
  let flipCLM := (ContinuousLinearMap.flipₗᵢ ℝ (StateSpace n) (EuclideanSpace ℝ (Fin m))
    (StateSpace n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hflip_asm : AEStronglyMeasurable
      (fun t ↦ (fderiv ℝ (fun y ↦ f₁ y ξ) (stateTraj f₀ f₁ x₀ u ξ t)).flip (u t))
      (volume.restrict (Icc (0 : ℝ) 1)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((flipCLM.continuous.comp_aestronglyMeasurable
        (hD1_cont.aestronglyMeasurable measurableSet_Icc)).prodMk hu_asm)
  have heq : stateLinearOp f₀ f₁ x₀ u ξ = fun t ↦
      fderiv ℝ (fun y ↦ f₀ y ξ) (stateTraj f₀ f₁ x₀ u ξ t) +
        (fderiv ℝ (fun y ↦ f₁ y ξ) (stateTraj f₀ f₁ x₀ u ξ t)).flip (u t) := by
    ext t v
    rw [stateLinearOp_def, fderiv_affineControlRHS
      ((hdf₀.differentiable one_ne_zero) _) ((hdf₁.differentiable one_ne_zero) _) (u t)]
  rw [heq]; exact (hD0_cont.aestronglyMeasurable measurableSet_Icc).add hflip_asm

/-- Almost-everywhere operator-norm bound `‖stateLinearOp ... t‖ ≤ rhsLipschitzConst Lf rψ` on
`[0, 1]`. -/
theorem ae_norm_stateLinearOp_le
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ‖stateLinearOp f₀ f₁ x₀ u ξ t‖ ≤ rhsLipschitzConst Lf rψ := by
  filter_upwards [ae_Icc_norm_le_of_mem_lInftyOpenBall hu] with t hut
  exact norm_fderiv_affineControlRHS_le hR (stateTraj_mem_tube_all hX hR hu ξ t) hut ξ

/-- $L^1$-integrability on `[0, 1]` of `t ↦ ‖stateLinearOp ... t‖`. -/
theorem integrableOn_norm_stateLinearOp
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    IntegrableOn (fun t ↦ ‖stateLinearOp f₀ f₁ x₀ u ξ t‖) (Set.Icc 0 1) := by
  refine (integrableOn_const (C := rhsLipschitzConst Lf rψ) (hs := measure_Icc_lt_top.ne)).mono'
    (aestronglyMeasurable_stateLinearOp hX hR hu ξ).norm ?_
  filter_upwards [ae_norm_stateLinearOp_le hX hR hu ξ] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact ht

/-- Carathéodory Lipschitz regularity on `[0, 1]` of the adjoint vector field with exact operator
norm bound. -/
theorem isCaratheodoryLipschitzOn_adjoint
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t p ↦ -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint p) 0 1
      (fun t ↦ ‖stateLinearOp f₀ f₁ x₀ u ξ t‖) := by
  simpa only [sub_zero] using ODE.isCaratheodoryLipschitzOn_neg_adjoint zero_le_one
    (aestronglyMeasurable_stateLinearOp hX hR hu ξ)
    (integrableOn_norm_stateLinearOp hX hR hu ξ) (integrableOn_zero (μ := volume))

/-- Carathéodory Lipschitz regularity on `[0, 1]` of the adjoint vector field with constant bound
`rhsLipschitzConst Lf rψ`. -/
theorem isCaratheodoryLipschitzOn_adjoint_const
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t p ↦ -(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint p) 0 1
      (fun _ ↦ rhsLipschitzConst Lf rψ) := by
  have h0 := isCaratheodoryLipschitzOn_adjoint hX hR hu ξ
  refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ (rhsLipschitzConst_pos hR.lf_pos rψ).le,
    h0.aestronglyMeasurable, h0.integrableOn_zero, ?_⟩
  filter_upwards [h0.ae_lipschitz, ae_norm_stateLinearOp_le hX hR hu ξ] with t hlip hle x y
  exact (hlip x y).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma adjointTraj_eqOn_backwardSol
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    EqOn (adjointTraj f₀ f₁ F x₀ u ξ)
      ((isCaratheodoryLipschitzOn_adjoint hX hR hu ξ).backwardSol
        (gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ)) (Icc 0 1) := by
  set hf := isCaratheodoryLipschitzOn_adjoint hX hR hu ξ
  set p1 := gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ
  have hex : ∃ p, IsAdjointSolution f₀ f₁ F x₀ u ξ p :=
    ⟨hf.backwardSol p1, hf.continuousOn_backwardSol p1, fun t ht ↦ by
      rw [hf.backwardSol_eq_sub_intervalIntegral p1 t ht, intervalIntegral.integral_neg,
        sub_neg_eq_add]⟩
  intro t ht
  have hdef := congrFun (adjointTraj_def f₀ f₁ F x₀ u ξ) t
  rw [dite_eq_left hex] at hdef
  rw [hdef, Set.projIcc_of_mem zero_le_one ht]
  exact hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hex.choose_spec.continuousOn
    (fun r hr ↦ by rw [intervalIntegral.integral_neg, sub_neg_eq_add]; exact hex.choose_spec.2 r hr)
    ht

/-- `adjointTraj` solves `IsAdjointSolution` on `[0, 1]`. -/
theorem isAdjointSolution_adjointTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    IsAdjointSolution f₀ f₁ F x₀ u ξ (adjointTraj f₀ f₁ F x₀ u ξ) := by
  set hf := isCaratheodoryLipschitzOn_adjoint hX hR hu ξ
  set p1 := gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ
  have heq := adjointTraj_eqOn_backwardSol hX hR hu ξ
  refine ⟨(hf.continuousOn_backwardSol p1).congr heq, fun t ht ↦ ?_⟩
  rw [heq ht, hf.backwardSol_eq_sub_intervalIntegral p1 t ht, intervalIntegral.integral_neg,
    sub_neg_eq_add]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs1 : s ∈ Icc (0 : ℝ) 1 := (uIcc_of_le ht.2 ▸ hs) |> fun h ↦ ⟨ht.1.trans h.1, h.2⟩
  rw [heq hs1]

/-- Continuity of `adjointTraj` on `[0, 1]`. -/
theorem continuousOn_adjointTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ContinuousOn (adjointTraj f₀ f₁ F x₀ u ξ) (Set.Icc 0 1) :=
  (isAdjointSolution_adjointTraj hX hR hu ξ).continuousOn

/-- Terminal condition `adjointTraj f₀ f₁ F x₀ u ξ 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ`. -/
theorem adjointTraj_terminal (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    adjointTraj f₀ f₁ F x₀ u ξ 1 = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ :=
  (isAdjointSolution_adjointTraj hX hR hu ξ).terminal

/-- **Global uniqueness of the adjoint trajectory on `[0, 1]`**. -/
theorem eqOn_adjointTraj_of_isAdjointSolution (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) {ξ : Ξ}
    {q : ℝ → StateSpace n} (hq : IsAdjointSolution f₀ f₁ F x₀ u ξ q) :
    Set.EqOn q (adjointTraj f₀ f₁ F x₀ u ξ) (Set.Icc 0 1) :=
  ((isCaratheodoryLipschitzOn_adjoint hX hR hu ξ).eqOn_backwardSol_of_eq_sub_intervalIntegral
    hq.continuousOn fun t ht ↦ by
      rw [intervalIntegral.integral_neg, sub_neg_eq_add]; exact hq.2 t ht).trans
    (adjointTraj_eqOn_backwardSol hX hR hu ξ).symm

/-- Absolute continuity of `adjointTraj` on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_adjointTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    AbsolutelyContinuousOnInterval (adjointTraj f₀ f₁ F x₀ u ξ) 0 1 :=
  ((isCaratheodoryLipschitzOn_adjoint hX hR hu ξ
    ).absolutelyContinuousOnInterval_backwardSol _).congr fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (adjointTraj_eqOn_backwardSol hX hR hu ξ ht).symm

/-- Almost-everywhere differential equation satisfied by `adjointTraj` on `(0, 1)`. -/
theorem ae_hasDerivAt_adjointTraj (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (adjointTraj f₀ f₁ F x₀ u ξ)
        (-(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t)) t := by
  have hint := (isCaratheodoryLipschitzOn_adjoint hX hR hu ξ).integrableOn_comp
    (continuousOn_adjointTraj hX hR hu ξ)
  have hac_iff :=
    ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := adjointTraj f₀ f₁ F x₀ u ξ) zero_le_one hint
  rw [← restrict_Ioo_eq_restrict_Icc] at hac_iff
  refine (hac_iff.mpr fun t ht ↦ ?_).2
  rw [adjointTraj_terminal hX hR hu ξ, intervalIntegral.integral_neg, sub_neg_eq_add]
  exact (isAdjointSolution_adjointTraj hX hR hu ξ).2 t ht

/-- Sharp adjoint norm bound `‖adjointTraj ... t‖ ≤ LF' * Real.exp (rhsLipschitzConst Lf rψ)` on
`[0, 1]`. -/
theorem norm_adjointTraj_le_tight (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ ≤ LF' * Real.exp (rhsLipschitzConst Lf rψ) := by
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hR.lf_pos rψ
  set p := adjointTraj f₀ f₁ F x₀ u ξ
  have hp_sol := isAdjointSolution_adjointTraj hX hR hu ξ
  have hp1_le : ‖gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ‖ ≤ LF' :=
    norm_gradXF_le hR (stateTraj_mem_tube_all hX hR hu ξ 1) ξ
  have hgr : ∀ t ∈ Icc (0 : ℝ) 1, ‖p t‖ ≤ LF' + ∫ s in t..(1 : ℝ), Lf' * ‖p s‖ := by
    intro t ht
    have hdom_i : IntervalIntegrable (fun s ↦ Lf' * ‖p s‖) volume t 1 :=
      ((hp_sol.continuousOn.norm.const_mul Lf').mono
        (uIcc_of_le ht.2 ▸ Icc_subset_Icc_left ht.1)).intervalIntegrable
    have hpt : ∀ᵐ s, s ∈ Ioc t (1 : ℝ) →
        ‖(stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s)‖ ≤ Lf' * ‖p s‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_norm_stateLinearOp_le hX hR hu ξ)] with s hsl hst
      calc ‖(stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s)‖
        _ ≤ ‖stateLinearOp f₀ f₁ x₀ u ξ s‖ * ‖p s‖ := by
            simpa only [LinearIsometryEquiv.norm_map] using
              (stateLinearOp f₀ f₁ x₀ u ξ s).adjoint.le_opNorm (p s)
        _ ≤ Lf' * ‖p s‖ := mul_le_mul_of_nonneg_right (hsl ⟨ht.1.trans hst.1.le, hst.2⟩)
            (norm_nonneg _)
    rw [show p t = gradXF F (stateTraj f₀ f₁ x₀ u ξ 1) ξ +
      ∫ s in t..(1 : ℝ), (stateLinearOp f₀ f₁ x₀ u ξ s).adjoint (p s) from hp_sol.2 t ht]
    exact (norm_add_le _ _).trans (add_le_add hp1_le
      (intervalIntegral.norm_integral_le_of_norm_le ht.2 hpt hdom_i))
  have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hp_sol.continuousOn.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hLf'.le) hgr
  intro t ht
  have hb := hres t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hLf'.le (by linarith [ht.1]))) hR.lf'_pos.le)

/-- **Adjoint trajectory stability bound**: for all `t ∈ [0, 1]`,
`‖adjointTraj f₀ f₁ F x₀ u ξ t‖ ≤ (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ)`. -/
theorem norm_adjointTraj_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ ≤ (1 + LF') * Real.exp (rhsLipschitzConst Lf rψ) :=
  fun t ht ↦ (norm_adjointTraj_le_tight hX hR hu ξ t ht).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

/-- **Adjoint time-derivative stability bound**: for a.e. `t ∈ (0, 1)`,
`‖deriv (adjointTraj f₀ f₁ F x₀ u ξ) t‖ ≤ rhsLipschitzConst Lf rψ * ‖adjointTraj ... t‖`. -/
theorem ae_norm_deriv_adjointTraj_le (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖deriv (adjointTraj f₀ f₁ F x₀ u ξ) t‖ ≤
        rhsLipschitzConst Lf rψ * ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ := by
  have hae_op : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ‖stateLinearOp f₀ f₁ x₀ u ξ t‖ ≤ rhsLipschitzConst Lf rψ := by
    rw [restrict_Ioo_eq_restrict_Icc]; exact ae_norm_stateLinearOp_le hX hR hu ξ
  filter_upwards [ae_hasDerivAt_adjointTraj hX hR hu ξ, hae_op] with t hderiv hop
  rw [hderiv.deriv, norm_neg]
  calc ‖(stateLinearOp f₀ f₁ x₀ u ξ t).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t)‖
    _ ≤ ‖stateLinearOp f₀ f₁ x₀ u ξ t‖ * ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using
          (stateLinearOp f₀ f₁ x₀ u ξ t).adjoint.le_opNorm _
    _ ≤ rhsLipschitzConst Lf rψ * ‖adjointTraj f₀ f₁ F x₀ u ξ t‖ :=
        mul_le_mul_of_nonneg_right hop (norm_nonneg _)

end AdjointSystem

/-! ### 3. Reduced Cost and Adjoint Gradient Carriers -/

/-- Parameterized reduced terminal cost $T(u, \xi) := F(x^u(1, \xi), \xi)$. -/
noncomputable def reducedCost {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) : ℝ :=
  F (stateTraj f₀ f₁ x₀ u ξ 1) ξ

theorem reducedCost_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    reducedCost f₀ f₁ F x₀ u ξ = F (stateTraj f₀ f₁ x₀ u ξ 1) ξ := rfl

@[simp, grind =]
theorem reducedCost_apply {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    reducedCost f₀ f₁ F x₀ u ξ = F (stateTraj f₀ f₁ x₀ u ξ 1) ξ := rfl

/-- Pointwise reduced gradient curve
$[\nabla_u T(u, \xi)](t) := f_1(x^u(t, \xi), \xi)^* p^u(t, \xi)$. -/
noncomputable def reducedGradCurve {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  (f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t)

theorem reducedGradCurve_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (t : ℝ) :
    reducedGradCurve f₀ f₁ F x₀ u ξ t =
      (f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t) := rfl

@[simp, grind =]
theorem reducedGradCurve_apply {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ)
    (t : ℝ) :
    reducedGradCurve f₀ f₁ F x₀ u ξ t =
      (f₁ (stateTraj f₀ f₁ x₀ u ξ t) ξ).adjoint (adjointTraj f₀ f₁ F x₀ u ξ t) := rfl

/-- $L^2(0, 1; \mathbb{R}^m)$ equivalence class $\nabla_u T(u, \xi) \in L^2(0, 1; \mathbb{R}^m)$ of
`reducedGradCurve`. -/
noncomputable def reducedGradL2 {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    ControlSpace m :=
  @dite _ (MemLp (reducedGradCurve f₀ f₁ F x₀ u ξ) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (Classical.propDecidable _) (fun h ↦ h.toLp (reducedGradCurve f₀ f₁ F x₀ u ξ)) (fun _ ↦ 0)

theorem reducedGradL2_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) :
    reducedGradL2 f₀ f₁ F x₀ u ξ =
      @dite _ (MemLp (reducedGradCurve f₀ f₁ F x₀ u ξ) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
        (Classical.propDecidable _) (fun h ↦ h.toLp (reducedGradCurve f₀ f₁ F x₀ u ξ))
        (fun _ ↦ 0) := rfl

/-- Reduced cost Lipschitz constant $L_T' := \sqrt{2} L_F' (L_f' + 1) e^{L_f' + 1}$. -/
noncomputable def reducedCostLipschitzConst (Lf LF' rψ : ℝ) : ℝ :=
  Real.sqrt 2 * LF' * (rhsLipschitzConst Lf rψ + 1) * Real.exp (rhsLipschitzConst Lf rψ + 1)

theorem reducedCostLipschitzConst_def (Lf LF' rψ : ℝ) :
    reducedCostLipschitzConst Lf LF' rψ =
      Real.sqrt 2 * LF' * (rhsLipschitzConst Lf rψ + 1) *
        Real.exp (rhsLipschitzConst Lf rψ + 1) := rfl

@[simp, grind =]
theorem reducedCostLipschitzConst_apply (Lf LF' rψ : ℝ) :
    reducedCostLipschitzConst Lf LF' rψ =
      Real.sqrt 2 * LF' * (rhsLipschitzConst Lf rψ + 1) *
        Real.exp (rhsLipschitzConst Lf rψ + 1) := rfl

/-- Positivity of `reducedCostLipschitzConst Lf LF' rψ` for `0 < Lf` and `0 < LF'`. -/
theorem reducedCostLipschitzConst_pos {Lf LF' : ℝ} (hLf : 0 < Lf) (hLF' : 0 < LF') (rψ : ℝ) :
    0 < reducedCostLipschitzConst Lf LF' rψ := by
  have hLf' : 0 < rhsLipschitzConst Lf rψ := rhsLipschitzConst_pos hLf rψ
  rw [reducedCostLipschitzConst_def]; positivity

/-- Explicit Lipschitz constant $L_{\nabla T}' > 0$ of $u \mapsto \nabla_u T(u, \xi)$ in
$L^2(0, 1; \mathbb{R}^m)$. -/
noncomputable def reducedGradLipschitzConst (Lf LF' rψ : ℝ) : ℝ :=
  let Lf' := rhsLipschitzConst Lf rψ
  let Cx := Lf' * Real.exp Lf'
  let Cp := (LF' * Cx + Lf' * (1 + LF') * Real.exp Lf' * (Cx + 1)) * Real.exp Lf'
  Lf * ((1 + LF') * Real.exp Lf' * Cx + Cp)

theorem reducedGradLipschitzConst_def (Lf LF' rψ : ℝ) :
    reducedGradLipschitzConst Lf LF' rψ =
      let Lf' := rhsLipschitzConst Lf rψ
      let Cx := Lf' * Real.exp Lf'
      let Cp := (LF' * Cx + Lf' * (1 + LF') * Real.exp Lf' * (Cx + 1)) * Real.exp Lf'
      Lf * ((1 + LF') * Real.exp Lf' * Cx + Cp) := rfl

/-- Positivity of `reducedGradLipschitzConst Lf LF' rψ` for `0 < Lf` and `0 < LF'`. -/
theorem reducedGradLipschitzConst_pos {Lf LF' : ℝ} (hLf : 0 < Lf) (hLF' : 0 < LF') (rψ : ℝ) :
    0 < reducedGradLipschitzConst Lf LF' rψ := by
  have hLf' : 0 < rhsLipschitzConst Lf rψ := rhsLipschitzConst_pos hLf rψ
  rw [reducedGradLipschitzConst_def]; dsimp only; positivity

section ReducedCarriers

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- Nonnegativity of `reducedCost` under `HasDynamicalCostRegularity`. -/
theorem reducedCost_nonneg (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (u : ControlSpace m) (ξ : Ξ) : 0 ≤ reducedCost f₀ f₁ F x₀ u ξ := hR.cost_nonneg _ ξ

/-- Continuity of `reducedGradCurve` on `[0, 1]`. -/
theorem continuousOn_reducedGradCurve (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    ContinuousOn (reducedGradCurve f₀ f₁ F x₀ u ξ) (Set.Icc 0 1) :=
  isBoundedBilinearMap_apply.continuous.comp_continuousOn
    ((ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      ((hR.contDiff_f₁ ξ).continuous.comp_continuousOn
        (continuousOn_stateTraj hX hR hu ξ))).prodMk (continuousOn_adjointTraj hX hR hu ξ))

private lemma memLp_reducedGradCurve (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    MemLp (reducedGradCurve f₀ f₁ F x₀ u ξ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hcont := continuousOn_reducedGradCurve hX hR hu ξ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine MemLp.of_bound
    (by rw [restrict_Ioo_eq_restrict_Icc]; exact hcont.aestronglyMeasurable measurableSet_Icc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

/-- Almost-everywhere agreement on `(0, 1)` between `reducedGradL2` and `reducedGradCurve`. -/
theorem reducedGradL2_coeFn_ae (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) :
    (reducedGradL2 f₀ f₁ F x₀ u ξ : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      reducedGradCurve f₀ f₁ F x₀ u ξ := by
  have hm := memLp_reducedGradCurve hX hR hu ξ
  rw [reducedGradL2_def, dite_eq_left hm]; exact hm.coeFn_toLp

/-- $L^2$ inner-product representation of `reducedGradL2` against any `w : ControlSpace m`. -/
theorem inner_reducedGradL2 (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {u : ControlSpace m} (hu : u ∈ lInftyOpenBall m (2 * rψ)) (ξ : Ξ) (w : ControlSpace m) :
    ⟪reducedGradL2 f₀ f₁ F x₀ u ξ, w⟫_ℝ =
      ∫ t in Set.Ioo (0 : ℝ) 1, ⟪reducedGradCurve f₀ f₁ F x₀ u ξ t, w t⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [reducedGradL2_coeFn_ae hX hR hu ξ] with t ht; simp [ht]

end ReducedCarriers

end Papers.arxiv_2407_18182
