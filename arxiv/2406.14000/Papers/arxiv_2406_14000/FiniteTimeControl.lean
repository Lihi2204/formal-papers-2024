module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, Denis Efimov,
   "Non-overshooting continuous in convergence sliding mode control of second-order systems",
   arXiv:2406.14000 (v1), https://arxiv.org/abs/2406.14000. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovStability
public import Papers.arxiv_2406_14000.Stability

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Finite-Time Convergence, Control Boundedness, and Invariant Cone (Section 3.3 & Section 2.1)

Formalization of Section 3.3 and Section 2.1 of Michael Ruderman & Denis Efimov,
*"Non-overshooting continuous in convergence sliding mode control of second-order systems"*
(`arXiv:2406.14000v1`, `math.OC`, 2025):

- Auxiliary $\zeta$-dynamics and finite-time entry into the second/fourth quadrants
  (`closedLoop_enters_q2_or_q4`).
- Exact two-sided $z / |x_1|$ comparison in the second/fourth quadrants (`ratioZ_q2q4_bounds`),
  lower separation $z(t) \ge \theta > 0$ (`closedLoop_ratioZ_lower_bound`), and the paper's
  separated square-root Lyapunov bound (`lyapV_cl_deriv_le_neg_sqrt_of_ratioZ_ge`).
- Theorem 4 (`closedLoop_thm4_ftc`) and the Section 2.1 robust finite-time stabilization goal
  (`closedLoop_problem_goal`, `clSettlingK`).
- Proposition 5 (`closedLoop_prop5_control_bound`, `closedLoop_prop5_filippov_control_bound`),
  forward invariance and attractiveness of $\{z \le 2(D + \gamma)\}$
  (`ratioZ_sublevel_forwardInvariant`, `ratioZ_sublevel_attractive`), and the steady-state
  control bound $|u(t)| \le 2D + 3\gamma$ (`control_steadyState_bound`).
- Remark 6 repaired second/fourth-quadrant invariant cone (`invariantConeQ2Q4`,
  `invariantConeQ2Q4_forwardInvariant`, `invariantConeQ2Q4_attractive`), compiling third-quadrant
  counterexample (`third_quadrant_cone_counterexample`), and intended-domain non-vacuity witness
  (`intended_domain_nonvacuity_witness`).

## Main declarations

- `closedLoop_enters_q2_or_q4`, `ratioZ_q2q4_bounds`, `closedLoop_ratioZ_lower_bound`,
  `lyapV_cl_deriv_le_neg_sqrt_of_ratioZ_ge`: $\zeta$-entry and $z$-separation proof steps.
- `clSettlingK`, `isClassK_clSettlingK`, `closedLoop_thm4_ftc`, `closedLoop_problem_goal`:
  Theorem 4 and Section 2.1 finite-time stabilization with class-$\mathcal{K}$ bounds.
- `closedLoop_prop5_control_bound`, `closedLoop_prop5_filippov_control_bound`,
  `ratioZ_sublevel_forwardInvariant`, `ratioZ_sublevel_attractive`, `control_steadyState_bound`:
  Proposition 5 and its control-amplitude corollaries.
- `invariantConeQ2Q4`, `invariantConeQ2Q4_forwardInvariant`, `invariantConeQ2Q4_attractive`,
  `third_quadrant_cone_counterexample`, `intended_domain_nonvacuity_witness`: Remark 6 repaired
  theorem, Remark 6 counterexample, and non-vacuity witness.

## Source correspondence

- `LAST_version_for_Arxiv.tex` (`arXiv:2406.14000v1`):
  Section 2.1 (L218–229), Section 3.3 Theorem 4 (`thm:FTC`, L526–578), Proposition 5 (L581–624),
  Remark 6 (L625–631).

## Formalization notes

Remark 6 (L630 of `arXiv:2406.14000v1`) refers to an invariant cone in the "second and third
quadrants", whereas L550–551 and Figure 1 place the attractive invariant cone in the second and
fourth quadrants ($\zeta < 0$). See `third_quadrant_cone_counterexample`,
`invariantConeQ2Q4_forwardInvariant`, and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2406_14000

/-! ## 1. Auxiliary $\zeta$- and $z$-Dynamics in the Second and Fourth Quadrants -/

section ZetaAndZAnalysis

private lemma coord_aci {x : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) (i : Fin 2) :
    AbsolutelyContinuousOnInterval (fun t ↦ x t i) a b := by
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, dist_eq_norm, one_mul, PiLp.sub_apply] using PiLp.norm_apply_le (u - v) i
  exact hlip.comp_absolutelyContinuousOnInterval (hx.absolutelyContinuousOnInterval hab)

private lemma ac_ratioZeta_on_nonzero {x : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) (h0 : ∀ t ∈ Icc a b, x t 0 ≠ 0) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ ratioZeta (x t)) a b := by
  have hdiv : AbsolutelyContinuousOnInterval (fun t ↦ x t 1 / x t 0) a b :=
    (coord_aci hab hx 1).div (coord_aci hab hx 0) fun t ht ↦ h0 t (uIcc_of_le hab ▸ ht)
  exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab <|
    hdiv.congr fun t ht ↦ (ratioZeta_of_ne_zero (h0 t (uIcc_of_le hab ▸ ht))).symm

private lemma ac_ratioZ_on_nonzero {x : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hx : ODE.IsAbsolutelyContinuousOn x a b) (h0 : ∀ t ∈ Icc a b, x t 0 ≠ 0) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ ratioZ (x t)) a b := by
  have habs_lip : LipschitzWith 1 (fun r : ℝ ↦ |r|) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le u v
  have hdiv : AbsolutelyContinuousOnInterval (fun t ↦ (x t 1 * x t 1) / |x t 0|) a b :=
    ((coord_aci hab hx 1).mul (coord_aci hab hx 1)).div
      (habs_lip.comp_absolutelyContinuousOnInterval (coord_aci hab hx 0))
      fun t ht ↦ (abs_pos.mpr (h0 t (uIcc_of_le hab ▸ ht))).ne'
  exact ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab <|
    hdiv.congr fun t ht ↦ by simpa [sq] using (ratioZ_of_ne_zero (h0 t (uIcc_of_le hab ▸ ht))).symm

private lemma coord0_integral_eq_sub {γ : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsClosedLoopSol γ d x₀ x) {T : ℝ} (hT : 0 < T) :
    ∀ s ∈ Icc 0 T, x s 0 = x 0 0 + ∫ r in (0 : ℝ)..s, x r 1 := by
  intro s hs
  obtain ⟨v, hv, hrep, hae⟩ := hx.2.2 T hT
  have hv0_eq : ∀ᵐ r ∂(volume.restrict (Icc 0 T)), v r 0 = x r 1 := by
    filter_upwards [hae] with r hr; exact (mem_closedLoopField_iff.mp hr).1
  have hproj := congr_arg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (hrep s hs)
  rw [map_add] at hproj
  have hv_sub : IntervalIntegrable v volume 0 s :=
    hv.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hs.2)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hv_sub] at hproj
  have hcongr : (∫ r in (0 : ℝ)..s, v r 0) = ∫ r in (0 : ℝ)..s, x r 1 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc 0 s ⊆ Icc 0 T := by
      rw [uIoc_of_le hs.1]; exact fun r hr ↦ ⟨hr.1.le, hr.2.trans hs.2⟩
    exact (ae_restrict_iff' measurableSet_uIoc).mp
      (ae_restrict_of_ae_restrict_of_subset hsub hv0_eq)
  change x s 0 = x 0 0 + ∫ r in (0 : ℝ)..s, v r 0 at hproj
  rwa [hcongr] at hproj

private lemma closedLoopSol_trajSettlingTime_props {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    ODE.SettlesBy x (ODE.trajSettlingTime x) ∧
      (x₀ ≠ 0 → 0 < ODE.trajSettlingTime x) ∧
      (∀ t ∈ Ico 0 (ODE.trajSettlingTime x), x t ≠ 0 ∧ x t 0 ≠ 0) ∧
      (∀ t ≥ 0, x t ≠ 0 → t < ODE.trajSettlingTime x) := by
  have hκpos : 0 < clDecayRate γ D := clDecayRate_pos hD hγ
  have hτ0 : 0 ≤ (2 / clDecayRate γ D) * Real.sqrt (lyapV γ (lyapEps γ D) x₀) := by positivity
  have hex : ∃ τ, ODE.SettlesBy x τ :=
    ⟨(2 / clDecayRate γ D) * Real.sqrt (lyapV γ (lyapEps γ D) x₀), hτ0,
      fun t ht ↦ closedLoopSol_settles_by_lyapV hD hγ hd hx hx₀ t ht⟩
  have hsettle : ODE.SettlesBy x (ODE.trajSettlingTime x) :=
    ODE.settlesBy_trajSettlingTime hx.continuousOn hex
  have hne_before : ∀ t ∈ Ico 0 (ODE.trajSettlingTime x), x t ≠ 0 ∧ x t 0 ≠ 0 := by
    intro t ht
    have hxt : x t ≠ 0 := by
      intro h0
      have hs : ODE.SettlesBy x t :=
        ⟨ht.1, closedLoopSol_eq_zero_of_eq_zero hD (hγ.gt_dist hD).le hd hx ht.1 h0⟩
      exact not_le_of_gt ht.2 (ODE.trajSettlingTime_le_of_settlesBy hs)
    have hdom := closedLoopSol_mem_stateDomain hD (hγ.pos hD).le hd hx hx₀ t ht.1
    exact ⟨hxt, hdom.resolve_right hxt⟩
  have hpos : x₀ ≠ 0 → 0 < ODE.trajSettlingTime x := by
    intro hx₀_ne
    refine lt_of_le_of_ne hsettle.1 fun h0 ↦ hx₀_ne ?_
    have := hsettle.2 0 (by linarith)
    rwa [hx.init] at this
  have hlt : ∀ t ≥ 0, x t ≠ 0 → t < ODE.trajSettlingTime x := by
    intro t _ hne
    by_contra hge
    push Not at hge
    exact hne (hsettle.2 t hge)
  exact ⟨hsettle, hpos, hne_before, hlt⟩

private lemma exists_preSettling_abs_coord0_lt {γ : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsClosedLoopSol γ d x₀ x) {t₁ T δ : ℝ}
    (ht₁0 : 0 ≤ t₁) (hT : t₁ < T) (hxT : x T = 0) (hδ : 0 < δ) :
    ∃ t₂ ∈ Ico t₁ T, |x t₂ 0| < δ := by
  have hcont : ContinuousOn (fun s ↦ |x s 0|) (Ici 0) :=
    continuous_abs.comp_continuousOn (continuousOn_euclidean2_iff.mp hx.continuousOn).1
  have hT0 : 0 ≤ T := ht₁0.trans hT.le
  have hval : |x T 0| < δ := by simpa [hxT] using hδ
  have hev := (hcont T hT0).eventually (Iio_mem_nhds hval)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set t₂ : ℝ := max t₁ (T - ρ / 2)
  have ht₂_lt : t₂ < T := max_lt hT (by linarith)
  have ht₂_mem : t₂ ∈ Metric.ball T ρ ∩ Ici 0 := by
    refine ⟨?_, ht₁0.trans (le_max_left _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right t₁ (T - ρ / 2)], by linarith⟩
  exact ⟨t₂, ⟨le_max_left _ _, ht₂_lt⟩, hball ht₂_mem⟩

private lemma abs_controlLaw_of_mul_neg (γ : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hq : x 0 * x 1 < 0) :
    |controlLaw γ x| = |ratioZ x - γ| := by
  have hx0 : x 0 ≠ 0 := fun h ↦ by rw [h, zero_mul] at hq; exact lt_irrefl _ hq
  rw [controlLaw_of_ne_zero hx0, ratioZ_of_ne_zero hx0]
  rcases mul_neg_iff.mp hq with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · rw [abs_of_pos hpos, abs_of_neg hneg]
    congr 1; field_simp [hpos.ne']; ring
  · rw [abs_of_neg hneg, abs_of_pos hpos, ← abs_neg (x 1 ^ 2 / -x 0 - γ)]
    congr 1; field_simp [hneg.ne]; ring

/-- Characterization of the open second and fourth quadrants via $\zeta(x) < 0$. -/
theorem ratioZeta_neg_iff_mul_neg {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 ≠ 0) :
    ratioZeta x < 0 ↔ x 0 * x 1 < 0 := by
  rw [ratioZeta_of_ne_zero hx, div_neg_iff, mul_neg_iff]
  tauto

/-- **Finite-time entry into the second or fourth quadrants (Section 3.3 L547–552).**
Under \eqref{eq:cond}, for every $x_0 \in \mathbb{X}$ and $\|d\|_\infty \le D$, there exists
$t_1 \ge 0$ — strictly preceding the settling time `ODE.trajSettlingTime x` whenever $x_0 \neq 0$ —
such that the closed-loop trajectory satisfies $\zeta(x(t)) < 0$ (equivalently
$x_1(t) x_2(t) < 0$) on the entire pre-origin interval $[t_1, T_{\mathrm{traj}}(x))$ and for all
$t \ge t_1$ with $x(t) \neq 0$. -/
theorem closedLoop_enters_q2_or_q4 {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    ∃ t₁ ≥ 0, (x₀ ≠ 0 → t₁ < ODE.trajSettlingTime x ∧ x t₁ ≠ 0) ∧
      (∀ t ∈ Ico t₁ (ODE.trajSettlingTime x),
        x t ≠ 0 ∧ ratioZeta (x t) < 0 ∧ x t 0 * x t 1 < 0) ∧
      (∀ t ≥ t₁, x t ≠ 0 → ratioZeta (x t) < 0 ∧ x t 0 * x t 1 < 0) := by
  obtain ⟨hsettle, hTs_pos, hne_before, hlt_Ts⟩ :=
    closedLoopSol_trajSettlingTime_props hD hγ hd hx₀ hx
  by_cases hx₀0 : x₀ = 0
  · have hzero : ∀ t ≥ 0, x t = 0 :=
      closedLoopSol_eq_zero_of_eq_zero hD (hγ.gt_dist hD).le hd hx le_rfl (by rwa [hx.init])
    exact ⟨0, le_rfl, fun h ↦ absurd hx₀0 h,
      fun t ht ↦ absurd (hzero t ht.1) (hne_before t ht).1,
      fun t ht hne ↦ absurd (hzero t ht) hne⟩
  · set T : ℝ := ODE.trajSettlingTime x
    have hT_pos : 0 < T := hTs_pos hx₀0
    have hxT : x T = 0 := hsettle.2 T le_rfl
    have hγD : 0 < γ - D := sub_pos.mpr (hγ.gt_dist hD)
    have hex_neg : ∃ t₁ ∈ Ico 0 T, x t₁ 0 * x t₁ 1 < 0 := by
      by_contra hall
      push Not at hall
      have hint_eq := coord0_integral_eq_sub hx hT_pos T (right_mem_Icc.mpr hT_pos.le)
      rw [hxT, hx.init] at hint_eq
      have hcont1 : ContinuousOn (fun r ↦ x r 1) (Icc 0 T) :=
        (continuousOn_euclidean2_iff.mp (hx.continuousOn.mono Icc_subset_Ici_self)).2
      have hx₀0_ne : x₀ 0 ≠ 0 := hx₀.resolve_right hx₀0
      rcases lt_or_gt_of_ne hx₀0_ne with hneg | hpos
      · have hle_on : ∀ r ∈ Icc 0 T, x r 1 ≤ 0 := by
          intro r hr
          rcases hr.2.eq_or_lt with rfl | hrlt
          · simp [hxT]
          · have hr_ne : x r 0 ≠ 0 := (hne_before r ⟨hr.1, hrlt⟩).2
            have hr_le : x r 0 ≤ 0 :=
              (closedLoopSol_sign_preserved hD (hγ.gt_dist hD).le hd hx).2.1 hneg r hr.1
            have hr_lt : x r 0 < 0 := lt_of_le_of_ne hr_le hr_ne
            have hprod : 0 ≤ x r 0 * x r 1 := hall r ⟨hr.1, hrlt⟩
            nlinarith
        have hint_le : (∫ r in (0 : ℝ)..T, x r 1) ≤ 0 := by
          simpa using intervalIntegral.integral_mono_on hT_pos.le
            (hcont1.intervalIntegrable_of_Icc hT_pos.le)
            (intervalIntegrable_const (μ := volume)) hle_on
        have hzero0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
        rw [hzero0] at hint_eq
        linarith
      · have hge_on : ∀ r ∈ Icc 0 T, 0 ≤ x r 1 := by
          intro r hr
          rcases hr.2.eq_or_lt with rfl | hrlt
          · simp [hxT]
          · have hr_ne : x r 0 ≠ 0 := (hne_before r ⟨hr.1, hrlt⟩).2
            have hr_ge : 0 ≤ x r 0 :=
              (closedLoopSol_sign_preserved hD (hγ.gt_dist hD).le hd hx).1 hpos r hr.1
            have hr_gt : 0 < x r 0 := lt_of_le_of_ne hr_ge hr_ne.symm
            have hprod : 0 ≤ x r 0 * x r 1 := hall r ⟨hr.1, hrlt⟩
            nlinarith
        have hint_ge : 0 ≤ ∫ r in (0 : ℝ)..T, x r 1 := by
          simpa using intervalIntegral.integral_mono_on hT_pos.le
            (intervalIntegrable_const (μ := volume))
            (hcont1.intervalIntegrable_of_Icc hT_pos.le) hge_on
        have hzero0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
        rw [hzero0] at hint_eq
        linarith
    obtain ⟨t₁, ht₁_mem, hq₁⟩ := hex_neg
    have hζ₁ : ratioZeta (x t₁) < 0 :=
      (ratioZeta_neg_iff_mul_neg (hne_before t₁ ht₁_mem).2).mpr hq₁
    have hIco : ∀ t ∈ Ico t₁ T, x t ≠ 0 ∧ ratioZeta (x t) < 0 ∧ x t 0 * x t 1 < 0 := by
      intro t ht
      have ht0 : 0 ≤ t := ht₁_mem.1.trans ht.1
      have hnz : ∀ s ∈ Icc t₁ t, x s 0 ≠ 0 := fun s hs ↦
        (hne_before s ⟨ht₁_mem.1.trans hs.1, hs.2.trans_lt ht.2⟩).2
      have hζ_ac := ac_ratioZeta_on_nonzero ht.1
        ((hx.isAbsolutelyContinuousOn ht0).mono ht₁_mem.1 ht.1 le_rfl) hnz
      have hsol_ab := (hx.2.2 (t + 1) (by linarith)).mono ht₁_mem.1 ht.1 (by linarith)
      have hζ_nonpos : ∀ᵐ s ∂(volume.restrict (Icc t₁ t)),
          deriv (fun u ↦ ratioZeta (x u)) s ≤ 0 := by
        filter_upwards [hsol_ab.ae_hasDerivAt_mem ht.1, hd.ae_abs_le_Icc hD ht₁_mem.1,
          ae_restrict_mem measurableSet_Icc] with s ⟨hds, hmem⟩ hdle hs
        rw [(hasDerivAt_ratioZeta_of_cl hds hmem (hnz s hs)).deriv]
        have hquad : 0 ≤ if 0 < ratioZeta (x s) then 2 * (ratioZeta (x s)) ^ 2 else 0 := by
          split_ifs <;> positivity
        have hd_sgn : d s * ODE.scalarSgn (x s 0) ≤ D := by
          calc d s * ODE.scalarSgn (x s 0) ≤ |d s * ODE.scalarSgn (x s 0)| := le_abs_self _
            _ = |d s| * |ODE.scalarSgn (x s 0)| := abs_mul _ _
            _ ≤ D * 1 := mul_le_mul hdle (ODE.abs_scalarSgn_le_one _) (abs_nonneg _) hD
            _ = D := mul_one D
        have hdiv : (d s * ODE.scalarSgn (x s 0) - γ) / |x s 0| ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
        linarith
      have hanti := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos ht.1 hζ_ac hζ_nonpos
      have hζt : ratioZeta (x t) < 0 := hanti.trans_lt hζ₁
      exact ⟨(hne_before t ⟨ht0, ht.2⟩).1, hζt,
        (ratioZeta_neg_iff_mul_neg (hne_before t ⟨ht0, ht.2⟩).2).mp hζt⟩
    refine ⟨t₁, ht₁_mem.1, fun _ ↦ ⟨ht₁_mem.2, (hne_before t₁ ht₁_mem).1⟩, hIco, fun t ht hne ↦ ?_⟩
    exact (hIco t ⟨ht, hlt_Ts t (ht₁_mem.1.trans ht) hne⟩).2

/-- **Exact two-sided $z / |x_1|$ comparison in the second and fourth quadrants.**
On any compact interval $[a, b] \subseteq [0, \infty)$ along which $x_1(s) x_2(s) < 0$,
$|x_1|$ is nonincreasing and
$$2(\gamma - D) - \bigl(2(\gamma - D) - z(a)\bigr)\frac{|x_1(b)|}{|x_1(a)|} \le z(b)
  \le 2(D + \gamma) + \bigl(z(a) - 2(D + \gamma)\bigr)\frac{|x_1(b)|}{|x_1(a)|}.$$ -/
theorem ratioZ_q2q4_bounds {γ D a b : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hd : IsBoundedDisturbance D d)
    (hx : IsClosedLoopSol γ d x₀ x) (ha : 0 ≤ a) (hab : a ≤ b)
    (hq : ∀ s ∈ Icc a b, x s 0 * x s 1 < 0) :
    0 < |x b 0| ∧ |x b 0| ≤ |x a 0| ∧
      2 * (γ - D) - (2 * (γ - D) - ratioZ (x a)) * (|x b 0| / |x a 0|) ≤ ratioZ (x b) ∧
      ratioZ (x b) ≤ 2 * (D + γ) + (ratioZ (x a) - 2 * (D + γ)) * (|x b 0| / |x a 0|) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have h0 : ∀ s ∈ Icc a b, x s 0 ≠ 0 := fun s hs h0s ↦ by
    have := hq s hs; rw [h0s, zero_mul] at this; exact lt_irrefl _ this
  have hx_ac : ODE.IsAbsolutelyContinuousOn x a b :=
    (hx.isAbsolutelyContinuousOn hb0).mono ha hab le_rfl
  have habs_lip : LipschitzWith 1 (fun r : ℝ ↦ |r|) :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using abs_abs_sub_abs_le u v
  have habs_aci : AbsolutelyContinuousOnInterval (fun s ↦ |x s 0|) a b :=
    habs_lip.comp_absolutelyContinuousOnInterval (coord_aci hab hx_ac 0)
  have habs_ac : ODE.IsAbsolutelyContinuousOn (fun s ↦ |x s 0|) a b :=
    ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab habs_aci
  have hsol_ab := (hx.2.2 (b + 1) (by linarith)).mono ha hab (by linarith)
  have hd_ab : ∀ᵐ s ∂(volume.restrict (Icc a b)), |d s| ≤ D := hd.ae_abs_le_Icc hD ha
  have hsgn_prod : ∀ s ∈ Icc a b,
      ODE.scalarSgn (x s 0) * ODE.scalarSgn (x s 1) = -1 ∧
        ODE.scalarSgn (x s 0) * x s 1 = -|x s 1| := by
    intro s hs
    rcases mul_neg_iff.mp (hq s hs) with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
    · rw [ODE.scalarSgn_of_pos hpos, ODE.scalarSgn_of_neg hneg, abs_of_neg hneg]; norm_num
    · rw [ODE.scalarSgn_of_neg hneg, ODE.scalarSgn_of_pos hpos, abs_of_pos hpos]; norm_num
  have habs_decr : |x b 0| ≤ |x a 0| := by
    refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos
      (f := fun s ↦ |x s 0|) hab habs_ac ?_
    filter_upwards [hsol_ab.ae_hasDerivAt_mem hab, ae_restrict_mem measurableSet_Icc]
      with s ⟨hds, hmem⟩ hs
    have hd0 := (hasDerivAt_euclidean2_iff.mp hds).1
    have hv0 : deriv x s 0 = x s 1 := (mem_closedLoopField_iff.mp hmem).1
    have hdabs : HasDerivAt (fun u ↦ |x u 0|) (ODE.scalarSgn (x s 0) * deriv x s 0) s := by
      simpa only [Function.comp_def] using (hasDerivAt_abs_of_ne_zero (h0 s hs)).comp s hd0
    rw [hdabs.deriv, hv0, (hsgn_prod s hs).2]
    linarith [abs_nonneg (x s 1)]
  have hz_ac := ac_ratioZ_on_nonzero hab hx_ac h0
  have hquot_deriv : ∀ c : ℝ,
      ODE.IsAbsolutelyContinuousOn (fun s ↦ (ratioZ (x s) - c) / |x s 0|) a b ∧
      ∀ᵐ s ∂(volume.restrict (Icc a b)),
        deriv (fun u ↦ (ratioZ (x u) - c) / |x u 0|) s =
          (|x s 1| / |x s 0| ^ 2) * (2 * (γ + ODE.scalarSgn (x s 1) * d s) - c) := by
    intro c
    have hq_aci : AbsolutelyContinuousOnInterval (fun s ↦ (ratioZ (x s) - c) / |x s 0|) a b :=
      ((hz_ac.absolutelyContinuousOnInterval hab).sub
        (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).div habs_aci
        fun s hs ↦ (abs_pos.mpr (h0 s (uIcc_of_le hab ▸ hs))).ne'
    refine ⟨ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval hab hq_aci, ?_⟩
    filter_upwards [hsol_ab.ae_hasDerivAt_mem hab, ae_restrict_mem measurableSet_Icc]
      with s ⟨hds, hmem⟩ hs
    have hs0 : x s 0 ≠ 0 := h0 s hs
    have habs_ne : |x s 0| ≠ 0 := (abs_pos.mpr hs0).ne'
    have hzd := (hasDerivAt_ratioZ_of_cl hds hmem hs0).sub_const c
    have hd0 := (hasDerivAt_euclidean2_iff.mp hds).1
    have hv0 : deriv x s 0 = x s 1 := (mem_closedLoopField_iff.mp hmem).1
    have hdabs : HasDerivAt (fun u ↦ |x u 0|) (ODE.scalarSgn (x s 0) * deriv x s 0) s := by
      simpa only [Function.comp_def] using (hasDerivAt_abs_of_ne_zero hs0).comp s hd0
    rw [(hzd.fun_div hdabs habs_ne).deriv, hv0, (hsgn_prod s hs).2]
    have hsp : ODE.scalarSgn (x s 0) * ODE.scalarSgn (x s 1) = -1 := (hsgn_prod s hs).1
    have hsp' : ODE.scalarSgn (x s 1) * ODE.scalarSgn (x s 0) = -1 := by linarith
    rw [hsp]
    field_simp [habs_ne]
    linear_combination -2 * γ * |x s 1| * hsp'
  have hlow_mono : (ratioZ (x a) - 2 * (γ - D)) / |x a 0| ≤
      (ratioZ (x b) - 2 * (γ - D)) / |x b 0| := by
    have hneg_ac := ODE.isAbsolutelyContinuousOn_smul (-1 : ℝ) (hquot_deriv (2 * (γ - D))).1
    have hneg_nonpos : ∀ᵐ s ∂(volume.restrict (Icc a b)),
        deriv (fun u ↦ (-1 : ℝ) • ((ratioZ (x u) - 2 * (γ - D)) / |x u 0|)) s ≤ 0 := by
      filter_upwards [(hquot_deriv (2 * (γ - D))).2, hd_ab,
        (hquot_deriv (2 * (γ - D))).1.ae_hasDerivAt_deriv hab] with s hdeq hdle hdd
      have hds : HasDerivAt (fun u ↦ (-1 : ℝ) • ((ratioZ (x u) - 2 * (γ - D)) / |x u 0|))
          ((-1 : ℝ) • deriv (fun u ↦ (ratioZ (x u) - 2 * (γ - D)) / |x u 0|) s) s :=
        hdd.const_smul (-1 : ℝ)
      rw [hds.deriv, smul_eq_mul, hdeq]
      have hsd : -D ≤ ODE.scalarSgn (x s 1) * d s := by
        have habs : |ODE.scalarSgn (x s 1) * d s| ≤ D := by
          rw [abs_mul]
          calc |ODE.scalarSgn (x s 1)| * |d s| ≤ 1 * D :=
                mul_le_mul (ODE.abs_scalarSgn_le_one _) hdle (abs_nonneg _) zero_le_one
            _ = D := one_mul D
        exact (abs_le.mp habs).1
      have hfac_nonneg : 0 ≤ |x s 1| / |x s 0| ^ 2 := by positivity
      nlinarith
    have hanti := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab hneg_ac hneg_nonpos
    simp only [smul_eq_mul] at hanti
    linarith
  have hup_anti : (ratioZ (x b) - 2 * (D + γ)) / |x b 0| ≤
      (ratioZ (x a) - 2 * (D + γ)) / |x a 0| := by
    refine ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hab
      (hquot_deriv (2 * (D + γ))).1 ?_
    filter_upwards [(hquot_deriv (2 * (D + γ))).2, hd_ab] with s hdeq hdle
    rw [hdeq]
    have hsd : ODE.scalarSgn (x s 1) * d s ≤ D := by
      calc ODE.scalarSgn (x s 1) * d s ≤ |ODE.scalarSgn (x s 1) * d s| := le_abs_self _
        _ = |ODE.scalarSgn (x s 1)| * |d s| := abs_mul _ _
        _ ≤ 1 * D := mul_le_mul (ODE.abs_scalarSgn_le_one _) hdle (abs_nonneg _) zero_le_one
        _ = D := one_mul D
    have hfac_nonneg : 0 ≤ |x s 1| / |x s 0| ^ 2 := by positivity
    nlinarith
  have habs_a : 0 < |x a 0| := abs_pos.mpr (h0 a (left_mem_Icc.mpr hab))
  have habs_b : 0 < |x b 0| := abs_pos.mpr (h0 b (right_mem_Icc.mpr hab))
  refine ⟨habs_b, habs_decr, ?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_right hlow_mono habs_b.le
    rw [div_mul_cancel₀ _ habs_b.ne'] at hmul
    have heq : (ratioZ (x a) - 2 * (γ - D)) / |x a 0| * |x b 0| =
        -(2 * (γ - D) - ratioZ (x a)) * (|x b 0| / |x a 0|) := by ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_right hup_anti habs_b.le
    rw [div_mul_cancel₀ _ habs_b.ne'] at hmul
    have heq : (ratioZ (x a) - 2 * (D + γ)) / |x a 0| * |x b 0| =
        (ratioZ (x a) - 2 * (D + γ)) * (|x b 0| / |x a 0|) := by ring
    linarith

/-- **Lower separation of $z(t)$ from zero (Section 3.3 L562–565).**
For any $0 < \theta < 2(\gamma - D)$, every closed-loop trajectory starting in $\mathbb{X}$
enters and remains in $\{x_1 x_2 < 0 \land z \ge \theta\}$ after some finite time $t_2 \ge 0$ —
strictly preceding `ODE.trajSettlingTime x` whenever $x_0 \neq 0$ — throughout the nonempty
pre-origin interval $[t_2, T_{\mathrm{traj}}(x))$ and for all $t \ge t_2$ with $x(t) \neq 0$. -/
theorem closedLoop_ratioZ_lower_bound {γ D θ : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hθ0 : 0 < θ) (hθ : θ < 2 * (γ - D))
    (hd : IsBoundedDisturbance D d) (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    ∃ t₂ ≥ 0, (x₀ ≠ 0 → t₂ < ODE.trajSettlingTime x ∧ x t₂ ≠ 0) ∧
      (∀ t ∈ Ico t₂ (ODE.trajSettlingTime x),
        x t ≠ 0 ∧ x t 0 * x t 1 < 0 ∧ θ ≤ ratioZ (x t)) ∧
      (∀ t ≥ t₂, x t ≠ 0 → x t 0 * x t 1 < 0 ∧ θ ≤ ratioZ (x t)) := by
  obtain ⟨hsettle, _, hne_before, hlt_Ts⟩ :=
    closedLoopSol_trajSettlingTime_props hD hγ hd hx₀ hx
  by_cases hx₀0 : x₀ = 0
  · have hzero : ∀ t ≥ 0, x t = 0 :=
      closedLoopSol_eq_zero_of_eq_zero hD (hγ.gt_dist hD).le hd hx le_rfl (by rwa [hx.init])
    exact ⟨0, le_rfl, fun h ↦ absurd hx₀0 h,
      fun t ht ↦ absurd (hzero t ht.1) (hne_before t ht).1,
      fun t ht hne ↦ absurd (hzero t ht) hne⟩
  · set T : ℝ := ODE.trajSettlingTime x
    obtain ⟨t₁, ht₁0, ht₁_pre, ht₁_Ico, _⟩ := closedLoop_enters_q2_or_q4 hD hγ hd hx₀ hx
    have ht₁_lt : t₁ < T := (ht₁_pre hx₀0).1
    have ht₁0_ne : x t₁ 0 ≠ 0 := (hne_before t₁ ⟨ht₁0, ht₁_lt⟩).2
    have habs_a : 0 < |x t₁ 0| := abs_pos.mpr ht₁0_ne
    have h2γD : 0 < 2 * (γ - D) := by linarith [hγ.gt_dist hD]
    set δ : ℝ := (1 - θ / (2 * (γ - D))) * |x t₁ 0|
    have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr ((div_lt_one h2γD).mpr hθ)) habs_a
    obtain ⟨t₂, ht₂_mem, ht₂_abs⟩ :=
      exists_preSettling_abs_coord0_lt hx ht₁0 ht₁_lt (hsettle.2 T le_rfl) hδ_pos
    have ht₂0 : 0 ≤ t₂ := ht₁0.trans ht₂_mem.1
    have hIco : ∀ t ∈ Ico t₂ T, x t ≠ 0 ∧ x t 0 * x t 1 < 0 ∧ θ ≤ ratioZ (x t) := by
      intro t ht
      have ht₁t : t₁ ≤ t := ht₂_mem.1.trans ht.1
      have hq_all : ∀ s ∈ Icc t₁ t, x s 0 * x s 1 < 0 := fun s hs ↦
        (ht₁_Ico s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2
      have hq_sub : ∀ s ∈ Icc t₂ t, x s 0 * x s 1 < 0 := fun s hs ↦
        hq_all s ⟨ht₂_mem.1.trans hs.1, hs.2⟩
      have hbounds_sub := ratioZ_q2q4_bounds hD hd hx ht₂0 ht.1 hq_sub
      have hbounds := ratioZ_q2q4_bounds hD hd hx ht₁0 ht₁t hq_all
      have hratio_le : |x t 0| / |x t₁ 0| ≤ 1 - θ / (2 * (γ - D)) := by
        rw [div_le_iff₀ habs_a]
        exact hbounds_sub.2.1.trans ht₂_abs.le
      refine ⟨(hne_before t ⟨ht₂0.trans ht.1, ht.2⟩).1, hq_all t (right_mem_Icc.mpr ht₁t), ?_⟩
      rcases le_or_gt (2 * (γ - D)) (ratioZ (x t₁)) with hge | hlt
      · have hprod : (2 * (γ - D) - ratioZ (x t₁)) * (|x t 0| / |x t₁ 0|) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (abs_nonneg _) habs_a.le)
        linarith [hbounds.2.2.1]
      · have hdiff_le : 2 * (γ - D) - ratioZ (x t₁) ≤ 2 * (γ - D) := by
          linarith [ratioZ_nonneg (x t₁)]
        have hmul : (2 * (γ - D) - ratioZ (x t₁)) * (|x t 0| / |x t₁ 0|) ≤
            2 * (γ - D) * (1 - θ / (2 * (γ - D))) :=
          mul_le_mul hdiff_le hratio_le (div_nonneg (abs_nonneg _) habs_a.le) h2γD.le
        have hsimp : 2 * (γ - D) * (1 - θ / (2 * (γ - D))) = 2 * (γ - D) - θ := by
          have hγD_ne : γ - D ≠ 0 := by linarith
          field_simp [hγD_ne]
        linarith [hbounds.2.2.1]
    refine ⟨t₂, ht₂0, fun _ ↦ ⟨ht₂_mem.2, (hne_before t₂ ⟨ht₂0, ht₂_mem.2⟩).1⟩, hIco,
      fun t ht hne ↦ ?_⟩
    exact (hIco t ⟨ht, hlt_Ts t (ht₂0.trans ht) hne⟩).2

/-- **Separated square-root Lyapunov inequality (Section 3.3 L571–575).**
Under \eqref{eq:cond} and $\theta > 0$, there exists a uniform constant $\kappa_\theta > 0$
(depending only on $\gamma, D, \theta$) such that for every $|d| \le D$ and every
$x \in \mathbb{X} \setminus \{0\}$ with $z(x) \ge \theta$, \eqref{eq:dV} yields
$\dot V \le -\bigl(\frac{2}{3}-\varepsilon\bigr)\theta |x_2| -
\bigl[\varepsilon(\gamma-\frac{1}{2}-D)-\frac{2}{3}D^{3/2}\bigr]\sqrt{|x_1|}
\le -\kappa_\theta \sqrt{V(x)}$. -/
theorem lyapV_cl_deriv_le_neg_sqrt_of_ratioZ_ge {γ D θ : ℝ}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hθ : 0 < θ) :
    ∃ κ > 0, ∀ dVal : ℝ, |dVal| ≤ D → ∀ x : EuclideanSpace ℝ (Fin 2),
      x 0 ≠ 0 → θ ≤ ratioZ x →
        (γ * ODE.scalarSgn (x 0) + lyapEps γ D * x 1 / (2 * Real.sqrt |x 0|)) * x 1 +
            (lyapEps γ D * lyapZ1 (x 0) + x 1) * (controlLaw γ x + dVal) ≤
          -(2 / 3 - lyapEps γ D) * θ * |x 1| -
            (lyapEps γ D * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) * Real.sqrt |x 0| ∧
        -(2 / 3 - lyapEps γ D) * θ * |x 1| -
            (lyapEps γ D * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)) * Real.sqrt |x 0| ≤
          -κ * Real.sqrt (lyapV γ (lyapEps γ D) x) := by
  set ε := lyapEps γ D
  set c₁ := ε * (γ - 1 / 2 - D) - (2 / 3) * D ^ ((3 : ℝ) / 2)
  set c₂ := 2 / 3 - ε
  set C := 1 + ε / Real.sqrt (2 * γ)
  have hγpos : 0 < γ := hγ.pos hD
  have hε0 : 0 ≤ ε := (lyapEps_pos hD hγ).le
  have hc₁ : 0 < c₁ := lyapEps_coeff1_pos hD hγ
  have hc₂ : 0 < c₂ := lyapEps_coeff2_pos hD hγ
  have hsq2γ : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
  have hCpos : 0 < C := by positivity
  have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hCpos
  have hsqγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγpos
  have hsqhalf : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  set κ := min (c₁ / (Real.sqrt C * Real.sqrt γ)) ((c₂ * θ) / (Real.sqrt C * Real.sqrt (1 / 2)))
  have hκpos : 0 < κ := lt_min (div_pos hc₁ (mul_pos hsqC hsqγ))
    (div_pos (mul_pos hc₂ hθ) (mul_pos hsqC hsqhalf))
  refine ⟨κ, hκpos, fun dVal hd x hx hz ↦ ⟨?_, ?_⟩⟩
  · have hdV := lyapV_cl_deriv_le (γ := γ) (ε := ε) hD hε0 hd hx
    rw [ratioZ_of_ne_zero hx] at hz
    have hterm : θ * |x 1| ≤ (x 1) ^ 2 * (|x 1| / |x 0|) := by
      have hmul := mul_le_mul_of_nonneg_right hz (abs_nonneg (x 1))
      have heq : (x 1) ^ 2 / |x 0| * |x 1| = (x 1) ^ 2 * (|x 1| / |x 0|) := by ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hterm hc₂.le
    change _ ≤ -c₂ * ((x 1) ^ 2 * (|x 1| / |x 0|)) - c₁ * Real.sqrt |x 0| at hdV
    change _ ≤ -c₂ * θ * |x 1| - c₁ * Real.sqrt |x 0|
    linarith
  · have hup := (lyapV_sandwich hγpos hε0 x).2
    have hsqrt_add : Real.sqrt (γ * |x 0| + (1 / 2) * (x 1) ^ 2) ≤
        Real.sqrt γ * Real.sqrt |x 0| + Real.sqrt (1 / 2) * |x 1| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : (Real.sqrt γ * Real.sqrt |x 0|) ^ 2 = γ * |x 0| := by
        rw [mul_pow, Real.sq_sqrt hγpos.le, Real.sq_sqrt (abs_nonneg _)]
      have h2 : (Real.sqrt (1 / 2) * |x 1|) ^ 2 = (1 / 2) * (x 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_abs]
      have hprod : 0 ≤ Real.sqrt γ * Real.sqrt |x 0| * (Real.sqrt (1 / 2) * |x 1|) := by positivity
      nlinarith
    have hsqrtV : Real.sqrt (lyapV γ ε x) ≤
        Real.sqrt C * Real.sqrt γ * Real.sqrt |x 0| +
          Real.sqrt C * Real.sqrt (1 / 2) * |x 1| := by
      have h1 : Real.sqrt (lyapV γ ε x) ≤ Real.sqrt (C * (γ * |x 0| + (1 / 2) * (x 1) ^ 2)) :=
        Real.sqrt_le_sqrt hup
      rw [Real.sqrt_mul hCpos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left hsqrt_add hsqC.le
      linarith
    have hκ1 : κ * (Real.sqrt C * Real.sqrt γ) ≤ c₁ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos hsqC hsqγ).le).trans
        (by rw [div_mul_cancel₀ _ (mul_pos hsqC hsqγ).ne'])
    have hκ2 : κ * (Real.sqrt C * Real.sqrt (1 / 2)) ≤ c₂ * θ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_pos hsqC hsqhalf).le).trans
        (by rw [div_mul_cancel₀ _ (mul_pos hsqC hsqhalf).ne'])
    have hmul := mul_le_mul_of_nonneg_left hsqrtV hκpos.le
    change -c₂ * θ * |x 1| - c₁ * Real.sqrt |x 0| ≤ -κ * Real.sqrt (lyapV γ ε x)
    nlinarith [Real.sqrt_nonneg |x 0|, abs_nonneg (x 1)]

end ZetaAndZAnalysis

/-! ## 2. Theorem 4 (`thm:FTC`) and Section 2.1 Finite-Time Stabilization Goal -/

section Theorem4AndGoal

/-- Explicit class-$\mathcal{K}$ settling-time horizon
$T(\|x_0\|) = \frac{2}{\kappa(\gamma, D)} \sqrt{\bar\alpha(\|x_0\|)}$ for \eqref{eq:CL_syst}. -/
noncomputable def clSettlingK (γ D r : ℝ) : ℝ :=
  (2 / clDecayRate γ D) * Real.sqrt (lyapUpperKInf γ (lyapEps γ D) r)

/-- Definitional unfolding of `clSettlingK`. -/
theorem clSettlingK_def (γ D r : ℝ) :
    clSettlingK γ D r = (2 / clDecayRate γ D) * Real.sqrt (lyapUpperKInf γ (lyapEps γ D) r) := rfl

/-- `clSettlingK γ D` belongs to class $\mathcal{K}$ under `0 ≤ D` and `GainCond γ D`. -/
theorem isClassK_clSettlingK {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ODE.IsClassK (clSettlingK γ D) := by
  have hκpos : 0 < clDecayRate γ D := clDecayRate_pos hD hγ
  have hU := (isClassKInf_lyapUpperKInf (hγ.pos hD) (lyapEps_pos hD hγ).le).isClassK
  have hsqrtK : ODE.IsClassK (fun r ↦ Real.sqrt (lyapUpperKInf γ (lyapEps γ D) r)) := by
    refine ⟨Real.continuous_sqrt.comp_continuousOn hU.continuousOn,
      by simp [hU.map_zero], fun a ha b hb hab ↦ ?_⟩
    exact Real.sqrt_lt_sqrt (hU.nonneg (mem_Ici.mp ha)) (hU.strictMonoOn ha hb hab)
  exact hsqrtK.const_mul (div_pos two_pos hκpos)

/-- **Theorem 4 (`thm:FTC`, Section 3.3 L526–578).**
Under \eqref{eq:cond}, every closed-loop solution starting in $\mathbb{X}$ under a disturbance
$\|d\|_\infty \le D$ converges to the origin in finite time bounded uniformly by
`clSettlingK γ D ‖x₀‖`. -/
theorem closedLoop_thm4_ftc {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    ODE.SettlesBy x (clSettlingK γ D ‖x₀‖) ∧
      ODE.trajSettlingTime x ≤ clSettlingK γ D ‖x₀‖ ∧
      ∀ t ≥ clSettlingK γ D ‖x₀‖, x t = 0 := by
  have hκpos : 0 < clDecayRate γ D := clDecayRate_pos hD hγ
  have hT_nonneg : 0 ≤ clSettlingK γ D ‖x₀‖ :=
    (isClassK_clSettlingK hD hγ).nonneg (norm_nonneg x₀)
  have hV_le : lyapV γ (lyapEps γ D) x₀ ≤ lyapUpperKInf γ (lyapEps γ D) ‖x₀‖ :=
    lyapV_le_lyapUpperKInf (hγ.pos hD) (lyapEps_pos hD hγ).le x₀
  have hT_ge : (2 / clDecayRate γ D) * Real.sqrt (lyapV γ (lyapEps γ D) x₀) ≤
      clSettlingK γ D ‖x₀‖ :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV_le) (by positivity)
  have hzero : ∀ t ≥ clSettlingK γ D ‖x₀‖, x t = 0 := fun t ht ↦
    closedLoopSol_settles_by_lyapV hD hγ hd hx hx₀ t (hT_ge.trans ht)
  have hsettle : ODE.SettlesBy x (clSettlingK γ D ‖x₀‖) := ⟨hT_nonneg, hzero⟩
  exact ⟨hsettle, ODE.trajSettlingTime_le_of_settlesBy hsettle, hzero⟩

/-- **Primary Control Goal (Section 2.1 L220–225).**
Under \eqref{eq:cond}, there exist class-$\mathcal{K}$ functions $\sigma, T \in \mathcal{K}$
such that every closed-loop solution from any $x_0 \in \mathbb{X}$ and any $\|d\|_\infty \le D$
satisfies $\|x(t)\| \le \sigma(\|x_0\|)$ for all $t \ge 0$ and $x(t) = 0$ for all
$t \ge T(\|x_0\|)$. -/
theorem closedLoop_problem_goal {γ D : ℝ} (hD : 0 ≤ D) (hγ : GainCond γ D) :
    ∃ σ T : ℝ → ℝ, ODE.IsClassK σ ∧ ODE.IsClassK T ∧
      ∀ d : ℝ → ℝ, IsBoundedDisturbance D d → ∀ x₀ ∈ stateDomain,
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x →
          (∀ t ≥ 0, ‖x t‖ ≤ σ ‖x₀‖) ∧ (∀ t ≥ T ‖x₀‖, x t = 0) :=
  ⟨clBoundKInf γ D, clSettlingK γ D,
    (isClassKInf_clBoundKInf hD hγ).isClassK, isClassK_clSettlingK hD hγ,
    fun d hd x₀ hx₀ x hx ↦
      ⟨fun t ht ↦ ((closedLoop_thm2_gas hD hγ).2.2.1 d hd x₀ hx₀ x hx t ht).1,
        (closedLoop_thm4_ftc hD hγ hd hx₀ hx).2.2⟩⟩

end Theorem4AndGoal

/-! ## 3. Proposition 5 and Control Amplitude Corollaries (Section 3.3 L581–624) -/

section Proposition5

/-- **Proposition 5 (Section 3.3 L581–611): Uniform upper estimate on the control amplitude.**
For any $x_0 \in \mathbb{X}$ and $\|d\|_\infty \le D$ with $0 \le D \le \gamma$ (in particular
under \eqref{eq:cond}), the control law \eqref{eq:ctrl} satisfies
$|u(t)| \le \gamma + \max\{z(x_0), 2(D + \gamma)\}$ for all $t \ge 0$. -/
theorem closedLoop_prop5_control_bound {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    ∀ t ≥ 0, |controlLaw γ (x t)| ≤ γ + max (ratioZ x₀) (2 * (D + γ)) := fun t ht ↦ by
  linarith [abs_controlLaw_le (hD.trans hγ) (x t), closedLoopSol_ratioZ_le hD hγ hd hx hx₀ t ht]

/-- **Proposition 5 (Filippov selection form).**
Every selection $u(t) \in \mathrm{controlSet}(\gamma, x(t))$ satisfies the exact same upper
estimate $|u(t)| \le \gamma + \max\{z(x_0), 2(D + \gamma)\}$ for all $t \ge 0$. -/
theorem closedLoop_prop5_filippov_control_bound {γ D : ℝ} {d u : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x)
    (hu : ∀ t ≥ 0, u t ∈ controlSet γ (x t)) :
    ∀ t ≥ 0, |u t| ≤ γ + max (ratioZ x₀) (2 * (D + γ)) := fun t ht ↦ by
  linarith [abs_le_of_mem_controlSet (hD.trans hγ) (hu t ht),
    closedLoopSol_ratioZ_le hD hγ hd hx hx₀ t ht]

/-- **Forward invariance of $\{z \le 2(D + \gamma)\}$ and control bound $2D + 3\gamma$
(Section 3.3 L612–618).** -/
theorem ratioZ_sublevel_forwardInvariant {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hz₀ : ratioZ x₀ ≤ 2 * (D + γ))
    (hx : IsClosedLoopSol γ d x₀ x) :
    ∀ t ≥ 0, ratioZ (x t) ≤ 2 * (D + γ) ∧ |controlLaw γ (x t)| ≤ 2 * D + 3 * γ := by
  intro t ht
  have hz := closedLoopSol_ratioZ_le hD hγ hd hx hx₀ t ht
  rw [max_eq_right hz₀] at hz
  refine ⟨hz, ?_⟩
  have hu := abs_controlLaw_le (hD.trans hγ) (x t)
  linarith

/-- **Steady-state initial condition corollary (Section 3.3 L620–624).**
When $x_1(0) \neq 0$ and $x_2(0) = 0$, the control amplitude satisfies
$|u(t)| \le 2D + 3\gamma$ for all $t \ge 0$. -/
theorem control_steadyState_bound {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D ≤ γ) (hd : IsBoundedDisturbance D d)
    (hx₀1 : x₀ 0 ≠ 0) (hx₀2 : x₀ 1 = 0) (hx : IsClosedLoopSol γ d x₀ x) :
    ∀ t ≥ 0, |controlLaw γ (x t)| ≤ 2 * D + 3 * γ := by
  have hz₀ : ratioZ x₀ ≤ 2 * (D + γ) := by
    rw [ratioZ_of_ne_zero hx₀1, hx₀2]; simp; linarith
  exact fun t ht ↦ (ratioZ_sublevel_forwardInvariant hD hγ hd (Or.inl hx₀1) hz₀ hx t ht).2

/-- **Attractiveness of $\{z \le 2(D + \gamma)\}$ and approaching-origin control bound
$2D + 3\gamma$ (Section 3.3 L612–619).**
Under \eqref{eq:cond}, every closed-loop trajectory from $\mathbb{X}$ satisfies:
1. finite-time entry into $\{z \le 2(D + \gamma)\}$ with $|u(t)| \le 2D + 3\gamma$;
2. strict pre-origin attainment of the exact bound $|u(t)| \le 2D + 3\gamma$ at some
   $t_u \ge 0$ with $t_u < T_{\mathrm{traj}}(x)$ and $x(t_u) \neq 0$ whenever $x_0 \neq 0$; and
3. for every $\eta > 0$, strict pre-origin entry into $\{z \le 2(D + \gamma) + \eta\}$ (and
   $|u(t)| \le 2D + 3\gamma + \eta$) at some $t_0 \ge 0$ with $t_0 < T_{\mathrm{traj}}(x)$ and
   $x(t_0) \neq 0$ whenever $x_0 \neq 0$. -/
theorem ratioZ_sublevel_attractive {γ D : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hd : IsBoundedDisturbance D d)
    (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    (∃ T ≥ 0, ∀ t ≥ T, ratioZ (x t) ≤ 2 * (D + γ) ∧ |controlLaw γ (x t)| ≤ 2 * D + 3 * γ) ∧
      (∃ tᵤ ≥ 0, (x₀ ≠ 0 → tᵤ < ODE.trajSettlingTime x ∧ x tᵤ ≠ 0) ∧
        ∀ t ≥ tᵤ, |controlLaw γ (x t)| ≤ 2 * D + 3 * γ) ∧
      (∀ η > 0, ∃ t₀ ≥ 0, (x₀ ≠ 0 → t₀ < ODE.trajSettlingTime x ∧ x t₀ ≠ 0) ∧
        ∀ t ≥ t₀,
          ratioZ (x t) ≤ 2 * (D + γ) + η ∧ |controlLaw γ (x t)| ≤ 2 * D + 3 * γ + η) := by
  have hγpos : 0 < γ := hγ.pos hD
  have hT := closedLoop_thm4_ftc hD hγ hd hx₀ hx
  obtain ⟨hsettle, _, hne_before, _⟩ := closedLoopSol_trajSettlingTime_props hD hγ hd hx₀ hx
  have hfin : ∃ T ≥ 0, ∀ t ≥ T,
      ratioZ (x t) ≤ 2 * (D + γ) ∧ |controlLaw γ (x t)| ≤ 2 * D + 3 * γ := by
    refine ⟨clSettlingK γ D ‖x₀‖, hT.1.1, fun t ht ↦ ?_⟩
    have hxt : x t = 0 := hT.2.2 t ht
    rw [hxt, ratioZ_zero, controlLaw_of_eq_zero rfl, abs_zero]
    constructor <;> linarith
  have hη_claim : ∀ η > 0, ∃ t₀ ≥ 0, (x₀ ≠ 0 → t₀ < ODE.trajSettlingTime x ∧ x t₀ ≠ 0) ∧
      ∀ t ≥ t₀, ratioZ (x t) ≤ 2 * (D + γ) + η ∧ |controlLaw γ (x t)| ≤ 2 * D + 3 * γ + η := by
    intro η hη
    by_cases hx₀0 : x₀ = 0
    · have hzero : ∀ t ≥ 0, x t = 0 :=
        closedLoopSol_eq_zero_of_eq_zero hD (hγ.gt_dist hD).le hd hx le_rfl (by rwa [hx.init])
      refine ⟨0, le_rfl, fun h ↦ absurd hx₀0 h, fun t ht ↦ ?_⟩
      rw [hzero t ht, ratioZ_zero, controlLaw_of_eq_zero rfl, abs_zero]
      constructor <;> linarith
    · set T : ℝ := ODE.trajSettlingTime x
      obtain ⟨t₁, ht₁0, ht₁_pre, ht₁_Ico, _⟩ := closedLoop_enters_q2_or_q4 hD hγ hd hx₀ hx
      have ht₁_lt : t₁ < T := (ht₁_pre hx₀0).1
      have ht₁0_ne : x t₁ 0 ≠ 0 := (hne_before t₁ ⟨ht₁0, ht₁_lt⟩).2
      have habs_a : 0 < |x t₁ 0| := abs_pos.mpr ht₁0_ne
      rcases le_or_gt (ratioZ (x t₁)) (2 * (D + γ)) with hz_le | hz_gt
      · refine ⟨t₁, ht₁0, fun _ ↦ ⟨ht₁_lt, (hne_before t₁ ⟨ht₁0, ht₁_lt⟩).1⟩, fun t ht ↦ ?_⟩
        have hz_t : ratioZ (x t) ≤ 2 * (D + γ) + η := by
          rcases le_or_gt T t with hgeT | hltT
          · rw [hsettle.2 t hgeT, ratioZ_zero]; linarith
          · have hq_all : ∀ s ∈ Icc t₁ t, x s 0 * x s 1 < 0 := fun s hs ↦
              (ht₁_Ico s ⟨hs.1, hs.2.trans_lt hltT⟩).2.2
            have hbounds := ratioZ_q2q4_bounds hD hd hx ht₁0 ht hq_all
            have hprod : (ratioZ (x t₁) - 2 * (D + γ)) * (|x t 0| / |x t₁ 0|) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (abs_nonneg _) habs_a.le)
            linarith [hbounds.2.2.2]
        exact ⟨hz_t, by linarith [abs_controlLaw_le hγpos.le (x t)]⟩
      · set M : ℝ := ratioZ (x t₁) - 2 * (D + γ)
        have hM_pos : 0 < M := by linarith
        set δ : ℝ := (η / M) * |x t₁ 0|
        have hδ_pos : 0 < δ := mul_pos (div_pos hη hM_pos) habs_a
        obtain ⟨t₀, ht₀_mem, ht₀_abs⟩ :=
          exists_preSettling_abs_coord0_lt hx ht₁0 ht₁_lt (hsettle.2 T le_rfl) hδ_pos
        have ht₀0 : 0 ≤ t₀ := ht₁0.trans ht₀_mem.1
        refine ⟨t₀, ht₀0, fun _ ↦ ⟨ht₀_mem.2, (hne_before t₀ ⟨ht₀0, ht₀_mem.2⟩).1⟩, fun t ht ↦ ?_⟩
        have hz_t : ratioZ (x t) ≤ 2 * (D + γ) + η := by
          rcases le_or_gt T t with hgeT | hltT
          · rw [hsettle.2 t hgeT, ratioZ_zero]; linarith
          · have ht₁t : t₁ ≤ t := ht₀_mem.1.trans ht
            have hq_all : ∀ s ∈ Icc t₁ t, x s 0 * x s 1 < 0 := fun s hs ↦
              (ht₁_Ico s ⟨hs.1, hs.2.trans_lt hltT⟩).2.2
            have hq_sub : ∀ s ∈ Icc t₀ t, x s 0 * x s 1 < 0 := fun s hs ↦
              hq_all s ⟨ht₀_mem.1.trans hs.1, hs.2⟩
            have hbounds_sub := ratioZ_q2q4_bounds hD hd hx ht₀0 ht hq_sub
            have hbounds := ratioZ_q2q4_bounds hD hd hx ht₁0 ht₁t hq_all
            have hratio_le : |x t 0| / |x t₁ 0| ≤ η / M := by
              rw [div_le_iff₀ habs_a]
              exact hbounds_sub.2.1.trans ht₀_abs.le
            have hmul : M * (|x t 0| / |x t₁ 0|) ≤ η := by
              have h1 := mul_le_mul_of_nonneg_left hratio_le hM_pos.le
              rwa [mul_div_cancel₀ _ hM_pos.ne'] at h1
            linarith [hbounds.2.2.2]
        exact ⟨hz_t, by linarith [abs_controlLaw_le hγpos.le (x t)]⟩
  have hu_claim : ∃ tᵤ ≥ 0, (x₀ ≠ 0 → tᵤ < ODE.trajSettlingTime x ∧ x tᵤ ≠ 0) ∧
      ∀ t ≥ tᵤ, |controlLaw γ (x t)| ≤ 2 * D + 3 * γ := by
    by_cases hx₀0 : x₀ = 0
    · have hzero : ∀ t ≥ 0, x t = 0 :=
        closedLoopSol_eq_zero_of_eq_zero hD (hγ.gt_dist hD).le hd hx le_rfl (by rwa [hx.init])
      refine ⟨0, le_rfl, fun h ↦ absurd hx₀0 h, fun t ht ↦ ?_⟩
      rw [hzero t ht, controlLaw_of_eq_zero rfl, abs_zero]
      linarith
    · set T : ℝ := ODE.trajSettlingTime x
      obtain ⟨t₁, ht₁0, ht₁_pre, ht₁_Ico, _⟩ := closedLoop_enters_q2_or_q4 hD hγ hd hx₀ hx
      obtain ⟨t₀, ht₀0, ht₀_pre, ht₀⟩ := hη_claim (2 * γ) (by linarith)
      set tᵤ : ℝ := max t₁ t₀
      have htᵤ0 : 0 ≤ tᵤ := ht₁0.trans (le_max_left _ _)
      have htᵤ_lt : tᵤ < T := max_lt (ht₁_pre hx₀0).1 (ht₀_pre hx₀0).1
      refine ⟨tᵤ, htᵤ0, fun _ ↦ ⟨htᵤ_lt, (hne_before tᵤ ⟨htᵤ0, htᵤ_lt⟩).1⟩, fun t ht ↦ ?_⟩
      rcases le_or_gt T t with hgeT | hltT
      · rw [hsettle.2 t hgeT, controlLaw_of_eq_zero rfl, abs_zero]; linarith
      · have hq : x t 0 * x t 1 < 0 := (ht₁_Ico t ⟨(le_max_left t₁ t₀).trans ht, hltT⟩).2.2
        have hz_le : ratioZ (x t) ≤ 2 * (D + γ) + 2 * γ := (ht₀ t ((le_max_right t₁ t₀).trans ht)).1
        rw [abs_controlLaw_of_mul_neg γ hq, abs_le]
        exact ⟨by linarith [ratioZ_nonneg (x t)], by linarith⟩
  exact ⟨hfin, hu_claim, hη_claim⟩

end Proposition5

/-! ## 4. Remark 6: Repaired Q2/Q4 Invariant Cone, Q3 Counterexample, and Non-Vacuity Witness -/

section Remark6AndWitnesses

/-- The repaired invariant cone in the second and fourth quadrants (Remark 6, L625–631):
$\{x \in \mathbb{X} : x_1 x_2 < 0 \land \theta \le z(x) \le 2(D + \gamma)\} \cup \{0\}$. -/
def invariantConeQ2Q4 (γ D θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ stateDomain | x 0 * x 1 < 0 ∧ θ ≤ ratioZ x ∧ ratioZ x ≤ 2 * (D + γ)} ∪ {0}

/-- Definitional unfolding of `invariantConeQ2Q4`. -/
theorem invariantConeQ2Q4_def (γ D θ : ℝ) :
    invariantConeQ2Q4 γ D θ =
      {x ∈ stateDomain | x 0 * x 1 < 0 ∧ θ ≤ ratioZ x ∧ ratioZ x ≤ 2 * (D + γ)} ∪ {0} := rfl

/-- Membership characterization for `invariantConeQ2Q4`. -/
@[simp, grind =]
theorem mem_invariantConeQ2Q4_iff {γ D θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ invariantConeQ2Q4 γ D θ ↔
      (x ∈ stateDomain ∧ x 0 * x 1 < 0 ∧ θ ≤ ratioZ x ∧ ratioZ x ≤ 2 * (D + γ)) ∨ x = 0 :=
  Iff.rfl

/-- **Repaired Remark 6 (forward invariance of the second/fourth-quadrant cone).**
For $0 \le D < \gamma$ and $\theta \le 2(\gamma - D)$, `invariantConeQ2Q4 γ D θ` is forward
invariant under \eqref{eq:CL_syst} for all $\|d\|_\infty \le D$. -/
theorem invariantConeQ2Q4_forwardInvariant {γ D θ : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : D < γ) (hθ : θ ≤ 2 * (γ - D))
    (hd : IsBoundedDisturbance D d) (hx₀ : x₀ ∈ invariantConeQ2Q4 γ D θ)
    (hx : IsClosedLoopSol γ d x₀ x) :
    ∀ t ≥ 0, x t ∈ invariantConeQ2Q4 γ D θ := by
  intro t ht
  rw [mem_invariantConeQ2Q4_iff] at hx₀ ⊢
  rcases hx₀ with ⟨hx₀_dom, hq0, hθ0, hz0⟩ | rfl
  · by_cases hxt : x t = 0
    · exact Or.inr hxt
    · left
      have hnz : ∀ s ∈ Icc 0 t, x s 0 ≠ 0 := fun s hs hs0 ↦
        hxt ((closedLoopSol_sign_preserved hD hγ.le hd hx).2.2 hx₀_dom s hs.1 hs0 t hs.2)
      have hζ_ac := ac_ratioZeta_on_nonzero ht (hx.isAbsolutelyContinuousOn ht) hnz
      have hζ_nonpos : ∀ᵐ s ∂(volume.restrict (Icc 0 t)),
          deriv (fun u ↦ ratioZeta (x u)) s ≤ 0 := by
        filter_upwards [hx.ae_hasDerivAt_mem ht, hd.ae_abs_le_Icc hD le_rfl,
          ae_restrict_mem measurableSet_Icc] with s ⟨hds, hmem⟩ hdle hs
        rw [(hasDerivAt_ratioZeta_of_cl hds hmem (hnz s hs)).deriv]
        have hquad : 0 ≤ if 0 < ratioZeta (x s) then 2 * (ratioZeta (x s)) ^ 2 else 0 := by
          split_ifs <;> positivity
        have hdsgn : d s * ODE.scalarSgn (x s 0) ≤ D := by
          calc d s * ODE.scalarSgn (x s 0) ≤ |d s * ODE.scalarSgn (x s 0)| := le_abs_self _
            _ = |d s| * |ODE.scalarSgn (x s 0)| := abs_mul _ _
            _ ≤ D * 1 := mul_le_mul hdle (ODE.abs_scalarSgn_le_one _) (abs_nonneg _) hD
            _ = D := mul_one D
        have hdiv : (d s * ODE.scalarSgn (x s 0) - γ) / |x s 0| ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)
        linarith
      have hq_all : ∀ s ∈ Icc 0 t, x s 0 * x s 1 < 0 := by
        intro s hs
        have hanti := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hs.1
          (hζ_ac.mono le_rfl hs.1 hs.2)
          (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hζ_nonpos)
        rw [hx.init] at hanti
        have hζ0 : ratioZeta x₀ < 0 :=
          (ratioZeta_neg_iff_mul_neg (by simpa [hx.init] using hnz 0 (left_mem_Icc.mpr ht))).mpr hq0
        exact (ratioZeta_neg_iff_mul_neg (hnz s hs)).mp (hanti.trans_lt hζ0)
      have hbounds := ratioZ_q2q4_bounds hD hd hx le_rfl ht hq_all
      rw [hx.init] at hbounds
      have hratio_le1 : |x t 0| / |x₀ 0| ≤ 1 :=
        (div_le_one (abs_pos.mpr (by simpa [hx.init] using hnz 0 (left_mem_Icc.mpr ht)))).mpr
          hbounds.2.1
      have hratio_nonneg : 0 ≤ |x t 0| / |x₀ 0| := div_nonneg (abs_nonneg _) (abs_nonneg _)
      have hlow : θ ≤ ratioZ (x t) := by
        rcases le_or_gt (2 * (γ - D)) (ratioZ x₀) with hge | hlt
        · have : (2 * (γ - D) - ratioZ x₀) * (|x t 0| / |x₀ 0|) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hratio_nonneg
          linarith [hbounds.2.2.1]
        · have : (2 * (γ - D) - ratioZ x₀) * (|x t 0| / |x₀ 0|) ≤ 2 * (γ - D) - ratioZ x₀ :=
            mul_le_of_le_one_right (by linarith) hratio_le1
          linarith [hbounds.2.2.1]
      have hup : ratioZ (x t) ≤ 2 * (D + γ) := by
        have := closedLoopSol_ratioZ_le hD hγ.le hd hx hx₀_dom t ht
        rwa [max_eq_right hz0] at this
      exact ⟨closedLoopSol_mem_stateDomain hD (hD.trans hγ.le) hd hx hx₀_dom t ht,
        hq_all t (right_mem_Icc.mpr ht), hlow, hup⟩
  · exact Or.inr (closedLoopSol_eq_zero_of_eq_zero hD hγ.le hd hx le_rfl hx.init t ht)

/-- **Repaired Remark 6 (attractiveness of the second/fourth-quadrant cone).**
Under \eqref{eq:cond} and $0 < \theta < 2(\gamma - D)$, every trajectory from $\mathbb{X}$
enters `invariantConeQ2Q4 γ D θ` in finite time, and for every $\eta > 0$ enters and remains in
$\{x_1 x_2 < 0 \land \theta \le z(x) \le 2(D + \gamma) + \eta\}$ on a nonempty pre-origin
interval $[t_2, T_{\mathrm{traj}}(x))$ (with $t_2 < T_{\mathrm{traj}}(x)$ and $x(t_2) \neq 0$
whenever $x_0 \neq 0$). -/
theorem invariantConeQ2Q4_attractive {γ D θ : ℝ} {d : ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hD : 0 ≤ D) (hγ : GainCond γ D) (hθ0 : 0 < θ) (hθ : θ < 2 * (γ - D))
    (hd : IsBoundedDisturbance D d) (hx₀ : x₀ ∈ stateDomain) (hx : IsClosedLoopSol γ d x₀ x) :
    (∃ T ≥ 0, ∀ t ≥ T, x t ∈ invariantConeQ2Q4 γ D θ) ∧
      (∀ η > 0, ∃ t₂ ≥ 0, (x₀ ≠ 0 → t₂ < ODE.trajSettlingTime x ∧ x t₂ ≠ 0) ∧
        (∀ t ∈ Ico t₂ (ODE.trajSettlingTime x),
          x t ≠ 0 ∧ x t 0 * x t 1 < 0 ∧ θ ≤ ratioZ (x t) ∧ ratioZ (x t) ≤ 2 * (D + γ) + η) ∧
        (∀ t ≥ t₂, x t ≠ 0 →
          x t 0 * x t 1 < 0 ∧ θ ≤ ratioZ (x t) ∧ ratioZ (x t) ≤ 2 * (D + γ) + η)) := by
  have hftc := closedLoop_thm4_ftc hD hγ hd hx₀ hx
  obtain ⟨_, _, hne_before, hlt_Ts⟩ := closedLoopSol_trajSettlingTime_props hD hγ hd hx₀ hx
  refine ⟨⟨clSettlingK γ D ‖x₀‖, hftc.1.1, fun t ht ↦ Or.inr (hftc.2.2 t ht)⟩, fun η hη ↦ ?_⟩
  obtain ⟨t₂, ht₂0, ht₂_pre, ht₂_Ico, _⟩ := closedLoop_ratioZ_lower_bound hD hγ hθ0 hθ hd hx₀ hx
  obtain ⟨t₃, ht₃0, ht₃_pre, ht₃⟩ := (ratioZ_sublevel_attractive hD hγ hd hx₀ hx).2.2 η hη
  set tₘ : ℝ := max t₂ t₃
  have htₘ0 : 0 ≤ tₘ := ht₂0.trans (le_max_left _ _)
  have hIco : ∀ t ∈ Ico tₘ (ODE.trajSettlingTime x),
      x t ≠ 0 ∧ x t 0 * x t 1 < 0 ∧ θ ≤ ratioZ (x t) ∧ ratioZ (x t) ≤ 2 * (D + γ) + η := by
    intro t ht
    have h1 := ht₂_Ico t ⟨(le_max_left t₂ t₃).trans ht.1, ht.2⟩
    have h2 := (ht₃ t ((le_max_right t₂ t₃).trans ht.1)).1
    exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  refine ⟨tₘ, htₘ0, fun hx₀_ne ↦ ?_, hIco, fun t ht hne ↦ ?_⟩
  · have htₘ_lt : tₘ < ODE.trajSettlingTime x := max_lt (ht₂_pre hx₀_ne).1 (ht₃_pre hx₀_ne).1
    exact ⟨htₘ_lt, (hne_before tₘ ⟨htₘ0, htₘ_lt⟩).1⟩
  · exact (hIco t ⟨ht, hlt_Ts t (htₘ0.trans ht) hne⟩).2

/-- **Compiling Counterexample to the Literal Third-Quadrant Wording of Remark 6 (L630).**
For $D = 1$, $\gamma = 3$ (satisfying \eqref{eq:cond}: $1^{3/2} + 1 + 1/2 = 5/2 < 3$), $d \equiv 0$,
$\theta = 2 \in (0, 2(\gamma - D)]$, and initial state $x_0 = (-1, -2)$ strictly inside the third
quadrant with $z(x_0) = 4 \in [\theta, 2(D + \gamma)] = [2, 8]$, the unique closed-loop trajectory
exits the third quadrant at some $t > 0$ with $x(t) \neq 0$, $x_1(t) < 0$, $x_2(t) = 0$, and
$z(x(t)) = 0 < \theta$. -/
theorem third_quadrant_cone_counterexample :
    let D : ℝ := 1
    let γ : ℝ := 3
    let d : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ := 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 (-1) (-2)
    0 < D ∧ GainCond γ D ∧ IsBoundedDisturbance D d ∧
      0 < θ ∧ θ ≤ 2 * (γ - D) ∧
      x₀ ∈ stateDomain ∧ x₀ 0 < 0 ∧ x₀ 1 < 0 ∧
      θ ≤ ratioZ x₀ ∧ ratioZ x₀ ≤ 2 * (D + γ) ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), IsClosedLoopSol γ d x₀ x ∧
        ∃ t > 0, x t ≠ 0 ∧ x t 0 < 0 ∧ x t 1 = 0 ∧ ratioZ (x t) = 0 := by
  dsimp only
  have hD : (0 : ℝ) < 1 := zero_lt_one
  have hγ : GainCond 3 1 := by rw [gainCond_iff]; norm_num
  have hd : IsBoundedDisturbance 1 (fun _ ↦ 0) := isBoundedDisturbance_zero hD.le
  have hx₀_dom : vec2 (-1) (-2) ∈ stateDomain := Or.inl (by norm_num)
  have hz₀ : ratioZ (vec2 (-1) (-2)) = 4 := by
    rw [ratioZ_of_ne_zero (by norm_num)]; norm_num
  refine ⟨hD, hγ, hd, by norm_num, by norm_num, hx₀_dom, by norm_num, by norm_num,
    by rw [hz₀]; norm_num, by rw [hz₀]; norm_num, ?_⟩
  obtain ⟨x, hx⟩ := exists_closedLoopSol hD.le (hγ.gt_dist hD.le) hd hx₀_dom
  refine ⟨x, hx, ?_⟩
  obtain ⟨t₁, ht₁0, _, _, ht₁⟩ := closedLoop_enters_q2_or_q4 hD.le hγ hd hx₀_dom hx
  set t₂ : ℝ := t₁ + 1
  have ht₂_pos : 0 < t₂ := by linarith
  have hcoord0_int : ∀ s ∈ Icc 0 t₂, x s 0 = x 0 0 + ∫ r in (0 : ℝ)..s, x r 1 :=
    coord0_integral_eq_sub hx ht₂_pos
  have hex_nonneg : ∃ s ∈ Icc 0 t₂, 0 ≤ x s 1 := by
    by_contra hall
    push Not at hall
    have hcont1 : ContinuousOn (fun r ↦ x r 1) (Icc 0 t₂) :=
      (continuousOn_euclidean2_iff.mp (hx.continuousOn.mono Icc_subset_Ici_self)).2
    have hint_nonpos : (∫ r in (0 : ℝ)..t₂, x r 1) ≤ 0 := by
      have hmono := intervalIntegral.integral_mono_on ht₂_pos.le
        (hcont1.intervalIntegrable_of_Icc ht₂_pos.le) (intervalIntegrable_const (μ := volume))
        fun r hr ↦ (hall r hr).le
      simpa using hmono
    have hxt₂0 : x t₂ 0 ≤ -1 := by
      have heq := hcoord0_int t₂ (right_mem_Icc.mpr ht₂_pos.le)
      rw [hx.init, vec2_coord0] at heq
      linarith
    have hxt₂_ne : x t₂ ≠ 0 := fun h0 ↦ by simp [h0] at hxt₂0; linarith
    have hq := (ht₁ t₂ (by linarith) hxt₂_ne).2
    have hneg2 : x t₂ 1 < 0 := hall t₂ (right_mem_Icc.mpr ht₂_pos.le)
    nlinarith
  set S : Set ℝ := {s ∈ Icc 0 t₂ | 0 ≤ x s 1}
  have hS_ne : S.Nonempty := hex_nonneg
  have hS_bd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S := by
    have hcont1 : ContinuousOn (fun r ↦ x r 1) (Icc 0 t₂) :=
      (continuousOn_euclidean2_iff.mp (hx.continuousOn.mono Icc_subset_Ici_self)).2
    exact hcont1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bd
  have htStar_pos : 0 < tStar := by
    refine lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ ?_
    have := htStar_mem.2
    rw [← h0, hx.init, vec2_coord1] at this
    linarith
  have hneg_before : ∀ r ∈ Ico 0 tStar, x r 1 < 0 := by
    intro r hr
    by_contra hge; push Not at hge
    have hrS : r ∈ S := ⟨⟨hr.1, hr.2.le.trans htStar_mem.1.2⟩, hge⟩
    exact not_lt_of_ge (csInf_le hS_bd hrS) hr.2
  have htStar_x2 : x tStar 1 = 0 := by
    refine le_antisymm ?_ htStar_mem.2
    by_contra hpos; push Not at hpos
    have hcont1 : ContinuousOn (fun r ↦ x r 1) (Icc 0 tStar) :=
      (continuousOn_euclidean2_iff.mp
        (hx.continuousOn.mono fun r (hr : r ∈ Icc 0 tStar) ↦ hr.1)).2
    have hev := (hcont1 tStar (right_mem_Icc.mpr htStar_pos.le)).eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
    set r : ℝ := max (tStar / 2) (tStar - δ / 2)
    have hr_le : r ≤ tStar := max_le (by linarith) (by linarith)
    have hr_mem : r ∈ Metric.ball tStar δ ∩ Icc 0 tStar := by
      refine ⟨?_, by linarith [le_max_left (tStar / 2) (tStar - δ / 2)], hr_le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (tStar / 2) (tStar - δ / 2)], by linarith⟩
    have hr_pos : 0 < x r 1 := hball hr_mem
    have hr_lt : r < tStar := max_lt (by linarith) (by linarith)
    linarith [hneg_before r ⟨hr_mem.2.1, hr_lt⟩]
  have hle_on : ∀ r ∈ Icc 0 tStar, x r 1 ≤ 0 := fun r hr ↦
    hr.2.eq_or_lt.elim (fun h ↦ by rw [h, htStar_x2]) (fun h ↦ (hneg_before r ⟨hr.1, h⟩).le)
  have htStar_x1 : x tStar 0 ≤ -1 := by
    have heq := hcoord0_int tStar htStar_mem.1
    rw [hx.init, vec2_coord0] at heq
    have hcont1 : ContinuousOn (fun r ↦ x r 1) (Icc 0 tStar) :=
      (continuousOn_euclidean2_iff.mp
        (hx.continuousOn.mono fun r (hr : r ∈ Icc 0 tStar) ↦ hr.1)).2
    have hint : (∫ r in (0 : ℝ)..tStar, x r 1) ≤ 0 := by
      have hmono := intervalIntegral.integral_mono_on htStar_pos.le
        (hcont1.intervalIntegrable_of_Icc htStar_pos.le) (intervalIntegrable_const (μ := volume))
        hle_on
      simpa using hmono
    linarith
  have htStar_ne : x tStar ≠ 0 := fun h0 ↦ by simp [h0] at htStar_x1; linarith
  have htStar_z : ratioZ (x tStar) = 0 := by
    rw [ratioZ_of_ne_zero (by linarith), htStar_x2]; simp
  exact ⟨tStar, htStar_pos, htStar_ne, by linarith, htStar_x2, htStar_z⟩

/-- **Intended-domain non-vacuity witness** instantiating Proposition 1, Theorem 2, Theorem 4, and
Proposition 5 jointly on the concrete non-degenerate parameters $D = 1$, $\gamma = 3$,
$d(t) = \sin t$, and $x_0 = (1, 1) \in \mathbb{X} \setminus \{0\}$. -/
theorem intended_domain_nonvacuity_witness :
    let D : ℝ := 1
    let γ : ℝ := 3
    let d : ℝ → ℝ := Real.sin
    let x₀ : EuclideanSpace ℝ (Fin 2) := vec2 1 1
    0 < D ∧ GainCond γ D ∧ IsBoundedDisturbance D d ∧ x₀ ∈ stateDomain ∧ x₀ ≠ 0 ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        IsClosedLoopSol γ d x₀ x ∧
        (∀ t ≥ 0, x t ∈ stateDomain ∧ 0 ≤ x t 0 ∧
          ‖x t‖ ≤ clBoundKInf γ D ‖x₀‖ ∧
          |controlLaw γ (x t)| ≤ γ + max (ratioZ x₀) (2 * (D + γ))) ∧
        (∀ t ≥ clSettlingK γ D ‖x₀‖, x t = 0) := by
  dsimp only
  have hD : (0 : ℝ) < 1 := zero_lt_one
  have hγ : GainCond 3 1 := by rw [gainCond_iff]; norm_num
  have hd : IsBoundedDisturbance 1 Real.sin :=
    isBoundedDisturbance_of_ae_bound Real.continuous_sin.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ Real.abs_sin_le_one t)
  have hx₀_dom : vec2 1 1 ∈ stateDomain := Or.inl one_ne_zero
  have hx₀_ne : vec2 1 1 ≠ 0 := fun h ↦ by
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num at this
  obtain ⟨x, hx⟩ := exists_closedLoopSol hD.le (hγ.gt_dist hD.le) hd hx₀_dom
  have hgas := (closedLoop_thm2_gas hD.le hγ).2.2.1 Real.sin hd (vec2 1 1) hx₀_dom x hx
  have hno := closedLoop_no_overshoot hD.le hγ hd hx₀_dom hx
  have hftc := closedLoop_thm4_ftc hD.le hγ hd hx₀_dom hx
  have hprop5 := closedLoop_prop5_control_bound hD.le (hγ.gt_dist hD.le).le hd hx₀_dom hx
  exact ⟨hD, hγ, hd, hx₀_dom, hx₀_ne, x, hx,
    fun t ht ↦ ⟨hno.1 t ht, hno.2.1 one_pos t ht, (hgas t ht).1, hprop5 t ht⟩,
    hftc.2.2⟩

end Remark6AndWitnesses

end Papers.arxiv_2406_14000
