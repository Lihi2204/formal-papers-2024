module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20502.TrajectoryGeneration
public import Papers.arxiv_2405_20502.WellDefinedness

import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn

/-!
# Formal Reach-Avoid Control Synthesis, Safe Initial Neighborhood, and Gain Tuning

This module formalizes the remaining Section VI-C results (Theorem 13, Remark 4, Corollary 4),
Section VIII gain-tuning admissibility and theoretical thrust bound, and the end-to-end RRT +
piecewise Bézier reach-avoid synthesis theorem of Mohamed Serry, Haocheng Chang, and Jun Liu,
*"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees"*,
arXiv:2405.20502v1, under standard Lean axioms.

## Main declarations

- **Theorem 13**:
  `conditionsForSolvingReachAvoidProblem`.
- **Remark 4 & Corollary 4 (initial trajectory feasibility and safe neighborhood)**:
  `initial_trajectory_feasibility_iff`, `exists_nhd_safeInitialSet`.
- **Section VIII gain tuning & theoretical thrust bound**: `tunedLyapC1`, `tunedLyapC2`,
  `validLyapC1_tunedLyapC1`, `validLyapC2_tunedLyapC2`, `theoreticalThrustBound`,
  `abs_closedLoopThrustAt_le_theoreticalThrustBound`.
- **End-to-end reach-avoid synthesis**: `reachAvoid_synthesis_from_rrt_bezier`.

## Source correspondence

- Section VI-C (lines 902–951): Theorem 13,
  conditions `\label{eq:SatisfyingThrustBound}` and `\label{eq:PropertiesOfDesiredTrajectory}`,
  Remark 4 (initial feasibility), and Corollary 4 (existence of a safe initial neighborhood).
- Section VII (lines 956–1213): composition of safe-tube RRT (`rrtRun_safe_path`) and iterative
  piecewise Bézier trajectory generation (`piecewiseBezier_soundness` / `scaledDurations`).
- Section VIII-B (lines 1232–1261): coupling-parameter tuning (`\label{eqn:opt_tuning}` setup)
  and theoretical thrust bound $\overline{\mathcal{F}} := \mathcal{L}_f + m \|a_{\max}\|$.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2405_20502

open Matrix Set Function
open scoped Matrix Pointwise Topology

public section

/-! ### 1. Reach-Avoid Synthesis Conditions (Section VI-C, Theorem 13) -/

section ReachAvoidConditions

/-- **Theorem 13**: given
$\alpha_\psi \in (0, 1)$, $\overline{\Psi} \in (0, 2)$, $\overline{\mathcal{V}}_1 > 0$, and
$\overline{\mathcal{V}}_2 = \overline{\mathcal{V}}_2(\alpha_\psi, \overline{\Psi})$ from
`initV2Bound`, suppose $m \|a_{\max}\| + \mathcal{L}_f(\overline{\mathcal{V}}_1,
\overline{\mathcal{V}}_2) \le f_{\max}$ and a $C^4$
reference trajectory $p_d : [0, T] \to \mathbb{R}^3$ ($T > 0$) satisfies
`\label{eq:BoundingAcceleration}` and all four conditions of
`\label{eq:PropertiesOfDesiredTrajectory}`.
Then for any initial state $(p_0, v_0, R_0, \omega_0)$ with $R_0 \in \mathrm{SO}(3)$ satisfying
`safeInitialSet`, the unique closed-loop quadrotor solution exists on $[0, T]$, satisfies
$\varepsilon \le F_{d,3}(t)$ (`forceWellDefined`), and solves `reachAvoidGoal`. -/
theorem conditionsForSolvingReachAvoidProblem {m g kp kv kR kω c1 c2 αψ Ψbar V1bar ε T fMax : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {Xo Xu Xt : Set (Fin 3 → ℝ)} {vMax aMax : Fin 3 → ℝ}
    (hT : 0 < T) (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv) (hkR : 0 < kR) (hkω : 0 < kω)
    (hJ : J.PosDef) (hαψ : αψ ∈ Set.Ioo 0 1) (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hc1 : validLyapC1 m kp kv c1) (hc2 : validLyapC2 J kR kω c2) (hV1bar : 0 < V1bar) (hε : 0 < ε)
    (hThrust :
      m * euclideanNorm aMax +
        forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar
          (initV2Bound J kR c2 αψ Ψbar) ≤ fMax)
    {pd pd1 pd2 pd3 pd4 : ℝ → Fin 3 → ℝ}
    (hpd : hasFourContDerivsOn (Icc 0 T) pd pd1 pd2 pd3 pd4)
    (hAcc : ∀ t ∈ Icc 0 T, vecAbs (g • e3Vec + pd2 t) ≤ aMax)
    (hSafe :
      let Lp := posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar
        (initV2Bound J kR c2 αψ Ψbar)
      ∀ t ∈ Icc 0 T,
        pd t ∈ pontryaginDiff Xo (Lp • euclideanUnitBall (Fin 3)) \
          (Xu + Lp • euclideanUnitBall (Fin 3)))
    (hVel :
      let Lv := velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar
        (initV2Bound J kR c2 αψ Ψbar)
      ∀ t ∈ Icc 0 T, vecAbs (pd1 t) ≤ vMax - Lv • onesVec (Fin 3))
    (hpd2_lb :
      let Lf := forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar
        (initV2Bound J kR c2 αψ Ψbar)
      ∀ t ∈ Icc 0 T, m * pd2 t 2 ≥ Lf - m * g + ε)
    (hTarget :
      let Lp := posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar
        (initV2Bound J kR c2 αψ Ψbar)
      pd T ∈ pontryaginDiff Xt (Lp • euclideanUnitBall (Fin 3)))
    {p0 v0 ω0 : Fin 3 → ℝ} {R0 : Matrix (Fin 3) (Fin 3) ℝ}
    (hR0 : R0 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hsafe : safeInitialSet m kp c1 J kR αψ Ψbar V1bar (pd 0) (pd1 0)
      (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) p0 v0)
      (closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) p0 v0 R0)
      p0 v0 R0 ω0) :
    ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      p 0 = p0 ∧ v 0 = v0 ∧ R 0 = R0 ∧ ω 0 = ω0 ∧
      closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p v R ω ∧
      (∀ t ∈ Icc 0 T,
        ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
        forceWellDefined (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t))) ∧
      reachAvoidGoal Xo Xu Xt vMax fMax T p v
        (fun t ↦ closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)) ∧
      (∀ p' v' ω' : ℝ → Fin 3 → ℝ, ∀ R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
        closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p' v' R' ω' →
        p' 0 = p0 → v' 0 = v0 → R' 0 = R0 → ω' 0 = ω0 →
        ∀ t ∈ Icc 0 T, p' t = p t ∧ v' t = v t ∧ R' t = R t ∧ ω' t = ω t) := by
  set V2bar := initV2Bound J kR c2 αψ Ψbar
  set Lp := posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  set Lv := velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  set Lf := forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  have hLp_nn : 0 ≤ Lp := posErrorBound_nonneg hm.le kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  obtain ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, hFd_ge, hub, huniq⟩ :=
    cor_pvf_bound hT hm hkp hkv hkR hkω hJ hαψ hΨbar hc1 hc2 hV1bar hε hpd hAcc hpd2_lb
      hR0 hsafe
  refine ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, hFd_ge, ?_, huniq⟩
  rw [reachAvoidGoal_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht i ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · have hep_mem : posError (p t) (pd t) ∈ Lp • euclideanUnitBall (Fin 3) :=
      (mem_smul_euclideanUnitBall_iff hLp_nn).mpr (hub t ht).1
    have hneg_mem : -posError (p t) (pd t) ∈ Lp • euclideanUnitBall (Fin 3) :=
      (mem_smul_euclideanUnitBall_iff hLp_nn).mpr (by rw [euclideanNorm_neg]; exact (hub t ht).1)
    have hsafe_t := hSafe t ht
    refine ⟨?_, fun hpu ↦ hsafe_t.2 ?_⟩
    · have hp_eq : p t = pd t + posError (p t) (pd t) := by
        ext i; simp only [posError_apply, Pi.add_apply]; ring
      rw [hp_eq]
      exact (mem_pontryaginDiff_iff.mp hsafe_t.1) _ hep_mem
    · have hpd_eq : pd t = p t + (-posError (p t) (pd t)) := by
        ext i; simp only [posError_apply, Pi.add_apply, Pi.neg_apply]; ring
      rw [hpd_eq]
      exact Set.add_mem_add hpu hneg_mem
  · have hvi : |v t i| ≤ |pd1 t i| + |velError (v t) (pd1 t) i| := by
      have hv_eq : v t i = pd1 t i + velError (v t) (pd1 t) i := by
        simp only [velError_apply]; ring
      rw [hv_eq]
      exact abs_add_le _ _
    have hpd1_le : |pd1 t i| ≤ vMax i - Lv := by
      simpa only [vecAbs_apply, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul,
        mul_one] using hVel t ht i
    have hev_le : |velError (v t) (pd1 t) i| ≤ Lv :=
      (abs_apply_le_euclideanNorm (velError (v t) (pd1 t)) i).trans (hub t ht).2.1
    simp only [vecAbs_apply]
    linarith
  · have hR_SO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
      (quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp hODE)).1 t ht
    rw [closedLoopThrustAt_def, thrustControl_def]
    calc |closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) ⬝ᵥ (R t *ᵥ e3Vec)|
        ≤ euclideanNorm (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) *
            euclideanNorm (R t *ᵥ e3Vec) :=
          abs_dotProduct_le_euclideanNorm_mul_euclideanNorm _ _
      _ = euclideanNorm (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) := by
          rw [euclideanNorm_mulVec_of_mem_specialOrthogonalGroup hR_SO,
            euclideanNorm_e3Vec, mul_one]
      _ ≤ euclideanNorm (kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t)) +
            m * euclideanNorm aMax := by
          rw [closedLoopForceAt_def]; exact euclideanNorm_desiredForce_le hm.le (hAcc t ht)
      _ ≤ Lf + m * euclideanNorm aMax := add_le_add (hub t ht).2.2 le_rfl
      _ ≤ fMax := by linarith
  · have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have hep_mem : posError (p T) (pd T) ∈ Lp • euclideanUnitBall (Fin 3) :=
      (mem_smul_euclideanUnitBall_iff hLp_nn).mpr (hub T hT_mem).1
    have hpT_eq : p T = pd T + posError (p T) (pd T) := by
      ext i; simp only [posError_apply, Pi.add_apply]; ring
    rw [hpT_eq]
    exact (mem_pontryaginDiff_iff.mp hTarget) _ hep_mem

end ReachAvoidConditions

/-! ### 2. Remark 4 and Corollary 4: Nominal Initial Compatibility and Open Neighborhood -/

section InitialNeighborhood

/-- **Remark 4 (`main.tex:936-944`)**: when $p_d(0) = p_0$, $\dot{p}_d(0) = v_0$, and
$\ddot{p}_d(0) = 0_3$, the first three desired-trajectory conditions of
`\label{eq:PropertiesOfDesiredTrajectory}` at $t = 0$ reduce to parameter feasibility at the
nominal initial state $(p_0, v_0)$. -/
theorem initial_trajectory_feasibility_iff {Xo Xu : Set (Fin 3 → ℝ)} {vMax : Fin 3 → ℝ}
    {m g Lp Lv Lf ε : ℝ} {pd pd1 pd2 : ℝ → Fin 3 → ℝ} {p0 v0 : Fin 3 → ℝ}
    (hp0 : pd 0 = p0) (hv0 : pd1 0 = v0) (ha0 : pd2 0 = 0) :
    (pd 0 ∈ pontryaginDiff Xo (Lp • euclideanUnitBall (Fin 3)) \
        (Xu + Lp • euclideanUnitBall (Fin 3)) ∧
      vecAbs (pd1 0) ≤ vMax - Lv • onesVec (Fin 3) ∧
      m * pd2 0 2 ≥ Lf - m * g + ε) ↔
    (p0 ∈ pontryaginDiff Xo (Lp • euclideanUnitBall (Fin 3)) \
        (Xu + Lp • euclideanUnitBall (Fin 3)) ∧
      vecAbs v0 ≤ vMax - Lv • onesVec (Fin 3) ∧
      (0 : ℝ) ≥ Lf - m * g + ε) := by
  simp only [hp0, hv0, ha0, Pi.zero_apply, mul_zero]

private lemma continuous_closedLoopForceAt_of_init {m g kp kv : ℝ}
    (pd0 pd1 pd2 : Fin 3 → ℝ) :
    Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
      closedLoopForceAt m g kp kv pd0 pd1 pd2 q.1 q.2.1) := by
  rw [continuous_pi_iff]
  intro i
  have hfun : (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
      closedLoopForceAt m g kp kv pd0 pd1 pd2 q.1 q.2.1 i) =
      fun q ↦ -(kp * (q.1 i - pd0 i)) - kv * (q.2.1 i - pd1 i) + m * g * e3Vec i +
        m * pd2 i := by
    ext q; exact closedLoopForceAt_apply m g kp kv pd0 pd1 pd2 q.1 q.2.1 i
  rw [hfun]
  fun_prop

private lemma continuous_closedLoopForceDerivAt_of_init {m g kp kv : ℝ}
    (pd0 pd1 pd2 pd3 : Fin 3 → ℝ) :
    Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
      closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 q.1 q.2.1 q.2.2.1) := by
  have hFd : Continuous
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        closedLoopForceAt m g kp kv pd0 pd1 pd2 q.1 q.2.1) :=
    continuous_closedLoopForceAt_of_init pd0 pd1 pd2
  rw [continuous_pi_iff]
  intro i
  have hFd_i : ∀ k : Fin 3, Continuous
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        closedLoopForceAt m g kp kv pd0 pd1 pd2 q.1 q.2.1 k) :=
    fun k ↦ (continuous_apply k).comp hFd
  have hR_ij : ∀ a b : Fin 3, Continuous
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        q.2.2.1 a b) := fun a b ↦
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).matrix_elem a b
  have hb3_i : ∀ a : Fin 3, Continuous
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        (q.2.2.1 *ᵥ e3Vec) a) := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((hR_ij a 0).mul continuous_const).add
      ((hR_ij a 1).mul continuous_const)).add ((hR_ij a 2).mul continuous_const)
  have hf : Continuous
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        thrustControl (closedLoopForceAt m g kp kv pd0 pd1 pd2 q.1 q.2.1) q.2.2.1) := by
    simp only [thrustControl_def, dotProduct, Fin.sum_univ_three]
    exact (((hFd_i 0).mul (hb3_i 0)).add ((hFd_i 1).mul (hb3_i 1))).add
      ((hFd_i 2).mul (hb3_i 2))
  have hv_i : Continuous
      (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
        q.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hfun : (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦
      closedLoopForceDerivAt m g kp kv pd0 pd1 pd2 pd3 q.1 q.2.1 q.2.2.1 i) =
      fun q ↦ -(kp * (q.2.1 i - pd1 i)) -
        kv * (-(g * e3Vec i) +
          (m⁻¹ * thrustControl (closedLoopForceAt m g kp kv pd0 pd1 pd2 q.1 q.2.1) q.2.2.1) *
            (q.2.2.1 *ᵥ e3Vec) i - pd2 i) + m * pd3 i := by
    ext q
    simp [closedLoopForceDerivAt_def, velError_apply]
  rw [hfun]
  exact (((hv_i.sub continuous_const).const_mul kp).neg.sub
    ((continuous_const.add ((hf.const_mul m⁻¹).mul (hb3_i i))).sub continuous_const |>.const_mul
      kv)).add continuous_const

/-- **Corollary 4 (`main.tex:948-950`)**: if $p_d$ satisfies `\label{eq:InitialConditionsPd}`
($p_d(0) = p_0$, $\dot{p}_d(0) = v_0$, $\ddot{p}_d(0) = 0_3$, $\dddot{p}_d(0) = 0_3$), then there
exists an open neighborhood $U$ of $(p_0, v_0, I_3, 0_3)$ in
$\mathbb{R}^3 \times \mathbb{R}^3 \times \mathbb{R}^{3 \times 3} \times \mathbb{R}^3$ (yielding a
non-singleton relative neighborhood of $(p_0, v_0, R_0, \omega_0)$ in
$\mathbb{R}^3 \times \mathbb{R}^3 \times \mathrm{SO}(3) \times \mathbb{R}^3$) such that every state
$(p, v, R, \omega) \in U$ satisfies `safeInitialSet` and `forceWellDefined (F_d(0))`. -/
theorem exists_nhd_safeInitialSet {m g kp kv c1 kR αψ Ψbar V1bar : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hm : 0 < m) (hg : 0 < g) (hkR : 0 < kR)
    (hαψ : αψ ∈ Set.Ioo 0 1) (hΨbar : Ψbar ∈ Set.Ioo 0 2) (hV1bar : 0 < V1bar)
    {pd pd1 pd2 pd3 : ℝ → Fin 3 → ℝ} {p0 v0 : Fin 3 → ℝ}
    (hp0 : pd 0 = p0) (hv0 : pd1 0 = v0) (ha0 : pd2 0 = 0) (hj0 : pd3 0 = 0) :
    ∃ U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)),
      IsOpen U ∧ (p0, v0, (1 : Matrix (Fin 3) (Fin 3) ℝ), (0 : Fin 3 → ℝ)) ∈ U ∧
      ∀ q ∈ U,
        forceWellDefined (closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) q.1 q.2.1) ∧
        safeInitialSet m kp c1 J kR αψ Ψbar V1bar (pd 0) (pd1 0)
          (closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) q.1 q.2.1)
          (closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) q.1 q.2.1 q.2.2.1)
          q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let S := (Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)
  let q0 : S := (p0, v0, 1, 0)
  let Fd : S → Fin 3 → ℝ :=
    fun q ↦ closedLoopForceAt m g kp kv (pd 0) (pd1 0) (pd2 0) q.1 q.2.1
  let Fd1 : S → Fin 3 → ℝ :=
    fun q ↦ closedLoopForceDerivAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) q.1 q.2.1 q.2.2.1
  let Rd : S → Matrix (Fin 3) (Fin 3) ℝ :=
    fun q ↦ closedLoopDesiredAttitudeAt m g kp kv (pd 0) (pd1 0) (pd2 0) q.1 q.2.1
  let ωd : S → Fin 3 → ℝ := fun q ↦
    closedLoopDesiredAngVelAt m g kp kv (pd 0) (pd1 0) (pd2 0) (pd3 0) q.1 q.2.1 q.2.2.1
  let Swd : Set S := {q : S | forceWellDefined (Fd q)}
  have hFd_cont : Continuous Fd := continuous_closedLoopForceAt_of_init (pd 0) (pd1 0) (pd2 0)
  have hFd1_cont : Continuous Fd1 :=
    continuous_closedLoopForceDerivAt_of_init (pd 0) (pd1 0) (pd2 0) (pd3 0)
  have hSwd_open : IsOpen Swd := isOpen_forceWellDefined.preimage hFd_cont
  have hnom := nominal_initial_attitude_and_angVel hm hg (kp := kp) (kv := kv) hp0 hv0 ha0 hj0
    (R0 := 1) (ω0 := 0) rfl rfl
  rcases hnom with ⟨_, hFd0_wd, _, _, hωd0, _, _, hΨ0_eq, _, heω0_eq⟩
  have hq0_wd : q0 ∈ Swd := hFd0_wd
  have hRd_cont : ∀ i j, ContinuousOn (fun q : S ↦ Rd q i j) Swd := fun i j ↦ by
    simp only [Rd, closedLoopDesiredAttitudeAt_def]
    exact (continuousOn_desiredAttitude_entry i j).comp hFd_cont.continuousOn (fun _ hq ↦ hq)
  have hωd_cont : ContinuousOn ωd Swd := by
    simp only [ωd, closedLoopDesiredAngVelAt_def]
    exact continuousOn_desiredAngVel.comp (hFd_cont.continuousOn.prodMk hFd1_cont.continuousOn)
      fun _ hq ↦ ⟨hq, mem_univ _⟩
  have hR_cont : ∀ i j, Continuous (fun q : S ↦ q.2.2.1 i j) := fun i j ↦
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).matrix_elem i j
  let g1 : S → ℝ := fun q ↦ configError (Rd q) q.2.2.1
  let g2 : S → ℝ := fun q ↦
    (1 / 2 : ℝ) *
      (angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 ⬝ᵥ
        (J *ᵥ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2))
  let g3 : S → ℝ := fun q ↦ lyapV1 m kp c1 (posError q.1 (pd 0)) (velError q.2.1 (pd1 0))
  have hg1_contOn : ContinuousOn g1 Swd := by
    have hdiag : ∀ i : Fin 3, ContinuousOn
        (fun q : S ↦ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (Rd q)ᵀ * q.2.2.1) i i) Swd := fun i ↦ by
      have hterm (k : Fin 3) : ContinuousOn (fun q : S ↦ Rd q k i * q.2.2.1 k i) Swd :=
        (hRd_cont k i).mul (hR_cont k i).continuousOn
      have hsum : ContinuousOn
          (fun q : S ↦ ∑ k : Fin 3, Rd q k i * q.2.2.1 k i) Swd := by
        simp only [Fin.sum_univ_three]
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      have heq : (fun q : S ↦ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (Rd q)ᵀ * q.2.2.1) i i) =
          fun q ↦ (1 : ℝ) - ∑ k : Fin 3, Rd q k i * q.2.2.1 k i := by
        ext q; simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [heq]
      exact continuousOn_const.sub hsum
    have hg1_eq : g1 = fun q ↦ (1 / 2 : ℝ) *
        ∑ i : Fin 3, ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (Rd q)ᵀ * q.2.2.1) i i := by
      ext q; simp [g1, configError_def, Matrix.trace]
    rw [hg1_eq]
    refine continuousOn_const.mul ?_
    simp only [Fin.sum_univ_three]
    exact ((hdiag 0).add (hdiag 1)).add (hdiag 2)
  have hg2_contOn : ContinuousOn g2 Swd := by
    have heω_contOn : ContinuousOn
        (fun q : S ↦ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2) Swd := by
      rw [continuousOn_pi]
      intro i
      have hω_i : ContinuousOn (fun q : S ↦ q.2.2.2 i) Swd :=
        ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
      have hωd_k (k : Fin 3) : ContinuousOn (fun q : S ↦ ωd q k) Swd :=
        (continuous_apply k).continuousOn.comp hωd_cont (mapsTo_univ _ _)
      have hmul_row (k : Fin 3) : ContinuousOn
          (fun q : S ↦ ((q.2.2.1)ᵀ * Rd q) i k * ωd q k) Swd := by
        have hm (j : Fin 3) : ContinuousOn (fun q : S ↦ q.2.2.1 j i * Rd q j k) Swd :=
          (hR_cont j i).continuousOn.mul (hRd_cont j k)
        have hs : ContinuousOn (fun q : S ↦ ∑ j : Fin 3, q.2.2.1 j i * Rd q j k) Swd := by
          simp only [Fin.sum_univ_three]; exact ((hm 0).add (hm 1)).add (hm 2)
        have hmul_eq : (fun q : S ↦ ((q.2.2.1)ᵀ * Rd q) i k * ωd q k) =
            fun q ↦ (∑ j : Fin 3, q.2.2.1 j i * Rd q j k) * ωd q k := by
          ext q; simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [hmul_eq]; exact hs.mul (hωd_k k)
      have hsum : ContinuousOn
          (fun q : S ↦ ∑ k : Fin 3, ((q.2.2.1)ᵀ * Rd q) i k * ωd q k) Swd := by
        simp only [Fin.sum_univ_three]
        exact ((hmul_row 0).add (hmul_row 1)).add (hmul_row 2)
      have heq : (fun q : S ↦ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 i) =
          fun q ↦ q.2.2.2 i - ∑ k : Fin 3, ((q.2.2.1)ᵀ * Rd q) i k * ωd q k := by
        ext q; simp [angVelError_def, Matrix.mulVec, dotProduct]
      rw [heq]
      exact hω_i.sub hsum
    have hq_contOn (i : Fin 3) : ContinuousOn
        (fun q : S ↦ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 i) Swd :=
      (continuous_apply i).continuousOn.comp heω_contOn (mapsTo_univ _ _)
    have hJmul_contOn (i : Fin 3) : ContinuousOn
        (fun q : S ↦ (J *ᵥ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2) i) Swd := by
      have heq : (fun q : S ↦ (J *ᵥ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2) i) =
          fun q ↦ ∑ j : Fin 3, J i j * angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 j := by
        ext q; simp [Matrix.mulVec, dotProduct]
      rw [heq]
      have ht (j : Fin 3) := continuousOn_const (c := J i j) |>.mul (hq_contOn j)
      simp only [Fin.sum_univ_three]; exact ((ht 0).add (ht 1)).add (ht 2)
    have hdot_contOn : ContinuousOn
        (fun q : S ↦ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 ⬝ᵥ
          (J *ᵥ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2)) Swd := by
      have heq : (fun q : S ↦ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 ⬝ᵥ
          (J *ᵥ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2)) =
          fun q ↦ ∑ i : Fin 3,
            angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2 i *
              (J *ᵥ angVelError (Rd q) q.2.2.1 (ωd q) q.2.2.2) i := by
        ext q; simp [dotProduct]
      rw [heq]
      have ht (i : Fin 3) := (hq_contOn i).mul (hJmul_contOn i)
      simp only [Fin.sum_univ_three]; exact ((ht 0).add (ht 1)).add (ht 2)
    exact continuousOn_const.mul hdot_contOn
  have hg3_cont : Continuous g3 := by
    have hp_i (i : Fin 3) : Continuous (fun q : S ↦ q.1 i - pd 0 i) :=
      ((continuous_apply i).comp continuous_fst).sub continuous_const
    have hv_i (i : Fin 3) : Continuous (fun q : S ↦ q.2.1 i - pd1 0 i) :=
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub continuous_const
    have heq : g3 = fun q ↦
        (1 / 2 : ℝ) * kp * ∑ i : Fin 3, (q.1 i - pd 0 i) * (q.1 i - pd 0 i) +
        c1 * ∑ i : Fin 3, (q.1 i - pd 0 i) * (q.2.1 i - pd1 0 i) +
        (1 / 2 : ℝ) * m * ∑ i : Fin 3, (q.2.1 i - pd1 0 i) * (q.2.1 i - pd1 0 i) := by
      ext q; simp [g3, lyapV1_eq, dotProduct, posError_apply, velError_apply]
    rw [heq]
    have h1 : Continuous (fun q : S ↦ ∑ i : Fin 3, (q.1 i - pd 0 i) * (q.1 i - pd 0 i)) := by
      simp only [Fin.sum_univ_three]; exact (((hp_i 0).mul (hp_i 0)).add
        ((hp_i 1).mul (hp_i 1))).add ((hp_i 2).mul (hp_i 2))
    have h2 : Continuous (fun q : S ↦ ∑ i : Fin 3, (q.1 i - pd 0 i) * (q.2.1 i - pd1 0 i)) := by
      simp only [Fin.sum_univ_three]; exact (((hp_i 0).mul (hv_i 0)).add
        ((hp_i 1).mul (hv_i 1))).add ((hp_i 2).mul (hv_i 2))
    have h3 : Continuous (fun q : S ↦ ∑ i : Fin 3, (q.2.1 i - pd1 0 i) * (q.2.1 i - pd1 0 i)) := by
      simp only [Fin.sum_univ_three]; exact (((hv_i 0).mul (hv_i 0)).add
        ((hv_i 1).mul (hv_i 1))).add ((hv_i 2).mul (hv_i 2))
    exact ((continuous_const.mul h1).add (continuous_const.mul h2)).add
      (continuous_const.mul h3)
  have hg1_at : ContinuousAt g1 q0 := hg1_contOn.continuousAt (hSwd_open.mem_nhds hq0_wd)
  have hg2_at : ContinuousAt g2 q0 := hg2_contOn.continuousAt (hSwd_open.mem_nhds hq0_wd)
  have hg3_at : ContinuousAt g3 q0 := hg3_cont.continuousAt
  have hg1_0 : g1 q0 < αψ * Ψbar := by
    have heq : g1 q0 = 0 := hΨ0_eq
    rw [heq]; exact mul_pos hαψ.1 hΨbar.1
  have hg2_0 : g2 q0 < kR * (1 - αψ) * Ψbar := by
    have heq : g2 q0 = 0 := by
      dsimp only [g2]
      have hew : angVelError (Rd q0) q0.2.2.1 (ωd q0) q0.2.2.2 = 0 := heω0_eq
      rw [hew, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
    rw [heq]
    exact mul_pos (mul_pos hkR (sub_pos.mpr hαψ.2)) hΨbar.1
  have hg3_0 : g3 q0 < V1bar := by
    have heq : g3 q0 = 0 := by
      dsimp only [g3, q0]
      simp [lyapV1_eq, hp0, hv0]
    rw [heq]; exact hV1bar
  have hnhds : Swd ∩ (g1 ⁻¹' Iio (αψ * Ψbar)) ∩
      (g2 ⁻¹' Iio (kR * (1 - αψ) * Ψbar)) ∩ (g3 ⁻¹' Iio V1bar) ∈ 𝓝 q0 :=
    Filter.inter_mem
      (Filter.inter_mem
        (Filter.inter_mem (hSwd_open.mem_nhds hq0_wd)
          (hg1_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hg1_0)))
        (hg2_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hg2_0)))
      (hg3_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hg3_0))
  obtain ⟨U, hU_sub, hU_open, hq0_U⟩ := mem_nhds_iff.mp hnhds
  refine ⟨U, hU_open, hq0_U, fun q hq ↦ ?_⟩
  obtain ⟨⟨⟨hq_wd, hq1⟩, hq2⟩, hq3⟩ := hU_sub hq
  refine ⟨hq_wd, safeInitialSet_iff.mpr ⟨le_of_lt hq1, le_of_lt hq2, le_of_lt hq3⟩⟩

end InitialNeighborhood

/-! ### 3. Section VIII Gain-Tuning Coupling Constants and Theoretical Thrust Bound -/

section GainTuningAndSynthesis

/-- Section VIII (`main.tex:1235`) translational coupling formula:
$c_1(\gamma_1) = \gamma_1 \min\left(\sqrt{k_p m}, \frac{4 m k_p k_v}{k_v^2 + 4 m k_p}\right)$. -/
noncomputable def tunedLyapC1 (m kp kv γ1 : ℝ) : ℝ :=
  γ1 * min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp))

theorem tunedLyapC1_def (m kp kv γ1 : ℝ) :
    tunedLyapC1 m kp kv γ1 =
      γ1 * min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp)) := by rfl

/-- Section VIII (`main.tex:1236`) rotational coupling formula:
$c_2(\gamma_2) = \gamma_2 \min\left(\sqrt{k_R \underline{\lambda}(J)},
\frac{4 \underline{\lambda}(J) k_R k_\omega}{k_\omega^2 + 4 \underline{\lambda}(J) k_R}\right)$. -/
noncomputable def tunedLyapC2 (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω γ2 : ℝ) : ℝ :=
  γ2 * min (Real.sqrt (kR * minEigenvalue J))
    (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR))

theorem tunedLyapC2_def (J : Matrix (Fin 3) (Fin 3) ℝ) (kR kω γ2 : ℝ) :
    tunedLyapC2 J kR kω γ2 =
      γ2 * min (Real.sqrt (kR * minEigenvalue J))
        (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR)) := by rfl

/-- Admissibility of `tunedLyapC1` for positive mass, positive gains, and $\gamma_1 \in (0, 1)$. -/
theorem validLyapC1_tunedLyapC1 {m kp kv γ1 : ℝ} (hm : 0 < m) (hkp : 0 < kp) (hkv : 0 < kv)
    (hγ1 : γ1 ∈ Set.Ioo 0 1) :
    validLyapC1 m kp kv (tunedLyapC1 m kp kv γ1) := by
  set B := min (Real.sqrt (kp * m)) (4 * m * kp * kv / (kv ^ 2 + 4 * m * kp))
  have hB : 0 < B := lt_min (Real.sqrt_pos.mpr (mul_pos hkp hm)) (by positivity)
  rw [validLyapC1_iff, tunedLyapC1_def]
  exact ⟨mul_pos hγ1.1 hB, by nlinarith [hγ1.2]⟩

/-- Admissibility of `tunedLyapC2` for $J \in \mathcal{S}_{++}^3$, positive rotational gains, and
$\gamma_2 \in (0, 1)$. -/
theorem validLyapC2_tunedLyapC2 {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {kR kω γ2 : ℝ} (hkR : 0 < kR) (hkω : 0 < kω) (hγ2 : γ2 ∈ Set.Ioo 0 1) :
    validLyapC2 J kR kω (tunedLyapC2 J kR kω γ2) := by
  have hlam : 0 < minEigenvalue J := minEigenvalue_pos_of_posDef hJ
  set B := min (Real.sqrt (kR * minEigenvalue J))
    (4 * minEigenvalue J * kR * kω / (kω ^ 2 + 4 * minEigenvalue J * kR))
  have hB : 0 < B := lt_min (Real.sqrt_pos.mpr (mul_pos hkR hlam)) (by positivity)
  rw [validLyapC2_iff, tunedLyapC2_def]
  exact ⟨mul_pos hγ2.1 hB, by nlinarith [hγ2.2]⟩

/-- Theoretical thrust bound $\overline{\mathcal{F}} := \mathcal{L}_f(\overline{\mathcal{V}}_1,
\overline{\mathcal{V}}_2) + m \|a_{\max}\|$ (`main.tex:1259`). -/
noncomputable def theoreticalThrustBound (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (V1bar V2bar : ℝ) : ℝ :=
  forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar + m * euclideanNorm aMax

theorem theoreticalThrustBound_def (m kp kv c1 : ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (kR kω c2 Ψbar : ℝ) (aMax : Fin 3 → ℝ) (V1bar V2bar : ℝ) :
    theoreticalThrustBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar =
      forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar + m * euclideanNorm aMax := by
  rfl

/-- Pointwise bound on total closed-loop thrust $|f(t)| \le \overline{\mathcal{F}}$ whenever
`‖k_p e_p + k_v e_v‖ ≤ L_f` and $|g e_3 + \ddot{p}_d| \le a_{\max}$. -/
theorem abs_closedLoopThrustAt_le_theoreticalThrustBound {m g kp kv c1 : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} {kR kω c2 Ψbar : ℝ} {aMax : Fin 3 → ℝ} {V1bar V2bar : ℝ}
    (hm : 0 ≤ m) {pd0 pd1 pd2 p v : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hAcc : vecAbs (g • e3Vec + pd2) ≤ aMax)
    (hef : euclideanNorm (kp • posError p pd0 + kv • velError v pd1) ≤
      forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar) :
    |closedLoopThrustAt m g kp kv pd0 pd1 pd2 p v R| ≤
      theoreticalThrustBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar := by
  rw [closedLoopThrustAt_def, thrustControl_def, theoreticalThrustBound_def]
  calc |closedLoopForceAt m g kp kv pd0 pd1 pd2 p v ⬝ᵥ (R *ᵥ e3Vec)|
      ≤ euclideanNorm (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v) *
          euclideanNorm (R *ᵥ e3Vec) :=
        abs_dotProduct_le_euclideanNorm_mul_euclideanNorm _ _
    _ = euclideanNorm (closedLoopForceAt m g kp kv pd0 pd1 pd2 p v) := by
        rw [euclideanNorm_mulVec_of_mem_specialOrthogonalGroup hR, euclideanNorm_e3Vec, mul_one]
    _ ≤ euclideanNorm (kp • posError p pd0 + kv • velError v pd1) + m * euclideanNorm aMax := by
        rw [closedLoopForceAt_def]; exact euclideanNorm_desiredForce_le hm hAcc
    _ ≤ forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar + m * euclideanNorm aMax :=
        add_le_add hef le_rfl

/-- **End-to-end RRT + piecewise Bézier reach-avoid synthesis theorem**: given positive quadrotor
and gain parameters, coupling factors $\gamma_1, \gamma_2 \in (0, 1)$, rotational budget
$\alpha_\psi \in (0, 1)$, $\overline{\Psi} \in (0, 2)$, $\overline{\mathcal{V}}_1 > 0$, a safe
RRT path extracted from `rrtRun`, and feasible piecewise Bézier control points for `scaledDurations`
at iteration `iter` satisfying $\overline{\mathcal{F}} \le f_{\max}$, there exists an open
neighborhood $U$ of the nominal initial state $(p_0, v_0, I_3, 0_3)$ such that every initial state
$(p(0), v(0), R(0), \omega(0)) \in U$ with $R(0) \in \mathrm{SO}(3)$ admits a unique well-defined
closed-loop trajectory on $[0, \alpha_T^{\mathrm{iter}} T_0]$ satisfying `reachAvoidGoal` and
$|f(t)| \le \overline{\mathcal{F}} \le f_{\max}$. -/
theorem reachAvoid_synthesis_from_rrt_bezier {Nu Ns Np : ℕ} (hNs : 1 ≤ Ns) (hNp : 4 ≤ Np)
    {m g kp kv kR kω γ1 γ2 αψ Ψbar V1bar ε T0 αT fMax : ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hm : 0 < m) (hg : 0 < g) (hkp : 0 < kp) (hkv : 0 < kv)
    (hkR : 0 < kR) (hkω : 0 < kω) (hJ : J.PosDef) (hγ1 : γ1 ∈ Set.Ioo 0 1)
    (hγ2 : γ2 ∈ Set.Ioo 0 1) (hαψ : αψ ∈ Set.Ioo 0 1) (hΨbar : Ψbar ∈ Set.Ioo 0 2)
    (hV1bar : 0 < V1bar) (hε : 0 < ε) (hT0 : 0 < T0) (hαT : 1 < αT)
    {xoL xoU xtL xtU : Fin 3 → ℝ} {xuL xuU : Fin Nu → Fin 3 → ℝ} (hxu : ∀ i, xuL i ≤ xuU i)
    {vMax aMax p0 v0 : Fin 3 → ℝ} {α : ℝ} (hα : α ∈ Set.Ico 0 1)
    (Nv : ℕ) (samples : ℕ → Fin 3 → ℝ) (wp : ℕ → Fin 3 → ℝ) (iter : ℕ)
    (c : ℕ → ℕ → Fin 3 → ℝ) :
    let c1 := tunedLyapC1 m kp kv γ1
    let c2 := tunedLyapC2 J kR kω γ2
    let V2bar := initV2Bound J kR c2 αψ Ψbar
    let Lp := posErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
    let Lv := velErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
    let Lf := forceErrorBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
    let xotildeL := xoL + Lp • onesVec (Fin 3)
    let xotildeU := xoU - Lp • onesVec (Fin 3)
    let xutildeL := fun i ↦ xuL i - Lp • onesVec (Fin 3)
    let xutildeU := fun i ↦ xuU i + Lp • onesVec (Fin 3)
    let xttildeL := xtL + Lp • onesVec (Fin 3)
    let xttildeU := xtU - Lp • onesVec (Fin 3)
    let rad := safeTubeRadii xotildeL xotildeU xutildeL xutildeU xttildeL xttildeU α Ns wp
    let δ := scaledDurations Ns wp T0 αT iter
    let T := αT ^ iter * T0
    let pd := piecewiseBezier Ns Np δ c
    let pd1 := piecewiseBezierDeriv1 Ns Np δ c
    let pd2 := piecewiseBezierDeriv2 Ns Np δ c
    let pd3 := piecewiseBezierDeriv3 Ns Np δ c
    let pd4 := piecewiseBezierDeriv4 Ns Np δ c
    p0 ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i) →
    wp 0 = p0 →
    (∀ i < Ns, wp (i + 1) ≠ wp i) →
    (∀ i < Ns,
      (wp i, wp (i + 1)) ∈
        (rrtRun xotildeL xotildeU xutildeL xutildeU (hyperRect xttildeL xttildeU) α p0 Nv
          samples).2) →
    wp Ns ∈ hyperRect xttildeL xttildeU →
    piecewiseBezierConstraints Ns Np δ wp rad v0 vMax aMax m g Lv Lf ε c →
    theoreticalThrustBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar ≤ fMax →
    0 < T ∧
      ∃ U : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ)),
        IsOpen U ∧ (p0, v0, (1 : Matrix (Fin 3) (Fin 3) ℝ), (0 : Fin 3 → ℝ)) ∈ U ∧
        ∀ q ∈ U, q.2.2.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
          ∃ p v ω : ℝ → Fin 3 → ℝ, ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
            p 0 = q.1 ∧ v 0 = q.2.1 ∧ R 0 = q.2.2.1 ∧ ω 0 = q.2.2.2 ∧
            closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4 p v R ω ∧
            (∀ t ∈ Icc 0 T,
              ε ≤ closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) 2 ∧
              forceWellDefined
                (closedLoopForceAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t)) ∧
              |closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)| ≤
                theoreticalThrustBound m kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar) ∧
            reachAvoidGoal (hyperRect xoL xoU) (⋃ i, hyperRect (xuL i) (xuU i))
              (hyperRect xtL xtU) vMax fMax T p v
              (fun t ↦ closedLoopThrustAt m g kp kv (pd t) (pd1 t) (pd2 t) (p t) (v t) (R t)) ∧
            (∀ p' v' ω' : ℝ → Fin 3 → ℝ, ∀ R' : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
              closedLoopQuadrotor m g J kp kv kR kω (Icc 0 T) pd pd1 pd2 pd3 pd4
                p' v' R' ω' →
              p' 0 = q.1 → v' 0 = q.2.1 → R' 0 = q.2.2.1 → ω' 0 = q.2.2.2 →
              ∀ t ∈ Icc 0 T, p' t = p t ∧ v' t = v t ∧ R' t = R t ∧ ω' t = ω t) := by
  intro c1 c2 V2bar Lp Lv Lf xotildeL xotildeU xutildeL xutildeU xttildeL xttildeU rad δ T
    pd pd1 pd2 pd3 pd4 hp0_safe hwp0 hwp_ne hedges htarget hc hThrust
  have hc1 : validLyapC1 m kp kv c1 := validLyapC1_tunedLyapC1 hm hkp hkv hγ1
  have hc2 : validLyapC2 J kR kω c2 := validLyapC2_tunedLyapC2 hJ hkR hkω hγ2
  have hLp_nn : 0 ≤ Lp := posErrorBound_nonneg hm.le kp kv c1 J kR kω c2 Ψbar aMax V1bar V2bar
  have hxu_tilde : ∀ i : Fin Nu, xutildeL i ≤ xutildeU i := fun i k ↦ by
    have h1 := hxu i k
    have h2 : Lp * onesVec (Fin 3) k = Lp := by simp
    simp only [xutildeL, xutildeU, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
    linarith
  have hrrt := rrtRun_safe_path hxu_tilde hα hp0_safe Nv Ns samples wp hwp0 hedges htarget
  have hXo_eq : deflatedSet (hyperRect xoL xoU) Lp = hyperRect xotildeL xotildeU :=
    deflatedSet_hyperRect_eq hLp_nn
  have hXt_eq : deflatedSet (hyperRect xtL xtU) Lp = hyperRect xttildeL xttildeU :=
    deflatedSet_hyperRect_eq hLp_nn
  have hXu_eq : inflatedUnsafeUnion xuL xuU Lp = ⋃ i, hyperRect (xutildeL i) (xutildeU i) := by
    rw [inflatedUnsafeUnion_def]
    exact Set.iUnion_congr fun i ↦ inflatedObstacle_eq_hyperRect (hxu i) hLp_nn
  rw [← hXo_eq, ← hXt_eq, ← hXu_eq] at hrrt
  obtain ⟨hδ_pos, hsum, _⟩ := scaledDurations_pos_and_sum hNs hwp_ne hT0 hαT iter
  have hpb := piecewiseBezier_soundness hNs hNp hδ_pos hLp_nn hrrt hc
  rw [hsum] at hpb
  obtain ⟨hT_pos, hcd_pd, hderivs, ⟨hpd0, hpd1_0, hpd2_0, hpd3_0⟩,
      hAcc, hSafe, hVel, hpd2_lb, hTarget⟩ :=
    hpb
  have hpd : hasFourContDerivsOn (Icc 0 T) pd pd1 pd2 pd3 pd4 := by
    rw [hasFourContDerivsOn_iff]
    refine ⟨fun t ht ↦ (hderivs t ht).1, fun t ht ↦ (hderivs t ht).2.1,
      fun t ht ↦ (hderivs t ht).2.2.1, fun t ht ↦ (hderivs t ht).2.2.2.1, ?_⟩
    have hd3 : ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (piecewiseBezierDeriv3 Ns Np δ c)
          (piecewiseBezierDeriv4 Ns Np δ c t) (Icc 0 T) t :=
      fun t ht ↦ (hderivs t ht).2.2.2.1
    have hpd4_cont : ContDiffOn ℝ 0 pd4 (Icc 0 T) := by
      have hcd3 : ContDiffOn ℝ 1 pd3 (Icc 0 T) := by
        have hs : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT_pos
        have h3 : ∀ t ∈ Icc 0 T, iteratedDerivWithin 3 pd (Icc 0 T) t = pd3 t :=
          fun t ht ↦ (hderivs t ht).2.2.2.2.2.2.1
        have hcd_iter3 : ContDiffOn ℝ 1 (iteratedDerivWithin 3 pd (Icc 0 T)) (Icc 0 T) := by
          have h1c : ContDiffOn ℝ 3 (iteratedDerivWithin 1 pd (Icc 0 T)) (Icc 0 T) := by
            have := hcd_pd.derivWithin hs (m := 3) (by decide)
            exact this.congr fun t ht ↦ by rw [iteratedDerivWithin_one]
          have h2c : ContDiffOn ℝ 2 (iteratedDerivWithin 2 pd (Icc 0 T)) (Icc 0 T) := by
            have := h1c.derivWithin hs (m := 2) (by decide)
            exact this.congr fun t ht ↦ by rw [iteratedDerivWithin_succ]
          have h3c : ContDiffOn ℝ 1 (iteratedDerivWithin 3 pd (Icc 0 T)) (Icc 0 T) := by
            have := h2c.derivWithin hs (m := 1) (by decide)
            exact this.congr fun t ht ↦ by rw [iteratedDerivWithin_succ]
          exact h3c
        exact hcd_iter3.congr fun t ht ↦ (h3 t ht).symm
      have hs : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT_pos
      have hcd_deriv : ContDiffOn ℝ 0 (derivWithin pd3 (Icc 0 T)) (Icc 0 T) :=
        hcd3.derivWithin hs (m := 0) le_rfl
      exact hcd_deriv.congr fun t ht ↦ ((hd3 t ht).derivWithin (hs t ht)).symm
    exact hpd4_cont.continuousOn
  have hAcc' : ∀ t ∈ Icc 0 T, vecAbs (g • e3Vec + pd2 t) ≤ aMax := fun t ht ↦ by
    simpa only [e3Vec_def] using hAcc t ht
  have hThrust' : m * euclideanNorm aMax + Lf ≤ fMax := by
    rw [theoreticalThrustBound_def] at hThrust; linarith
  obtain ⟨U, hU_open, hq0_U, hU_safe⟩ := exists_nhd_safeInitialSet hm hg hkR (c1 := c1)
    hαψ hΨbar hV1bar hpd0 hpd1_0 hpd2_0 hpd3_0
  refine ⟨hT_pos, U, hU_open, hq0_U, fun q hq hRq_SO ↦ ?_⟩
  have hsafe_q := (hU_safe q hq).2
  obtain ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, hFd_ge, hgoal, huniq⟩ :=
    conditionsForSolvingReachAvoidProblem hT_pos hm hkp hkv hkR hkω hJ hαψ hΨbar hc1 hc2
      hV1bar hε hThrust' hpd hAcc' hSafe hVel hpd2_lb hTarget hRq_SO hsafe_q
  have hub := cor_pvf_bound hT_pos hm hkp hkv hkR hkω hJ hαψ hΨbar hc1 hc2 hV1bar hε hpd hAcc'
    hpd2_lb hRq_SO hsafe_q
  obtain ⟨p', v', ω', R', hp0', hv0', hR0', hω0', hODE', _, hub', _⟩ := hub
  refine ⟨p, v, ω, R, hp0_eq, hv0_eq, hR0_eq, hω0_eq, hODE, fun t ht ↦ ?_, hgoal, huniq⟩
  have heq := huniq p' v' ω' R' hODE' hp0' hv0' hR0' hω0' t ht
  have hRt_SO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    (quadrotorODE_iff.mp (closedLoopQuadrotor_iff.mp hODE)).1 t ht
  have hef_t : euclideanNorm (kp • posError (p t) (pd t) + kv • velError (v t) (pd1 t)) ≤ Lf := by
    rw [← heq.1, ← heq.2.1]; exact (hub' t ht).2.2
  exact ⟨(hFd_ge t ht).1, (hFd_ge t ht).2,
    abs_closedLoopThrustAt_le_theoreticalThrustBound hm.le hRt_SO (hAcc' t ht) hef_t⟩

end GainTuningAndSynthesis

end

end Papers.arxiv_2405_20502
