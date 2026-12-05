module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Espinel-Ríos, José L. Avalos,
   "Hybrid physics-informed metabolic cybergenetics: process rates augmented with
   machine-learning surrogates informed by flux balance analysis", arXiv:2401.00670 (v1),
   https://arxiv.org/abs/2401.00670v1, DOI: https://doi.org/10.1021/acs.iecr.4c00001. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00670.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Receding-Horizon MPC and Moving / Full Information State Estimation

Formalization of the single-level model predictive control (MPC) and moving / full information
estimation (MHE / FIE) theory from Section 3.1–3.2 and Section 4.5 of Espinel-Ríos and Avalos
(`arXiv:2401.00670v1`), together with direct-transcription bridges to
`PaperLib.Optimization.Control.DirectTranscription`:

1. **Equidistant sampling grid & direct-transcription bridge** (Section 3.1):
   `samplingTime_zero`, `samplingTime_succ_sub`, `samplingTime_add_step`, `monotone_samplingTime`,
   `strictMono_samplingTime`, `timeGridStep_samplingHorizon`, `samplingTime_eq_timeGridNode`,
   `clampedPiecewiseConstFun_samplingInterval`, `integral_comp_clampedPiecewiseConstFun_sampling`,
   and `integral_samplingStep_clampedPiecewiseConstFun`.
2. **Open-loop optimization vs closed-loop MPC & Bellman tail feasibility** (Eqs. (20)–(25)):
   `isProkaryoticMPCFeasible_zero_iff`, `prokaryotic_olo_fixedInit_feasible`,
   `prokaryotic_olo_fixedInit_le`, `prokaryotic_olo_mpcFeasible_le`,
   `prokaryotic_mpc_tail_feasible`, `eukaryotic_mpc_tail_feasible`,
   `prokaryotic_mpc_same_trajectory_feasible`, `prokaryotic_mpc_pos_step_feasible`,
   `eukaryotic_mpc_same_trajectory_feasible`, and `eukaryotic_mpc_pos_step_feasible`.
3. **Weighted quadratic forms, MHE nonnegativity, and exact noiseless state reconstruction**
   (Eqs. (24)–(27)): `weightedNormSq_nonneg`, `weightedNormSq_zero`, `weightedNormSq_eq_zero_iff`,
   `mheObjective_nonneg`, `mheObjective_noiseless_planted_zero`, `mheObjective_eq_zero_iff`, and
   `mhe_exact_reconstruction_of_posDef`.
4. **Full Information Estimation (FIE) & disturbance-free case study specialization**
   (Section 3.2 & Section 4.5): `fieObjective_nonneg`, `fieObjective_monotone_horizon`,
   `fieObjective_disturbanceFree_eq_zero_iff`, `fie_disturbanceFree_exact_reconstruction`,
   `ecoliVOptFIE_P_posDef`, and `ecoliVOptFIE_R_posDef`.

## Source correspondence

- Compiled source `ms.tex` (`arXiv:2401.00670v1`, up to
  `\end{document}`):
  - Section 3.1, sampling grid `t_k := k h_s`: `samplingTime_zero`, `samplingTime_succ_sub`,
    `samplingTime_add_step`, `monotone_samplingTime`, `strictMono_samplingTime`,
    `samplingTime_eq_timeGridNode`, `clampedPiecewiseConstFun_samplingInterval`.
  - Eqs. (`\ref{eq:MPC_obj}`)–(`\ref{eq:MPC_xk}`): `isProkaryoticMPCFeasible_zero_iff`,
    `prokaryotic_olo_fixedInit_feasible`, `prokaryotic_olo_fixedInit_le`,
    `prokaryotic_olo_mpcFeasible_le`, `prokaryotic_mpc_tail_feasible`,
    `eukaryotic_mpc_tail_feasible`, `prokaryotic_mpc_same_trajectory_feasible`,
    `prokaryotic_mpc_pos_step_feasible`, `eukaryotic_mpc_same_trajectory_feasible`,
    `eukaryotic_mpc_pos_step_feasible`.
  - Eqs. (`\ref{eq:MHE_obj}`)–(`\ref{eq:g_cons_mhe}`): `weightedNormSq_nonneg`,
    `weightedNormSq_zero`, `weightedNormSq_eq_zero_iff`, `mheObjective_nonneg`,
    `mheObjective_noiseless_planted_zero`, `mheObjective_eq_zero_iff`,
    `mhe_exact_reconstruction_of_posDef`.
  - Section 3.2 (FIE, `N = k`) and Section 4.5 (disturbance-free FIE with `P = 10 I_5`,
    `R = 1000 I_4`): `fieObjective_nonneg`, `fieObjective_monotone_horizon`,
    `fieObjective_disturbanceFree_eq_zero_iff`, `fie_disturbanceFree_exact_reconstruction`,
    `ecoliVOptFIE_P_posDef`, `ecoliVOptFIE_R_posDef`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_00670

/-! ### 1. Equidistant Sampling Grid and Direct-Transcription Bridge -/

section SamplingGridBridge

/-- At `k = 0`, the equidistant sampling time `samplingTime hs 0` equals `0`. -/
theorem samplingTime_zero (hs : ℝ) : samplingTime hs 0 = 0 := by
  rw [samplingTime_apply, Nat.cast_zero, zero_mul]

/-- Consecutive sampling instants `t_{k+1}` and `t_k` are separated by step size `h_s`. -/
theorem samplingTime_succ_sub (hs : ℝ) (k : ℕ) :
    samplingTime hs (k + 1) - samplingTime hs k = hs := by
  simp only [samplingTime_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Advancing one sampling interval from `t_k` yields `t_{k+1} = t_k + h_s`. -/
theorem samplingTime_add_step (hs : ℝ) (k : ℕ) :
    samplingTime hs k + hs = samplingTime hs (k + 1) := by
  simp only [samplingTime_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- For nonnegative sampling interval `0 ≤ h_s`, `samplingTime hs` is monotone. -/
theorem monotone_samplingTime {hs : ℝ} (hhs : 0 ≤ hs) : Monotone (samplingTime hs) :=
  fun _ _ hij ↦ by
    simp only [samplingTime_apply]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hhs

/-- For strictly positive sampling interval `0 < h_s`, `samplingTime hs` is strictly increasing. -/
theorem strictMono_samplingTime {hs : ℝ} (hhs : 0 < hs) : StrictMono (samplingTime hs) :=
  fun _ _ hij ↦ by
    simp only [samplingTime_apply]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hhs

/-- For `N ≠ 0`, the uniform direct-transcription grid step on `[0, N * h_s]` equals `h_s`. -/
theorem timeGridStep_samplingHorizon (hs : ℝ) {N : ℕ} (hN : N ≠ 0) :
    Dynamics.timeGridStep 0 ((N : ℝ) * hs) N = hs := by
  rw [Dynamics.timeGridStep_apply, sub_zero, mul_div_cancel_left₀ hs (Nat.cast_ne_zero.mpr hN)]

/-- For `N ≠ 0`, the `k`-th sampling instant `t_k = k · h_s` coincides with the uniform direct
transcription grid node `Dynamics.timeGridNode 0 (N * h_s) N k`. -/
theorem samplingTime_eq_timeGridNode (hs : ℝ) {N : ℕ} (hN : N ≠ 0) (k : ℕ) :
    samplingTime hs k = Dynamics.timeGridNode 0 ((N : ℝ) * hs) N k := by
  rw [samplingTime_apply, Dynamics.timeGridNode_apply, timeGridStep_samplingHorizon hs hN, zero_add]

/-- On each half-open sampling interval `[t_k, t_{k+1})` (`k < N`, `0 < h_s`, `0 < N`), the
zero-order-hold piecewise-constant control `Dynamics.clampedPiecewiseConstFun 0 (N * h_s) N uSeq`
evaluates to `uSeq k`. -/
theorem clampedPiecewiseConstFun_samplingInterval {U : Type*} {hs t : ℝ} {N k : ℕ}
    (hhs : 0 < hs) (hN : 0 < N) (hk : k < N) (uSeq : ℕ → U)
    (ht : t ∈ Set.Ico (samplingTime hs k) (samplingTime hs (k + 1))) :
    Dynamics.clampedPiecewiseConstFun 0 ((N : ℝ) * hs) N uSeq t = uSeq k := by
  rw [samplingTime_eq_timeGridNode hs hN.ne' k,
    samplingTime_eq_timeGridNode hs hN.ne' (k + 1)] at ht
  exact Dynamics.clampedPiecewiseConstFun_apply_of_mem_Ico
    (mul_pos (Nat.cast_pos.mpr hN) hhs) hN hk uSeq ht

/-- Exact Riemann-sum interval integral over `[0, N * h_s]` for any observable `g` composed with
a zero-order-hold piecewise-constant control `Dynamics.clampedPiecewiseConstFun 0 (N * h_s) N uSeq`.
-/
theorem integral_comp_clampedPiecewiseConstFun_sampling {U F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hs : ℝ) {N : ℕ} (hN : 0 < N) (uSeq : ℕ → U) (g : U → F) :
    (∫ t in (0 : ℝ)..(N : ℝ) * hs,
      g (Dynamics.clampedPiecewiseConstFun 0 ((N : ℝ) * hs) N uSeq t)) =
      hs • ∑ k ∈ Finset.range N, g (uSeq k) := by
  rw [Dynamics.integral_comp_clampedPiecewiseConstFun 0 ((N : ℝ) * hs) hN uSeq g,
    timeGridStep_samplingHorizon hs hN.ne']

/-- On any sampling step `[t_i, t_{i+1}]` (`i < N`, `0 < h_s`, `0 < N`), integrating any
time-dependent integrand against `Dynamics.clampedPiecewiseConstFun 0 (N * h_s) N uSeq` reduces to
integrating against the constant step input `uSeq i`. -/
theorem integral_samplingStep_clampedPiecewiseConstFun {U F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hs : ℝ} {N i : ℕ} (hhs : 0 < hs) (hN : 0 < N) (hi : i < N)
    (uSeq : ℕ → U) (f : ℝ → U → F) :
    (∫ t in samplingTime hs i..samplingTime hs (i + 1),
      f t (Dynamics.clampedPiecewiseConstFun 0 ((N : ℝ) * hs) N uSeq t)) =
      ∫ t in samplingTime hs i..samplingTime hs (i + 1), f t (uSeq i) := by
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [samplingTime_eq_timeGridNode hs hN.ne' i,
    samplingTime_eq_timeGridNode hs hN.ne' (i + 1)] at ht
  rw [Dynamics.clampedPiecewiseConstFun_apply_of_mem_uIoo
    (mul_pos (Nat.cast_pos.mpr hN) hhs).ne'.symm hN hi uSeq ht]

end SamplingGridBridge

/-! ### 2. Open-Loop Optimization vs Closed-Loop MPC and Bellman Tail Feasibility -/

section OpenLoopAndRecedingHorizonMPC

/-- At `k = 0` (`t_0 = 0`), `IsProkaryoticMPCFeasible` imposes no equality constraint relating
`(z0, e0)` to `(zk, ek)`, reducing to trajectory validity on `[0, th]` and path constraints. -/
theorem isProkaryoticMPCFeasible_zero_iff {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (zk z0 : Fin nz → ℝ) (ek e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ) :
    IsProkaryoticMPCFeasible dyn ctrl hs th 0 zk ek z0 e0 u z e ↔
      IsProkaryoticTrajectory dyn u 0 th z0 e0 z e ∧
      (∀ t ∈ Set.Icc 0 th, ∀ j, 0 ≤ ctrl.gp (packProkaryoticState (z t, e t)) (u t) j) := by
  rw [isProkaryoticMPCFeasible_iff, samplingTime_zero]
  exact ⟨fun ⟨htraj, _, hgp⟩ ↦ ⟨htraj, hgp⟩,
    fun ⟨htraj, hgp⟩ ↦ ⟨htraj, fun h ↦ False.elim (h rfl), hgp⟩⟩

/-- Any prokaryotic trajectory `(u, z, e)` feasible on `[0, th]` for a fixed initial state
`(z0, e0)` is feasible for the free-initial-state open-loop optimization at `k = 0`. -/
theorem prokaryotic_olo_fixedInit_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (zk z0 : Fin nz → ℝ) (ek e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u 0 th z0 e0 z e)
    (hgp : ∀ t ∈ Set.Icc 0 th, ∀ j, 0 ≤ ctrl.gp (packProkaryoticState (z t, e t)) (u t) j) :
    IsProkaryoticMPCFeasible dyn ctrl hs th 0 zk ek z0 e0 u z e :=
  (isProkaryoticMPCFeasible_zero_iff dyn ctrl hs th zk z0 ek e0 u z e).mpr ⟨htraj, hgp⟩

/-- At `k = 0` (`t_0 = 0`), the optimal objective of the free-initial-state open-loop optimization
problem is at least the objective achieved by any trajectory feasible for a fixed initial state
`(z0, e0)` (Section 3.1, Eqs. (20)–(25)). -/
theorem prokaryotic_olo_fixedInit_le {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (zk z0Opt : Fin nz → ℝ) (ek e0Opt : Fin ne → ℝ)
    (uOpt : ℝ → Fin ne → ℝ) (zOpt : ℝ → Fin nz → ℝ) (eOpt : ℝ → Fin ne → ℝ)
    (hOpt : IsProkaryoticMPCOptimal dyn ctrl hs th 0 zk ek z0Opt e0Opt uOpt zOpt eOpt)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (htraj : IsProkaryoticTrajectory dyn u 0 th z0 e0 z e)
    (hgp : ∀ t ∈ Set.Icc 0 th, ∀ j, 0 ≤ ctrl.gp (packProkaryoticState (z t, e t)) (u t) j) :
    ctrl.obj (fun t ↦ packProkaryoticState (z t, e t)) u ≤
      ctrl.obj (fun t ↦ packProkaryoticState (zOpt t, eOpt t)) uOpt := by
  have hFeas : IsProkaryoticMPCFeasible dyn ctrl hs th 0 zk ek z0 e0 u z e :=
    prokaryotic_olo_fixedInit_feasible dyn ctrl hs th zk z0 ek e0 u z e htraj hgp
  exact ((isProkaryoticMPCOptimal_iff dyn ctrl hs th 0 zk ek z0Opt e0Opt uOpt zOpt eOpt).mp hOpt).2
    z0 e0 u z e hFeas

/-- Variant of `prokaryotic_olo_fixedInit_le` when fixed-initial-state feasibility at `k = 0` is
given via `IsProkaryoticMPCFeasible dyn ctrl hs th 0 z0 e0 z0 e0 u z e`. -/
theorem prokaryotic_olo_mpcFeasible_le {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (zk z0Opt : Fin nz → ℝ) (ek e0Opt : Fin ne → ℝ)
    (uOpt : ℝ → Fin ne → ℝ) (zOpt : ℝ → Fin nz → ℝ) (eOpt : ℝ → Fin ne → ℝ)
    (hOpt : IsProkaryoticMPCOptimal dyn ctrl hs th 0 zk ek z0Opt e0Opt uOpt zOpt eOpt)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (hFeas : IsProkaryoticMPCFeasible dyn ctrl hs th 0 z0 e0 z0 e0 u z e) :
    ctrl.obj (fun t ↦ packProkaryoticState (z t, e t)) u ≤
      ctrl.obj (fun t ↦ packProkaryoticState (zOpt t, eOpt t)) uOpt := by
  obtain ⟨htraj, hgp⟩ :=
    (isProkaryoticMPCFeasible_zero_iff dyn ctrl hs th z0 z0 e0 e0 u z e).mp hFeas
  exact prokaryotic_olo_fixedInit_le dyn ctrl hs th zk z0Opt ek e0Opt uOpt zOpt eOpt hOpt
    z0 e0 u z e htraj hgp

private lemma continuousOn_and_hasDerivWithinAt_Icc_mono {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a a' b : ℝ} (haa' : a ≤ a')
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f (g t) (Set.Icc a b) t) :
    ContinuousOn f (Set.Icc a' b) ∧
      ∀ t ∈ Set.Icc a' b, HasDerivWithinAt f (g t) (Set.Icc a' b) t := by
  have hsub : Set.Icc a' b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left haa'
  exact ⟨hcont.mono hsub, fun t ht ↦ (hderiv t (hsub ht)).mono hsub⟩

/-- **Bellman receding-horizon tail-restriction feasibility (prokaryotic).** If `(z, e)` is
MPC-feasible on `[t_k, t_h]` (`0 ≤ h_s`), then for any later sampling index `m ≥ k`, `(z, e)`
restricted to `[t_m, t_h]` is MPC-feasible starting from its reached state `(z(t_m), e(t_m))`
(Section 3.1, Eqs. (20)–(25)). -/
theorem prokaryotic_mpc_tail_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k m : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (hhs : 0 ≤ hs) (hkm : k ≤ m)
    (hFeas : IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e) :
    IsProkaryoticMPCFeasible dyn ctrl hs th m
      (z (samplingTime hs m)) (e (samplingTime hs m))
      (z (samplingTime hs m)) (e (samplingTime hs m)) u z e := by
  obtain ⟨htraj, _, hgp⟩ :=
    (isProkaryoticMPCFeasible_iff dyn ctrl hs th k zk ek z0 e0 u z e).mp hFeas
  obtain ⟨hz_cont, he_cont, _, _, hz_deriv, he_deriv⟩ :=
    (isProkaryoticTrajectory_iff dyn u (samplingTime hs k) th z0 e0 z e).mp htraj
  have htm : samplingTime hs k ≤ samplingTime hs m := monotone_samplingTime hhs hkm
  obtain ⟨hz_cont', hz_deriv'⟩ :=
    continuousOn_and_hasDerivWithinAt_Icc_mono htm hz_cont hz_deriv
  obtain ⟨he_cont', he_deriv'⟩ :=
    continuousOn_and_hasDerivWithinAt_Icc_mono htm he_cont he_deriv
  refine (isProkaryoticMPCFeasible_iff dyn ctrl hs th m
    (z (samplingTime hs m)) (e (samplingTime hs m))
    (z (samplingTime hs m)) (e (samplingTime hs m)) u z e).mpr ⟨?_, fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  · exact (isProkaryoticTrajectory_iff dyn u (samplingTime hs m) th
      (z (samplingTime hs m)) (e (samplingTime hs m)) z e).mpr
      ⟨hz_cont', he_cont', rfl, rfl, hz_deriv', he_deriv'⟩
  · exact fun t ht j ↦ hgp t (Set.Icc_subset_Icc_left htm ht) j

/-- **Bellman receding-horizon tail-restriction feasibility (eukaryotic).** If `(z, e, p)` is
MPC-feasible on `[t_k, t_h]` (`0 ≤ h_s`), then for any later sampling index `m ≥ k`, `(z, e, p)`
restricted to `[t_m, t_h]` is MPC-feasible starting from its reached state
`(z(t_m), e(t_m), p(t_m))` (Section 3.1, Eqs. (20)–(25)). -/
theorem eukaryotic_mpc_tail_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne + ne) ne ngp)
    (hs th : ℝ) (k m : ℕ) (zk : Fin nz → ℝ) (ek pk : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (hhs : 0 ≤ hs) (hkm : k ≤ m)
    (hFeas : IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p) :
    IsEukaryoticMPCFeasible dyn ctrl hs th m
      (z (samplingTime hs m)) (e (samplingTime hs m)) (p (samplingTime hs m))
      (z (samplingTime hs m)) (e (samplingTime hs m)) (p (samplingTime hs m)) u z e p := by
  obtain ⟨htraj, _, hgp⟩ :=
    (isEukaryoticMPCFeasible_iff dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p).mp hFeas
  obtain ⟨hz_cont, he_cont, hp_cont, _, _, _, hz_deriv, he_deriv, hp_deriv⟩ :=
    (isEukaryoticTrajectory_iff dyn u (samplingTime hs k) th z0 e0 p0 z e p).mp htraj
  have htm : samplingTime hs k ≤ samplingTime hs m := monotone_samplingTime hhs hkm
  obtain ⟨hz_cont', hz_deriv'⟩ :=
    continuousOn_and_hasDerivWithinAt_Icc_mono htm hz_cont hz_deriv
  obtain ⟨he_cont', he_deriv'⟩ :=
    continuousOn_and_hasDerivWithinAt_Icc_mono htm he_cont he_deriv
  obtain ⟨hp_cont', hp_deriv'⟩ :=
    continuousOn_and_hasDerivWithinAt_Icc_mono htm hp_cont hp_deriv
  refine (isEukaryoticMPCFeasible_iff dyn ctrl hs th m
    (z (samplingTime hs m)) (e (samplingTime hs m)) (p (samplingTime hs m))
    (z (samplingTime hs m)) (e (samplingTime hs m)) (p (samplingTime hs m)) u z e p).mpr
    ⟨?_, fun _ ↦ ⟨rfl, rfl, rfl⟩, ?_⟩
  · exact (isEukaryoticTrajectory_iff dyn u (samplingTime hs m) th
      (z (samplingTime hs m)) (e (samplingTime hs m)) (p (samplingTime hs m)) z e p).mpr
      ⟨hz_cont', he_cont', hp_cont', rfl, rfl, rfl, hz_deriv', he_deriv', hp_deriv'⟩
  · exact fun t ht j ↦ hgp t (Set.Icc_subset_Icc_left htm ht) j

/-- If `(z, e)` is prokaryotic MPC-feasible at step `k` with `z0 = zk` and `e0 = ek`, it
satisfies `IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek zk ek u z e`. -/
theorem prokaryotic_mpc_same_trajectory_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (hz0 : z0 = zk) (he0 : e0 = ek)
    (hFeas : IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e) :
    IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek zk ek u z e := by
  subst hz0 he0
  exact hFeas

/-- For any closed-loop sampling index `k ≠ 0`, prokaryotic MPC feasibility at `(zk, ek)`
automatically enforces `(z0, e0) = (zk, ek)` (Eq. (25)). -/
theorem prokaryotic_mpc_pos_step_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : ProkaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne) ne ngp)
    (hs th : ℝ) {k : ℕ} (hk : k ≠ 0) (zk : Fin nz → ℝ) (ek : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e : ℝ → Fin ne → ℝ)
    (hFeas : IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek z0 e0 u z e) :
    IsProkaryoticMPCFeasible dyn ctrl hs th k zk ek zk ek u z e := by
  obtain ⟨_, hinit, _⟩ :=
    (isProkaryoticMPCFeasible_iff dyn ctrl hs th k zk ek z0 e0 u z e).mp hFeas
  obtain ⟨hz0, he0⟩ := hinit hk
  exact prokaryotic_mpc_same_trajectory_feasible dyn ctrl hs th k zk ek z0 e0 u z e hz0 he0 hFeas

/-- If `(z, e, p)` is eukaryotic MPC-feasible at step `k` with `z0 = zk`, `e0 = ek`, and
`p0 = pk`, it satisfies `IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk zk ek pk u z e p`. -/
theorem eukaryotic_mpc_same_trajectory_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne + ne) ne ngp)
    (hs th : ℝ) (k : ℕ) (zk : Fin nz → ℝ) (ek pk : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (hz0 : z0 = zk) (he0 : e0 = ek) (hp0 : p0 = pk)
    (hFeas : IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p) :
    IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk zk ek pk u z e p := by
  subst hz0 he0 hp0
  exact hFeas

/-- For any closed-loop sampling index `k ≠ 0`, eukaryotic MPC feasibility at `(zk, ek, pk)`
automatically enforces `(z0, e0, p0) = (zk, ek, pk)` (Eq. (25)). -/
theorem eukaryotic_mpc_pos_step_feasible {nz ne nθ nΘ ngp : ℕ}
    (dyn : EukaryoticDynamics nz ne nθ nΘ)
    (ctrl : HorizonControlSpec (nz + ne + ne) ne ngp)
    (hs th : ℝ) {k : ℕ} (hk : k ≠ 0) (zk : Fin nz → ℝ) (ek pk : Fin ne → ℝ)
    (z0 : Fin nz → ℝ) (e0 p0 : Fin ne → ℝ)
    (u : ℝ → Fin ne → ℝ) (z : ℝ → Fin nz → ℝ) (e p : ℝ → Fin ne → ℝ)
    (hFeas : IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p) :
    IsEukaryoticMPCFeasible dyn ctrl hs th k zk ek pk zk ek pk u z e p := by
  obtain ⟨_, hinit, _⟩ :=
    (isEukaryoticMPCFeasible_iff dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p).mp hFeas
  obtain ⟨hz0, he0, hp0⟩ := hinit hk
  exact eukaryotic_mpc_same_trajectory_feasible dyn ctrl hs th k zk ek pk z0 e0 p0 u z e p
    hz0 he0 hp0 hFeas

end OpenLoopAndRecedingHorizonMPC

/-! ### 3. Weighted Quadratic Forms, MHE Nonnegativity, and Exact Reconstruction -/

section MovingHorizonEstimation

/-- For any positive semidefinite matrix `A`, the weighted quadratic form `‖v‖_A^2 = v^T A v`
is nonnegative (Section 3.2). -/
theorem weightedNormSq_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (v : Fin n → ℝ) :
    0 ≤ weightedNormSq A v := by
  rw [weightedNormSq_apply]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v

/-- Evaluating `weightedNormSq A` at the zero vector yields `0`. -/
theorem weightedNormSq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    weightedNormSq A 0 = 0 := by
  rw [weightedNormSq_apply, Matrix.mulVec_zero, dotProduct_zero]

/-- For any positive definite matrix `A`, `‖v‖_A^2 = 0` if and only if `v = 0`. -/
theorem weightedNormSq_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {v : Fin n → ℝ} :
    weightedNormSq A v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ weightedNormSq_zero A⟩
  by_contra hne
  have hpos : 0 < weightedNormSq A v := by
    rw [weightedNormSq_apply]
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne
  linarith

/-- Under positive semidefinite weighting matrices `P`, `R`, and `Q`, the Moving Horizon
Estimation objective (Eq. (24)) is nonnegative. -/
theorem mheObjective_nonneg {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosSemidef) (hR : spec.R.PosSemidef) (hQ : spec.Q.PosSemidef)
    (N k : ℕ) (xBar : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    0 ≤ mheObjective spec N k xBar yHat xSeq wSeq ySeq := by
  rw [mheObjective_apply]
  refine add_nonneg (add_nonneg (weightedNormSq_nonneg hP _) ?_) ?_
  · exact Finset.sum_nonneg fun i _ ↦ weightedNormSq_nonneg hR _
  · exact Finset.sum_nonneg fun i _ ↦ weightedNormSq_nonneg hQ _

/-- **Noiseless planted-trajectory optimality for Moving Horizon Estimation.** If a noiseless
trajectory `(xCont, xSeq, ySeq)` satisfies the continuous-discrete MHE dynamics on
`{k - N, ..., k}` with `wSeq = 0`, exact arrival prior `xSeq (k - N) = xBar`, exact output
measurements `yHat i = ySeq i`, and path constraints `0 ≤ spec.gp (xSeq i) (uHat i) j`, then
`(xCont, xSeq, 0, ySeq)` is MHE-feasible with `mheObjective = 0`, and hence globally optimal
whenever `P`, `R`, and `Q` are positive semidefinite (Eqs. (24)–(27)). -/
theorem mheObjective_noiseless_planted_zero {nx nu ny ngp : ℕ}
    (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosSemidef) (hR : spec.R.PosSemidef) (hQ : spec.Q.PosSemidef)
    (hs : ℝ) (N k : ℕ) (xBar : Fin nx → ℝ)
    (uHat : ℕ → Fin nu → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xCont : ℕ → ℝ → Fin nx → ℝ) (xSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ)
    (hdyn : ∀ i ∈ Finset.Icc (k - N) k,
      ContinuousOn (xCont i) (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) ∧
      xCont i (samplingTime hs i) = xSeq i ∧
      (∀ t ∈ Set.Icc (samplingTime hs i) (samplingTime hs i + hs),
        HasDerivWithinAt (xCont i) (spec.rhs (xCont i t) (uHat i))
          (Set.Icc (samplingTime hs i) (samplingTime hs i + hs)) t) ∧
      (∀ coord : Fin nx,
        xSeq (i + 1) coord =
          xSeq i coord +
            ∫ t in samplingTime hs i..samplingTime hs i + hs,
              spec.rhs (xCont i t) (uHat i) coord) ∧
      ySeq i = spec.meas (xSeq i) (uHat i))
    (hprior : xSeq (k - N) = xBar)
    (hmeas : ∀ i ∈ Finset.Icc (k - N) k, yHat i = ySeq i)
    (hgp : ∀ i ∈ Finset.Icc (k - N) k, ∀ j, 0 ≤ spec.gp (xSeq i) (uHat i) j) :
    IsMHEFeasible spec hs N k uHat xCont xSeq (fun _ _ ↦ 0) ySeq ∧
    mheObjective spec N k xBar yHat xSeq (fun _ _ ↦ 0) ySeq = 0 ∧
    ∀ xSeq' wSeq' ySeq',
      mheObjective spec N k xBar yHat xSeq (fun _ _ ↦ 0) ySeq ≤
        mheObjective spec N k xBar yHat xSeq' wSeq' ySeq' := by
  have hFeas : IsMHEFeasible spec hs N k uHat xCont xSeq (fun _ _ ↦ 0) ySeq := by
    rw [isMHEFeasible_iff]
    intro i hi
    obtain ⟨hcont, hinit, hderiv, hshoot, hy⟩ := hdyn i hi
    refine ⟨hcont, hinit, hderiv, fun coord ↦ ?_, hy, hgp i hi⟩
    rw [add_zero]
    exact hshoot coord
  have hZero : mheObjective spec N k xBar yHat xSeq (fun _ _ ↦ 0) ySeq = 0 := by
    rw [mheObjective_apply, hprior, sub_self, weightedNormSq_zero, zero_add]
    have hRzero : (∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.R (yHat i - ySeq i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hmeas i hi, sub_self, weightedNormSq_zero]
    have hQzero : (∑ i ∈ Finset.Icc (k - N) k, weightedNormSq spec.Q fun _ ↦ 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ weightedNormSq_zero spec.Q
    rw [hRzero, hQzero, zero_add]
  refine ⟨hFeas, hZero, fun xSeq' wSeq' ySeq' ↦ ?_⟩
  rw [hZero]
  exact mheObjective_nonneg spec hP hR hQ N k xBar yHat xSeq' wSeq' ySeq'

private lemma sum_weightedNormSq_eq_zero_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (s : Finset ℕ) (f : ℕ → Fin m → ℝ) :
    (∑ i ∈ s, weightedNormSq A (f i)) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ weightedNormSq_nonneg hA.posSemidef (f i))]
  exact ⟨fun h i hi ↦ (weightedNormSq_eq_zero_iff hA).mp (h i hi),
    fun h i hi ↦ (weightedNormSq_eq_zero_iff hA).mpr (h i hi)⟩

private lemma add_add_eq_zero_iff_of_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a + b + c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨ha0, hb0, hc0⟩ ↦ by rw [ha0, hb0, hc0]; ring⟩ <;> linarith

/-- Characterization of zero MHE objective under positive definite weighting matrices `P`, `R`,
and `Q`: `mheObjective = 0` holds if and only if the arrival prior error, all measurement
residuals, and all process disturbances vanish identically on `{k - N, ..., k}`. -/
theorem mheObjective_eq_zero_iff {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosDef) (hR : spec.R.PosDef) (hQ : spec.Q.PosDef)
    (N k : ℕ) (xBar : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    mheObjective spec N k xBar yHat xSeq wSeq ySeq = 0 ↔
      xSeq (k - N) = xBar ∧
      (∀ i ∈ Finset.Icc (k - N) k, ySeq i = yHat i) ∧
      (∀ i ∈ Finset.Icc (k - N) k, wSeq i = 0) := by
  rw [mheObjective_apply, add_add_eq_zero_iff_of_nonneg
    (weightedNormSq_nonneg hP.posSemidef _)
    (Finset.sum_nonneg fun i _ ↦ weightedNormSq_nonneg hR.posSemidef _)
    (Finset.sum_nonneg fun i _ ↦ weightedNormSq_nonneg hQ.posSemidef _)]
  rw [weightedNormSq_eq_zero_iff hP, sub_eq_zero,
    sum_weightedNormSq_eq_zero_iff hR, sum_weightedNormSq_eq_zero_iff hQ]
  simp only [sub_eq_zero, eq_comm]

private lemma mhe_shooting_state_eq_of_zero_noise {nx nu ny ngp : ℕ}
    (spec : EstimatorSpec nx nu ny ngp) (hs : ℝ) (N k : ℕ)
    (uHat : ℕ → Fin nu → ℝ)
    (xCont₁ xCont₂ : ℕ → ℝ → Fin nx → ℝ)
    (xSeq₁ wSeq₁ xSeq₂ wSeq₂ : ℕ → Fin nx → ℝ)
    (ySeq₁ ySeq₂ : ℕ → Fin ny → ℝ)
    (hFeas₁ : IsMHEFeasible spec hs N k uHat xCont₁ xSeq₁ wSeq₁ ySeq₁)
    (hFeas₂ : IsMHEFeasible spec hs N k uHat xCont₂ xSeq₂ wSeq₂ ySeq₂)
    (hInit : xSeq₁ (k - N) = xSeq₂ (k - N))
    (hw₁ : ∀ i ∈ Finset.Icc (k - N) k, wSeq₁ i = 0)
    (hw₂ : ∀ i ∈ Finset.Icc (k - N) k, wSeq₂ i = 0)
    (hShoot : ∀ i ∈ Finset.Icc (k - N) k, xSeq₁ i = xSeq₂ i → ∀ coord,
      (∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₁ i t) (uHat i) coord) =
      ∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₂ i t) (uHat i) coord) :
    ∀ i ∈ Finset.Icc (k - N) (k + 1), xSeq₁ i = xSeq₂ i := by
  rw [isMHEFeasible_iff] at hFeas₁ hFeas₂
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨hikN, hik1⟩ := hi
  induction i, hikN using Nat.le_induction with
  | base => exact hInit
  | succ i hikN ih =>
      have hik : i ≤ k := Nat.le_of_succ_le_succ hik1
      have hi_mem : i ∈ Finset.Icc (k - N) k := Finset.mem_Icc.mpr ⟨hikN, hik⟩
      have hx_i : xSeq₁ i = xSeq₂ i := ih (hik.trans (Nat.le_succ k))
      obtain ⟨_, _, _, hstep₁, _, _⟩ := hFeas₁ i hi_mem
      obtain ⟨_, _, _, hstep₂, _, _⟩ := hFeas₂ i hi_mem
      ext coord
      rw [hstep₁ coord, hstep₂ coord, hx_i, hw₁ i hi_mem, hw₂ i hi_mem, Pi.zero_apply,
        hShoot i hi_mem hx_i coord]

/-- **Unique exact state reconstruction for noiseless Moving Horizon Estimation.** Under
positive definite weighting matrices `P`, `R`, and `Q`, if two MHE-feasible trajectories on
`{k - N, ..., k}` achieve zero MHE objective and share identical interval shooting integrals
whenever their discrete step states coincide, then they reconstruct the exact same state
sequence `xSeq₁ i = xSeq₂ i` across the entire window `i ∈ {k - N, ..., k + 1}`
(Section 3.2, Eqs. (24)–(27)). -/
theorem mhe_exact_reconstruction_of_posDef {nx nu ny ngp : ℕ}
    (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosDef) (hR : spec.R.PosDef) (hQ : spec.Q.PosDef)
    (hs : ℝ) (N k : ℕ) (xBar : Fin nx → ℝ)
    (uHat : ℕ → Fin nu → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xCont₁ xCont₂ : ℕ → ℝ → Fin nx → ℝ)
    (xSeq₁ wSeq₁ xSeq₂ wSeq₂ : ℕ → Fin nx → ℝ)
    (ySeq₁ ySeq₂ : ℕ → Fin ny → ℝ)
    (hFeas₁ : IsMHEFeasible spec hs N k uHat xCont₁ xSeq₁ wSeq₁ ySeq₁)
    (hFeas₂ : IsMHEFeasible spec hs N k uHat xCont₂ xSeq₂ wSeq₂ ySeq₂)
    (hObj₁ : mheObjective spec N k xBar yHat xSeq₁ wSeq₁ ySeq₁ = 0)
    (hObj₂ : mheObjective spec N k xBar yHat xSeq₂ wSeq₂ ySeq₂ = 0)
    (hShoot : ∀ i ∈ Finset.Icc (k - N) k, xSeq₁ i = xSeq₂ i → ∀ coord,
      (∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₁ i t) (uHat i) coord) =
      ∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₂ i t) (uHat i) coord) :
    ∀ i ∈ Finset.Icc (k - N) (k + 1), xSeq₁ i = xSeq₂ i := by
  obtain ⟨hx0₁, _, hw₁⟩ := (mheObjective_eq_zero_iff spec hP hR hQ N k xBar yHat
    xSeq₁ wSeq₁ ySeq₁).mp hObj₁
  obtain ⟨hx0₂, _, hw₂⟩ := (mheObjective_eq_zero_iff spec hP hR hQ N k xBar yHat
    xSeq₂ wSeq₂ ySeq₂).mp hObj₂
  exact mhe_shooting_state_eq_of_zero_noise spec hs N k uHat xCont₁ xCont₂
    xSeq₁ wSeq₁ xSeq₂ wSeq₂ ySeq₁ ySeq₂ hFeas₁ hFeas₂ (hx0₁.trans hx0₂.symm) hw₁ hw₂ hShoot

end MovingHorizonEstimation

/-! ### 4. Full Information Estimation (FIE) and Case Study Specialization -/

section FullInformationEstimation

/-- Under positive semidefinite weighting matrices `P`, `R`, and `Q`, the Full Information
Estimation objective on `{0, ..., k}` (`N = k`) is nonnegative (Section 3.2). -/
theorem fieObjective_nonneg {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosSemidef) (hR : spec.R.PosSemidef) (hQ : spec.Q.PosSemidef)
    (k : ℕ) (xBar0 : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    0 ≤ fieObjective spec k xBar0 yHat xSeq wSeq ySeq := by
  rw [fieObjective_apply]
  exact mheObjective_nonneg spec hP hR hQ k k xBar0 yHat xSeq wSeq ySeq

/-- **Growing estimation window monotonicity for Full Information Estimation.** Under positive
semidefinite measurement and disturbance weights `R` and `Q` (and in particular whenever `P`, `R`,
and `Q` are positive semidefinite), expanding the FIE horizon `k₁ ≤ k₂` monotonically increases
the FIE objective (Section 3.2). -/
theorem fieObjective_monotone_horizon {nx nu ny ngp : ℕ} (spec : EstimatorSpec nx nu ny ngp)
    (hR : spec.R.PosSemidef) (hQ : spec.Q.PosSemidef)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (xBar0 : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq wSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    fieObjective spec k₁ xBar0 yHat xSeq wSeq ySeq ≤
      fieObjective spec k₂ xBar0 yHat xSeq wSeq ySeq := by
  rw [fieObjective_apply, fieObjective_apply, mheObjective_apply, mheObjective_apply,
    Nat.sub_self, Nat.sub_self]
  have hsub : Finset.Icc 0 k₁ ⊆ Finset.Icc 0 k₂ := Finset.Icc_subset_Icc_right hk
  have hRle : (∑ i ∈ Finset.Icc 0 k₁, weightedNormSq spec.R (yHat i - ySeq i)) ≤
      ∑ i ∈ Finset.Icc 0 k₂, weightedNormSq spec.R (yHat i - ySeq i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ weightedNormSq_nonneg hR _
  have hQle : (∑ i ∈ Finset.Icc 0 k₁, weightedNormSq spec.Q (wSeq i)) ≤
      ∑ i ∈ Finset.Icc 0 k₂, weightedNormSq spec.Q (wSeq i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ weightedNormSq_nonneg hQ _
  exact add_le_add (add_le_add le_rfl hRle) hQle

/-- Characterization of zero disturbance-free FIE objective (`wSeq = 0`, matching the `Q = 0` FIE
formulation in Section 4.5) when `P` and `R` are positive definite: `fieObjective = 0` if and
only if `xSeq 0 = xBar0` and `ySeq i = yHat i` for all `i ≤ k`. -/
theorem fieObjective_disturbanceFree_eq_zero_iff {nx nu ny ngp : ℕ}
    (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosDef) (hR : spec.R.PosDef)
    (k : ℕ) (xBar0 : Fin nx → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xSeq : ℕ → Fin nx → ℝ) (ySeq : ℕ → Fin ny → ℝ) :
    fieObjective spec k xBar0 yHat xSeq (fun _ _ ↦ 0) ySeq = 0 ↔
      xSeq 0 = xBar0 ∧ ∀ i ≤ k, ySeq i = yHat i := by
  rw [fieObjective_apply, mheObjective_apply, Nat.sub_self]
  have hQzero : (∑ i ∈ Finset.Icc 0 k, weightedNormSq spec.Q fun _ ↦ 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ weightedNormSq_zero spec.Q
  rw [hQzero, add_zero]
  have hPnn : 0 ≤ weightedNormSq spec.P (xSeq 0 - xBar0) :=
    weightedNormSq_nonneg hP.posSemidef _
  have hRnn : 0 ≤ ∑ i ∈ Finset.Icc 0 k, weightedNormSq spec.R (yHat i - ySeq i) :=
    Finset.sum_nonneg fun i _ ↦ weightedNormSq_nonneg hR.posSemidef _
  have hsum : weightedNormSq spec.P (xSeq 0 - xBar0) +
      (∑ i ∈ Finset.Icc 0 k, weightedNormSq spec.R (yHat i - ySeq i)) = 0 ↔
      weightedNormSq spec.P (xSeq 0 - xBar0) = 0 ∧
      (∑ i ∈ Finset.Icc 0 k, weightedNormSq spec.R (yHat i - ySeq i)) = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [hsum, weightedNormSq_eq_zero_iff hP, sub_eq_zero, sum_weightedNormSq_eq_zero_iff hR]
  simp only [Finset.mem_Icc, zero_le, true_and, sub_eq_zero, eq_comm]

/-- **Unique exact state and output reconstruction for disturbance-free Full Information
Estimation (Section 4.5).** When process disturbances vanish (`wSeq = 0`, matching the `Q = 0`
FIE formulation in Section 4.5) and `P` and `R` are positive definite, zero FIE objective forces
exact initial state recovery `xSeq 0 = xBar0`, exact output matching `ySeq i = yHat i` for all
`i ≤ k`, and unique state reconstruction `xSeq₁ i = xSeq₂ i` for all `i ≤ k + 1`. -/
theorem fie_disturbanceFree_exact_reconstruction {nx nu ny ngp : ℕ}
    (spec : EstimatorSpec nx nu ny ngp)
    (hP : spec.P.PosDef) (hR : spec.R.PosDef)
    (hs : ℝ) (k : ℕ) (xBar0 : Fin nx → ℝ)
    (uHat : ℕ → Fin nu → ℝ) (yHat : ℕ → Fin ny → ℝ)
    (xCont₁ xCont₂ : ℕ → ℝ → Fin nx → ℝ)
    (xSeq₁ xSeq₂ : ℕ → Fin nx → ℝ)
    (ySeq₁ ySeq₂ : ℕ → Fin ny → ℝ)
    (hFeas₁ : IsFIEFeasible spec hs k uHat xCont₁ xSeq₁ (fun _ _ ↦ 0) ySeq₁)
    (hFeas₂ : IsFIEFeasible spec hs k uHat xCont₂ xSeq₂ (fun _ _ ↦ 0) ySeq₂)
    (hObj₁ : fieObjective spec k xBar0 yHat xSeq₁ (fun _ _ ↦ 0) ySeq₁ = 0)
    (hObj₂ : fieObjective spec k xBar0 yHat xSeq₂ (fun _ _ ↦ 0) ySeq₂ = 0)
    (hShoot : ∀ i ≤ k, xSeq₁ i = xSeq₂ i → ∀ coord,
      (∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₁ i t) (uHat i) coord) =
      ∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₂ i t) (uHat i) coord) :
    xSeq₁ 0 = xBar0 ∧
    xSeq₂ 0 = xBar0 ∧
    (∀ i ≤ k, ySeq₁ i = yHat i ∧ ySeq₂ i = yHat i) ∧
    ∀ i ≤ k + 1, xSeq₁ i = xSeq₂ i := by
  obtain ⟨hx0₁, hy₁⟩ :=
    (fieObjective_disturbanceFree_eq_zero_iff spec hP hR k xBar0 yHat xSeq₁ ySeq₁).mp hObj₁
  obtain ⟨hx0₂, hy₂⟩ :=
    (fieObjective_disturbanceFree_eq_zero_iff spec hP hR k xBar0 yHat xSeq₂ ySeq₂).mp hObj₂
  rw [isFIEFeasible_iff] at hFeas₁ hFeas₂
  have hinit : xSeq₁ (k - k) = xSeq₂ (k - k) := by
    rw [Nat.sub_self]
    exact hx0₁.trans hx0₂.symm
  have hShoot' : ∀ i ∈ Finset.Icc (k - k) k, xSeq₁ i = xSeq₂ i → ∀ coord,
      (∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₁ i t) (uHat i) coord) =
      ∫ t in samplingTime hs i..samplingTime hs i + hs,
        spec.rhs (xCont₂ i t) (uHat i) coord := by
    intro i hi
    rw [Nat.sub_self, Finset.mem_Icc] at hi
    exact hShoot i hi.2
  have hRec := mhe_shooting_state_eq_of_zero_noise spec hs k k uHat xCont₁ xCont₂
    xSeq₁ (fun _ _ ↦ 0) xSeq₂ (fun _ _ ↦ 0) ySeq₁ ySeq₂
    hFeas₁ hFeas₂ hinit (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hShoot'
  refine ⟨hx0₁, hx0₂, fun i hi ↦ ⟨hy₁ i hi, hy₂ i hi⟩, fun i hi ↦ ?_⟩
  apply hRec i
  rw [Nat.sub_self, Finset.mem_Icc]
  exact ⟨Nat.zero_le i, hi⟩

/-- The *E. coli* vOpt FIE arrival-cost matrix `P = 10 I_5` (Section 4.5) is positive definite.
-/
theorem ecoliVOptFIE_P_posDef : ecoliVOptFIE_P.PosDef := by
  rw [ecoliVOptFIE_P_eq]
  exact Matrix.PosDef.diagonal fun _ ↦ by norm_num

/-- The *E. coli* vOpt FIE measurement-weight matrix `R = 1000 I_4` (Section 4.5) is positive
definite. -/
theorem ecoliVOptFIE_R_posDef : ecoliVOptFIE_R.PosDef := by
  rw [ecoliVOptFIE_R_eq]
  exact Matrix.PosDef.diagonal fun _ ↦ by norm_num

end FullInformationEstimation

end Papers.arxiv_2401_00670
