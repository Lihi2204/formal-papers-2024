module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00447.ConstraintQualification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Active Box-Bound LICQ Counterexample (`licqCounterexampleOCP`)

This module constructs an explicit single-stage, single-subsystem, conservative-node
`PowerNetworkOCP` (`licqCounterexampleOCP`) satisfying all structural requirements (`ReqConvex`,
`ReqStrictDecOutput`, `ReqStrictPosCostAndGain`, `ReqNoSelfLoop`, `ReqFullRowRank`) and
nondegenerate input bounds `1 < 2`, while failing `Optimization.NonlinearProgram.HasLICQ` at its
unique relaxed and nonconvex global minimizer `licqCounterexampleTraj` because the input lower
bound `u = 1` is simultaneously active with the converter and network constraints.

## Main declarations

- `Papers.arxiv_2405_00447.licqCounterexampleOCP`,
  `Papers.arxiv_2405_00447.licqCounterexampleTraj`,
  `Papers.arxiv_2405_00447.licqCounterexampleOCP_reqConvex`,
  `Papers.arxiv_2405_00447.licqCounterexampleOCP_reqStrictDecOutput`,
  `Papers.arxiv_2405_00447.licqCounterexampleOCP_reqStrictPosCostAndGain`,
  `Papers.arxiv_2405_00447.licqCounterexampleOCP_reqNoSelfLoop`,
  `Papers.arxiv_2405_00447.licqCounterexampleOCP_reqFullRowRank`,
  `Papers.arxiv_2405_00447.isMinOn_licqCounterexampleTraj`,
  `Papers.arxiv_2405_00447.not_hasLICQ_licqCounterexampleOCP`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`), Section III-A
(LICQ Lemma, lines 287–289 and 308).

## Formalization Notes

- In `arXiv:2405.00447v1`, Section III-A (lines 287–289 and 308), the LICQ Lemma states that
  Requirements ii, iv, and v imply LICQ while omitting the state and input box bounds
  `\label{eq:NLLP_rel_e}`. `not_hasLICQ_licqCounterexampleOCP` demonstrates that an active box
  bound can break LICQ even at the unique global minimum under Requirements i–v.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2405_00447

section Counterexample

/-- Explicit single-stage, single-subsystem, conservative-node `PowerNetworkOCP` satisfying all
structural requirements (`ReqConvex`, `ReqStrictDecOutput`, `ReqStrictPosCostAndGain`,
`ReqNoSelfLoop`, `ReqFullRowRank`) and nondegenerate input bounds `1 < 2`, whose unique optimal
relaxed trajectory activates the lower input bound `u = 1` and violates `HasLICQ`. -/
noncomputable def licqCounterexampleOCP : PowerNetworkOCP 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) where
  a := fun _ ↦ 0
  b := fun _ ↦ 1
  h := fun _ _ u y ↦ (1 / 2 : ℝ) * (u 0) ^ 2 + u 0 - y
  A := 0
  B := 0
  xInit := 0
  f := 0
  E := 0
  F := 0
  G := Matrix.of fun _ _ ↦ 1
  v := fun _ _ ↦ 3 / 2
  isDissipative := fun _ ↦ false
  xLower := 0
  xUpper := 0
  uLower := fun _ _ ↦ 1
  uUpper := fun _ _ ↦ 2

theorem licqCounterexampleOCP_def :
    licqCounterexampleOCP =
      ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ _ u y ↦ (1 / 2 : ℝ) * (u 0) ^ 2 + u 0 - y,
        0, 0, 0, 0, 0, 0, Matrix.of fun _ _ ↦ 1, fun _ _ ↦ 3 / 2, fun _ ↦ false,
        0, 0, fun _ _ ↦ 1, fun _ _ ↦ 2⟩ := rfl

/-- Unique relaxed-feasible (and nonconvex-feasible) trajectory `(x = 0, u = 1, y = 3/2, s = 0)`
for `licqCounterexampleOCP`. -/
noncomputable def licqCounterexampleTraj : Trajectory 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1) :=
  ⟨0, fun _ _ ↦ 1, fun _ _ ↦ 3 / 2, 0⟩

theorem licqCounterexampleTraj_def :
    licqCounterexampleTraj = ⟨0, fun _ _ ↦ 1, fun _ _ ↦ 3 / 2, 0⟩ := rfl

@[simp, grind =] theorem licqCounterexampleTraj_x : licqCounterexampleTraj.x = 0 := rfl
@[simp, grind =] theorem licqCounterexampleTraj_u (k : Fin 1) (idx : InputIdx (fun _ : Fin 1 ↦ 1)) :
    licqCounterexampleTraj.u k idx = 1 := rfl
@[simp, grind =] theorem licqCounterexampleTraj_y (k : Fin 1) (m : Fin 1) :
    licqCounterexampleTraj.y k m = 3 / 2 := rfl
@[simp, grind =] theorem licqCounterexampleTraj_s : licqCounterexampleTraj.s = 0 := rfl

/-- Nondegeneracy `1 < 2` of the input box bounds of `licqCounterexampleOCP`. -/
theorem licqCounterexampleOCP_uLower_lt_uUpper (k : Fin 1)
    (idx : InputIdx (fun _ : Fin 1 ↦ 1)) :
    licqCounterexampleOCP.uLower k idx < licqCounterexampleOCP.uUpper k idx := by
  change (1 : ℝ) < 2; norm_num

/-- `licqCounterexampleOCP` satisfies `ReqConvex`. -/
theorem licqCounterexampleOCP_reqConvex : licqCounterexampleOCP.ReqConvex := by
  rw [PowerNetworkOCP.reqConvex_iff]; intro k m
  refine ⟨licqCounterexampleOCP.convex_subsysCyl k m, ?_⟩
  rintro ⟨_, u₁, y₁⟩ _ ⟨_, u₂, y₂⟩ _ a b ha hb hab
  simp only [PowerNetworkOCP.hTuple_apply, licqCounterexampleOCP_def, Prod.smul_mk, Prod.mk_add_mk,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; nlinarith [sq_nonneg (u₁ 0 - u₂ 0), mul_nonneg ha hb]

private theorem differentiableAt_licqCounterexample_hTuple
    (z : (Fin 0 → ℝ) × (Fin 1 → ℝ) × ℝ) :
    DifferentiableAt ℝ (licqCounterexampleOCP.hTuple 0) z := by
  let lu : ((Fin 0 → ℝ) × (Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ((Fin 1 → ℝ) × ℝ)))
  let ly : ((Fin 0 → ℝ) × (Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ((Fin 1 → ℝ) × ℝ))
  have heq : licqCounterexampleOCP.hTuple 0 =
      fun p ↦ (1 / 2 : ℝ) * (lu p) ^ 2 + lu p - ly p := by ext ⟨_, _, _⟩; rfl
  rw [heq]
  exact (((differentiableAt_const (1 / 2 : ℝ)).mul (lu.differentiableAt.pow 2)).add
    lu.differentiableAt).sub ly.differentiableAt

/-- `licqCounterexampleOCP` satisfies `ReqStrictDecOutput`. -/
theorem licqCounterexampleOCP_reqStrictDecOutput : licqCounterexampleOCP.ReqStrictDecOutput := by
  rw [PowerNetworkOCP.reqStrictDecOutput_iff]; intro _ m xm um ym _; fin_cases m
  refine ⟨differentiableAt_licqCounterexample_hTuple (xm, um, ym), ?_⟩
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (um 0) ^ 2 + um 0 - y) (-1) ym := by
    simpa using (hasDerivAt_id ym).const_sub ((1 / 2 : ℝ) * (um 0) ^ 2 + um 0)
  change deriv (fun y : ℝ ↦ (1 / 2 : ℝ) * (um 0) ^ 2 + um 0 - y) ym < 0
  rw [hd.deriv]; norm_num

/-- `licqCounterexampleOCP` satisfies `ReqStrictPosCostAndGain` (and hence
`ReqNonnegCostAndGain`). -/
theorem licqCounterexampleOCP_reqStrictPosCostAndGain :
    licqCounterexampleOCP.ReqStrictPosCostAndGain := by
  rw [PowerNetworkOCP.reqStrictPosCostAndGain_iff]
  exact ⟨fun _ ↦ by change (0 : ℝ) < 1; norm_num, fun _ _ ↦ by change (0 : ℝ) < 1; norm_num⟩

/-- `licqCounterexampleOCP` satisfies `ReqNonnegCostAndGain`. -/
theorem licqCounterexampleOCP_reqNonnegCostAndGain :
    licqCounterexampleOCP.ReqNonnegCostAndGain :=
  licqCounterexampleOCP_reqStrictPosCostAndGain.reqNonnegCostAndGain

/-- `licqCounterexampleOCP` satisfies `ReqNoSelfLoop`. -/
theorem licqCounterexampleOCP_reqNoSelfLoop : licqCounterexampleOCP.ReqNoSelfLoop := by
  rw [PowerNetworkOCP.reqNoSelfLoop_iff]; intro _ m _; fin_cases m
  exact ⟨fun i ↦ i.elim0, fun _ ↦ rfl⟩

/-- Exact characterization of the relaxed feasible set of `licqCounterexampleOCP` as the singleton
`{licqCounterexampleTraj}`. -/
theorem mem_relaxedFeasibleSet_licqCounterexampleOCP_iff
    {w : Trajectory 1 1 1 (fun _ ↦ 0) (fun _ ↦ 1)} :
    w ∈ licqCounterexampleOCP.relaxedFeasibleSet ↔ w = licqCounterexampleTraj := by
  rw [PowerNetworkOCP.mem_relaxedFeasibleSet_iff, PowerNetworkOCP.isRelaxedFeasible_iff,
    PowerNetworkOCP.isOmegaFeasible_iff, PowerNetworkOCP.isDynamicsFeasible_iff,
    PowerNetworkOCP.isBoxFeasible_iff, PowerNetworkOCP.isSlackFeasible_iff,
    PowerNetworkOCP.isNetworkFeasible_iff]
  refine ⟨fun ⟨⟨_, ⟨_, huB⟩, ⟨_, hs0⟩⟩, hnet, hconv⟩ ↦ ?_, ?_⟩
  · have hs : w.s 0 0 = 0 := hs0 0 0 rfl
    have hy : w.y 0 0 = 3 / 2 := by
      have hn := congr_fun (hnet 0) 0
      have hex : (licqCounterexampleOCP.E *ᵥ w.x (0 : Fin 1).castSucc) 0 = 0 := by
        simp [Matrix.mulVec, dotProduct]
      have hfu : (licqCounterexampleOCP.F *ᵥ w.u 0) 0 = 0 := by simp [licqCounterexampleOCP_def]
      have hgy : (licqCounterexampleOCP.G *ᵥ w.y 0) 0 = w.y 0 0 := by
        simp [licqCounterexampleOCP_def, Matrix.mulVec, dotProduct]
      have hv : licqCounterexampleOCP.v 0 0 = 3 / 2 := rfl
      simp only [Pi.add_apply] at hn; linarith
    have hu_low : 1 ≤ w.u 0 ⟨0, 0⟩ := (huB 0 ⟨0, 0⟩).1
    have hcv : (1 / 2 : ℝ) * (w.u 0 ⟨0, 0⟩) ^ 2 + w.u 0 ⟨0, 0⟩ - w.y 0 0 ≤ 0 := by
      simpa [PowerNetworkOCP.evalConverter_apply, licqCounterexampleOCP_def] using hconv 0 0
    have hu : w.u 0 ⟨0, 0⟩ = 1 := by rw [hy] at hcv; nlinarith [sq_nonneg (w.u 0 ⟨0, 0⟩ - 1)]
    ext k idx
    · exact idx.2.elim0
    · fin_cases k; rcases idx with ⟨m, i⟩; fin_cases m; fin_cases i; simpa using hu
    · fin_cases k; fin_cases idx; simpa using hy
    · fin_cases k; fin_cases idx; simpa using hs
  · rintro rfl
    refine ⟨⟨⟨by ext ⟨_, i⟩; exact i.elim0, fun _ ↦ by ext ⟨_, i⟩; exact i.elim0⟩,
      ⟨fun _ ⟨_, i⟩ ↦ i.elim0, fun _ _ ↦ ⟨le_rfl, by norm_num [licqCounterexampleOCP_def]⟩⟩,
      ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩⟩, fun k ↦ ?_, fun k m ↦ ?_⟩
    · fin_cases k; ext j; fin_cases j
      simp [licqCounterexampleOCP_def, Matrix.mulVec, dotProduct]
    · fin_cases k; fin_cases m
      simp [PowerNetworkOCP.evalConverter_apply, licqCounterexampleOCP_def]; norm_num

/-- `licqCounterexampleTraj` is feasible for the original nonconvex problem and globally minimizes
`licqCounterexampleOCP.objective` on `licqCounterexampleOCP.relaxedFeasibleSet`. -/
theorem isMinOn_licqCounterexampleTraj :
    licqCounterexampleTraj ∈ licqCounterexampleOCP.nonconvexFeasibleSet ∧
      IsMinOn licqCounterexampleOCP.objective licqCounterexampleOCP.relaxedFeasibleSet
        licqCounterexampleTraj := by
  have hrel : licqCounterexampleTraj ∈ licqCounterexampleOCP.relaxedFeasibleSet :=
    mem_relaxedFeasibleSet_licqCounterexampleOCP_iff.2 rfl
  refine ⟨⟨hrel.1, hrel.2.1, fun k m ↦ ?_⟩, fun w hw ↦ ?_⟩
  · fin_cases k; fin_cases m
    simp [PowerNetworkOCP.evalConverter_apply, licqCounterexampleOCP_def]; norm_num
  · exact le_of_eq (by rw [mem_relaxedFeasibleSet_licqCounterexampleOCP_iff.1 hw])

private theorem licqCounterexample_outputPartial (xm : Fin 0 → ℝ) (um : Fin 1 → ℝ) (ym : ℝ) :
    licqCounterexampleOCP.outputPartial 0 xm um ym = -1 := by
  rw [PowerNetworkOCP.outputPartial_apply]
  have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (um 0) ^ 2 + um 0 - y) (-1) ym := by
    simpa using (hasDerivAt_id ym).const_sub ((1 / 2 : ℝ) * (um 0) ^ 2 + um 0)
  exact hd.deriv

private theorem licqCounterexample_inputPartial (xm : Fin 0 → ℝ) (um : Fin 1 → ℝ) (ym : ℝ) :
    licqCounterexampleOCP.inputPartial 0 xm um ym 0 = um 0 + 1 := by
  rw [PowerNetworkOCP.inputPartial_apply]
  have hfn : (fun t : ℝ ↦ licqCounterexampleOCP.h 0 xm (Function.update um 0 t) ym) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + t - ym := by ext t; simp [licqCounterexampleOCP_def]
  rw [hfn]
  have hsq : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (um 0) (um 0) :=
    ((hasDerivAt_pow 2 (um 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  exact ((hsq.add (hasDerivAt_id (um 0))).sub_const ym).deriv

/-- `licqCounterexampleOCP` satisfies `ReqFullRowRank`. -/
theorem licqCounterexampleOCP_reqFullRowRank : licqCounterexampleOCP.ReqFullRowRank := by
  rw [PowerNetworkOCP.reqFullRowRank_iff]
  intro w hw k; rw [mem_relaxedFeasibleSet_licqCounterexampleOCP_iff.1 hw]; fin_cases k
  let M := licqCounterexampleOCP.F + licqCounterexampleOCP.G *
    licqCounterexampleOCP.implicitInputJac
      (licqCounterexampleTraj.x (0 : Fin 1).castSucc)
      (licqCounterexampleTraj.u 0) (licqCounterexampleTraj.y 0)
  have hM : M 0 ⟨0, 0⟩ = 2 := by
    change licqCounterexampleOCP.F 0 ⟨0, 0⟩ + (licqCounterexampleOCP.G *
      licqCounterexampleOCP.implicitInputJac
        (licqCounterexampleTraj.x (0 : Fin 1).castSucc)
        (licqCounterexampleTraj.u 0) (licqCounterexampleTraj.y 0)) 0 ⟨0, 0⟩ = 2
    rw [licqCounterexampleOCP.mul_implicitInputJac_apply _ _ _ 0 0 0,
      licqCounterexample_outputPartial, licqCounterexample_inputPartial]
    simp [licqCounterexampleOCP_def]; norm_num
  have hli : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 * M 0 ⟨0, 0⟩ = 0 := by
      simpa [Finset.sum_apply, Matrix.row_apply] using congr_fun hc ⟨0, 0⟩
    rw [hM] at h0; intro j; fin_cases j; change c 0 = 0; linarith
  simpa [M] using hli.rank_matrix

/-- **Active box-bound LICQ failure (`not_hasLICQ_licqCounterexampleOCP`)**: despite satisfying all
structural requirements (`ReqConvex`, `ReqStrictDecOutput`, `ReqStrictPosCostAndGain`,
`ReqNoSelfLoop`, `ReqFullRowRank`) and having nondegenerate input bounds `1 < 2`,
`licqCounterexampleOCP.toRelaxedNLP` fails to satisfy `HasLICQ` at its unique global minimizer
`licqCounterexampleTraj`. -/
theorem not_hasLICQ_licqCounterexampleOCP :
    ¬ licqCounterexampleOCP.toRelaxedNLP.HasLICQ
      (Trajectory.equivEuclidean licqCounterexampleTraj) := by
  classical
  let P := licqCounterexampleOCP
  let w := licqCounterexampleTraj
  let z := Trajectory.equivEuclidean w
  rw [P.toRelaxedNLP.hasLICQ_iff_forall_sum_eq_zero z]
  intro hall
  let eqNet : P.RelaxedEqIdx := Sum.inr (Sum.inr (Sum.inl (0, 0)))
  let eqSlack : P.RelaxedEqIdx := Sum.inr (Sum.inr (Sum.inr (0, ⟨0, rfl⟩)))
  let ineqConv : P.RelaxedIneqIdx := Sum.inl (0, 0)
  let ineqULow : P.RelaxedIneqIdx := Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, ⟨0, 0⟩))))
  let μEq : P.RelaxedEqIdx → ℝ := Pi.single eqNet (-1) + Pi.single eqSlack 1
  let lamIneq : P.RelaxedIneqIdx → ℝ := Pi.single ineqConv 1 + Pi.single ineqULow 2
  have hconv_act : ineqConv ∈ P.toRelaxedNLP.activeSet z := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff]
    dsimp [z, w, P, ineqConv]; simp [licqCounterexampleOCP_def]; norm_num
  have hulow_act : ineqULow ∈ P.toRelaxedNLP.activeSet z := by
    rw [Optimization.NonlinearProgram.mem_activeSet_iff]
    dsimp [z, w, P, ineqULow]; simp [licqCounterexampleOCP_def]
  have hact : ∀ j, j ∉ P.toRelaxedNLP.activeSet z → lamIneq j = 0 := fun j hj ↦ by
    simp only [lamIneq, Pi.add_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1 ▸ hconv_act) hj
    · exact absurd (h1 ▸ hconv_act) hj
    · exact absurd (h2 ▸ hulow_act) hj
    · ring
  have hsum : (∑ i, μEq i • fderiv ℝ (P.toRelaxedNLP.eqCon i) z) +
      (∑ j, lamIneq j • fderiv ℝ (P.toRelaxedNLP.ineqCon j) z) = 0 := by
    have hμ_sum : (∑ i, μEq i • fderiv ℝ (P.toRelaxedNLP.eqCon i) z) =
        (-1 : ℝ) • fderiv ℝ (P.toRelaxedNLP.eqCon eqNet) z +
          fderiv ℝ (P.toRelaxedNLP.eqCon eqSlack) z := by
      simp only [μEq, Pi.add_apply, add_smul, Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_eq_single eqNet (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · rw [Finset.sum_eq_single eqSlack (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hlam_sum : (∑ j, lamIneq j • fderiv ℝ (P.toRelaxedNLP.ineqCon j) z) =
        fderiv ℝ (P.toRelaxedNLP.ineqCon ineqConv) z +
          (2 : ℝ) • fderiv ℝ (P.toRelaxedNLP.ineqCon ineqULow) z := by
      simp only [lamIneq, Pi.add_apply, add_smul, Finset.sum_add_distrib]; congr 1
      · rw [Finset.sum_eq_single ineqConv (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · rw [Finset.sum_eq_single ineqULow (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [hμ_sum, hlam_sum]; ext v
    let dw := Trajectory.equivEuclidean.symm v
    rw [(Trajectory.equivEuclidean.apply_symm_apply v).symm]
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply]
    have heq_val : fderiv ℝ (P.toRelaxedNLP.eqCon eqNet) z (Trajectory.equivEuclidean dw) =
        dw.y 0 0 + dw.s 0 0 := by
      dsimp [eqNet]; rw [P.fderiv_toRelaxedNLP_eqCon_net_apply]
      simp [P, licqCounterexampleOCP_def, Matrix.mulVec, dotProduct]
    have hslack_val : fderiv ℝ (P.toRelaxedNLP.eqCon eqSlack) z (Trajectory.equivEuclidean dw) =
        dw.s 0 0 := P.fderiv_toRelaxedNLP_eqCon_slack_apply z dw 0 ⟨0, rfl⟩
    have hd_conv : DifferentiableAt ℝ (P.hTuple 0)
        (subsysState (w.x (0 : Fin 1).castSucc) 0, subsysInput (w.u 0) 0, w.y 0 0) :=
      differentiableAt_licqCounterexample_hTuple _
    have hconv_val : fderiv ℝ (P.toRelaxedNLP.ineqCon ineqConv) z (Trajectory.equivEuclidean dw) =
        -(2 * dw.u 0 ⟨0, 0⟩ - dw.y 0 0) := by
      dsimp [ineqConv, z]; rw [P.fderiv_toRelaxedNLP_ineqCon_conv_apply 0 0 w dw hd_conv]
      have hst0 : dotProduct (P.statePartial 0 (subsysState (w.x (0 : Fin 1).castSucc) 0)
          (subsysInput (w.u 0) 0) (w.y 0 0)) (subsysState (dw.x (0 : Fin 1).castSucc) 0) = 0 := by
        simp [dotProduct]
      have hinp : dotProduct (P.inputPartial 0 (subsysState (w.x (0 : Fin 1).castSucc) 0)
          (subsysInput (w.u 0) 0) (w.y 0 0)) (subsysInput (dw.u 0) 0) = 2 * dw.u 0 ⟨0, 0⟩ := by
        simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          subsysInput_apply]
        rw [show P.inputPartial 0 (subsysState (w.x (0 : Fin 1).castSucc) 0)
            (subsysInput (w.u 0) 0) (w.y 0 0) 0 =
            subsysInput (w.u 0) 0 0 + 1 from licqCounterexample_inputPartial _ _ _]
        have hu0 : subsysInput (w.u 0) 0 0 = 1 := rfl
        rw [hu0]; ring
      have hout : P.outputPartial 0 (subsysState (w.x (0 : Fin 1).castSucc) 0)
          (subsysInput (w.u 0) 0) (w.y 0 0) * dw.y 0 0 = -dw.y 0 0 := by
        rw [licqCounterexample_outputPartial]; ring
      rw [hst0, hinp, hout]; ring
    have hulow_val : fderiv ℝ (P.toRelaxedNLP.ineqCon ineqULow) z (Trajectory.equivEuclidean dw) =
        dw.u 0 ⟨0, 0⟩ := P.fderiv_toRelaxedNLP_ineqCon_uLower_apply z dw 0 ⟨0, 0⟩
    rw [heq_val, hslack_val, hconv_val, hulow_val]; ring
  have hμ0 : μEq eqNet = 0 := by simpa using congr_fun (hall μEq lamIneq hact hsum).1 eqNet
  have hne_eq : eqNet ≠ eqSlack := by decide
  have hμ_val : μEq eqNet = -1 := by simp [μEq, Pi.single_eq_of_ne hne_eq]
  linarith

end Counterexample

end Papers.arxiv_2405_00447
