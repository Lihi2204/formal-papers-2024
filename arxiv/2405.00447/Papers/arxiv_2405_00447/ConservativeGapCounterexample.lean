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

public import Papers.arxiv_2405_00447.ExactRelaxation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Conservative-Node Relaxation Gap Witness (`conservativeGapOCP`)

This module constructs an explicit two-stage (`K = 2`), single-subsystem (`M = 1`),
single-conservative-node (`J = 1`) power-network optimal control problem (`conservativeGapOCP`)
satisfying all structural requirements (`ReqConvex`, `ReqStrictDecOutput`,
`ReqStrictPosCostAndGain`, `ReqNoSelfLoop`, `ReqFullRowRank`) and strict Slater feasibility
(`conservativeSlaterTraj`), while exhibiting a strict convex-relaxation gap
`pCR = 1 / 2 < 1 = pNC`.

## Main declarations

- `Papers.arxiv_2405_00447.conservativeGapOCP`,
  `Papers.arxiv_2405_00447.conservativeSlaterTraj`,
  `Papers.arxiv_2405_00447.conservativeNonconvexTraj`,
  `Papers.arxiv_2405_00447.conservativeRelaxedOptTraj`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_reqConvex`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_reqStrictDecOutput`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_reqStrictPosCostAndGain`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_reqNoSelfLoop`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_reqFullRowRank`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_exists_strictSlater`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_pNC`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_pCR`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_pCR_lt_pNC`,
  `Papers.arxiv_2405_00447.conservativeGapOCP_no_relaxed_minimizer_mem_nonconvexFeasibleSet`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`), Section III-A
(`\label{th}`, lines 339–357).

## Formalization Notes

- In `arXiv:2405.00447v1`, Section III-A (`\label{th}`, lines 339–357), the proof infers from
  `b > 0`, `G > 0`, and `∂h/∂y < 0` that dual node multipliers `λ_k` cannot be negative without
  violating `μ_k ≥ 0`. At a conservative node (`s_{k,j} = 0`), the equality multiplier `λ_{k,j}`
  is unrestricted in sign and can take negative values `-b_m / G_{j,m} ≤ λ_{k,j} < 0` with
  `μ_{k,m} ≥ 0`. `conservativeGapOCP` gives a compiling instance satisfying Requirements i–v and
  strict Slater feasibility where `pCR = 1 / 2 < 1 = pNC`.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2405_00447

section ConservativeGapCounterexample

/-- Explicit two-stage (`K = 2`), single-subsystem (`M = 1`), single-conservative-node (`J = 1`)
power-network optimal control problem satisfying all structural requirements and strict Slater
feasibility while exhibiting a strict relaxation gap `pCR = 1 / 2 < 1 = pNC`. -/
noncomputable def conservativeGapOCP : PowerNetworkOCP 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun _ ↦ -1, ![1], fun _ xm um ym ↦ 2 * (xm 0) ^ 2 + (1 / 2) * (um 0) ^ 2 - ym,
    Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0, 0, 0,
    Matrix.of fun _ _ ↦ 1, fun k _ ↦ if k.val = 0 then 1 / 2 else 5 / 2, fun _ ↦ false,
    fun _ _ ↦ -10, fun _ _ ↦ 10, fun _ _ ↦ 1 / 10, fun _ _ ↦ 10⟩

theorem conservativeGapOCP_def : conservativeGapOCP =
    ⟨fun _ ↦ -1, ![1], fun _ xm um ym ↦ 2 * (xm 0) ^ 2 + (1 / 2) * (um 0) ^ 2 - ym,
      Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0, 0, 0,
      Matrix.of fun _ _ ↦ 1, fun k _ ↦ if k.val = 0 then 1 / 2 else 5 / 2, fun _ ↦ false,
      fun _ _ ↦ -10, fun _ _ ↦ 10, fun _ _ ↦ 1 / 10, fun _ _ ↦ 10⟩ := rfl

@[simp, grind =] theorem conservativeGapOCP_a (i : InputIdx (fun _ : Fin 1 ↦ 1)) :
    conservativeGapOCP.a i = -1 := rfl
@[simp, grind =] theorem conservativeGapOCP_b : conservativeGapOCP.b = ![1] := rfl
@[simp, grind =] theorem conservativeGapOCP_h (m : Fin 1) (xm um : Fin 1 → ℝ) (ym : ℝ) :
    conservativeGapOCP.h m xm um ym = 2 * (xm 0) ^ 2 + (1 / 2) * (um 0) ^ 2 - ym := rfl
@[simp, grind =] theorem conservativeGapOCP_A (i j : StateIdx (fun _ : Fin 1 ↦ 1)) :
    conservativeGapOCP.A i j = 1 := rfl
@[simp, grind =] theorem conservativeGapOCP_B (i : StateIdx (fun _ : Fin 1 ↦ 1))
    (j : InputIdx (fun _ : Fin 1 ↦ 1)) : conservativeGapOCP.B i j = 1 := rfl
@[simp, grind =] theorem conservativeGapOCP_xInit (i : StateIdx (fun _ : Fin 1 ↦ 1)) :
    conservativeGapOCP.xInit i = 0 := rfl
@[simp, grind =] theorem conservativeGapOCP_f (k : Fin 2) (i : StateIdx (fun _ : Fin 1 ↦ 1)) :
    conservativeGapOCP.f k i = 0 := rfl
@[simp, grind =] theorem conservativeGapOCP_E : conservativeGapOCP.E = 0 := rfl
@[simp, grind =] theorem conservativeGapOCP_F : conservativeGapOCP.F = 0 := rfl
@[simp, grind =] theorem conservativeGapOCP_G (j m : Fin 1) : conservativeGapOCP.G j m = 1 := rfl
@[simp, grind =] theorem conservativeGapOCP_v (k : Fin 2) (j : Fin 1) :
    conservativeGapOCP.v k j = if k.val = 0 then 1 / 2 else 5 / 2 := rfl
@[simp, grind =] theorem conservativeGapOCP_isDissipative (j : Fin 1) :
    conservativeGapOCP.isDissipative j = false := rfl
@[simp, grind =] theorem conservativeGapOCP_xLower (k : Fin 3)
    (i : StateIdx (fun _ : Fin 1 ↦ 1)) : conservativeGapOCP.xLower k i = -10 := rfl
@[simp, grind =] theorem conservativeGapOCP_xUpper (k : Fin 3)
    (i : StateIdx (fun _ : Fin 1 ↦ 1)) : conservativeGapOCP.xUpper k i = 10 := rfl
@[simp, grind =] theorem conservativeGapOCP_uLower (k : Fin 2)
    (i : InputIdx (fun _ : Fin 1 ↦ 1)) : conservativeGapOCP.uLower k i = 1 / 10 := rfl
@[simp, grind =] theorem conservativeGapOCP_uUpper (k : Fin 2)
    (i : InputIdx (fun _ : Fin 1 ↦ 1)) : conservativeGapOCP.uUpper k i = 10 := rfl

/-- `conservativeGapOCP` satisfies converter convexity (`ReqConvex`). -/
theorem conservativeGapOCP_reqConvex : conservativeGapOCP.ReqConvex :=
  (quadConverter_reqConvex_and_strictDec (by norm_num) (by norm_num) conservativeGapOCP_h).1

/-- `conservativeGapOCP` satisfies Fréchet differentiability and strict output decrease
(`ReqStrictDecOutput`). -/
theorem conservativeGapOCP_reqStrictDecOutput : conservativeGapOCP.ReqStrictDecOutput :=
  (quadConverter_reqConvex_and_strictDec (by norm_num) (by norm_num) conservativeGapOCP_h).2

/-- `conservativeGapOCP` satisfies strict positivity of `b` and `G` (`ReqStrictPosCostAndGain`). -/
theorem conservativeGapOCP_reqStrictPosCostAndGain :
    conservativeGapOCP.ReqStrictPosCostAndGain :=
  conservativeGapOCP.reqStrictPosCostAndGain_iff.2
    ⟨fun m ↦ by fin_cases m; norm_num, fun _ _ ↦ by norm_num⟩

/-- `conservativeGapOCP` satisfies nonnegativity of `b` and `G` (`ReqNonnegCostAndGain`). -/
theorem conservativeGapOCP_reqNonnegCostAndGain : conservativeGapOCP.ReqNonnegCostAndGain :=
  conservativeGapOCP_reqStrictPosCostAndGain.reqNonnegCostAndGain

/-- `conservativeGapOCP` satisfies no-self-loop (`ReqNoSelfLoop`). -/
theorem conservativeGapOCP_reqNoSelfLoop : conservativeGapOCP.ReqNoSelfLoop :=
  conservativeGapOCP.reqNoSelfLoop_iff.2 fun _ _ _ ↦ by simp

/-- `conservativeGapOCP` satisfies the full-row-rank condition (`ReqFullRowRank`). -/
theorem conservativeGapOCP_reqFullRowRank : conservativeGapOCP.ReqFullRowRank := by
  rw [PowerNetworkOCP.reqFullRowRank_iff]; intro w hw k
  have hu_pos : 0 < w.u k ⟨0, 0⟩ := by
    have hbox := ((conservativeGapOCP.isOmegaFeasible_iff w).1
      ((conservativeGapOCP.isRelaxedFeasible_iff w).1
        ((conservativeGapOCP.mem_relaxedFeasibleSet_iff).1 hw)).1).2.1
    have hlow := ((conservativeGapOCP.isBoxFeasible_iff w).1 hbox).2 k ⟨0, 0⟩
    rw [conservativeGapOCP_uLower] at hlow; linarith [hlow.1]
  let M := conservativeGapOCP.F +
    conservativeGapOCP.G * conservativeGapOCP.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)
  change Matrix.rank M = 1
  have hM00 : M 0 ⟨0, 0⟩ = w.u k ⟨0, 0⟩ := by
    dsimp only [M]
    rw [Matrix.add_apply, conservativeGapOCP_F, Matrix.zero_apply, zero_add,
      conservativeGapOCP.mul_implicitInputJac_apply, conservativeGapOCP_G, one_mul,
      PowerNetworkOCP.outputPartial_apply, PowerNetworkOCP.inputPartial_apply]
    let u0 := subsysInput (w.u k) 0 0
    have hout_fn : (fun y : ℝ ↦ conservativeGapOCP.h 0 (subsysState (w.x k.castSucc) 0)
        (subsysInput (w.u k) 0) y) =
        fun y : ℝ ↦ 2 * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + (1 / 2) * u0 ^ 2 - y :=
      funext fun y ↦ by simp [u0]
    have hd_out : HasDerivAt (fun y : ℝ ↦
        2 * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + (1 / 2) * u0 ^ 2 - y) (0 - 1) (w.y k 0) :=
      (hasDerivAt_const (w.y k 0) _).fun_sub (hasDerivAt_id (w.y k 0))
    have hin_fn : (fun t : ℝ ↦ conservativeGapOCP.h 0 (subsysState (w.x k.castSucc) 0)
        (Function.update (subsysInput (w.u k) 0) 0 t) (w.y k 0)) =
        fun t : ℝ ↦ 2 * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + (1 / 2) * t ^ 2 - w.y k 0 :=
      funext fun t ↦ by simp
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u0) u0 := by
      simpa [pow_one] using (hasDerivAt_id u0).fun_pow 2
    have hd_in : HasDerivAt (fun t : ℝ ↦
        2 * (w.x k.castSucc ⟨0, 0⟩) ^ 2 + (1 / 2) * t ^ 2 - w.y k 0)
        (0 + (1 / 2) * (2 * u0) - 0) u0 :=
      ((hasDerivAt_const u0 (2 * (w.x k.castSucc ⟨0, 0⟩) ^ 2)).fun_add
        (hpow.const_mul (1 / 2 : ℝ))).fun_sub (hasDerivAt_const u0 (w.y k 0))
    rw [hout_fn, hd_out.deriv, hin_fn, show subsysInput (w.u k) 0 0 = u0 from rfl, hd_in.deriv]
    dsimp only [u0]; rw [subsysInput_apply]; ring
  have hsurj : Function.Surjective M.mulVecLin := fun v ↦
    ⟨fun _ ↦ v 0 / M 0 ⟨0, 0⟩, funext fun j ↦ by
      fin_cases j; change (M *ᵥ fun _ ↦ v 0 / M 0 ⟨0, 0⟩) 0 = v 0
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      exact mul_div_cancel₀ (v 0) (hM00 ▸ hu_pos.ne')⟩
  rw [Matrix.rank, LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Canonical two-step trajectory for `conservativeGapOCP` generated by stage inputs `(u0, u1)`:
`x = ![0, u0, u0 + u1]`, `u = ![u0, u1]`, `y = ![1/2, 5/2]`, `s = 0`. -/
noncomputable def mkConservativeTraj (u0 u1 : ℝ) :
    Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun k _ ↦ ![0, u0, u0 + u1] k, fun k _ ↦ ![u0, u1] k, fun k _ ↦ ![1 / 2, 5 / 2] k, 0⟩

theorem mkConservativeTraj_def (u0 u1 : ℝ) : mkConservativeTraj u0 u1 =
    ⟨fun k _ ↦ ![0, u0, u0 + u1] k, fun k _ ↦ ![u0, u1] k, fun k _ ↦ ![1 / 2, 5 / 2] k, 0⟩ := rfl
@[simp, grind =] theorem mkConservativeTraj_x (u0 u1 : ℝ) (k : Fin 3)
    (i : StateIdx (fun _ : Fin 1 ↦ 1)) :
    (mkConservativeTraj u0 u1).x k i = (![0, u0, u0 + u1] : Fin 3 → ℝ) k := rfl
@[simp, grind =] theorem mkConservativeTraj_u (u0 u1 : ℝ) (k : Fin 2)
    (i : InputIdx (fun _ : Fin 1 ↦ 1)) :
    (mkConservativeTraj u0 u1).u k i = (![u0, u1] : Fin 2 → ℝ) k := rfl
@[simp, grind =] theorem mkConservativeTraj_y (u0 u1 : ℝ) (k : Fin 2) (m : Fin 1) :
    (mkConservativeTraj u0 u1).y k m = (![1 / 2, 5 / 2] : Fin 2 → ℝ) k := rfl
@[simp, grind =] theorem mkConservativeTraj_s (u0 u1 : ℝ) : (mkConservativeTraj u0 u1).s = 0 := rfl

private lemma mkConservativeTraj_omega_net {u0 u1 : ℝ}
    (hu0 : 1 / 10 ≤ u0 ∧ u0 ≤ 10) (hu1 : 1 / 10 ≤ u1 ∧ u1 ≤ 10) (hsum : u0 + u1 ≤ 10) :
    conservativeGapOCP.IsOmegaFeasible (mkConservativeTraj u0 u1) ∧
      conservativeGapOCP.IsNetworkFeasible (mkConservativeTraj u0 u1) := by
  rw [PowerNetworkOCP.isOmegaFeasible_iff, PowerNetworkOCP.isDynamicsFeasible_iff,
    PowerNetworkOCP.isBoxFeasible_iff, PowerNetworkOCP.isSlackFeasible_iff,
    PowerNetworkOCP.isNetworkFeasible_iff]
  refine ⟨⟨⟨by ext ⟨m, i⟩; fin_cases m; fin_cases i; simp, fun k ↦ ?_⟩,
    ⟨fun k ⟨m, i⟩ ↦ by
        fin_cases m; fin_cases i; fin_cases k
        · simp
        · simp; constructor <;> linarith
        · simp; constructor <;> linarith,
     fun k ⟨m, i⟩ ↦ by
        fin_cases m; fin_cases i; fin_cases k <;> (simp; constructor <;> linarith)⟩,
    ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩, fun k ↦ ?_⟩
  · ext ⟨m, i⟩; fin_cases m; fin_cases i
    fin_cases k <;> simp [Matrix.mulVec, dotProduct]
  · ext j; fin_cases j; fin_cases k <;> simp [Matrix.mulVec, dotProduct]

/-- Strict Slater witness trajectory `u = ![1/2, 1]`, `y = ![1/2, 5/2]`, `x = ![0, 1/2, 3/2]`,
`s = 0` for `conservativeGapOCP`. -/
noncomputable def conservativeSlaterTraj : Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) :=
  mkConservativeTraj (1 / 2) 1
theorem conservativeSlaterTraj_def : conservativeSlaterTraj = mkConservativeTraj (1 / 2) 1 := rfl
@[simp, grind =] theorem conservativeSlaterTraj_apply :
    conservativeSlaterTraj = mkConservativeTraj (1 / 2) 1 := rfl

/-- Unique nonconvex-feasible trajectory `u = ![1, 1]`, `y = ![1/2, 5/2]`, `x = ![0, 1, 2]`,
`s = 0` for `conservativeGapOCP`. -/
noncomputable def conservativeNonconvexTraj : Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) :=
  mkConservativeTraj 1 1
theorem conservativeNonconvexTraj_def : conservativeNonconvexTraj = mkConservativeTraj 1 1 := rfl
@[simp, grind =] theorem conservativeNonconvexTraj_apply :
    conservativeNonconvexTraj = mkConservativeTraj 1 1 := rfl

/-- Unique relaxed global minimizer `u* = ![1/2, 2]`, `y* = ![1/2, 5/2]`, `x* = ![0, 1/2, 5/2]`,
`s* = 0` for `conservativeGapOCP`. -/
noncomputable def conservativeRelaxedOptTraj : Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1) :=
  mkConservativeTraj (1 / 2) 2
theorem conservativeRelaxedOptTraj_def :
    conservativeRelaxedOptTraj = mkConservativeTraj (1 / 2) 2 := rfl
@[simp, grind =] theorem conservativeRelaxedOptTraj_apply :
    conservativeRelaxedOptTraj = mkConservativeTraj (1 / 2) 2 := rfl

/-- Strict Slater feasibility of `conservativeGapOCP`: `conservativeSlaterTraj` is relaxed-feasible
with strictly negative converter evaluations at every stage. -/
theorem conservativeGapOCP_exists_strictSlater :
    ∃ w₀ ∈ conservativeGapOCP.relaxedFeasibleSet,
      ∀ (k : Fin 2) (m : Fin 1), conservativeGapOCP.evalConverter w₀ k m < 0 := by
  obtain ⟨hom, hnet⟩ := mkConservativeTraj_omega_net (u0 := 1 / 2) (u1 := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hlt : ∀ (k : Fin 2) (m : Fin 1),
      conservativeGapOCP.evalConverter (mkConservativeTraj (1 / 2) 1) k m < 0 := fun k m ↦ by
    fin_cases m; fin_cases k <;> (simp [PowerNetworkOCP.evalConverter_apply]; norm_num)
  exact ⟨conservativeSlaterTraj, (conservativeGapOCP.mem_relaxedFeasibleSet_iff).2
    ((conservativeGapOCP.isRelaxedFeasible_iff _).2 ⟨hom, hnet, fun k m ↦ (hlt k m).le⟩), hlt⟩

private lemma conservativeGapOCP_traj_eqns {w : Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1)}
    (hom : conservativeGapOCP.IsOmegaFeasible w)
    (hnet : conservativeGapOCP.IsNetworkFeasible w) :
    w.s = 0 ∧ w.y 0 0 = 1 / 2 ∧ w.y 1 0 = 5 / 2 ∧
      w.x 0 ⟨0, 0⟩ = 0 ∧ w.x 1 ⟨0, 0⟩ = w.u 0 ⟨0, 0⟩ ∧
      w.x 2 ⟨0, 0⟩ = w.u 0 ⟨0, 0⟩ + w.u 1 ⟨0, 0⟩ ∧
      0 < w.u 0 ⟨0, 0⟩ ∧ 0 < w.u 1 ⟨0, 0⟩ ∧
      conservativeGapOCP.objective w = 3 - (w.u 0 ⟨0, 0⟩ + w.u 1 ⟨0, 0⟩) := by
  obtain ⟨hdyn, hbox, hslack⟩ := (conservativeGapOCP.isOmegaFeasible_iff w).1 hom
  obtain ⟨hx0, hstep⟩ := (conservativeGapOCP.isDynamicsFeasible_iff w).1 hdyn
  have huB := ((conservativeGapOCP.isBoxFeasible_iff w).1 hbox).2
  have hs : w.s = 0 := funext fun k ↦ funext fun j ↦
    ((conservativeGapOCP.isSlackFeasible_iff w).1 hslack).2 k j rfl
  have hnet_fn := (conservativeGapOCP.isNetworkFeasible_iff w).1 hnet
  have hy0 : w.y 0 0 = 1 / 2 := by
    simpa [Matrix.mulVec, dotProduct, hs] using congr_fun (hnet_fn 0) 0
  have hy1 : w.y 1 0 = 5 / 2 := by
    simpa [Matrix.mulVec, dotProduct, hs] using congr_fun (hnet_fn 1) 0
  have hx0_val : w.x 0 ⟨0, 0⟩ = 0 := by simpa using congr_fun hx0 ⟨0, 0⟩
  have hx1_val : w.x 1 ⟨0, 0⟩ = w.u 0 ⟨0, 0⟩ := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sigma, hx0_val] using congr_fun (hstep 0) ⟨0, 0⟩
  have hx2_val : w.x 2 ⟨0, 0⟩ = w.u 0 ⟨0, 0⟩ + w.u 1 ⟨0, 0⟩ := by
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.castSucc_one, hx1_val] using
      congr_fun (hstep 1) ⟨0, 0⟩
  have hu0_pos : 0 < w.u 0 ⟨0, 0⟩ := by
    have h := (huB 0 ⟨0, 0⟩).1; rw [conservativeGapOCP_uLower] at h; linarith
  have hu1_pos : 0 < w.u 1 ⟨0, 0⟩ := by
    have h := (huB 1 ⟨0, 0⟩).1; rw [conservativeGapOCP_uLower] at h; linarith
  have hobj : conservativeGapOCP.objective w = 3 - (w.u 0 ⟨0, 0⟩ + w.u 1 ⟨0, 0⟩) := by
    rw [PowerNetworkOCP.objective_apply, Fin.sum_univ_two]
    simp only [dotProduct, Fintype.sum_sigma, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, conservativeGapOCP_a, conservativeGapOCP_b, Matrix.cons_val_zero,
      hy0, hy1]; ring
  exact ⟨hs, hy0, hy1, hx0_val, hx1_val, hx2_val, hu0_pos, hu1_pos, hobj⟩

/-- `conservativeNonconvexTraj` is feasible for the nonconvex problem `conservativeGapOCP`. -/
theorem conservativeNonconvexTraj_mem_nonconvexFeasibleSet :
    conservativeNonconvexTraj ∈ conservativeGapOCP.nonconvexFeasibleSet := by
  obtain ⟨hom, hnet⟩ := mkConservativeTraj_omega_net (u0 := 1) (u1 := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact (conservativeGapOCP.mem_nonconvexFeasibleSet_iff).2
    ((conservativeGapOCP.isNonconvexFeasible_iff _).2 ⟨hom, hnet, fun k m ↦ by
      fin_cases m; fin_cases k
      · simp [PowerNetworkOCP.evalConverter_apply]
      · simp [PowerNetworkOCP.evalConverter_apply]; norm_num⟩)

/-- `conservativeNonconvexTraj` is the unique nonconvex-feasible trajectory of
`conservativeGapOCP`. -/
theorem conservativeGapOCP_nonconvexFeasibleSet_eq_singleton :
    conservativeGapOCP.nonconvexFeasibleSet = {conservativeNonconvexTraj} := by
  ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ hw.symm ▸ conservativeNonconvexTraj_mem_nonconvexFeasibleSet⟩
  rw [PowerNetworkOCP.mem_nonconvexFeasibleSet_iff, PowerNetworkOCP.isNonconvexFeasible_iff] at hw
  obtain ⟨hs, hy0, hy1, hx0, hx1, hx2, hu0_pos, hu1_pos, _⟩ :=
    conservativeGapOCP_traj_eqns hw.1 hw.2.1
  have hc0 := hw.2.2 0 0; have hc1 := hw.2.2 1 0
  simp only [PowerNetworkOCP.evalConverter_apply, conservativeGapOCP_h, subsysState_apply,
    subsysInput_apply, Fin.castSucc_zero, Fin.castSucc_one, hx0, hx1, hy0, hy1] at hc0 hc1
  have hu0 : w.u 0 ⟨0, 0⟩ = 1 := by nlinarith
  have hu1 : w.u 1 ⟨0, 0⟩ = 1 := by nlinarith
  rw [Set.mem_singleton_iff]; ext k idx
  · rcases idx with ⟨m, i⟩; fin_cases m; fin_cases i
    fin_cases k <;> simp [hx0, hx1, hx2, hu0, hu1]
  · rcases idx with ⟨m, i⟩; fin_cases m; fin_cases i; fin_cases k <;> simp [hu0, hu1]
  · fin_cases idx; fin_cases k <;> simp [hy0, hy1]
  · simp [hs]

/-- Exact nonconvex optimal value `conservativeGapOCP.pNC = 1`. -/
theorem conservativeGapOCP_pNC : conservativeGapOCP.pNC = ((1 : ℝ) : EReal) := by
  have hobj : conservativeGapOCP.objective conservativeNonconvexTraj = 1 := by
    rw [PowerNetworkOCP.objective_apply, Fin.sum_univ_two]
    simp [dotProduct]; norm_num
  have hmin : IsMinOn conservativeGapOCP.objective conservativeGapOCP.nonconvexFeasibleSet
      conservativeNonconvexTraj := fun w hw ↦ by
    rw [conservativeGapOCP_nonconvexFeasibleSet_eq_singleton, Set.mem_singleton_iff] at hw
    change conservativeGapOCP.objective conservativeNonconvexTraj ≤ conservativeGapOCP.objective w
    rw [hw]
  rw [conservativeGapOCP.pNC_eq_coe_of_isMinOn conservativeNonconvexTraj_mem_nonconvexFeasibleSet
    hmin, hobj]

/-- `conservativeRelaxedOptTraj` belongs to `conservativeGapOCP.relaxedFeasibleSet`. -/
theorem conservativeRelaxedOptTraj_mem_relaxedFeasibleSet :
    conservativeRelaxedOptTraj ∈ conservativeGapOCP.relaxedFeasibleSet := by
  obtain ⟨hom, hnet⟩ := mkConservativeTraj_omega_net (u0 := 1 / 2) (u1 := 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact (conservativeGapOCP.mem_relaxedFeasibleSet_iff).2
    ((conservativeGapOCP.isRelaxedFeasible_iff _).2 ⟨hom, hnet, fun k m ↦ by
      fin_cases m; fin_cases k <;> (simp [PowerNetworkOCP.evalConverter_apply]; norm_num)⟩)

/-- Sharp lower bound `1 / 2 ≤ conservativeGapOCP.objective w` on
`conservativeGapOCP.relaxedFeasibleSet`, with equality iff `w = conservativeRelaxedOptTraj`. -/
theorem conservativeGapOCP_objective_ge_half_and_eq_iff
    {w : Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1)}
    (hw : w ∈ conservativeGapOCP.relaxedFeasibleSet) :
    1 / 2 ≤ conservativeGapOCP.objective w ∧
      (conservativeGapOCP.objective w = 1 / 2 ↔ w = conservativeRelaxedOptTraj) := by
  have hrel := (conservativeGapOCP.isRelaxedFeasible_iff w).1
    ((conservativeGapOCP.mem_relaxedFeasibleSet_iff).1 hw)
  obtain ⟨hs, hy0, hy1, hx0, hx1, hx2, _, _, hobj⟩ := conservativeGapOCP_traj_eqns hrel.1 hrel.2.1
  have hc1 := hrel.2.2 1 0
  simp only [PowerNetworkOCP.evalConverter_apply, conservativeGapOCP_h, subsysState_apply,
    subsysInput_apply, Fin.castSucc_one, hx1, hy1] at hc1
  let u0 := w.u 0 ⟨0, 0⟩; let u1 := w.u 1 ⟨0, 0⟩
  have hid : (u0 + u1) ^ 2 =
      (5 / 2) * (2 * u0 ^ 2 + (1 / 2) * u1 ^ 2) - (2 * u0 - (1 / 2) * u1) ^ 2 := by ring
  have hsq_le : (u0 + u1) ^ 2 ≤ (5 / 2) ^ 2 := by
    nlinarith [sq_nonneg (2 * u0 - (1 / 2) * u1),
      show 2 * u0 ^ 2 + (1 / 2) * u1 ^ 2 ≤ 5 / 2 by dsimp only [u0, u1]; linarith]
  have hsum_le : u0 + u1 ≤ 5 / 2 := by
    by_contra hgt; have hgt' : 5 / 2 < u0 + u1 := not_le.1 hgt; nlinarith
  have hge : 1 / 2 ≤ conservativeGapOCP.objective w := by dsimp only [u0, u1] at hsum_le; linarith
  refine ⟨hge, ⟨fun heq ↦ ?_, fun hweq ↦ ?_⟩⟩
  · have hsum_eq : u0 + u1 = 5 / 2 := by dsimp only [u0, u1]; linarith
    have hdiff_sq : (2 * u0 - (1 / 2) * u1) ^ 2 ≤ 0 := by
      nlinarith [show 2 * u0 ^ 2 + (1 / 2) * u1 ^ 2 ≤ 5 / 2 by dsimp only [u0, u1]; linarith]
    have hrel_u : 2 * u0 - (1 / 2) * u1 = 0 := by nlinarith [sq_nonneg (2 * u0 - (1 / 2) * u1)]
    have hu0 : w.u 0 ⟨0, 0⟩ = 1 / 2 := by dsimp only [u0, u1] at hsum_eq hrel_u; linarith
    have hu1 : w.u 1 ⟨0, 0⟩ = 2 := by dsimp only [u0, u1] at hsum_eq hrel_u; linarith
    ext k idx
    · rcases idx with ⟨m, i⟩; fin_cases m; fin_cases i
      fin_cases k <;> simp [hx0, hx1, hx2, hu0, hu1]
    · rcases idx with ⟨m, i⟩; fin_cases m; fin_cases i; fin_cases k <;> simp [hu0, hu1]
    · fin_cases idx; fin_cases k <;> simp [hy0, hy1]
    · simp [hs]
  · rw [hweq, PowerNetworkOCP.objective_apply, Fin.sum_univ_two]
    simp [dotProduct]; norm_num

/-- `conservativeRelaxedOptTraj` globally minimizes `conservativeGapOCP.objective` over
`conservativeGapOCP.relaxedFeasibleSet`. -/
theorem conservativeGapOCP_isMinOn_relaxed :
    IsMinOn conservativeGapOCP.objective conservativeGapOCP.relaxedFeasibleSet
      conservativeRelaxedOptTraj := fun w hw ↦ by
  have hval := (conservativeGapOCP_objective_ge_half_and_eq_iff
    conservativeRelaxedOptTraj_mem_relaxedFeasibleSet).2.2 rfl
  change conservativeGapOCP.objective conservativeRelaxedOptTraj ≤ conservativeGapOCP.objective w
  rw [hval]; exact (conservativeGapOCP_objective_ge_half_and_eq_iff hw).1

/-- Exact relaxed optimal value `conservativeGapOCP.pCR = 1 / 2`. -/
theorem conservativeGapOCP_pCR : conservativeGapOCP.pCR = ((1 / 2 : ℝ) : EReal) := by
  have hval := (conservativeGapOCP_objective_ge_half_and_eq_iff
    conservativeRelaxedOptTraj_mem_relaxedFeasibleSet).2.2 rfl
  rw [conservativeGapOCP.pCR_eq_coe_of_isMinOn conservativeRelaxedOptTraj_mem_relaxedFeasibleSet
    conservativeGapOCP_isMinOn_relaxed, hval]

/-- **Strict relaxation gap on a conservative network node**:
`conservativeGapOCP.pCR < conservativeGapOCP.pNC`. -/
theorem conservativeGapOCP_pCR_lt_pNC : conservativeGapOCP.pCR < conservativeGapOCP.pNC := by
  rw [conservativeGapOCP_pCR, conservativeGapOCP_pNC, EReal.coe_lt_coe_iff]; norm_num

/-- No global minimizer of `conservativeGapOCP` on `relaxedFeasibleSet` belongs to
`nonconvexFeasibleSet`. -/
theorem conservativeGapOCP_no_relaxed_minimizer_mem_nonconvexFeasibleSet
    {w : Trajectory 1 1 2 (fun _ ↦ 1) (fun _ ↦ 1)}
    (hw : w ∈ conservativeGapOCP.relaxedFeasibleSet)
    (hmin : IsMinOn conservativeGapOCP.objective conservativeGapOCP.relaxedFeasibleSet w) :
    w ∉ conservativeGapOCP.nonconvexFeasibleSet := by
  have hval_opt := (conservativeGapOCP_objective_ge_half_and_eq_iff
    conservativeRelaxedOptTraj_mem_relaxedFeasibleSet).2.2 rfl
  have hweq := (conservativeGapOCP_objective_ge_half_and_eq_iff hw).2.1
    (le_antisymm (hval_opt ▸ hmin conservativeRelaxedOptTraj_mem_relaxedFeasibleSet)
      (conservativeGapOCP_objective_ge_half_and_eq_iff hw).1)
  intro hnc
  have hc0 := ((conservativeGapOCP.isNonconvexFeasible_iff _).1
    ((conservativeGapOCP.mem_nonconvexFeasibleSet_iff).1 (hweq ▸ hnc))).2.2 0 0
  simp [PowerNetworkOCP.evalConverter_apply] at hc0; norm_num at hc0

end ConservativeGapCounterexample

end Papers.arxiv_2405_00447
