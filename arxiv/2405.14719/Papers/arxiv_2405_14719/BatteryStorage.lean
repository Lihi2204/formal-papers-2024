module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
   "Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
   arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Egon Peršak, Miguel F. Anjos,
"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture",
arXiv:2405.14719, https://arxiv.org/abs/2405.14719. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_14719/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2405_14719.MultistageSetting

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Battery Storage Arbitrage Quadratic Program and Intertemporal Sensitivity

Formalization of Section 4.1 (`Battery Storage`, Equation (9)) of Egon Peršak and Miguel F. Anjos,
*"Decision-Focused Forecasting: A Differentiable Multistage Optimisation Architecture"*,
`arXiv:2405.14719`:

1. **Task parameters and benchmark instantiation**: `BatteryStorageParams`,
   `IsValidBatteryParams`, `batteryDefaultParams` (`h = 48`, `λ = 0.1`, `ε = 0.05`, `γ = 0.9`,
   `c^{in} = 0.5`, `c^{out} = 0.2`, `B = 1`), `sInitDefault = 1 / 2`, and
   `isValidBatteryParams_default`.
2. **Multistage dynamics, feasibility, and recourse**: state projection `batteryStateProj`,
   stagewise constraint set `batteryStageSet`, trajectory feasible set `batteryFeasibleSet` on
   `Fin h → (Fin 3 → ℝ)`, relatively complete recourse on `[0, B]`
   (`hasRelativelyCompleteRecourseOn_battery`), convexity (`convex_batteryFeasibleSet`),
   compactness (`isCompact_batteryFeasibleSet`), and non-emptiness via `batteryIdleTraj`
   (`nonempty_batteryFeasibleSet`).
3. **Equation (9) strictly convex quadratic objective and optimal solution**: objective
   `batteryPlanningObj`, bridge to `Optimization.qpObj` (`batteryHessian_posDef`,
   `batteryPlanningObj_eq_qpObj`), strict convexity (`strictConvexOn_batteryPlanningObj`), and
   existence/uniqueness of `batteryOptSol` (`existsUnique_batteryPlanningOpt`,
   `batteryOptSol_mem_feasibleSet`, `isMinOn_batteryOptSol`).
4. **Closed-form interior optimality and non-zero intertemporal state sensitivity (`h = 1`)**:
   explicit interior solution `batteryH1InteriorCand`, exact Fréchet derivative
   `hasFDerivAt_battery_h1_interior`, non-zero intertemporal gradient
   `fderiv_battery_h1_interior_state_ne_zero`, and concrete rational interior witness
   `exists_battery_h1_interior_default_witness`.

## Main declarations

- `Papers.arxiv_2405_14719.BatteryStorageParams`,
  `Papers.arxiv_2405_14719.IsValidBatteryParams`,
  `Papers.arxiv_2405_14719.batteryDefaultParams`, `Papers.arxiv_2405_14719.sInitDefault`,
  `Papers.arxiv_2405_14719.isValidBatteryParams_default`.
- `Papers.arxiv_2405_14719.batteryStateProj`, `Papers.arxiv_2405_14719.batteryStageSet`,
  `Papers.arxiv_2405_14719.batteryFeasibleSet`, `Papers.arxiv_2405_14719.batteryIdleTraj`,
  `Papers.arxiv_2405_14719.hasRelativelyCompleteRecourseOn_battery`,
  `Papers.arxiv_2405_14719.convex_batteryFeasibleSet`,
  `Papers.arxiv_2405_14719.isCompact_batteryFeasibleSet`,
  `Papers.arxiv_2405_14719.nonempty_batteryFeasibleSet`.
- `Papers.arxiv_2405_14719.batteryPlanningObj`, `Papers.arxiv_2405_14719.batteryHessian`,
  `Papers.arxiv_2405_14719.batteryGrad`, `Papers.arxiv_2405_14719.batteryHessian_posDef`,
  `Papers.arxiv_2405_14719.batteryPlanningObj_eq_qpObj`,
  `Papers.arxiv_2405_14719.strictConvexOn_batteryPlanningObj`,
  `Papers.arxiv_2405_14719.existsUnique_batteryPlanningOpt`,
  `Papers.arxiv_2405_14719.batteryOptSol`,
  `Papers.arxiv_2405_14719.batteryOptSol_mem_feasibleSet`,
  `Papers.arxiv_2405_14719.isMinOn_batteryOptSol`.
- `Papers.arxiv_2405_14719.batteryH1InteriorCand`,
  `Papers.arxiv_2405_14719.IsBatteryH1Interior`,
  `Papers.arxiv_2405_14719.batteryH1InteriorDeriv`,
  `Papers.arxiv_2405_14719.hasFDerivAt_battery_h1_interior`,
  `Papers.arxiv_2405_14719.fderiv_battery_h1_interior_state_ne_zero`,
  `Papers.arxiv_2405_14719.exists_battery_h1_interior_default_witness`.

## Source correspondence

In `main.tex`:
- Section 4.1 (`Battery Storage`, Equation (9)): `BatteryStorageParams`,
  `IsValidBatteryParams`, `batteryDefaultParams`, `sInitDefault`, `batteryStageSet`,
  `batteryFeasibleSet`, `batteryPlanningObj`, `strictConvexOn_batteryPlanningObj`,
  `existsUnique_batteryPlanningOpt`, `batteryOptSol`, `hasFDerivAt_battery_h1_interior`,
  `fderiv_battery_h1_interior_state_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14719

open scoped Topology BigOperators

/-! ### 1. Battery storage parameters and Section 4.1 benchmark configuration -/

section BatteryParams

/-- Parameters of the Section 4.1 battery storage arbitrage problem: planning horizon `h`,
state-centering weight `lam`, charge/discharge quadratic penalty `eps`, charging efficiency
`gamma`, charging limit `cIn`, discharging limit `cOut`, and total battery capacity `cap` ($B$). -/
@[ext]
structure BatteryStorageParams where
  /-- Planning horizon $h$. -/
  h : ℕ
  /-- Quadratic state-centering weight $\lambda$. -/
  lam : ℝ
  /-- Quadratic charge/discharge health penalty $\epsilon$. -/
  eps : ℝ
  /-- Charging efficiency factor $\gamma \in (0, 1]$. -/
  gamma : ℝ
  /-- Maximum per-stage charging rate $c^{\mathrm{in}}$. -/
  cIn : ℝ
  /-- Maximum per-stage discharging rate $c^{\mathrm{out}}$. -/
  cOut : ℝ
  /-- Total battery energy storage capacity $B$. -/
  cap : ℝ

/-- Validity conditions for `BatteryStorageParams`: positive horizon `h`, strictly positive
quadratic weights `lam` and `eps`, positive charging efficiency `gamma`, non-negative charge and
discharge limits `cIn` and `cOut`, and strictly positive capacity `cap`. -/
def IsValidBatteryParams (p : BatteryStorageParams) : Prop :=
  0 < p.h ∧ 0 < p.lam ∧ 0 < p.eps ∧ 0 < p.gamma ∧ 0 ≤ p.cIn ∧ 0 ≤ p.cOut ∧ 0 < p.cap

theorem isValidBatteryParams_def (p : BatteryStorageParams) :
    IsValidBatteryParams p =
      (0 < p.h ∧ 0 < p.lam ∧ 0 < p.eps ∧ 0 < p.gamma ∧ 0 ≤ p.cIn ∧ 0 ≤ p.cOut ∧ 0 < p.cap) :=
  rfl

@[simp, grind =]
lemma isValidBatteryParams_iff (p : BatteryStorageParams) :
    IsValidBatteryParams p ↔
      0 < p.h ∧ 0 < p.lam ∧ 0 < p.eps ∧ 0 < p.gamma ∧ 0 ≤ p.cIn ∧ 0 ≤ p.cOut ∧ 0 < p.cap :=
  Iff.rfl

/-- Exact Section 4.1 benchmark parameter instantiation (`h = 48`, `λ = 0.1`, `ε = 0.05`,
`γ = 0.9`, `c^{in} = 0.5`, `c^{out} = 0.2`, `B = 1`). -/
noncomputable def batteryDefaultParams : BatteryStorageParams where
  h := 48
  lam := 1 / 10
  eps := 1 / 20
  gamma := 9 / 10
  cIn := 1 / 2
  cOut := 1 / 5
  cap := 1

/-- Default initial stored energy $s_{-1} = B / 2 = 1 / 2$ in Section 4.1. -/
noncomputable def sInitDefault : ℝ := 1 / 2

/-- The Section 4.1 benchmark parameters satisfy `IsValidBatteryParams`. -/
theorem isValidBatteryParams_default : IsValidBatteryParams batteryDefaultParams := by
  norm_num [IsValidBatteryParams, batteryDefaultParams]

/-- The default initial state `sInitDefault = 1 / 2` lies in `[0, batteryDefaultParams.cap]`. -/
theorem sInitDefault_mem_Icc : sInitDefault ∈ Set.Icc 0 batteryDefaultParams.cap := by
  norm_num [sInitDefault, batteryDefaultParams]

end BatteryParams

/-! ### 2. Stagewise constraints, trajectory feasibility, recourse, and compactness -/

section BatteryFeasibility

/-- Linear state projection `(Fin 3 → ℝ) →L[ℝ] ℝ` extracting the stored energy `s_i = v 0` from a
stage triple `(s_i, x_i^{in}, x_i^{out})`. -/
def batteryStateProj : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)

@[simp, grind =]
lemma batteryStateProj_apply (v : Fin 3 → ℝ) : batteryStateProj v = v 0 := rfl

/-- Single-stage feasible decision set `batteryStageSet p k sPrev` on `Fin 3 → ℝ` with coordinates
`(s_i, x_i^{in}, x_i^{out})`: `s_i = sPrev + γ x_i^{in} - x_i^{out}`, `0 ≤ s_i ≤ cap`,
`0 ≤ x_i^{in} ≤ cIn`, and `0 ≤ x_i^{out} ≤ cOut`. -/
def batteryStageSet (p : BatteryStorageParams) (_ : ℕ) (sPrev : ℝ) : Set (Fin 3 → ℝ) :=
  {v | v 0 = sPrev + p.gamma * v 1 - v 2 ∧
    v 0 ∈ Set.Icc 0 p.cap ∧ v 1 ∈ Set.Icc 0 p.cIn ∧ v 2 ∈ Set.Icc 0 p.cOut}

theorem batteryStageSet_def (p : BatteryStorageParams) (k : ℕ) (sPrev : ℝ) :
    batteryStageSet p k sPrev =
      {v | v 0 = sPrev + p.gamma * v 1 - v 2 ∧
        v 0 ∈ Set.Icc 0 p.cap ∧ v 1 ∈ Set.Icc 0 p.cIn ∧ v 2 ∈ Set.Icc 0 p.cOut} :=
  rfl

@[simp, grind =]
lemma mem_batteryStageSet_iff {p : BatteryStorageParams} {k : ℕ} {sPrev : ℝ} {v : Fin 3 → ℝ} :
    v ∈ batteryStageSet p k sPrev ↔
      v 0 = sPrev + p.gamma * v 1 - v 2 ∧
        v 0 ∈ Set.Icc 0 p.cap ∧ v 1 ∈ Set.Icc 0 p.cIn ∧ v 2 ∈ Set.Icc 0 p.cOut :=
  Iff.rfl

/-- At `batteryDefaultParams`, `batteryStageSet` coincides with `batteryBenchmarkStageSet`. -/
theorem batteryStageSet_default : batteryStageSet batteryDefaultParams = batteryBenchmarkStageSet :=
  rfl

/-- Feasible trajectory set of the `p.h`-stage battery storage planning problem starting from
initial stored energy `sInit`: `s_{-1} = sInit` and at each stage `i : Fin p.h`,
`s_i = s_{i-1} + γ x_i^{in} - x_i^{out}`, `0 ≤ s_i ≤ cap`, `0 ≤ x_i^{in} ≤ cIn`, and
`0 ≤ x_i^{out} ≤ cOut`. -/
def batteryFeasibleSet (p : BatteryStorageParams) (sInit : ℝ) : Set (Fin p.h → (Fin 3 → ℝ)) :=
  multistageFeasibleSet batteryStateProj (batteryStageSet p) sInit 0 p.h

theorem batteryFeasibleSet_def (p : BatteryStorageParams) (sInit : ℝ) :
    batteryFeasibleSet p sInit =
      multistageFeasibleSet batteryStateProj (batteryStageSet p) sInit 0 p.h :=
  rfl

@[simp, grind =]
lemma mem_batteryFeasibleSet_iff {p : BatteryStorageParams} {sInit : ℝ}
    {x : Fin p.h → (Fin 3 → ℝ)} :
    x ∈ batteryFeasibleSet p sInit ↔
      ∀ i : Fin p.h, x i ∈ batteryStageSet p 0 (trajPrevState batteryStateProj sInit x i) :=
  Iff.rfl

/-- Idle battery trajectory `s_i = sInit`, `x_i^{in} = 0`, `x_i^{out} = 0` at every stage. -/
def batteryIdleTraj (p : BatteryStorageParams) (sInit : ℝ) : Fin p.h → (Fin 3 → ℝ) :=
  fun _ ↦ ![sInit, 0, 0]

@[simp, grind =]
lemma batteryIdleTraj_apply (p : BatteryStorageParams) (sInit : ℝ) (i : Fin p.h) :
    batteryIdleTraj p sInit i = ![sInit, 0, 0] := rfl

/-- **Relatively complete recourse on `[0, p.cap]`**: from any stored energy `s ∈ [0, p.cap]`, the
idle decision `![s, 0, 0]` is stage-feasible and keeps the resulting state inside `[0, p.cap]`. -/
theorem hasRelativelyCompleteRecourseOn_battery (p : BatteryStorageParams)
    (hp : IsValidBatteryParams p) :
    HasRelativelyCompleteRecourseOn (Set.Icc 0 p.cap) batteryStateProj (batteryStageSet p) := by
  intro k s hs
  refine ⟨![s, 0, 0], ?_, hs⟩
  simp only [mem_batteryStageSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, sub_zero, true_and]
  exact ⟨hs, ⟨le_rfl, hp.2.2.2.2.1⟩, ⟨le_rfl, hp.2.2.2.2.2.1⟩⟩

/-- **Convexity of `batteryFeasibleSet`**: for every parameter tuple `p` and initial state `sInit`,
`batteryFeasibleSet p sInit` is convex over `ℝ`. -/
theorem convex_batteryFeasibleSet (p : BatteryStorageParams) (sInit : ℝ) :
    Convex ℝ (batteryFeasibleSet p sInit) := by
  refine convex_multistageFeasibleSet batteryStateProj (fun k ↦ ?_) sInit 0 p.h
  rintro ⟨s₁, v₁⟩ ⟨hdyn₁, hv10, hv11, hv12⟩ ⟨s₂, v₂⟩ ⟨hdyn₂, hv20, hv21, hv22⟩ a b ha hb hab
  dsimp only at hdyn₁ hdyn₂
  refine ⟨?_,
    convex_Icc 0 p.cap hv10 hv20 ha hb hab,
    convex_Icc 0 p.cIn hv11 hv21 ha hb hab,
    convex_Icc 0 p.cOut hv12 hv22 ha hb hab⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdyn₁, hdyn₂]
  ring

private lemma isClosed_batteryFeasibleSet (p : BatteryStorageParams) (sInit : ℝ) :
    IsClosed (batteryFeasibleSet p sInit) := by
  have heq : batteryFeasibleSet p sInit =
      ⋂ i : Fin p.h,
        ({x : Fin p.h → (Fin 3 → ℝ) |
            (x i) 0 = trajPrevState batteryStateProj sInit x i + p.gamma * (x i) 1 - (x i) 2} ∩
          {x | (x i) 0 ∈ Set.Icc 0 p.cap} ∩
          {x | (x i) 1 ∈ Set.Icc 0 p.cIn} ∩
          {x | (x i) 2 ∈ Set.Icc 0 p.cOut}) := by
    ext x; simp [Set.inter_assoc]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcoord : ∀ (k : Fin p.h) (j : Fin 3),
      Continuous fun x : Fin p.h → (Fin 3 → ℝ) ↦ (x k) j :=
    fun k j ↦ (continuous_apply j).comp (continuous_apply k)
  have hprev : Continuous fun x : Fin p.h → (Fin 3 → ℝ) ↦
      trajPrevState batteryStateProj sInit x i := by
    simp_rw [trajPrevState_def]
    split_ifs with hi
    · exact continuous_const
    · exact hcoord _ 0
  refine (((isClosed_eq (hcoord i 0)
      ((hprev.add (continuous_const.mul (hcoord i 1))).sub (hcoord i 2))).inter
      (isClosed_Icc.preimage (hcoord i 0))).inter
      (isClosed_Icc.preimage (hcoord i 1))).inter
      (isClosed_Icc.preimage (hcoord i 2))

/-- **Compactness of `batteryFeasibleSet`**: `batteryFeasibleSet p sInit` is closed and bounded by
the stagewise box `[0, cap] × [0, cIn] × [0, cOut]`, hence compact. -/
theorem isCompact_batteryFeasibleSet (p : BatteryStorageParams) (sInit : ℝ) :
    IsCompact (batteryFeasibleSet p sInit) := by
  let box : Set (Fin p.h → (Fin 3 → ℝ)) :=
    Set.pi Set.univ fun _ : Fin p.h ↦
      Set.pi Set.univ fun j : Fin 3 ↦
        if j = 0 then Set.Icc 0 p.cap else if j = 1 then Set.Icc 0 p.cIn else Set.Icc 0 p.cOut
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun j ↦ by split_ifs <;> exact isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_batteryFeasibleSet p sInit) fun x hx i _ j _ ↦ ?_
  rcases hx i with ⟨_, hs0, hs1, hs2⟩
  fin_cases j <;> simp [hs0, hs1, hs2]

/-- Whenever `sInit ∈ [0, p.cap]`, the idle trajectory `batteryIdleTraj p sInit` belongs to
`batteryFeasibleSet p sInit`. -/
theorem batteryIdleTraj_mem_feasibleSet (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap) :
    batteryIdleTraj p sInit ∈ batteryFeasibleSet p sInit := by
  intro i
  have hprev : trajPrevState batteryStateProj sInit (batteryIdleTraj p sInit) i = sInit := by
    rw [trajPrevState_def]; split_ifs <;> simp [batteryIdleTraj]
  rw [hprev, mem_batteryStageSet_iff]
  simp only [batteryIdleTraj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, sub_zero, true_and]
  exact ⟨hs, ⟨le_rfl, hp.2.2.2.2.1⟩, ⟨le_rfl, hp.2.2.2.2.2.1⟩⟩

/-- **Non-emptiness of `batteryFeasibleSet`** for every initial state `sInit ∈ [0, p.cap]`. -/
theorem nonempty_batteryFeasibleSet (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap) :
    (batteryFeasibleSet p sInit).Nonempty :=
  ⟨batteryIdleTraj p sInit, batteryIdleTraj_mem_feasibleSet p hp hs⟩

end BatteryFeasibility

/-! ### 3. Equation (9) quadratic planning objective, QP bridge, and optimal solution -/

section BatteryObjective

/-- Equation (9) quadratic planning objective for the battery storage arbitrage task:
`∑ i, (θHat i * (x_i^{in} - x_i^{out}) + lam * (s_i - cap / 2)^2 + eps * (x_i^{in})^2 +
eps * (x_i^{out})^2) + θHat (h - 1) * s_{h - 1}`. -/
noncomputable def batteryPlanningObj (p : BatteryStorageParams) (θHat : Fin p.h → ℝ)
    (x : Fin p.h → (Fin 3 → ℝ)) : ℝ :=
  (∑ i : Fin p.h,
    (θHat i * ((x i) 1 - (x i) 2) + p.lam * ((x i) 0 - p.cap / 2) ^ 2 +
      p.eps * ((x i) 1) ^ 2 + p.eps * ((x i) 2) ^ 2)) +
    if h0 : 0 < p.h then
      θHat ⟨p.h - 1, Nat.sub_lt h0 Nat.one_pos⟩ * (x ⟨p.h - 1, Nat.sub_lt h0 Nat.one_pos⟩) 0
    else 0

theorem batteryPlanningObj_def (p : BatteryStorageParams) (θHat : Fin p.h → ℝ)
    (x : Fin p.h → (Fin 3 → ℝ)) :
    batteryPlanningObj p θHat x =
      (∑ i : Fin p.h,
        (θHat i * ((x i) 1 - (x i) 2) + p.lam * ((x i) 0 - p.cap / 2) ^ 2 +
          p.eps * ((x i) 1) ^ 2 + p.eps * ((x i) 2) ^ 2)) +
        if h0 : 0 < p.h then
          θHat ⟨p.h - 1, Nat.sub_lt h0 Nat.one_pos⟩ * (x ⟨p.h - 1, Nat.sub_lt h0 Nat.one_pos⟩) 0
        else 0 :=
  rfl

@[simp, grind =]
lemma batteryPlanningObj_eq_of_pos (p : BatteryStorageParams) (hp : 0 < p.h)
    (θHat : Fin p.h → ℝ) (x : Fin p.h → (Fin 3 → ℝ)) :
    batteryPlanningObj p θHat x =
      (∑ i : Fin p.h,
        (θHat i * ((x i) 1 - (x i) 2) + p.lam * ((x i) 0 - p.cap / 2) ^ 2 +
          p.eps * ((x i) 1) ^ 2 + p.eps * ((x i) 2) ^ 2)) +
        θHat ⟨p.h - 1, Nat.sub_lt hp Nat.one_pos⟩ * (x ⟨p.h - 1, Nat.sub_lt hp Nat.one_pos⟩) 0 := by
  simp [batteryPlanningObj, hp]

/-- Diagonal Hessian matrix of Equation (9) on `Fin p.h × Fin 3`, with diagonal entries `2 * lam`
on state coordinates and `2 * eps` on charge/discharge coordinates. -/
def batteryHessian (p : BatteryStorageParams) :
    Matrix (Fin p.h × Fin 3) (Fin p.h × Fin 3) ℝ :=
  Matrix.diagonal fun idx ↦ if idx.2 = 0 then 2 * p.lam else 2 * p.eps

/-- Linear cost vector of Equation (9) on `Fin p.h × Fin 3`. -/
def batteryGrad (p : BatteryStorageParams) (θHat : Fin p.h → ℝ) : Fin p.h × Fin 3 → ℝ :=
  fun idx ↦
    if idx.2 = 0 then
      -p.lam * p.cap +
        if h0 : 0 < p.h then
          if idx.1 = ⟨p.h - 1, Nat.sub_lt h0 Nat.one_pos⟩ then θHat idx.1 else 0
        else 0
    else if idx.2 = 1 then θHat idx.1
    else -θHat idx.1

/-- Whenever `0 < p.lam` and `0 < p.eps`, `batteryHessian p` is positive definite. -/
theorem batteryHessian_posDef (p : BatteryStorageParams) (hlam : 0 < p.lam) (heps : 0 < p.eps) :
    (batteryHessian p).PosDef := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [batteryHessian]
    · simp [batteryHessian, hij, Ne.symm hij]
  · obtain ⟨idx₀, hidx₀⟩ := Finsupp.support_nonempty_iff.mpr hv
    simp only [Finsupp.sum, star, batteryHessian, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq]
    refine Finset.sum_pos' (fun idx _ ↦ ?_) ⟨idx₀, hidx₀, ?_⟩
    · have hsq : 0 ≤ v idx ^ 2 := sq_nonneg (v idx)
      split_ifs <;> nlinarith
    · have hne : v idx₀ ≠ 0 := Finsupp.mem_support_iff.mp hidx₀
      have hsq : 0 < v idx₀ ^ 2 := sq_pos_of_ne_zero hne
      simp only [hidx₀, ↓reduceIte]
      split_ifs <;> nlinarith

/-- Exact identification of `batteryPlanningObj` with `Optimization.qpObj` up to the state-centering
constant `p.h * (p.lam * (p.cap / 2) ^ 2)`. -/
theorem batteryPlanningObj_eq_qpObj (p : BatteryStorageParams) (θHat : Fin p.h → ℝ)
    (x : Fin p.h → (Fin 3 → ℝ)) :
    batteryPlanningObj p θHat x =
      Optimization.qpObj (batteryHessian p) (batteryGrad p θHat) (Function.uncurry x) +
        (p.h : ℝ) * (p.lam * (p.cap / 2) ^ 2) := by
  rw [batteryPlanningObj_def, Optimization.qpObj_def]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, batteryHessian,
    Matrix.mulVec_diagonal, batteryGrad, Function.uncurry_apply_pair, Fin.isValue, ↓reduceIte,
    Fin.reduceEq]
  have hsum :
      ∑ i : Fin p.h,
        (θHat i * ((x i) 1 - (x i) 2) + p.lam * ((x i) 0 - p.cap / 2) ^ 2 +
          p.eps * ((x i) 1) ^ 2 + p.eps * ((x i) 2) ^ 2) =
      (∑ i : Fin p.h,
        ((-p.lam * p.cap) * (x i) 0 + θHat i * (x i) 1 + (-θHat i) * (x i) 2)) +
      (1 / 2 : ℝ) *
        (∑ i : Fin p.h,
          ((x i) 0 * ((2 * p.lam) * (x i) 0) + (x i) 1 * ((2 * p.eps) * (x i) 1) +
            (x i) 2 * ((2 * p.eps) * (x i) 2))) +
      (p.h : ℝ) * (p.lam * (p.cap / 2) ^ 2) := by
    rw [Finset.mul_sum]
    have hconst : (p.h : ℝ) * (p.lam * (p.cap / 2) ^ 2) =
        ∑ _ : Fin p.h, p.lam * (p.cap / 2) ^ 2 := by simp
    rw [hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  split_ifs with h0
  · let ilast : Fin p.h := ⟨p.h - 1, Nat.sub_lt h0 Nat.one_pos⟩
    have hterm :
        ∑ i : Fin p.h,
          ((-p.lam * p.cap + if i = ilast then θHat i else 0) * (x i) 0 +
            θHat i * (x i) 1 + (-θHat i) * (x i) 2) =
        (∑ i : Fin p.h,
          ((-p.lam * p.cap) * (x i) 0 + θHat i * (x i) 1 + (-θHat i) * (x i) 2)) +
          θHat ilast * (x ilast) 0 := by
      have hsplit :
          ∑ i : Fin p.h,
            ((-p.lam * p.cap + if i = ilast then θHat i else 0) * (x i) 0 +
              θHat i * (x i) 1 + (-θHat i) * (x i) 2) =
          (∑ i : Fin p.h,
            ((-p.lam * p.cap) * (x i) 0 + θHat i * (x i) 1 + (-θHat i) * (x i) 2)) +
            ∑ i : Fin p.h, (if i = ilast then θHat i * (x i) 0 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hsplit, Finset.sum_ite_eq' Finset.univ ilast (fun i ↦ θHat i * (x i) 0)]
      simp [ilast]
    rw [hterm]; ring
  · simp [add_assoc, add_comm]

/-- Continuity of `batteryPlanningObj p θHat` on `Fin p.h → (Fin 3 → ℝ)`. -/
theorem continuous_batteryPlanningObj (p : BatteryStorageParams) (θHat : Fin p.h → ℝ) :
    Continuous (batteryPlanningObj p θHat) := by
  unfold batteryPlanningObj
  have hcoord : ∀ (k : Fin p.h) (j : Fin 3),
      Continuous fun x : Fin p.h → (Fin 3 → ℝ) ↦ (x k) j :=
    fun k j ↦ (continuous_apply j).comp (continuous_apply k)
  refine (continuous_finsetSum _ fun i _ ↦ ?_).add ?_
  · exact (((continuous_const.mul ((hcoord i 1).sub (hcoord i 2))).add
      (continuous_const.mul (((hcoord i 0).sub continuous_const).pow 2))).add
      (continuous_const.mul ((hcoord i 1).pow 2))).add
      (continuous_const.mul ((hcoord i 2).pow 2))
  · split_ifs
    · exact continuous_const.mul (hcoord _ 0)
    · exact continuous_const

private lemma sq_affine_combo_lt {a b u v c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (huv : u ≠ v) :
    (a * u + b * v - c) ^ 2 < a * (u - c) ^ 2 + b * (v - c) ^ 2 := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hid : a * (u - c) ^ 2 + (1 - a) * (v - c) ^ 2 - (a * u + (1 - a) * v - c) ^ 2 =
      a * (1 - a) * (u - v) ^ 2 := by ring
  have hpos : 0 < a * (1 - a) * (u - v) ^ 2 := by
    have hsq : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
    positivity
  linarith

private lemma sq_affine_combo_le {a b u v c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (a * u + b * v - c) ^ 2 ≤ a * (u - c) ^ 2 + b * (v - c) ^ 2 := by
  by_cases huv : u = v
  · rw [huv, ← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
  · exact (sq_affine_combo_lt ha hb hab huv).le

/-- **Strict convexity of Equation (9)**: whenever `0 < p.lam` and `0 < p.eps`,
`batteryPlanningObj p θHat` is strictly convex on `Fin p.h → (Fin 3 → ℝ)`. -/
theorem strictConvexOn_batteryPlanningObj (p : BatteryStorageParams) (hlam : 0 < p.lam)
    (heps : 0 < p.eps) (θHat : Fin p.h → ℝ) :
    StrictConvexOn ℝ Set.univ (batteryPlanningObj p θHat) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
  have hcoord : ∃ j : Fin 3, (x i₀) j ≠ (y i₀) j := by
    by_contra hall; push Not at hall; exact hi₀ (funext hall)
  have hle_stage : ∀ i : Fin p.h,
      (θHat i * (a * (x i) 1 + b * (y i) 1 - (a * (x i) 2 + b * (y i) 2)) +
          p.lam * (a * (x i) 0 + b * (y i) 0 - p.cap / 2) ^ 2 +
          p.eps * (a * (x i) 1 + b * (y i) 1) ^ 2 +
          p.eps * (a * (x i) 2 + b * (y i) 2) ^ 2) ≤
        a * (θHat i * ((x i) 1 - (x i) 2) + p.lam * ((x i) 0 - p.cap / 2) ^ 2 +
              p.eps * ((x i) 1) ^ 2 + p.eps * ((x i) 2) ^ 2) +
          b * (θHat i * ((y i) 1 - (y i) 2) + p.lam * ((y i) 0 - p.cap / 2) ^ 2 +
              p.eps * ((y i) 1) ^ 2 + p.eps * ((y i) 2) ^ 2) := by
    intro i
    have h0 := sq_affine_combo_le (u := (x i) 0) (v := (y i) 0) (c := p.cap / 2) ha hb hab
    have h1 := sq_affine_combo_le (u := (x i) 1) (v := (y i) 1) (c := 0) ha hb hab
    have h2 := sq_affine_combo_le (u := (x i) 2) (v := (y i) 2) (c := 0) ha hb hab
    simp only [sub_zero] at h1 h2; nlinarith
  have hlt_stage :
      (θHat i₀ * (a * (x i₀) 1 + b * (y i₀) 1 - (a * (x i₀) 2 + b * (y i₀) 2)) +
          p.lam * (a * (x i₀) 0 + b * (y i₀) 0 - p.cap / 2) ^ 2 +
          p.eps * (a * (x i₀) 1 + b * (y i₀) 1) ^ 2 +
          p.eps * (a * (x i₀) 2 + b * (y i₀) 2) ^ 2) <
        a * (θHat i₀ * ((x i₀) 1 - (x i₀) 2) + p.lam * ((x i₀) 0 - p.cap / 2) ^ 2 +
              p.eps * ((x i₀) 1) ^ 2 + p.eps * ((x i₀) 2) ^ 2) +
          b * (θHat i₀ * ((y i₀) 1 - (y i₀) 2) + p.lam * ((y i₀) 0 - p.cap / 2) ^ 2 +
              p.eps * ((y i₀) 1) ^ 2 + p.eps * ((y i₀) 2) ^ 2) := by
    have h0le := sq_affine_combo_le (u := (x i₀) 0) (v := (y i₀) 0) (c := p.cap / 2) ha hb hab
    have h1le := sq_affine_combo_le (u := (x i₀) 1) (v := (y i₀) 1) (c := 0) ha hb hab
    have h2le := sq_affine_combo_le (u := (x i₀) 2) (v := (y i₀) 2) (c := 0) ha hb hab
    simp only [sub_zero] at h1le h2le
    rcases hcoord with ⟨j, hj⟩
    fin_cases j
    · change (x i₀) 0 ≠ (y i₀) 0 at hj
      have h0 := sq_affine_combo_lt (c := p.cap / 2) ha hb hab hj; nlinarith
    · change (x i₀) 1 ≠ (y i₀) 1 at hj
      have h1 := sq_affine_combo_lt (c := 0) ha hb hab hj; simp only [sub_zero] at h1; nlinarith
    · change (x i₀) 2 ≠ (y i₀) 2 at hj
      have h2 := sq_affine_combo_lt (c := 0) ha hb hab hj; simp only [sub_zero] at h2; nlinarith
  have hsum_lt :
      (∑ i : Fin p.h,
        (θHat i * (a * (x i) 1 + b * (y i) 1 - (a * (x i) 2 + b * (y i) 2)) +
          p.lam * (a * (x i) 0 + b * (y i) 0 - p.cap / 2) ^ 2 +
          p.eps * (a * (x i) 1 + b * (y i) 1) ^ 2 +
          p.eps * (a * (x i) 2 + b * (y i) 2) ^ 2)) <
      a * (∑ i : Fin p.h,
            (θHat i * ((x i) 1 - (x i) 2) + p.lam * ((x i) 0 - p.cap / 2) ^ 2 +
              p.eps * ((x i) 1) ^ 2 + p.eps * ((x i) 2) ^ 2)) +
        b * (∑ i : Fin p.h,
            (θHat i * ((y i) 1 - (y i) 2) + p.lam * ((y i) 0 - p.cap / 2) ^ 2 +
              p.eps * ((y i) 1) ^ 2 + p.eps * ((y i) 2) ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hle_stage i) ⟨i₀, Finset.mem_univ i₀, hlt_stage⟩
  simp only [batteryPlanningObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h0
  · linarith
  · exact absurd (Nat.pos_of_ne_zero (Fin.pos i₀).ne') h0

/-- **Existence and uniqueness of the optimal battery planning trajectory**: for every valid
parameter tuple `p`, every initial state `sInit ∈ [0, p.cap]`, and every forecast vector
`θHat : Fin p.h → ℝ`, `batteryPlanningObj p θHat` attains a unique global minimum on
`batteryFeasibleSet p sInit`. -/
theorem existsUnique_batteryPlanningOpt (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap) (θHat : Fin p.h → ℝ) :
    ∃! x : Fin p.h → (Fin 3 → ℝ),
      x ∈ batteryFeasibleSet p sInit ∧
        IsMinOn (batteryPlanningObj p θHat) (batteryFeasibleSet p sInit) x := by
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    (isCompact_batteryFeasibleSet p sInit).exists_isMinOn
      (nonempty_batteryFeasibleSet p hp hs) (continuous_batteryPlanningObj p θHat).continuousOn
  refine ⟨xStar, ⟨hxStar_mem, hxStar_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  by_contra hne
  have hm_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar ∈ batteryFeasibleSet p sInit :=
    convex_batteryFeasibleSet p sInit hy_mem hxStar_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt : batteryPlanningObj p θHat ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) <
      (1 / 2 : ℝ) * batteryPlanningObj p θHat y +
        (1 / 2 : ℝ) * batteryPlanningObj p θHat xStar := by
    simpa [smul_eq_mul] using
      (strictConvexOn_batteryPlanningObj p hp.2.1 hp.2.2.1 θHat).2
        (Set.mem_univ y) (Set.mem_univ xStar) hne
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have heq : batteryPlanningObj p θHat y = batteryPlanningObj p θHat xStar :=
    le_antisymm (hy_min hxStar_mem) (hxStar_min hy_mem)
  linarith [show batteryPlanningObj p θHat xStar ≤
    batteryPlanningObj p θHat ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar) from hxStar_min hm_mem]

/-- Unique optimal planning solution `x^*(sInit, θHat)` of the Section 4.1 battery storage
quadratic program (Equation (9)). -/
noncomputable def batteryOptSol (p : BatteryStorageParams) (sInit : ℝ) (θHat : Fin p.h → ℝ) :
    Fin p.h → (Fin 3 → ℝ) :=
  Classical.epsilon fun x ↦
    x ∈ batteryFeasibleSet p sInit ∧
      IsMinOn (batteryPlanningObj p θHat) (batteryFeasibleSet p sInit) x

/-- Primal feasibility of `batteryOptSol p sInit θHat` in `batteryFeasibleSet p sInit`. -/
theorem batteryOptSol_mem_feasibleSet (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap) (θHat : Fin p.h → ℝ) :
    batteryOptSol p sInit θHat ∈ batteryFeasibleSet p sInit :=
  (Classical.epsilon_spec (existsUnique_batteryPlanningOpt p hp hs θHat).exists).1

/-- Global optimality of `batteryOptSol p sInit θHat` on `batteryFeasibleSet p sInit`. -/
theorem isMinOn_batteryOptSol (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap) (θHat : Fin p.h → ℝ) :
    IsMinOn (batteryPlanningObj p θHat) (batteryFeasibleSet p sInit)
      (batteryOptSol p sInit θHat) :=
  (Classical.epsilon_spec (existsUnique_batteryPlanningOpt p hp hs θHat).exists).2

/-- Any feasible global minimizer of `batteryPlanningObj p θHat` equals `batteryOptSol`. -/
theorem eq_batteryOptSol_of_isMinOn (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap) (θHat : Fin p.h → ℝ)
    {x : Fin p.h → (Fin 3 → ℝ)} (hx_mem : x ∈ batteryFeasibleSet p sInit)
    (hx_min : IsMinOn (batteryPlanningObj p θHat) (batteryFeasibleSet p sInit) x) :
    x = batteryOptSol p sInit θHat :=
  (existsUnique_batteryPlanningOpt p hp hs θHat).unique ⟨hx_mem, hx_min⟩
    ⟨batteryOptSol_mem_feasibleSet p hp hs θHat, isMinOn_batteryOptSol p hp hs θHat⟩

end BatteryObjective

/-! ### 4. Closed-form `h = 1` interior optimality and intertemporal Fréchet sensitivity -/

section InteriorSensitivity

/-- Denominator $D = \epsilon + \lambda(\gamma^2 + 1) > 0$ of the single-stage (`h = 1`) interior
battery KKT linear system. -/
def batteryH1Denom (p : BatteryStorageParams) : ℝ :=
  p.eps + p.lam * (p.gamma ^ 2 + 1)

/-- Strict positivity of `batteryH1Denom p` whenever `0 < p.lam` and `0 < p.eps`. -/
theorem batteryH1Denom_pos (p : BatteryStorageParams) (hlam : 0 < p.lam) (heps : 0 < p.eps) :
    0 < batteryH1Denom p := by
  unfold batteryH1Denom; have hsq : 0 ≤ p.gamma ^ 2 := sq_nonneg p.gamma; nlinarith

/-- Closed-form interior optimal terminal stored energy $s_0^*(s_{-1}, \hat{\theta}_0)$ for
`h = 1`. -/
noncomputable def batteryH1InteriorState (p : BatteryStorageParams) (sInit θ : ℝ) : ℝ :=
  p.cap / 2 +
    (2 * p.eps * (sInit - p.cap / 2) - θ * (p.gamma ^ 2 + p.gamma + 2)) /
      (2 * batteryH1Denom p)

/-- Closed-form interior optimal charging decision $x_0^{in,*}(s_{-1}, \hat{\theta}_0)$ for
`h = 1`. -/
noncomputable def batteryH1InteriorCharge (p : BatteryStorageParams) (sInit θ : ℝ) : ℝ :=
  (θ * (p.lam * (p.gamma - 1) - p.eps * (1 + p.gamma)) -
      2 * p.eps * p.lam * p.gamma * (sInit - p.cap / 2)) /
    (2 * p.eps * batteryH1Denom p)

/-- Closed-form interior optimal discharging decision $x_0^{out,*}(s_{-1}, \hat{\theta}_0)$ for
`h = 1`. -/
noncomputable def batteryH1InteriorDischarge (p : BatteryStorageParams) (sInit θ : ℝ) : ℝ :=
  (θ * (2 * p.eps + p.lam * p.gamma * (p.gamma - 1)) +
      2 * p.eps * p.lam * (sInit - p.cap / 2)) /
    (2 * p.eps * batteryH1Denom p)

/-- Closed-form interior candidate trajectory `(s_0^*, x_0^{in,*}, x_0^{out,*})` for `h = 1`. -/
noncomputable def batteryH1InteriorCand (p : BatteryStorageParams) (sInit : ℝ)
    (θHat : Fin p.h → ℝ) : Fin p.h → (Fin 3 → ℝ) :=
  fun i ↦
    let θ := θHat ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    ![batteryH1InteriorState p sInit θ,
      batteryH1InteriorCharge p sInit θ,
      batteryH1InteriorDischarge p sInit θ]

/-- Strict interior regime predicate for `h = 1`: all six box inequality bounds
`0 < s_0^* < cap`, `0 < x_0^{in,*} < cIn`, and `0 < x_0^{out,*} < cOut` are strictly slack. -/
def IsBatteryH1Interior (p : BatteryStorageParams) (sInit θ : ℝ) : Prop :=
  batteryH1InteriorState p sInit θ ∈ Set.Ioo 0 p.cap ∧
    batteryH1InteriorCharge p sInit θ ∈ Set.Ioo 0 p.cIn ∧
    batteryH1InteriorDischarge p sInit θ ∈ Set.Ioo 0 p.cOut

private lemma batteryH1Interior_dynamics (p : BatteryStorageParams) (heps : p.eps ≠ 0)
    (hD : batteryH1Denom p ≠ 0) (sInit θ : ℝ) :
    batteryH1InteriorState p sInit θ =
      sInit + p.gamma * batteryH1InteriorCharge p sInit θ -
        batteryH1InteriorDischarge p sInit θ := by
  unfold batteryH1InteriorState batteryH1InteriorCharge
    batteryH1InteriorDischarge batteryH1Denom at *
  field_simp [heps, hD]; ring

private lemma batteryH1Interior_excess_obj (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    (hh : p.h = 1) (sInit : ℝ) (θHat : Fin p.h → ℝ)
    {y : Fin p.h → (Fin 3 → ℝ)} (hy : y ∈ batteryFeasibleSet p sInit) :
    batteryPlanningObj p θHat y -
        batteryPlanningObj p θHat (batteryH1InteriorCand p sInit θHat) =
      p.lam * ((y ⟨0, hh ▸ Nat.zero_lt_one⟩) 0 -
          batteryH1InteriorState p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) ^ 2 +
        p.eps * ((y ⟨0, hh ▸ Nat.zero_lt_one⟩) 1 -
          batteryH1InteriorCharge p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) ^ 2 +
        p.eps * ((y ⟨0, hh ▸ Nat.zero_lt_one⟩) 2 -
          batteryH1InteriorDischarge p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) ^ 2 := by
  let idx0 : Fin p.h := ⟨0, hh ▸ Nat.zero_lt_one⟩
  have huniv : (Finset.univ : Finset (Fin p.h)) = {idx0} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; simp [idx0]; omega
  have hlast : (⟨p.h - 1, Nat.sub_lt hp.1 Nat.one_pos⟩ : Fin p.h) = idx0 := by
    ext; simp [idx0]; omega
  have hy_dyn : (y idx0) 0 = sInit + p.gamma * (y idx0) 1 - (y idx0) 2 := by
    have h0 := (hy idx0).1
    have hprev : trajPrevState batteryStateProj sInit y idx0 = sInit := by
      rw [trajPrevState_def]; simp [idx0]
    rwa [hprev] at h0
  have heps : p.eps ≠ 0 := hp.2.2.1.ne'
  have hD : batteryH1Denom p ≠ 0 := (batteryH1Denom_pos p hp.2.1 hp.2.2.1).ne'
  have hcand_dyn := batteryH1Interior_dynamics p heps hD sInit (θHat idx0)
  rw [batteryPlanningObj_eq_of_pos p hp.1, batteryPlanningObj_eq_of_pos p hp.1, huniv, hlast]
  simp only [Finset.sum_singleton, batteryH1InteriorCand, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hy_dyn, hcand_dyn]
  unfold batteryH1InteriorState batteryH1InteriorCharge
    batteryH1InteriorDischarge batteryH1Denom at *
  field_simp [heps, hD]; ring

/-- When `p.h = 1` and `IsBatteryH1Interior` holds, `batteryH1InteriorCand p sInit θHat` belongs to
`batteryFeasibleSet p sInit`. -/
theorem batteryH1InteriorCand_mem_feasibleSet (p : BatteryStorageParams)
    (hp : IsValidBatteryParams p) (hh : p.h = 1) (sInit : ℝ) (θHat : Fin p.h → ℝ)
    (hint : IsBatteryH1Interior p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) :
    batteryH1InteriorCand p sInit θHat ∈ batteryFeasibleSet p sInit := by
  intro i
  have hi0 : i = ⟨0, hh ▸ Nat.zero_lt_one⟩ := by ext; simp; omega
  subst hi0
  have hprev : trajPrevState batteryStateProj sInit (batteryH1InteriorCand p sInit θHat)
      ⟨0, hh ▸ Nat.zero_lt_one⟩ = sInit := by rw [trajPrevState_def]; simp
  rw [hprev, mem_batteryStageSet_iff]
  simp only [batteryH1InteriorCand, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact ⟨batteryH1Interior_dynamics p hp.2.2.1.ne'
      (batteryH1Denom_pos p hp.2.1 hp.2.2.1).ne' sInit _,
    Set.Ioo_subset_Icc_self hint.1, Set.Ioo_subset_Icc_self hint.2.1,
    Set.Ioo_subset_Icc_self hint.2.2⟩

/-- **Exact closed-form interior solution for `h = 1`**: whenever `sInit ∈ [0, p.cap]` and all box
constraints are strictly slack (`IsBatteryH1Interior`), `batteryOptSol p sInit θHat` equals
`batteryH1InteriorCand p sInit θHat`. -/
theorem batteryOptSol_eq_batteryH1InteriorCand (p : BatteryStorageParams)
    (hp : IsValidBatteryParams p) (hh : p.h = 1) {sInit : ℝ} (hs : sInit ∈ Set.Icc 0 p.cap)
    (θHat : Fin p.h → ℝ)
    (hint : IsBatteryH1Interior p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) :
    batteryOptSol p sInit θHat = batteryH1InteriorCand p sInit θHat := by
  symm
  refine eq_batteryOptSol_of_isMinOn p hp hs θHat
    (batteryH1InteriorCand_mem_feasibleSet p hp hh sInit θHat hint) fun y hy ↦ ?_
  have hdiff := batteryH1Interior_excess_obj p hp hh sInit θHat hy
  have hnonneg :
      0 ≤ p.lam * ((y ⟨0, hh ▸ Nat.zero_lt_one⟩) 0 -
            batteryH1InteriorState p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) ^ 2 +
          p.eps * ((y ⟨0, hh ▸ Nat.zero_lt_one⟩) 1 -
            batteryH1InteriorCharge p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) ^ 2 +
          p.eps * ((y ⟨0, hh ▸ Nat.zero_lt_one⟩) 2 -
            batteryH1InteriorDischarge p sInit (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) ^ 2 := by
    have hlam := hp.2.1.le; have heps := hp.2.2.1.le; positivity
  exact sub_nonneg.mp (hdiff ▸ hnonneg)

/-- Explicit continuous linear Fréchet sensitivity operator
`∂x^*(s_{-1}, \hat{\theta}) / ∂s_{-1} : ℝ →L[ℝ] (Fin p.h → (Fin 3 → ℝ))` in the `h = 1`
interior regime, mapping `ds` to `ds • ![ε / D, -λγ / D, λ / D]`. -/
noncomputable def batteryH1InteriorDeriv (p : BatteryStorageParams) :
    ℝ →L[ℝ] (Fin p.h → (Fin 3 → ℝ)) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (fun _ ↦
      ![p.eps / batteryH1Denom p,
        -(p.lam * p.gamma) / batteryH1Denom p,
        p.lam / batteryH1Denom p])

private lemma hasFDerivAt_batteryH1InteriorCand (p : BatteryStorageParams)
    (hp : IsValidBatteryParams p) (s₀ : ℝ) (θHat : Fin p.h → ℝ) :
    HasFDerivAt (fun sInit ↦ batteryH1InteriorCand p sInit θHat)
      (batteryH1InteriorDeriv p) s₀ := by
  have heps : p.eps ≠ 0 := hp.2.2.1.ne'
  have hD : batteryH1Denom p ≠ 0 := (batteryH1Denom_pos p hp.2.1 hp.2.2.1).ne'
  have hlin : ∀ ds : ℝ,
      batteryH1InteriorCand p (s₀ + ds) θHat - batteryH1InteriorCand p s₀ θHat =
        batteryH1InteriorDeriv p ds := by
    intro ds
    ext i j
    simp only [Pi.sub_apply, batteryH1InteriorCand, batteryH1InteriorDeriv,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul]
    fin_cases j
    · change ![batteryH1InteriorState p (s₀ + ds) _, _, _] 0 -
        ![batteryH1InteriorState p s₀ _, _, _] 0 = ds * ![p.eps / batteryH1Denom p, _, _] 0
      simp only [Matrix.cons_val_zero]
      unfold batteryH1InteriorState batteryH1Denom at *; field_simp [hD]; ring
    · change ![_, batteryH1InteriorCharge p (s₀ + ds) _, _] 1 -
        ![_, batteryH1InteriorCharge p s₀ _, _] 1 =
          ds * ![_, -(p.lam * p.gamma) / batteryH1Denom p, _] 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      unfold batteryH1InteriorCharge batteryH1Denom at *; field_simp [heps, hD]; ring
    · change ![_, _, batteryH1InteriorDischarge p (s₀ + ds) _] 2 -
        ![_, _, batteryH1InteriorDischarge p s₀ _] 2 =
          ds * ![_, _, p.lam / batteryH1Denom p] 2
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      unfold batteryH1InteriorDischarge batteryH1Denom at *; field_simp [heps, hD]; ring
  have h0 : HasFDerivAt (fun _ : ℝ ↦ (0 : Fin p.h → (Fin 3 → ℝ))) 0 s₀ :=
    hasFDerivAt_const (𝕜 := ℝ) (0 : Fin p.h → (Fin 3 → ℝ)) s₀
  have hcongr :
      (fun ds : ℝ ↦
        batteryH1InteriorCand p (s₀ + ds) θHat - batteryH1InteriorCand p s₀ θHat -
          batteryH1InteriorDeriv p ds) =
      fun _ ↦ (0 : Fin p.h → (Fin 3 → ℝ)) := by
    ext ds; rw [hlin ds, sub_self]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h0 ⊢
  simp [hcongr]

/-- **Fréchet differentiability of `batteryOptSol` with respect to initial state `sInit`** in the
`h = 1` interior regime. -/
theorem hasFDerivAt_battery_h1_interior (p : BatteryStorageParams) (hp : IsValidBatteryParams p)
    (hh : p.h = 1) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 p.cap) (θHat : Fin p.h → ℝ)
    (hint : IsBatteryH1Interior p s₀ (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) :
    HasFDerivAt (fun sInit ↦ batteryOptSol p sInit θHat) (batteryH1InteriorDeriv p) s₀ := by
  let θ := θHat ⟨0, hh ▸ Nat.zero_lt_one⟩
  have hcont_s : Continuous fun sInit ↦ batteryH1InteriorState p sInit θ := by
    unfold batteryH1InteriorState
    exact continuous_const.add
      (((continuous_const.mul (continuous_id.sub continuous_const)).sub continuous_const).div_const
        _)
  have hcont_u : Continuous fun sInit ↦ batteryH1InteriorCharge p sInit θ := by
    unfold batteryH1InteriorCharge
    exact (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
  have hcont_v : Continuous fun sInit ↦ batteryH1InteriorDischarge p sInit θ := by
    unfold batteryH1InteriorDischarge
    exact (continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
  have hev : ∀ᶠ sInit in 𝓝 s₀,
      batteryOptSol p sInit θHat = batteryH1InteriorCand p sInit θHat := by
    have h1 : ∀ᶠ sInit in 𝓝 s₀, sInit ∈ Set.Ioo 0 p.cap := isOpen_Ioo.mem_nhds hs₀
    have h2 : ∀ᶠ sInit in 𝓝 s₀, batteryH1InteriorState p sInit θ ∈ Set.Ioo 0 p.cap :=
      (isOpen_Ioo.preimage hcont_s).mem_nhds hint.1
    have h3 : ∀ᶠ sInit in 𝓝 s₀, batteryH1InteriorCharge p sInit θ ∈ Set.Ioo 0 p.cIn :=
      (isOpen_Ioo.preimage hcont_u).mem_nhds hint.2.1
    have h4 : ∀ᶠ sInit in 𝓝 s₀, batteryH1InteriorDischarge p sInit θ ∈ Set.Ioo 0 p.cOut :=
      (isOpen_Ioo.preimage hcont_v).mem_nhds hint.2.2
    filter_upwards [h1, h2, h3, h4] with sInit hsInit hs1 hs2 hs3
    exact batteryOptSol_eq_batteryH1InteriorCand p hp hh (Set.Ioo_subset_Icc_self hsInit) θHat
      ⟨hs1, hs2, hs3⟩
  exact (hasFDerivAt_batteryH1InteriorCand p hp s₀ θHat).congr_of_eventuallyEq hev

/-- **Non-zero intertemporal state sensitivity**: in the `h = 1` interior regime, the Fréchet
derivative `fderiv ℝ (fun sInit ↦ batteryOptSol p sInit θHat) s₀` is strictly non-zero (with
state sensitivity `ε / D > 0`, charging sensitivity `-λγ / D < 0`, and discharging sensitivity
`λ / D > 0`). -/
theorem fderiv_battery_h1_interior_state_ne_zero (p : BatteryStorageParams)
    (hp : IsValidBatteryParams p) (hh : p.h = 1) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo 0 p.cap)
    (θHat : Fin p.h → ℝ)
    (hint : IsBatteryH1Interior p s₀ (θHat ⟨0, hh ▸ Nat.zero_lt_one⟩)) :
    fderiv ℝ (fun sInit ↦ batteryOptSol p sInit θHat) s₀ ≠ 0 := by
  rw [(hasFDerivAt_battery_h1_interior p hp hh hs₀ θHat hint).fderiv]
  intro hzero
  have hval : ((batteryH1InteriorDeriv p 1) ⟨0, hh ▸ Nat.zero_lt_one⟩) 0 = 0 := by
    rw [hzero]; rfl
  simp only [batteryH1InteriorDeriv, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, Pi.smul_apply, one_smul, Matrix.cons_val_zero] at hval
  have hpos : 0 < p.eps / batteryH1Denom p :=
    div_pos hp.2.2.1 (batteryH1Denom_pos p hp.2.1 hp.2.2.1)
  linarith

/-- Concrete rational witness (`s₀ = 3 / 5`, `θ̂₀ = -1 / 100`) demonstrating that the `h = 1`
interior regime and non-zero intertemporal state sensitivity hold on the Section 4.1 benchmark
parameters (`λ = 0.1`, `ε = 0.05`, `γ = 0.9`, `c^{in} = 0.5`, `c^{out} = 0.2`, `B = 1`). -/
theorem exists_battery_h1_interior_default_witness :
    let p : BatteryStorageParams := { batteryDefaultParams with h := 1 }
    let s₀ : ℝ := 3 / 5
    let θHat : Fin p.h → ℝ := fun _ ↦ -(1 / 100)
    IsValidBatteryParams p ∧ s₀ ∈ Set.Ioo 0 p.cap ∧
      IsBatteryH1Interior p s₀ (θHat ⟨0, Nat.zero_lt_one⟩) ∧
      fderiv ℝ (fun sInit ↦ batteryOptSol p sInit θHat) s₀ ≠ 0 := by
  dsimp only
  let p : BatteryStorageParams := { batteryDefaultParams with h := 1 }
  let s₀ : ℝ := 3 / 5
  let θHat : Fin p.h → ℝ := fun _ ↦ -(1 / 100)
  have hp : IsValidBatteryParams p := by
    norm_num [p, IsValidBatteryParams, batteryDefaultParams]
  have hs₀ : s₀ ∈ Set.Ioo 0 p.cap := by
    norm_num [s₀, p, batteryDefaultParams]
  have hint : IsBatteryH1Interior p s₀ (θHat ⟨0, Nat.zero_lt_one⟩) := by
    norm_num [IsBatteryH1Interior, batteryH1InteriorState, batteryH1InteriorCharge,
      batteryH1InteriorDischarge, batteryH1Denom, s₀, θHat, p, batteryDefaultParams]
  exact ⟨hp, hs₀, hint, fderiv_battery_h1_interior_state_ne_zero p hp rfl hs₀ θHat hint⟩

end InteriorSensitivity

end Papers.arxiv_2405_14719
