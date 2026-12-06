module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park,
   Gaofeng Pan, "3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS
   Channel", arXiv:2406.01313 (v1), https://arxiv.org/abs/2406.01313v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01313.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Papers.arxiv_2406_01313.LogRateConvexity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for `arXiv:2406.01313v1`

Formalizes under standard Lean axioms genuine-carrier counterexamples and structural refutations
for the compiled source discrepancies in *3D Trajectory Design for Energy-constrained Aerial CRNs
Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`).

## Main declarations

- `IsFeasibleP0Literal.vZ_pos_of_descent`, `IsFeasibleP0Literal.verPropPower_pos_of_descent`,
  `not_isFeasibleP0Literal_of_descent`, `table1DescentState`, `table1ReversalState`:
  refutations of literal kinematic equations `(10g)` and `(10k)`.
- `literalF2`, `literalF2_refutes_ineq_at_zero`, `literalF2_refutes_ineq`,
  `table1_literalF2_witness`: refutation of literal `F_2^{(κ)}[n]` in `(17b)`.
- `literalF3`, `literalF3_refutes_ineq`, `table1_literalF3_witness`: refutation of literal
  `F_{3,h}^{(κ)}[n]` in `(17c)`.
- `literalF7`, `arctan_div_lt_literalF7`, `arctan_div_le_literalF7`,
  `elevationAngle_le_of_literalF7_le`, `table1_literalF7_witness`: refutation of `(24b)` and
  validity of `(25b)`.
- `constraint15cSet`, `constraint15cSet_not_convex`, `table1_constraint15cSet_not_convex`:
  non-convexity of `(16c)` in `P_{3.2}`.
- `shared_xL_strict_gap_of_farther_user`, `table1_hover_shared_xL_strict_gap`,
  `shared_xL_surrogate_diverges_on_table1_values`, `table1_shared_xL_surrogate_diverges`:
  refutations of unindexed `x_L[n]` in `(19b)` and `(29)`–`(30)`.

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: `double.tex:471, 475, 586, 610, 611, 617, 618, 641, 646,
  686, 692, 722, 727, 735, 798, 806` and Table II.

## Formalization Notes

- Provides the six formal counterexample witnesses corresponding 1-to-1 to
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_01313

open Set

/-! ### 1. Literal Kinematic Equations `(10g)` and `(10k)` -/

/-- Under literal `(10k)` (`|z_B[n+1] - z_B[n]| = δ_t v_z[n]`), any descending slot
`z_B[n+1] < z_B[n]` forces strictly positive vertical velocity `0 < v_z[n]` when `0 < δ_t`. -/
theorem IsFeasibleP0Literal.vZ_pos_of_descent {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} (hdt : 0 < sys.deltaT) (h : IsFeasibleP0Literal sys s)
    {n : Fin sys.N} (hn : n.1 + 1 < sys.N) (hdesc : s.zB ⟨n.1 + 1, hn⟩ < s.zB n) :
    0 < s.vZ n := by
  have hpos : 0 < sys.deltaT * s.vZ n := by
    rw [← h.zB_step n hn]
    exact abs_pos.mpr (sub_ne_zero.mpr hdesc.ne)
  exact pos_of_mul_pos_right hpos hdt.le

/-- Under literal `(10k)`, any descending slot `z_B[n+1] < z_B[n]` forces strictly positive
vertical propulsion power `0 < P_{ver}(v_z[n])` when `0 < δ_t` and `0 < W`, contradicting the
zero-power descent law `P_{ver}(v_z) = 0` for `v_z ≤ 0`. -/
theorem IsFeasibleP0Literal.verPropPower_pos_of_descent {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} (hdt : 0 < sys.deltaT) (hw : 0 < sys.weight)
    (h : IsFeasibleP0Literal sys s) {n : Fin sys.N} (hn : n.1 + 1 < sys.N)
    (hdesc : s.zB ⟨n.1 + 1, hn⟩ < s.zB n) :
    0 < verPropPower sys (s.vZ n) := by
  have hv : 0 < s.vZ n := h.vZ_pos_of_descent hdt hn hdesc
  rw [verPropPower_of_pos sys hv]
  exact mul_pos hw hv

/-- Any trajectory satisfying repaired `(10k)` (`z_B[n+1] - z_B[n] = δ_t v_z[n]`) that descends
in at least one slot cannot satisfy literal `(10k)` (`|z_B[n+1] - z_B[n]| = δ_t v_z[n]`). -/
theorem not_isFeasibleP0Literal_of_descent {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} (hdt : 0 < sys.deltaT) (hfeas : IsFeasibleP0 sys s)
    {n : Fin sys.N} (hn : n.1 + 1 < sys.N) (hdesc : s.zB ⟨n.1 + 1, hn⟩ < s.zB n) :
    ¬ IsFeasibleP0Literal sys s := by
  intro hlit
  have hpos : 0 < sys.deltaT * s.vZ n := mul_pos hdt (hlit.vZ_pos_of_descent hdt hn hdesc)
  have hneg : sys.deltaT * s.vZ n < 0 := by
    rw [← hfeas.zB_step n hn]
    linarith
  linarith

private lemma table1_interference_le {s : CRNState table1Params.N 4}
    (hpB : ∀ n, s.pB n = (10 : ℝ)⁻¹ ^ 18) (hzB : ∀ n, 30 ≤ s.zB n)
    (n : Fin table1Params.N) :
    interferenceAtPU table1Params s n ≤ table1Params.gammaThresh := by
  rw [interferenceAtPU_def]
  set d := dist3D (s.zB n) (s.qB n) table1Params.wD
  have hd_ge : (30 : ℝ) ≤ d := le_trans (hzB n) (z_le_dist3D (by linarith [hzB n]) _ _)
  have hd_ge1 : (1 : ℝ) ≤ d := by linarith
  have halphaL : table1Params.alphaL = 11 / 5 := by rw [table1Params_def]
  have halphaN : table1Params.alphaN = 7 / 2 := by rw [table1Params_def]
  have hmu : table1Params.mu = (10 : ℝ)⁻¹ ^ 2 := by rw [table1Params_def]
  have hthresh_eq : table1Params.gammaThresh = (10 : ℝ) ^ (-(121 : ℝ) / 10) := by
    rw [table1Params_def]
  have h900_L : (900 : ℝ) ≤ d ^ table1Params.alphaL := by
    have h2 : (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
    have hexp : d ^ (2 : ℝ) ≤ d ^ table1Params.alphaL :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by rw [halphaL]; norm_num)
    exact h2.le.trans (hsq.trans hexp)
  have h900_N : (900 : ℝ) ≤ d ^ table1Params.alphaN := by
    have h2 : (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d ^ (2 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
    have hexp : d ^ (2 : ℝ) ≤ d ^ table1Params.alphaN :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1 (by rw [halphaN]; norm_num)
    exact h2.le.trans (hsq.trans hexp)
  have hpB_gamma : s.pB n * table1Params.gamma = (10 : ℝ)⁻¹ ^ 11 := by
    rw [hpB n, table1Params_gamma]
    norm_num
  have hL_le : s.pB n * table1Params.gamma / d ^ table1Params.alphaL ≤ (10 : ℝ)⁻¹ ^ 13 := by
    rw [hpB_gamma]
    calc (10 : ℝ)⁻¹ ^ 11 / d ^ table1Params.alphaL
        ≤ (10 : ℝ)⁻¹ ^ 11 / 900 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h900_L
      _ ≤ (10 : ℝ)⁻¹ ^ 13 := by norm_num
  have hN_le : s.pB n * table1Params.gamma * table1Params.mu / d ^ table1Params.alphaN ≤
      (10 : ℝ)⁻¹ ^ 13 := by
    rw [hpB_gamma, hmu]
    calc (10 : ℝ)⁻¹ ^ 11 * ((10 : ℝ)⁻¹ ^ 2) / d ^ table1Params.alphaN
        ≤ (10 : ℝ)⁻¹ ^ 11 * ((10 : ℝ)⁻¹ ^ 2) / 900 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h900_N
      _ ≤ (10 : ℝ)⁻¹ ^ 13 := by norm_num
  have hprobL : 0 ≤ losProb table1Params.a table1Params.b (s.thetaBD n) :=
    (losProb_pos table1Params_physical.a_pos.le).le
  have hprobN : 0 ≤ nlosProb table1Params.a table1Params.b (s.thetaBD n) :=
    nlosProb_nonneg table1Params_physical.a_pos.le
  have hcomb : losProb table1Params.a table1Params.b (s.thetaBD n) *
        (s.pB n * table1Params.gamma / d ^ table1Params.alphaL) +
      nlosProb table1Params.a table1Params.b (s.thetaBD n) *
        (s.pB n * table1Params.gamma * table1Params.mu / d ^ table1Params.alphaN) ≤
      (10 : ℝ)⁻¹ ^ 13 := by
    calc _ ≤ losProb table1Params.a table1Params.b (s.thetaBD n) * (10 : ℝ)⁻¹ ^ 13 +
            nlosProb table1Params.a table1Params.b (s.thetaBD n) * (10 : ℝ)⁻¹ ^ 13 :=
          add_le_add (mul_le_mul_of_nonneg_left hL_le hprobL)
            (mul_le_mul_of_nonneg_left hN_le hprobN)
      _ = (losProb table1Params.a table1Params.b (s.thetaBD n) +
            nlosProb table1Params.a table1Params.b (s.thetaBD n)) * (10 : ℝ)⁻¹ ^ 13 := by ring
      _ = (10 : ℝ)⁻¹ ^ 13 := by rw [losProb_add_nlosProb, one_mul]
  have hthresh : (10 : ℝ)⁻¹ ^ 13 ≤ table1Params.gammaThresh := by
    rw [hthresh_eq]
    have hpow : (10 : ℝ)⁻¹ ^ 13 = (10 : ℝ) ^ (-13 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), inv_pow]
      norm_num
    rw [hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  exact le_trans hcomb hthresh

/-- Table-II trajectory that hovers at `z_B = 30`, ascends to `31` in slot `0`, and descends
back to `30` in slot `1`, satisfying repaired `(10k)` with zero descent power while refuting
literal `(10k)`. -/
noncomputable def table1DescentState : CRNState table1Params.N 4 where
  alpha r _ := if r = 0 then 1 else 0
  pB _ := (10 : ℝ)⁻¹ ^ 18
  thetaBU r n := elevationAngle (if n.1 = 1 then 31 else 30) !₂[336, 187] (table1Params.wU r)
  thetaBD n := elevationAngle (if n.1 = 1 then 31 else 30) !₂[336, 187] table1Params.wD
  qB _ := !₂[336, 187]
  vXY _ := 0
  zB n := if n.1 = 1 then 31 else 30
  vZ n := if n.1 = 0 then 1 else if n.1 = 1 then -1 else 0

/-- Definitional characterization of `table1DescentState`. -/
theorem table1DescentState_def :
    table1DescentState =
      { alpha := fun r _ ↦ if r = 0 then 1 else 0
        pB := fun _ ↦ (10 : ℝ)⁻¹ ^ 18
        thetaBU := fun r n ↦
          elevationAngle (if n.1 = 1 then 31 else 30) !₂[336, 187] (table1Params.wU r)
        thetaBD := fun n ↦
          elevationAngle (if n.1 = 1 then 31 else 30) !₂[336, 187] table1Params.wD
        qB := fun _ ↦ !₂[336, 187]
        vXY := fun _ ↦ 0
        zB := fun n ↦ if n.1 = 1 then 31 else 30
        vZ := fun n ↦ if n.1 = 0 then 1 else if n.1 = 1 then -1 else 0 } := by
  rfl

/-- `table1DescentState` satisfies all repaired feasibility constraints `IsFeasibleP0 table1Params`,
while descending at slot `n = 1` with `v_z[1] = -1`. -/
theorem table1DescentState_feasible : IsFeasibleP0 table1Params table1DescentState := by
  have hpB_eq : ∀ n, table1DescentState.pB n = table1HoverState.pB n := fun n ↦ by
    rw [table1HoverState_def]; rfl
  have hvXY_eq : ∀ n, table1DescentState.vXY n = table1HoverState.vXY n := fun n ↦ by
    rw [table1HoverState_def]; rfl
  refine
    { pB_nonneg := fun n ↦ by rw [hpB_eq]; exact table1HoverState_feasible.pB_nonneg n
      pB_le_max := fun n ↦ by rw [hpB_eq]; exact table1HoverState_feasible.pB_le_max n
      pB_avg_le := by simp only [hpB_eq]; exact table1HoverState_feasible.pB_avg_le
      horPower_avg_le := by simp only [hvXY_eq]; exact table1HoverState_feasible.horPower_avg_le
      verPower_avg_le := by
        have hN_eq : table1Params.N = 70 := table1Params_N
        have hw : table1Params.weight = 100 := by rw [table1Params_def]
        have hpVer : table1Params.pVerAve = 265 := by rw [table1Params_def]
        let n0 : Fin table1Params.N := ⟨0, table1Params_physical.one_le_N⟩
        have hsum :
            ∑ n : Fin table1Params.N, verPropPower table1Params (table1DescentState.vZ n) =
              100 := by
          rw [Finset.sum_eq_single n0]
          · dsimp [table1DescentState, n0]
            rw [verPropPower_of_pos _ (by norm_num), hw, mul_one]
          · intro n _ hn
            have hn0 : n.1 ≠ 0 := fun hzero ↦ hn (Fin.ext hzero)
            have hv_le : table1DescentState.vZ n ≤ 0 := by
              dsimp [table1DescentState]
              split_ifs with h0 h1 <;> [exact absurd h0 hn0; norm_num; norm_num]
            exact verPropPower_of_nonpos _ hv_le
          · intro hmem
            exact absurd (Finset.mem_univ n0) hmem
        rw [hsum, hN_eq, hpVer]
        norm_num
      qB_periodic := fun _ ↦ rfl
      qB_step := fun _ _ ↦ by simp [table1DescentState]
      vXY_norm_le := fun n ↦ by rw [hvXY_eq]; exact table1HoverState_feasible.vXY_norm_le n
      vXY_accel_le := fun n hn ↦ by
        simp only [hvXY_eq]; exact table1HoverState_feasible.vXY_accel_le n hn
      zB_periodic := fun _ ↦ by simp [table1DescentState]
      zB_step := fun n _ ↦ by
        rw [table1Params_deltaT, one_mul]
        dsimp [table1DescentState]
        by_cases h0 : n.1 = 0
        · simp [h0]
          norm_num
        · by_cases h1 : n.1 = 1
          · simp [h1]
            norm_num
          · simp [h0, h1]
      vZ_abs_le := fun n ↦ by
        have hvZ : table1Params.vZMax = 10 := by rw [table1Params_def]
        rw [hvZ]
        dsimp [table1DescentState]
        split_ifs <;> norm_num
      zB_ge_hMin := fun n ↦ by
        have hhMin : table1Params.hMin = 30 := by rw [table1Params_def]
        rw [hhMin]
        dsimp [table1DescentState]
        split_ifs <;> norm_num
      zB_le_hMax := fun n ↦ by
        have hhMax : table1Params.hMax = 100 := by rw [table1Params_def]
        rw [hhMax]
        dsimp [table1DescentState]
        split_ifs <;> norm_num
      thetaBU_eq := fun _ _ ↦ rfl
      thetaBD_eq := fun _ ↦ rfl
      alpha_sum_le := fun _ ↦ by
        change ∑ r : Fin 4, (if r = 0 then (1 : ℝ) else 0) ≤ 1
        simp
      alpha_binary := fun r _ ↦ by
        change (if r = 0 then (1 : ℝ) else 0) = 0 ∨ (if r = 0 then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
      interference_le := table1_interference_le (fun _ ↦ rfl) fun n ↦ by
        dsimp [table1DescentState]; split_ifs <;> norm_num }

/-- `table1DescentState.qB` avoids all cognitive users and the primary user. -/
theorem table1DescentState_avoids_users :
    TrajAvoidsUsers table1Params table1DescentState.qB := by
  have hq : table1DescentState.qB = table1HoverState.qB := by
    ext n i
    rw [table1HoverState_def]
    rfl
  rw [hq]
  exact table1HoverState_avoids_users

/-- During the descending slot `n = 1` (`v_z[1] = -1`), vertical propulsion power vanishes. -/
theorem table1DescentState_verPropPower_descent :
    verPropPower table1Params (table1DescentState.vZ ⟨1, by rw [table1Params_N]; decide⟩) = 0 := by
  refine verPropPower_of_nonpos table1Params ?_
  dsimp [table1DescentState]
  norm_num

/-- `table1DescentState` violates literal `(10k)` (`double.tex:475`,
`IsFeasibleP0Literal table1Params`), proving literal `(10k)` rejects physically valid periodic
descending trajectories. -/
theorem table1DescentState_not_literal :
    ¬ IsFeasibleP0Literal table1Params table1DescentState := by
  let n1 : Fin table1Params.N := ⟨1, by rw [table1Params_N]; decide⟩
  have hn2 : n1.1 + 1 < table1Params.N := by dsimp [n1]; rw [table1Params_N]; decide
  have hdesc : table1DescentState.zB ⟨n1.1 + 1, hn2⟩ < table1DescentState.zB n1 := by
    dsimp [table1DescentState, n1]
    norm_num
  exact not_isFeasibleP0Literal_of_descent table1Params_physical.deltaT_pos
    table1DescentState_feasible hn2 hdesc

private lemma table1_horPropPower_le_of_norm_le_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : ‖v‖ ≤ 1) :
    horPropPower table1Params v ≤ 880 := by
  rw [horPropPower_def]
  have hp0 : table1Params.p0 = 80 := by rw [table1Params_def]
  have hp1 : table1Params.p1 = 89 := by rw [table1Params_def]
  have huTip : table1Params.uTip = 120 := by rw [table1Params_def]
  have hd0 : table1Params.d0 = 3 / 5 := by rw [table1Params_def]
  have hrho : table1Params.rhoAir = 49 / 40 := by rw [table1Params_def]
  have hs : table1Params.sRotor = 1 / 20 := by rw [table1Params_def]
  have ha : table1Params.aDisc = 1 / 2 := by rw [table1Params_def]
  have hv0 : table1Params.v0 = 4 := by rw [table1Params_def]
  rw [hp0, hp1, huTip, hd0, hrho, hs, ha, hv0]
  have hnorm_nn : 0 ≤ ‖v‖ := norm_nonneg v
  have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith
  have hcb : ‖v‖ ^ 3 ≤ 1 := by nlinarith
  have h4 : ‖v‖ ^ 4 ≤ 1 := by nlinarith
  have ht1 : (80 : ℝ) * (1 + 3 * ‖v‖ ^ 2 / (120 : ℝ) ^ 2) ≤ 160 := by linarith
  have ht2 : (1 / 2 : ℝ) * (3 / 5) * (49 / 40) * (1 / 20) * (1 / 2) * ‖v‖ ^ 3 ≤ 1 := by
    linarith
  have hinner_le : 1 + ‖v‖ ^ 4 / (4 * (4 : ℝ) ^ 4) ≤ 2 ^ 2 := by linarith
  have hsqrt1 : Real.sqrt (1 + ‖v‖ ^ 4 / (4 * (4 : ℝ) ^ 4)) ≤ 2 := by
    calc Real.sqrt (1 + ‖v‖ ^ 4 / (4 * (4 : ℝ) ^ 4))
        ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt hinner_le
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsub_le : Real.sqrt (1 + ‖v‖ ^ 4 / (4 * (4 : ℝ) ^ 4)) -
      ‖v‖ ^ 2 / (2 * (4 : ℝ) ^ 2) ≤ 2 ^ 2 := by
    have hnn : 0 ≤ ‖v‖ ^ 2 / (2 * (4 : ℝ) ^ 2) := by positivity
    linarith
  have hsqrt2 : Real.sqrt (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * (4 : ℝ) ^ 4)) -
      ‖v‖ ^ 2 / (2 * (4 : ℝ) ^ 2)) ≤ 2 := by
    calc Real.sqrt (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * (4 : ℝ) ^ 4)) -
          ‖v‖ ^ 2 / (2 * (4 : ℝ) ^ 2))
        ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt hsub_le
      _ = 2 := Real.sqrt_sq (by norm_num)
  linarith

/-- Table-II horizontal reversal trajectory `!₂[336, 187] → !₂[337, 187] → !₂[336, 187]`
while keeping velocity `!₂[1, 0]` in slots `0` and `1`: feasible under literal `(10g)`
(`‖q_B[n+1] - q_B[n]‖ = δ_t ‖v_{xy}[n]‖`), yet violating the signed kinematic update `(10g)`. -/
noncomputable def table1ReversalState : CRNState table1Params.N 4 where
  alpha r _ := if r = 0 then 1 else 0
  pB _ := (10 : ℝ)⁻¹ ^ 18
  thetaBU r n :=
    elevationAngle 30 (if n.1 = 1 then !₂[337, 187] else !₂[336, 187]) (table1Params.wU r)
  thetaBD n :=
    elevationAngle 30 (if n.1 = 1 then !₂[337, 187] else !₂[336, 187]) table1Params.wD
  qB n := if n.1 = 1 then !₂[337, 187] else !₂[336, 187]
  vXY n := if n.1 = 0 ∨ n.1 = 1 then !₂[1, 0] else 0
  zB _ := 30
  vZ _ := 0

/-- Definitional characterization of `table1ReversalState`. -/
theorem table1ReversalState_def :
    table1ReversalState =
      { alpha := fun r _ ↦ if r = 0 then 1 else 0
        pB := fun _ ↦ (10 : ℝ)⁻¹ ^ 18
        thetaBU := fun r n ↦
          elevationAngle 30 (if n.1 = 1 then !₂[337, 187] else !₂[336, 187]) (table1Params.wU r)
        thetaBD := fun n ↦
          elevationAngle 30 (if n.1 = 1 then !₂[337, 187] else !₂[336, 187]) table1Params.wD
        qB := fun n ↦ if n.1 = 1 then !₂[337, 187] else !₂[336, 187]
        vXY := fun n ↦ if n.1 = 0 ∨ n.1 = 1 then !₂[1, 0] else 0
        zB := fun _ ↦ 30
        vZ := fun _ ↦ 0 } := by
  rfl

/-- `table1ReversalState` satisfies literal `IsFeasibleP0Literal table1Params`, admitting an
instantaneous direction reversal with zero acceleration at slot `0`. -/
theorem table1ReversalState_literal_feasible :
    IsFeasibleP0Literal table1Params table1ReversalState := by
  have hpB_eq : ∀ n, table1ReversalState.pB n = table1HoverState.pB n := fun n ↦ by
    rw [table1HoverState_def]; rfl
  have hnorm_e1 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hv_norm_le1 : ∀ n, ‖table1ReversalState.vXY n‖ ≤ 1 := fun n ↦ by
    dsimp [table1ReversalState]
    split_ifs <;> simp [hnorm_e1]
  have hdiff01 : (!₂[337, 187] : EuclideanSpace ℝ (Fin 2)) - !₂[336, 187] = !₂[1, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  have hdiff10 : (!₂[336, 187] : EuclideanSpace ℝ (Fin 2)) - !₂[337, 187] = -!₂[1, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  refine
    { pB_nonneg := fun n ↦ by rw [hpB_eq]; exact table1HoverState_feasible.pB_nonneg n
      pB_le_max := fun n ↦ by rw [hpB_eq]; exact table1HoverState_feasible.pB_le_max n
      pB_avg_le := by simp only [hpB_eq]; exact table1HoverState_feasible.pB_avg_le
      horPower_avg_le := by
        have hN_pos : (0 : ℝ) < table1Params.N := table1Params_physical.N_pos_real
        have hpHor : table1Params.pHorAve = 880 := by rw [table1Params_def]
        rw [hpHor]
        calc (∑ n : Fin table1Params.N, horPropPower table1Params (table1ReversalState.vXY n)) /
              table1Params.N
            ≤ (∑ _ : Fin table1Params.N, (880 : ℝ)) / table1Params.N :=
              div_le_div_of_nonneg_right
                (Finset.sum_le_sum fun n _ ↦ table1_horPropPower_le_of_norm_le_one (hv_norm_le1 n))
                hN_pos.le
          _ = (table1Params.N * (880 : ℝ)) / table1Params.N := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = 880 := by field_simp [hN_pos.ne']
      verPower_avg_le := by
        change (∑ _ : Fin table1Params.N, verPropPower table1Params 0) / table1Params.N ≤
          table1Params.pVerAve
        have hpVer : table1Params.pVerAve = 265 := by rw [table1Params_def]
        rw [hpVer, verPropPower_zero]
        simp
      qB_periodic := fun _ ↦ by simp [table1ReversalState]
      qB_step := fun n _ ↦ by
        rw [table1Params_deltaT, one_mul]
        dsimp [table1ReversalState]
        by_cases h0 : n.1 = 0
        · simp [h0, hdiff01]
        · by_cases h1 : n.1 = 1
          · simp [h1, hdiff10]
          · simp [h0, h1]
      vXY_norm_le := fun n ↦ by
        have hvMax : table1Params.vMax = 25 := by rw [table1Params_def]
        rw [hvMax]
        linarith [hv_norm_le1 n]
      vXY_accel_le := fun n _ ↦ by
        rw [table1Params_deltaT, one_mul]
        have haMax : table1Params.aMax = 6 := by rw [table1Params_def]
        rw [haMax]
        dsimp [table1ReversalState]
        by_cases h0 : n.1 = 0
        · simp [h0]
        · by_cases h1 : n.1 = 1
          · simp [h1, hnorm_e1]
          · simp [h0, h1]
      zB_periodic := fun _ ↦ rfl
      zB_step := fun _ _ ↦ by simp [table1ReversalState]
      vZ_abs_le := fun _ ↦ by
        have hvZ : table1Params.vZMax = 10 := by rw [table1Params_def]
        rw [hvZ]
        change |(0 : ℝ)| ≤ 10
        norm_num
      zB_ge_hMin := fun _ ↦ by
        have hhMin : table1Params.hMin = 30 := by rw [table1Params_def]
        rw [hhMin]
        change (30 : ℝ) ≤ 30
        norm_num
      zB_le_hMax := fun _ ↦ by
        have hhMax : table1Params.hMax = 100 := by rw [table1Params_def]
        rw [hhMax]
        change (30 : ℝ) ≤ 100
        norm_num
      thetaBU_eq := fun _ _ ↦ rfl
      thetaBD_eq := fun _ ↦ rfl
      alpha_sum_le := fun _ ↦ by
        change ∑ r : Fin 4, (if r = 0 then (1 : ℝ) else 0) ≤ 1
        simp
      alpha_binary := fun r _ ↦ by
        change (if r = 0 then (1 : ℝ) else 0) = 0 ∨ (if r = 0 then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
      interference_le := table1_interference_le (fun _ ↦ rfl) fun _ ↦ by
        dsimp [table1ReversalState]; norm_num }

/-- `table1ReversalState.qB` avoids all cognitive users and the primary user. -/
theorem table1ReversalState_avoids_users :
    TrajAvoidsUsers table1Params table1ReversalState.qB := by
  have hwU : table1Params.wU = ![!₂[162, 23], !₂[112, 301], !₂[332, 50], !₂[298, 381]] := by
    rw [table1Params_def]
  have hwD : table1Params.wD = !₂[200, 360] := by rw [table1Params_def]
  rw [TrajAvoidsUsers_iff]
  refine ⟨fun n r heq ↦ ?_, fun n heq ↦ ?_⟩
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    dsimp [table1ReversalState] at h0
    rw [hwU] at h0
    split_ifs at h0 <;> fin_cases r <;> dsimp at h0 <;> norm_num at h0
  · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    dsimp [table1ReversalState] at h0
    rw [hwD] at h0
    split_ifs at h0 <;> dsimp at h0 <;> norm_num at h0

/-- At slot `n = 1`, `table1ReversalState` violates the signed horizontal update `(10g)`. -/
theorem table1ReversalState_step1_ne :
    table1ReversalState.qB ⟨2, by rw [table1Params_N]; decide⟩ -
        table1ReversalState.qB ⟨1, by rw [table1Params_N]; decide⟩ ≠
      table1Params.deltaT • table1ReversalState.vXY ⟨1, by rw [table1Params_N]; decide⟩ := by
  intro heq
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  rw [table1Params_deltaT, one_smul] at h0
  dsimp [table1ReversalState] at h0
  norm_num at h0

/-- `table1ReversalState` fails repaired feasibility `IsFeasibleP0 table1Params` despite
satisfying literal `IsFeasibleP0Literal table1Params`. -/
theorem table1ReversalState_not_feasible :
    ¬ IsFeasibleP0 table1Params table1ReversalState := by
  intro hfeas
  let n1 : Fin table1Params.N := ⟨1, by rw [table1Params_N]; decide⟩
  have hn2 : n1.1 + 1 < table1Params.N := by dsimp [n1]; rw [table1Params_N]; decide
  exact table1ReversalState_step1_ne (hfeas.qB_step n1 hn2)

/-! ### 2. Sign Error in `F_2^{(κ)}[n]` (Eq. `(17b)`) -/

/-- Literal surrogate `F_2^{(κ)}[n]` from `double.tex:617`, containing the sign error `-b` in the
linear term's exponential factor. -/
noncomputable def literalF2 (b phi0 phi : ℝ) : ℝ :=
  Real.exp (b * phi0) + b * Real.exp (-b * phi0) * (phi - phi0)

/-- Definitional unfolding of `literalF2`. -/
theorem literalF2_def (b phi0 phi : ℝ) :
    literalF2 b phi0 phi =
      Real.exp (b * phi0) + b * Real.exp (-b * phi0) * (phi - phi0) := by
  rfl

/-- `literalF2` agrees with `exp(b * φ₀)` at `φ = φ₀`. -/
@[simp]
theorem literalF2_self (b phi0 : ℝ) :
    literalF2 b phi0 phi0 = Real.exp (b * phi0) := by
  simp [literalF2_def]

/-- For any `0 < b` and `φ₀ ≠ 0`, `literalF2` strictly exceeds `exp (b * 0)` at `φ = 0`,
refuting `(17b)` (`exp (b * φ) ≥ F_2^{(κ)}`). -/
theorem literalF2_refutes_ineq_at_zero {b phi0 : ℝ} (hb : 0 < b) (hphi0 : phi0 ≠ 0) :
    Real.exp (b * 0) < literalF2 b phi0 0 := by
  rw [mul_zero, Real.exp_zero, literalF2_def, zero_sub]
  rcases lt_or_gt_of_ne hphi0 with hneg | hpos
  · set u := -(b * phi0)
    have hu : 0 < u := by dsimp [u]; nlinarith
    have hexp1 : 1 - u < Real.exp (-u) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
      linarith
    have hexp2 : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
    have hu_lt : u < u * Real.exp u := by nlinarith
    have hEq : Real.exp (b * phi0) + b * Real.exp (-b * phi0) * (-phi0) =
        Real.exp (-u) + u * Real.exp u := by
      have h1 : b * phi0 = -u := by dsimp [u]; ring
      have h2 : -b * phi0 = u := by dsimp [u]; ring
      rw [h1, h2]
      ring
    rw [hEq]
    linarith
  · set t := b * phi0
    have ht : 0 < t := mul_pos hb hpos
    have hexp1 : t + 1 < Real.exp t := Real.add_one_lt_exp ht.ne'
    have hexp2 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have hmul : (1 + t) * Real.exp t < Real.exp t * Real.exp t :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos t)
    have ht_lt : t < t * Real.exp t := by nlinarith
    have hprod : Real.exp t + t < Real.exp t * Real.exp t := by linarith
    have hdiv := mul_lt_mul_of_pos_right hprod (Real.exp_pos (-t))
    have hcancel1 : (Real.exp t + t) * Real.exp (-t) = 1 + t * Real.exp (-t) := by
      have hid : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [show (Real.exp t + t) * Real.exp (-t) =
        Real.exp t * Real.exp (-t) + t * Real.exp (-t) by ring]
    have hcancel2 : Real.exp t * Real.exp t * Real.exp (-t) = Real.exp t := by
      have hid : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp t * Real.exp t * Real.exp (-t)
          = Real.exp t * (Real.exp t * Real.exp (-t)) := by ring
        _ = Real.exp t := by rw [hid, mul_one]
    rw [hcancel1, hcancel2] at hdiv
    have hEq : Real.exp (b * phi0) + b * Real.exp (-b * phi0) * (-phi0) =
        Real.exp t - t * Real.exp (-t) := by
      have h1 : b * phi0 = t := rfl
      have h2 : -b * phi0 = -t := by dsimp [t]; ring
      rw [h1, h2]
      ring
    rw [hEq]
    linarith

/-- For any `0 < b` and `φ₀ ≠ 0`, there exists `φ` refuting literal `(17b)`. -/
theorem literalF2_refutes_ineq {b phi0 : ℝ} (hb : 0 < b) (hphi0 : phi0 ≠ 0) :
    ∃ phi : ℝ, Real.exp (b * phi) < literalF2 b phi0 phi :=
  ⟨0, literalF2_refutes_ineq_at_zero hb hphi0⟩

/-- Concrete Table-II witness refuting literal `(17b)` for `table1Params.b` at `φ₀ = 10`,
`φ = 0`. -/
theorem table1_literalF2_witness :
    Real.exp (table1Params.b * 0) < literalF2 table1Params.b 10 0 :=
  literalF2_refutes_ineq_at_zero table1Params_physical.b_pos (by norm_num)

/-! ### 3. Stray `+` in `F_{3,h}^{(κ)}[n]` (Eq. `(17c)`) -/

/-- Literal surrogate `F_{3,h}^{(κ)}[n]` from `double.tex:618`, containing the stray `+` sign
between `α_h (d^{(κ)})^{α_h - 2}` and `(q_B^{(κ)} - w)ᵀ (q_B - q_B^{(κ)})`. -/
noncomputable def literalF3 (alpha : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (q0 q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist3D z q0 w ^ alpha + alpha * dist3D z q0 w ^ (alpha - 2) +
    inner ℝ (q0 - w) (q - q0)

/-- Definitional unfolding of `literalF3`. -/
theorem literalF3_def (alpha : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (q0 q : EuclideanSpace ℝ (Fin 2)) :
    literalF3 alpha w z q0 q =
      dist3D z q0 w ^ alpha + alpha * dist3D z q0 w ^ (alpha - 2) +
        inner ℝ (q0 - w) (q - q0) := by
  rfl

/-- For any `0 < α` and `0 < z`, `literalF3` violates `(17c)` at the expansion point `q = q₀`. -/
theorem literalF3_refutes_ineq {alpha : ℝ} (halpha : 0 < alpha) (w : EuclideanSpace ℝ (Fin 2))
    {z : ℝ} (hz : 0 < z) (q0 : EuclideanSpace ℝ (Fin 2)) :
    (‖q0 - w‖ ^ 2 + z ^ 2) ^ (alpha / 2) < literalF3 alpha w z q0 q0 := by
  rw [literalF3_def, sub_self, inner_zero_right, add_zero]
  have hd_pos : 0 < dist3D z q0 w := dist3D_pos_of_z_pos hz q0 w
  have hpow : dist3D z q0 w ^ alpha = (‖q0 - w‖ ^ 2 + z ^ 2) ^ (alpha / 2) := by
    rw [dist3D_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), add_comm (z ^ 2)]
    congr 1
    ring
  have herr : 0 < alpha * dist3D z q0 w ^ (alpha - 2) :=
    mul_pos halpha (Real.rpow_pos_of_pos hd_pos _)
  linarith

/-- Concrete Table-II witness refuting `(17c)` for `table1Params.alphaL` at
`table1HoverState` (`n = 0`). -/
theorem table1_literalF3_witness :
    (‖table1HoverState.qB ⟨0, table1Params_physical.one_le_N⟩ - table1Params.wD‖ ^ 2 +
        table1HoverState.zB ⟨0, table1Params_physical.one_le_N⟩ ^ 2) ^
        (table1Params.alphaL / 2) <
      literalF3 table1Params.alphaL table1Params.wD
        (table1HoverState.zB ⟨0, table1Params_physical.one_le_N⟩)
        (table1HoverState.qB ⟨0, table1Params_physical.one_le_N⟩)
        (table1HoverState.qB ⟨0, table1Params_physical.one_le_N⟩) :=
  literalF3_refutes_ineq table1Params_physical.alphaL_pos table1Params.wD
    (lt_of_lt_of_le table1Params_physical.hMin_pos
      (table1HoverState_feasible.zB_ge_hMin ⟨0, table1Params_physical.one_le_N⟩))
    (table1HoverState.qB ⟨0, table1Params_physical.one_le_N⟩)

/-! ### 4. Reversed Inequality `(24b)` for `F_7^{(κ)}[n]` -/

/-- Surrogate `F_7^{(κ)}[n]` from `double.tex:727`, the first-order Taylor tangent of the concave
function `z ↦ arctan(z / r)` at `z₀`. -/
noncomputable def literalF7 (r z0 z : ℝ) : ℝ :=
  Real.arctan (z0 / r) + r * (z - z0) / (r ^ 2 + z0 ^ 2)

/-- Definitional unfolding of `literalF7`. -/
theorem literalF7_def (r z0 z : ℝ) :
    literalF7 r z0 z = Real.arctan (z0 / r) + r * (z - z0) / (r ^ 2 + z0 ^ 2) := by
  rfl

/-- `literalF7` agrees with `arctan (z₀ / r)` at `z = z₀`. -/
@[simp]
theorem literalF7_self (r z0 : ℝ) : literalF7 r z0 z0 = Real.arctan (z0 / r) := by
  simp [literalF7_def]

private lemma hasDerivAt_literalF7_sub_arctan {r z0 : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ literalF7 r z0 x - Real.arctan (x / r))
      (r * (t ^ 2 - z0 ^ 2) / ((r ^ 2 + z0 ^ 2) * (r ^ 2 + t ^ 2))) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ literalF7 r z0 x) (r / (r ^ 2 + z0 ^ 2)) t := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - z0) 1 t := (hasDerivAt_id t).sub_const z0
    have hmul := (hsub.const_mul (r / (r ^ 2 + z0 ^ 2))).const_add (Real.arctan (z0 / r))
    convert hmul using 1
    · ext x
      rw [literalF7_def]
      ring
    · ring
  have harc : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / r)) (r / (r ^ 2 + t ^ 2)) t := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / r) r⁻¹ t := by
      simpa using (hasDerivAt_id t).div_const r
    have h := hdiv.arctan
    convert h using 1
    have hden : r ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp [hr.ne']
  have hsub := hlin.sub harc
  convert hsub using 1
  have h1 : r ^ 2 + z0 ^ 2 ≠ 0 := by positivity
  have h2 : r ^ 2 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- For `0 < r`, `0 < z₀`, `0 ≤ z`, and `z ≠ z₀`, `arctan (z / r)` lies strictly below `literalF7`,
refuting `(24b)` (`double.tex:722`, `arctan (z / r) ≥ F_7^{(κ)}`). -/
theorem arctan_div_lt_literalF7 {r z0 z : ℝ} (hr : 0 < r) (hz0 : 0 < z0) (hz : 0 ≤ z)
    (hne : z ≠ z0) :
    Real.arctan (z / r) < literalF7 r z0 z := by
  set g : ℝ → ℝ := fun x ↦ literalF7 r z0 x - Real.arctan (x / r)
  have hg_z0 : g z0 = 0 := by simp [g]
  have hg_cont : Continuous g := by
    refine Continuous.sub ?_ (Real.continuous_arctan.comp (continuous_id.div_const r))
    change Continuous (fun x : ℝ ↦ Real.arctan (z0 / r) + r * (x - z0) / (r ^ 2 + z0 ^ 2))
    continuity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : StrictAntiOn g (Icc z z0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc z z0) hg_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have ht_pos : 0 < t := lt_of_le_of_lt hz ht.1
      rw [(hasDerivAt_literalF7_sub_arctan hr t).deriv]
      have hnum : r * (t ^ 2 - z0 ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hr (by nlinarith [ht.2])
      have hden : 0 < (r ^ 2 + z0 ^ 2) * (r ^ 2 + t ^ 2) := by positivity
      exact div_neg_of_neg_of_pos hnum hden
    have hlt_g : g z0 < g z :=
      hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    dsimp [g] at hlt_g hg_z0
    linarith
  · have hmono : StrictMonoOn g (Icc z0 z) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc z0 z) hg_cont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_literalF7_sub_arctan hr t).deriv]
      have hnum : 0 < r * (t ^ 2 - z0 ^ 2) := mul_pos hr (by nlinarith [ht.1])
      have hden : 0 < (r ^ 2 + z0 ^ 2) * (r ^ 2 + t ^ 2) := by positivity
      exact div_pos hnum hden
    have hlt_g : g z0 < g z :=
      hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    dsimp [g] at hlt_g hg_z0
    linarith

/-- Non-strict valid bound `arctan (z / r) ≤ literalF7 r z0 z` for `0 < r`, `0 < z₀`, `0 ≤ z`. -/
theorem arctan_div_le_literalF7 {r z0 z : ℝ} (hr : 0 < r) (hz0 : 0 < z0) (hz : 0 ≤ z) :
    Real.arctan (z / r) ≤ literalF7 r z0 z := by
  by_cases hne : z = z0
  · subst hne; simp
  · exact (arctan_div_lt_literalF7 hr hz0 hz hne).le

/-- Soundness of `(25b)`: `θ ≥ (180 / π) F_7^{(κ)}` implies `(16c)`. -/
theorem elevationAngle_le_of_literalF7_le {q w : EuclideanSpace ℝ (Fin 2)} (hq : q ≠ w)
    {z0 z theta : ℝ} (hz0 : 0 < z0) (hz : 0 ≤ z)
    (h24b : (180 / Real.pi) * literalF7 ‖q - w‖ z0 z ≤ theta) :
    elevationAngle z q w ≤ theta := by
  have hr : 0 < ‖q - w‖ := norm_sub_pos_iff.mpr hq
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  rw [elevationAngle_def]
  exact le_trans (mul_le_mul_of_nonneg_left (arctan_div_le_literalF7 hr hz0 hz) hpi) h24b

/-- Concrete Table-II witness refuting `(24b)` for `r = ‖q_B[0] - w_D‖`,
`z₀ = 30`, `z = 60`. -/
theorem table1_literalF7_witness :
    let r := ‖table1HoverState.qB ⟨0, table1Params_physical.one_le_N⟩ - table1Params.wD‖
    Real.arctan (60 / r) < literalF7 r 30 60 := by
  intro r
  have hr : 0 < r :=
    norm_sub_pos_iff.mpr
      (table1HoverState_avoids_users.ne_wD ⟨0, table1Params_physical.one_le_N⟩)
  exact arctan_div_lt_literalF7 hr (by norm_num) (by norm_num) (by norm_num)

/-! ### 5. Non-Convexity of Constraint `(16c)` in `P_{3.2}` -/

/-- Epigraph-like constraint set `{(q_B, θ_{BD}) | (180 / π) arctan(z / ‖q_B - w‖) ≤ θ_{BD}}` of
`(16c)` at fixed altitude `z`. -/
def constraint15cSet (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {p | elevationAngle z p.1 w ≤ p.2}

/-- Definitional unfolding of `constraint15cSet`. -/
theorem constraint15cSet_def (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    constraint15cSet z w = {p : EuclideanSpace ℝ (Fin 2) × ℝ | elevationAngle z p.1 w ≤ p.2} := by
  rfl

/-- Membership characterization for `constraint15cSet`. -/
@[simp, grind =]
theorem mem_constraint15cSet_iff (z : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    p ∈ constraint15cSet z w ↔ elevationAngle z p.1 w ≤ p.2 := by
  rfl

/-- For any altitude `0 < z` and any primary-user location `w`, `constraint15cSet z w` is not
convex, refuting `double.tex:692` that `P_{3.2}` with `(16c)` is a convex problem. -/
theorem constraint15cSet_not_convex {z : ℝ} (hz : 0 < z) (w : EuclideanSpace ℝ (Fin 2)) :
    ¬ Convex ℝ (constraint15cSet z w) := by
  intro hconv
  let q1 : EuclideanSpace ℝ (Fin 2) := w + !₂[z, z]
  let q2 : EuclideanSpace ℝ (Fin 2) := w + !₂[z, -z]
  let theta : ℝ := elevationAngle z q1 w
  have hmem1 : (q1, theta) ∈ constraint15cSet z w :=
    (mem_constraint15cSet_iff z w (q1, theta)).mpr le_rfl
  have hnorm_eq : ‖q2 - w‖ = ‖q1 - w‖ := by
    have h1 : q1 - w = !₂[z, z] := add_sub_cancel_left w !₂[z, z]
    have h2 : q2 - w = !₂[z, -z] := add_sub_cancel_left w !₂[z, -z]
    rw [h1, h2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp
  have hmem2 : (q2, theta) ∈ constraint15cSet z w := by
    rw [mem_constraint15cSet_iff]
    dsimp [theta]
    rw [elevationAngle_def, elevationAngle_def, hnorm_eq]
  have hmid := hconv hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [mem_constraint15cSet_iff] at hmid
  have hfst : (1 / 2 : ℝ) • q1 + (1 / 2 : ℝ) • q2 - w = !₂[z, 0] := by
    ext i
    fin_cases i <;> simp [q1, q2] <;> ring
  have hsnd : ((1 / 2 : ℝ) • (q1, theta) + (1 / 2 : ℝ) • (q2, theta)).2 = theta := by
    simp [smul_eq_mul]
    ring
  have hmid_norm : ‖(1 / 2 : ℝ) • q1 + (1 / 2 : ℝ) • q2 - w‖ = z := by
    rw [hfst, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq hz.le]
  have hq1_norm_sq : ‖q1 - w‖ ^ 2 = 2 * z ^ 2 := by
    have h1 : q1 - w = !₂[z, z] := add_sub_cancel_left w !₂[z, z]
    rw [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    ring
  have hnorm_lt : z < ‖q1 - w‖ := by
    have hsq : z ^ 2 < ‖q1 - w‖ ^ 2 := by
      rw [hq1_norm_sq]
      nlinarith [sq_pos_of_pos hz]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  have hdiv_lt : z / ‖q1 - w‖ < z / z :=
    div_lt_div_of_pos_left hz hz hnorm_lt
  have harc_lt : Real.arctan (z / ‖q1 - w‖) < Real.arctan (z / z) :=
    Real.arctan_strictMono hdiv_lt
  have hpi : 0 < 180 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have helev_lt : theta < elevationAngle z
      ((1 / 2 : ℝ) • (q1, theta) + (1 / 2 : ℝ) • (q2, theta)).1 w := by
    dsimp [theta]
    rw [elevationAngle_def, elevationAngle_def, hmid_norm]
    exact mul_lt_mul_of_pos_left harc_lt hpi
  linarith [hsnd]

/-- Concrete Table-II witness proving `(16c)` is non-convex at `z = 30`
and `w_D = table1Params.wD`. -/
theorem table1_constraint15cSet_not_convex :
    ¬ Convex ℝ (constraint15cSet 30 table1Params.wD) :=
  constraint15cSet_not_convex (by norm_num) table1Params.wD

/-! ### 6. Unindexed Slack `x_L[n]` in `(19b)` and `(29)`–`(30)` -/

/-- Whenever a single user-independent slack variable `x_L[n]` satisfies `(19b)` for all users
`r : Fin R` at `(q_B[n], z_B[n])`, if `P_B[n] > 0`, `z_B[n] > 0`, `q_B[n] ≠ w_{U_{r₁}}`, and
some unscheduled user `r₂` is strictly farther horizontally than `r₁`, then the unindexed
surrogate rate `(1 / x_L) log₂(1 + P_B[n] γ / d_{BU_{r₁}}^{α_L})` is strictly less than
`slotRateLB`, refuting step `(a)` equality in `(29)` and `(30)`. -/
theorem shared_xL_strict_gap_of_farther_user {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} (ha : 0 < sys.a) (hb : 0 < sys.b) (hg : 0 < sys.gamma)
    {n : Fin sys.N} (hp : 0 < s.pB n) (hz : 0 < s.zB n)
    (htheta : ∀ r, s.thetaBU r n = elevationAngle (s.zB n) (s.qB n) (sys.wU r))
    {r₁ r₂ : Fin R} (hne₁ : s.qB n ≠ sys.wU r₁)
    (hfar : ‖s.qB n - sys.wU r₁‖ < ‖s.qB n - sys.wU r₂‖)
    {xL : ℝ}
    (hxL : ∀ r : Fin R, 1 + sys.a * Real.exp (sys.a * sys.b) *
      Real.exp (-sys.b * s.thetaBU r n) ≤ xL) :
    (1 / xL) * Real.logb 2 (1 + s.pB n * sys.gamma /
      dist3D (s.zB n) (s.qB n) (sys.wU r₁) ^ sys.alphaL) < slotRateLB sys s r₁ n := by
  have hr₁_pos : 0 < ‖s.qB n - sys.wU r₁‖ := norm_sub_pos_iff.mpr hne₁
  have hpi : 0 < 180 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have htheta_lt : s.thetaBU r₂ n < s.thetaBU r₁ n := by
    rw [htheta r₂, htheta r₁, elevationAngle_def, elevationAngle_def]
    exact mul_lt_mul_of_pos_left
      (Real.arctan_strictMono (div_lt_div_of_pos_left hz hr₁_pos hfar)) hpi
  have hprob_lt : losProb sys.a sys.b (s.thetaBU r₂ n) <
      losProb sys.a sys.b (s.thetaBU r₁ n) :=
    losProb_strictMono ha hb htheta_lt
  have hden2_pos : 0 < 1 + sys.a * Real.exp (sys.a * sys.b) *
      Real.exp (-sys.b * s.thetaBU r₂ n) := by positivity
  have hxL_inv : 1 / xL ≤ losProb sys.a sys.b (s.thetaBU r₂ n) := by
    rw [losProb_eq_inv, one_div]
    exact inv_anti₀ hden2_pos (hxL r₂)
  have hd_pos : 0 < dist3D (s.zB n) (s.qB n) (sys.wU r₁) :=
    dist3D_pos_of_z_pos hz (s.qB n) (sys.wU r₁)
  have hrate_pos : 0 < losRate sys (s.pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r₁)) := by
    rw [losRate_def]
    apply Real.logb_pos one_lt_two
    have hpow : 0 < dist3D (s.zB n) (s.qB n) (sys.wU r₁) ^ sys.alphaL :=
      Real.rpow_pos_of_pos hd_pos _
    have hterm : 0 < s.pB n * sys.gamma /
        dist3D (s.zB n) (s.qB n) (sys.wU r₁) ^ sys.alphaL :=
      div_pos (mul_pos hp hg) hpow
    linarith
  have hlt_prob : 1 / xL < losProb sys.a sys.b (s.thetaBU r₁ n) := lt_of_le_of_lt hxL_inv hprob_lt
  rw [slotRateLB_def, losRate_def]
  rw [losRate_def] at hrate_pos
  exact mul_lt_mul_of_pos_right hlt_prob hrate_pos

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2))
      hx_pos Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
    rw [Real.arctan_zero, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hc
    have hinv : 1 / (1 + c ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [sq_nonneg c]) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hinv hx]

private lemma elevationAngle_lt_eight_of_norm_gt_251 {q w : EuclideanSpace ℝ (Fin 2)}
    (hnorm : 251 < ‖q - w‖) :
    elevationAngle 30 q w < 8 := by
  have hr_pos : 0 < ‖q - w‖ := by linarith
  have hv_pos : 0 < 30 / ‖q - w‖ := div_pos (by norm_num) hr_pos
  have hv_lt : 30 / ‖q - w‖ < 30 / 251 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hnorm
  have harc : Real.arctan (30 / ‖q - w‖) ≤ 30 / ‖q - w‖ := arctan_le_self_of_nonneg hv_pos.le
  have hpi_pos : 0 < 180 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hpi_lt : 180 / Real.pi < 180 / 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
  have h1 : (180 / Real.pi) * Real.arctan (30 / ‖q - w‖) ≤ (180 / Real.pi) * (30 / ‖q - w‖) :=
    mul_le_mul_of_nonneg_left harc hpi_pos.le
  have h2 : (180 / Real.pi) * (30 / ‖q - w‖) < (180 / Real.pi) * (30 / 251) :=
    mul_lt_mul_of_pos_left hv_lt hpi_pos
  have h3 : (180 / Real.pi) * (30 / 251) < (180 / 3) * (30 / 251) :=
    mul_lt_mul_of_pos_right hpi_lt (by norm_num)
  rw [elevationAngle_def]
  linarith

private lemma elevationAngle_diff_gt_of_norms {q0 w0 q1 w1 : EuclideanSpace ℝ (Fin 2)}
    (h251 : 251 < ‖q0 - w0‖) (h235 : 235 < ‖q1 - w1‖) (h236 : ‖q1 - w1‖ < 236) :
    252 / 1000 < elevationAngle 30 q1 w1 - elevationAngle 30 q0 w0 := by
  have hr0_pos : 0 < ‖q0 - w0‖ := by linarith
  have hr1_pos : 0 < ‖q1 - w1‖ := by linarith
  set v := 30 / ‖q0 - w0‖
  set u := 30 / ‖q1 - w1‖
  have hv_pos : 0 < v := div_pos (by norm_num) hr0_pos
  have hv_lt : v < 30 / 251 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h251
  have hu_gt : 30 / 236 < u := div_lt_div_of_pos_left (by norm_num) hr1_pos h236
  have hu_lt : u < 30 / 235 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h235
  have hvu : v < u := by linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun t ↦ 1 / (1 + t ^ 2))
    hvu Real.continuous_arctan.continuousOn (fun t _ ↦ Real.hasDerivAt_arctan t)
  have hc_pos : 0 < c := lt_trans hv_pos hc_mem.1
  have hc_lt : c < 30 / 235 := lt_trans hc_mem.2 hu_lt
  have hc_sq : 1 + c ^ 2 < 5 / 4 := by nlinarith
  have h1c : 0 < 1 + c ^ 2 := by positivity
  have hslope_gt : 4 / 5 < 1 / (1 + c ^ 2) := by
    rw [one_div, lt_inv_comm₀ (by norm_num) h1c]
    linarith
  have hdiff_gt : 7 / 1000 < u - v := by linarith
  have harc_diff : 28 / 5000 < Real.arctan u - Real.arctan v := by
    have h1 : (4 / 5 : ℝ) * (7 / 1000) < (1 / (1 + c ^ 2)) * (u - v) := by nlinarith
    have h2 : (1 / (1 + c ^ 2)) * (u - v) = Real.arctan u - Real.arctan v := by
      rw [hc_eq]
      field_simp [(sub_pos.mpr hvu).ne']
    linarith
  have hpi_gt : 45 < 180 / Real.pi := by
    have h := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 180) Real.pi_pos Real.pi_lt_four
    linarith
  have hprod : 45 * (28 / 5000 : ℝ) < (180 / Real.pi) * (Real.arctan u - Real.arctan v) := by
    nlinarith
  rw [elevationAngle_def, elevationAngle_def]
  have hEq : (180 / Real.pi) * Real.arctan u - (180 / Real.pi) * Real.arctan v =
      (180 / Real.pi) * (Real.arctan u - Real.arctan v) := by ring
  linarith

private lemma shared_xL_ratio_lt_988 {a b theta0 theta1 : ℝ}
    (ha : a = 1195 / 100) (hb : b = 14 / 100)
    (htheta0 : theta0 < 8) (hdiff : 252 / 1000 < theta1 - theta0) :
    1 + a * Real.exp (a * b) * Real.exp (-b * theta1) <
      (988 / 1000 : ℝ) * (1 + a * Real.exp (a * b) * Real.exp (-b * theta0)) := by
  have hb_pos : 0 < b := by rw [hb]; norm_num
  have hb_diff : 7 / 200 < b * (theta1 - theta0) := by rw [hb]; linarith
  have hexp_E : Real.exp (-b * (theta1 - theta0)) < 200 / 207 := by
    have h1 : (1 : ℝ) + 7 / 200 < Real.exp (7 / 200) := by
      have h := Real.add_one_lt_exp (by norm_num : (7 / 200 : ℝ) ≠ 0)
      linarith
    have h2 : Real.exp (7 / 200) < Real.exp (b * (theta1 - theta0)) :=
      Real.exp_lt_exp.mpr hb_diff
    have hneg : Real.exp (-b * (theta1 - theta0)) =
        (Real.exp (b * (theta1 - theta0)))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hneg]
    exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  set K := a * Real.exp (a * b) * Real.exp (-b * theta0)
  have hK_gt : 1195 / 100 < K := by
    have hexp_gt : 1 < Real.exp (b * (a - theta0)) := by
      rw [Real.one_lt_exp_iff]
      have ha_gt : theta0 < a := by rw [ha]; linarith
      exact mul_pos hb_pos (sub_pos.mpr ha_gt)
    have hK_eq : K = a * Real.exp (b * (a - theta0)) := by
      dsimp [K]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hK_eq, ha]
    rw [ha] at hexp_gt
    nlinarith
  have hsplit : 1 + a * Real.exp (a * b) * Real.exp (-b * theta1) =
      1 + K * Real.exp (-b * (theta1 - theta0)) := by
    dsimp [K]
    have hexp : Real.exp (-b * theta1) =
        Real.exp (-b * theta0) * Real.exp (-b * (theta1 - theta0)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hsplit]
  have hK_pos : 0 < K := by linarith
  have h1 : 1 + K * Real.exp (-b * (theta1 - theta0)) < 1 + K * (200 / 207) := by
    nlinarith [mul_lt_mul_of_pos_left hexp_E hK_pos]
  have h2 : 1 + K * (200 / 207 : ℝ) < (988 / 1000 : ℝ) * (1 + K) := by nlinarith
  linarith

private lemma log_ratio_gt_988 {d0 d1 alphaL A : ℝ} (hA : A = (10 : ℝ)⁻¹ ^ 11)
    (halphaL : alphaL = 11 / 5) (hd0_pos : 0 < d0) (hd1_pos : 0 < d1)
    (hd0_sq : d0 ^ 2 = 19685) (hd1_sq : d1 ^ 2 = 19790) (hd1_ge30 : 30 ≤ d1) :
    (988 / 1000 : ℝ) * Real.log (1 + A / d0 ^ alphaL) < Real.log (1 + A / d1 ^ alphaL) := by
  have hA_pos : 0 < A := by rw [hA]; positivity
  set u0 := A / d0 ^ alphaL
  set u1 := A / d1 ^ alphaL
  have hu0_pos : 0 < u0 := div_pos hA_pos (Real.rpow_pos_of_pos hd0_pos _)
  have hu1_pos : 0 < u1 := div_pos hA_pos (Real.rpow_pos_of_pos hd1_pos _)
  have hL0_le : Real.log (1 + u0) ≤ u0 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u0)
    linarith
  have hL1_ge : 1 - (1 + u1)⁻¹ ≤ Real.log (1 + u1) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  have hu1_small : u1 ≤ 1 / 10000 := by
    have hd1_ge1 : (1 : ℝ) ≤ d1 := by linarith
    have h900 : (900 : ℝ) ≤ d1 ^ alphaL := by
      have h2 : (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        norm_num
      have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d1 ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hd1_ge30 (by norm_num)
      have hexp : d1 ^ (2 : ℝ) ≤ d1 ^ alphaL :=
        Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by rw [halphaL]; norm_num)
      exact h2.le.trans (hsq.trans hexp)
    dsimp [u1]
    rw [hA]
    calc (10 : ℝ)⁻¹ ^ 11 / d1 ^ alphaL
        ≤ (10 : ℝ)⁻¹ ^ 11 / 900 := div_le_div_of_nonneg_left (by positivity) (by norm_num) h900
      _ ≤ 1 / 10000 := by norm_num
  have hd_lt : d0 < d1 := by
    refine lt_of_pow_lt_pow_left₀ 2 hd1_pos.le ?_
    linarith [hd0_sq, hd1_sq]
  have hbase_pos : 0 < d0 / d1 := div_pos hd0_pos hd1_pos
  have hbase_le : d0 / d1 ≤ 1 := (div_le_one hd1_pos).mpr hd_lt.le
  have hrpow_ge : (d0 / d1) ^ (4 : ℝ) ≤ (d0 / d1) ^ alphaL :=
    Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le (by rw [halphaL]; norm_num)
  have hrpow4_eq : (d0 / d1) ^ (4 : ℝ) = (19685 / 19790 : ℝ) ^ 2 := by
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast, div_pow]
    have hnum : d0 ^ 4 = 19685 ^ 2 := by
      calc d0 ^ 4 = (d0 ^ 2) ^ 2 := by ring
        _ = 19685 ^ 2 := by rw [hd0_sq]
    have hden : d1 ^ 4 = 19790 ^ 2 := by
      calc d1 ^ 4 = (d1 ^ 2) ^ 2 := by ring
        _ = 19790 ^ 2 := by rw [hd1_sq]
    rw [hnum, hden, div_pow]
  have hu_eq : u1 / u0 = (d0 / d1) ^ alphaL := by
    dsimp [u1, u0]
    rw [Real.div_rpow hd0_pos.le hd1_pos.le]
    have hpow0 : d0 ^ alphaL ≠ 0 := (Real.rpow_pos_of_pos hd0_pos _).ne'
    have hpow1 : d1 ^ alphaL ≠ 0 := (Real.rpow_pos_of_pos hd1_pos _).ne'
    field_simp [hA_pos.ne']
  have h989 : (989 / 1000 : ℝ) < (19685 / 19790 : ℝ) ^ 2 := by norm_num
  have hratio_u : 989 / 1000 * u0 < u1 := (lt_div_iff₀ hu0_pos).mp (by linarith)
  have h1u1_pos : 0 < 1 + u1 := by positivity
  have hfrac_u1 : 1 - (1 + u1)⁻¹ = u1 / (1 + u1) := by
    field_simp [h1u1_pos.ne']
    ring
  rw [hfrac_u1] at hL1_ge
  have hprod_lt : (988 / 1000 : ℝ) * u0 * (1 + u1) < u1 := by
    have h1 : (988 / 1000 : ℝ) * (1 + u1) ≤ (988 / 1000 : ℝ) * (10001 / 10000) := by nlinarith
    have h2 : (988 / 1000 : ℝ) * (10001 / 10000) < 989 / 1000 := by norm_num
    nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) hu0_pos]
  have hdiv_lt : (988 / 1000 : ℝ) * u0 < u1 / (1 + u1) := (lt_div_iff₀ h1u1_pos).mpr hprod_lt
  linarith

/-- Under the Table II coordinates and channel parameters, moving horizontally from
`q₀ = (336, 187)` to `q₁ = (241, 153)` at altitude `z = 30` with user `r = 2` scheduled strictly
increases the optimal shared-`x_L` surrogate objective while strictly decreasing the true LoS
lower-bound slot rate. -/
theorem shared_xL_surrogate_diverges_on_table1_values {sys : SystemParams 4}
    (hwU : sys.wU = ![!₂[162, 23], !₂[112, 301], !₂[332, 50], !₂[298, 381]])
    (ha : sys.a = 1195 / 100) (hb : sys.b = 14 / 100)
    (halphaL : sys.alphaL = 11 / 5) (hgamma : sys.gamma = (10 : ℝ) ^ 7) :
    let q0 : EuclideanSpace ℝ (Fin 2) := !₂[336, 187]
    let q1 : EuclideanSpace ℝ (Fin 2) := !₂[241, 153]
    let z : ℝ := 30
    let pB : ℝ := (10 : ℝ)⁻¹ ^ 18
    let xL0 := 1 + sys.a * Real.exp (sys.a * sys.b) *
      Real.exp (-sys.b * elevationAngle z q0 (sys.wU 1))
    let xL1 := 1 + sys.a * Real.exp (sys.a * sys.b) *
      Real.exp (-sys.b * elevationAngle z q1 (sys.wU 3))
    (∀ r : Fin 4, 1 + sys.a * Real.exp (sys.a * sys.b) *
        Real.exp (-sys.b * elevationAngle z q0 (sys.wU r)) ≤ xL0) ∧
      (∀ r : Fin 4, 1 + sys.a * Real.exp (sys.a * sys.b) *
        Real.exp (-sys.b * elevationAngle z q1 (sys.wU r)) ≤ xL1) ∧
      (1 / xL0) * losRate sys pB (dist3D z q0 (sys.wU 2)) <
        (1 / xL1) * losRate sys pB (dist3D z q1 (sys.wU 2)) ∧
      losProb sys.a sys.b (elevationAngle z q1 (sys.wU 2)) *
          losRate sys pB (dist3D z q1 (sys.wU 2)) <
        losProb sys.a sys.b (elevationAngle z q0 (sys.wU 2)) *
          losRate sys pB (dist3D z q0 (sys.wU 2)) := by
  intro q0 q1 z pB xL0 xL1
  have hz_pos : 0 < z := by dsimp [z]; norm_num
  have hpB_pos : 0 < pB := by dsimp [pB]; positivity
  have ha_pos : 0 < sys.a := by rw [ha]; norm_num
  have hb_pos : 0 < sys.b := by rw [hb]; norm_num
  have hgamma_pos : 0 < sys.gamma := by rw [hgamma]; positivity
  have hq0_sq0 : ‖q0 - sys.wU 0‖ ^ 2 = 57172 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q0]; norm_num
  have hq0_sq1 : ‖q0 - sys.wU 1‖ ^ 2 = 63172 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q0]; norm_num
  have hq0_sq2 : ‖q0 - sys.wU 2‖ ^ 2 = 18785 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q0]; norm_num
  have hq0_sq3 : ‖q0 - sys.wU 3‖ ^ 2 = 39080 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q0]; norm_num
  have hq1_sq0 : ‖q1 - sys.wU 0‖ ^ 2 = 23141 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q1]; norm_num
  have hq1_sq1 : ‖q1 - sys.wU 1‖ ^ 2 = 38545 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q1]; norm_num
  have hq1_sq2 : ‖q1 - sys.wU 2‖ ^ 2 = 18890 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q1]; norm_num
  have hq1_sq3 : ‖q1 - sys.wU 3‖ ^ 2 = 55233 := by
    rw [hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [q1]; norm_num
  have hq0_pos : ∀ r : Fin 4, 0 < ‖q0 - sys.wU r‖ := fun r ↦ by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    have hsq : ‖q0 - sys.wU r‖ ^ 2 = 0 := by simp [hzero]
    fin_cases r <;> dsimp at hsq <;> linarith [hq0_sq0, hq0_sq1, hq0_sq2, hq0_sq3]
  have hq1_pos : ∀ r : Fin 4, 0 < ‖q1 - sys.wU r‖ := fun r ↦ by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    have hsq : ‖q1 - sys.wU r‖ ^ 2 = 0 := by simp [hzero]
    fin_cases r <;> dsimp at hsq <;> linarith [hq1_sq0, hq1_sq1, hq1_sq2, hq1_sq3]
  have hpi : 0 < 180 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hxL0_all : ∀ r : Fin 4, 1 + sys.a * Real.exp (sys.a * sys.b) *
      Real.exp (-sys.b * elevationAngle z q0 (sys.wU r)) ≤ xL0 := by
    intro r
    have hnorm_le : ‖q0 - sys.wU r‖ ≤ ‖q0 - sys.wU 1‖ := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) ?_
      fin_cases r <;> dsimp <;> linarith [hq0_sq0, hq0_sq1, hq0_sq2, hq0_sq3]
    have htheta_ge : elevationAngle z q0 (sys.wU 1) ≤ elevationAngle z q0 (sys.wU r) := by
      rw [elevationAngle_def, elevationAngle_def]
      exact mul_le_mul_of_nonneg_left
        (Real.arctan_mono (div_le_div_of_nonneg_left hz_pos.le (hq0_pos r) hnorm_le)) hpi.le
    have hexp_le : Real.exp (-sys.b * elevationAngle z q0 (sys.wU r)) ≤
        Real.exp (-sys.b * elevationAngle z q0 (sys.wU 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoef : 0 ≤ sys.a * Real.exp (sys.a * sys.b) := by positivity
    dsimp [xL0]
    linarith [mul_le_mul_of_nonneg_left hexp_le hcoef]
  have hxL1_all : ∀ r : Fin 4, 1 + sys.a * Real.exp (sys.a * sys.b) *
      Real.exp (-sys.b * elevationAngle z q1 (sys.wU r)) ≤ xL1 := by
    intro r
    have hnorm_le : ‖q1 - sys.wU r‖ ≤ ‖q1 - sys.wU 3‖ := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (norm_nonneg _) ?_
      fin_cases r <;> dsimp <;> linarith [hq1_sq0, hq1_sq1, hq1_sq2, hq1_sq3]
    have htheta_ge : elevationAngle z q1 (sys.wU 3) ≤ elevationAngle z q1 (sys.wU r) := by
      rw [elevationAngle_def, elevationAngle_def]
      exact mul_le_mul_of_nonneg_left
        (Real.arctan_mono (div_le_div_of_nonneg_left hz_pos.le (hq1_pos r) hnorm_le)) hpi.le
    have hexp_le : Real.exp (-sys.b * elevationAngle z q1 (sys.wU r)) ≤
        Real.exp (-sys.b * elevationAngle z q1 (sys.wU 3)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoef : 0 ≤ sys.a * Real.exp (sys.a * sys.b) := by positivity
    dsimp [xL1]
    linarith [mul_le_mul_of_nonneg_left hexp_le hcoef]
  have hnorm2_lt : ‖q0 - sys.wU 2‖ < ‖q1 - sys.wU 2‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    linarith [hq0_sq2, hq1_sq2]
  have hd0_sq : dist3D z q0 (sys.wU 2) ^ 2 = 19685 := by
    rw [dist3D_def, Real.sq_sqrt (by positivity), hq0_sq2]
    dsimp [z]; norm_num
  have hd1_sq : dist3D z q1 (sys.wU 2) ^ 2 = 19790 := by
    rw [dist3D_def, Real.sq_sqrt (by positivity), hq1_sq2]
    dsimp [z]; norm_num
  have hd0_pos : 0 < dist3D z q0 (sys.wU 2) := dist3D_pos_of_z_pos hz_pos _ _
  have hd1_pos : 0 < dist3D z q1 (sys.wU 2) := dist3D_pos_of_z_pos hz_pos _ _
  have hd_lt : dist3D z q0 (sys.wU 2) < dist3D z q1 (sys.wU 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 hd1_pos.le ?_
    linarith [hd0_sq, hd1_sq]
  have hrate_dec : losRate sys pB (dist3D z q1 (sys.wU 2)) <
      losRate sys pB (dist3D z q0 (sys.wU 2)) := by
    rw [losRate_def, losRate_def]
    have hpow_lt : dist3D z q0 (sys.wU 2) ^ sys.alphaL < dist3D z q1 (sys.wU 2) ^ sys.alphaL :=
      Real.rpow_lt_rpow hd0_pos.le hd_lt (by rw [halphaL]; norm_num)
    have harg_pos : 0 < 1 + pB * sys.gamma / dist3D z q1 (sys.wU 2) ^ sys.alphaL := by positivity
    have harg_lt : 1 + pB * sys.gamma / dist3D z q1 (sys.wU 2) ^ sys.alphaL <
        1 + pB * sys.gamma / dist3D z q0 (sys.wU 2) ^ sys.alphaL := by
      linarith [div_lt_div_of_pos_left (mul_pos hpB_pos hgamma_pos)
        (Real.rpow_pos_of_pos hd0_pos _) hpow_lt]
    exact Real.logb_lt_logb one_lt_two harg_pos harg_lt
  have hprob_dec : losProb sys.a sys.b (elevationAngle z q1 (sys.wU 2)) <
      losProb sys.a sys.b (elevationAngle z q0 (sys.wU 2)) := by
    apply losProb_strictMono ha_pos hb_pos
    rw [elevationAngle_def, elevationAngle_def]
    exact mul_lt_mul_of_pos_left
      (Real.arctan_strictMono (div_lt_div_of_pos_left hz_pos (hq0_pos 2) hnorm2_lt)) hpi
  have hrate1_pos : 0 < losRate sys pB (dist3D z q1 (sys.wU 2)) := by
    rw [losRate_def]
    apply Real.logb_pos one_lt_two
    have hterm : 0 < pB * sys.gamma / dist3D z q1 (sys.wU 2) ^ sys.alphaL :=
      div_pos (mul_pos hpB_pos hgamma_pos) (Real.rpow_pos_of_pos hd1_pos _)
    linarith
  have htrue_dec : losProb sys.a sys.b (elevationAngle z q1 (sys.wU 2)) *
        losRate sys pB (dist3D z q1 (sys.wU 2)) <
      losProb sys.a sys.b (elevationAngle z q0 (sys.wU 2)) *
        losRate sys pB (dist3D z q0 (sys.wU 2)) := by
    calc losProb sys.a sys.b (elevationAngle z q1 (sys.wU 2)) *
          losRate sys pB (dist3D z q1 (sys.wU 2))
        < losProb sys.a sys.b (elevationAngle z q0 (sys.wU 2)) *
            losRate sys pB (dist3D z q1 (sys.wU 2)) :=
          mul_lt_mul_of_pos_right hprob_dec hrate1_pos
      _ < losProb sys.a sys.b (elevationAngle z q0 (sys.wU 2)) *
            losRate sys pB (dist3D z q0 (sys.wU 2)) :=
          mul_lt_mul_of_pos_left hrate_dec (losProb_pos ha_pos.le)
  have hsurr_inc : (1 / xL0) * losRate sys pB (dist3D z q0 (sys.wU 2)) <
      (1 / xL1) * losRate sys pB (dist3D z q1 (sys.wU 2)) := by
    have h251 : (251 : ℝ) < ‖q0 - sys.wU 1‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [hq0_sq1]; norm_num
    have h235 : (235 : ℝ) < ‖q1 - sys.wU 3‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [hq1_sq3]; norm_num
    have h236 : ‖q1 - sys.wU 3‖ < (236 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [hq1_sq3]; norm_num
    have hxL_ratio : xL1 < (988 / 1000 : ℝ) * xL0 :=
      shared_xL_ratio_lt_988 ha hb (elevationAngle_lt_eight_of_norm_gt_251 h251)
        (elevationAngle_diff_gt_of_norms h251 h235 h236)
    have hA_eq : pB * sys.gamma = (10 : ℝ)⁻¹ ^ 11 := by
      dsimp [pB]; rw [hgamma]; norm_num
    have hd1_ge30 : (30 : ℝ) ≤ dist3D z q1 (sys.wU 2) := z_le_dist3D hz_pos.le _ _
    have hL_ratio : (988 / 1000 : ℝ) * Real.log (1 + pB * sys.gamma /
          dist3D z q0 (sys.wU 2) ^ sys.alphaL) <
        Real.log (1 + pB * sys.gamma / dist3D z q1 (sys.wU 2) ^ sys.alphaL) :=
      log_ratio_gt_988 hA_eq halphaL hd0_pos hd1_pos hd0_sq hd1_sq hd1_ge30
    set L0 := Real.log (1 + pB * sys.gamma / dist3D z q0 (sys.wU 2) ^ sys.alphaL)
    set L1 := Real.log (1 + pB * sys.gamma / dist3D z q1 (sys.wU 2) ^ sys.alphaL)
    have hxL0_pos : 0 < xL0 := by dsimp [xL0]; positivity
    have hxL1_pos : 0 < xL1 := by dsimp [xL1]; positivity
    have hL0_pos : 0 < L0 := by
      apply Real.log_pos
      have hterm : 0 < pB * sys.gamma / dist3D z q0 (sys.wU 2) ^ sys.alphaL :=
        div_pos (mul_pos hpB_pos hgamma_pos) (Real.rpow_pos_of_pos hd0_pos _)
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcross : xL1 * L0 < xL0 * L1 := by
      have h1 : xL1 * L0 < ((988 / 1000 : ℝ) * xL0) * L0 :=
        mul_lt_mul_of_pos_right hxL_ratio hL0_pos
      have h2 : xL0 * ((988 / 1000 : ℝ) * L0) < xL0 * L1 :=
        mul_lt_mul_of_pos_left hL_ratio hxL0_pos
      linarith
    have hcross_div : (1 / xL0) * L0 < (1 / xL1) * L1 := by
      rw [one_div_mul_eq_div, one_div_mul_eq_div, div_lt_div_iff₀ hxL0_pos hxL1_pos]
      linarith
    rw [losRate_def, losRate_def, Real.logb, Real.logb]
    change (1 / xL0) * (L0 / Real.log 2) < (1 / xL1) * (L1 / Real.log 2)
    have hdiv2 : (1 / xL0) * L0 / Real.log 2 < (1 / xL1) * L1 / Real.log 2 :=
      div_lt_div_of_pos_right hcross_div hlog2_pos
    convert hdiv2 using 1 <;> ring
  exact ⟨hxL0_all, hxL1_all, hsurr_inc, htrue_dec⟩

/-- Concrete Table-II refutation of step `(a)` in `(29)`–`(30)` at `table1HoverState`: for any
user-independent slack `xL` satisfying `(19b)` for all four users in Table II,
the unindexed surrogate rate for scheduled user `2` lies strictly below
`slotRateLB table1Params table1HoverState 2 n`. -/
theorem table1_hover_shared_xL_strict_gap (n : Fin table1Params.N) {xL : ℝ}
    (hxL : ∀ r : Fin 4, 1 + table1Params.a * Real.exp (table1Params.a * table1Params.b) *
      Real.exp (-table1Params.b * table1HoverState.thetaBU r n) ≤ xL) :
    (1 / xL) * Real.logb 2 (1 + table1HoverState.pB n * table1Params.gamma /
      dist3D (table1HoverState.zB n) (table1HoverState.qB n) (table1Params.wU 2) ^
        table1Params.alphaL) <
      slotRateLB table1Params table1HoverState 2 n := by
  have hg : 0 < table1Params.gamma := by rw [table1Params_gamma]; positivity
  have hp : 0 < table1HoverState.pB n := by
    rw [table1HoverState_def]
    dsimp
    positivity
  have hz : 0 < table1HoverState.zB n := by
    rw [table1HoverState_def]
    dsimp
    norm_num
  have hfar : ‖table1HoverState.qB n - table1Params.wU 2‖ <
      ‖table1HoverState.qB n - table1Params.wU 1‖ := by
    have hq : table1HoverState.qB n = !₂[336, 187] := by rw [table1HoverState_def]
    have hwU : table1Params.wU = ![!₂[162, 23], !₂[112, 301], !₂[332, 50], !₂[298, 381]] := by
      rw [table1Params_def]
    have hsq2 : ‖table1HoverState.qB n - table1Params.wU 2‖ ^ 2 = 18785 := by
      rw [hq, hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have hsq1 : ‖table1HoverState.qB n - table1Params.wU 1‖ ^ 2 = 63172 := by
      rw [hq, hwU, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      norm_num
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    linarith [hsq1, hsq2]
  exact shared_xL_strict_gap_of_farther_user table1Params_physical.a_pos
    table1Params_physical.b_pos hg hp hz (fun r ↦ table1HoverState_feasible.thetaBU_eq r n)
    (table1HoverState_avoids_users.ne_wU n 2) hfar hxL

/-- Concrete Table-II specialization of `shared_xL_surrogate_diverges_on_table1_values`: on
`table1Params`, moving horizontally from `!₂[336, 187]` to `!₂[241, 153]` at altitude `30` with
user `2` scheduled strictly increases the optimal unindexed `x_L` surrogate while strictly
decreasing the true LoS lower-bound slot rate. -/
theorem table1_shared_xL_surrogate_diverges :
    let q0 : EuclideanSpace ℝ (Fin 2) := !₂[336, 187]
    let q1 : EuclideanSpace ℝ (Fin 2) := !₂[241, 153]
    let z : ℝ := 30
    let pB : ℝ := (10 : ℝ)⁻¹ ^ 18
    let xL0 := 1 + table1Params.a * Real.exp (table1Params.a * table1Params.b) *
      Real.exp (-table1Params.b * elevationAngle z q0 (table1Params.wU 1))
    let xL1 := 1 + table1Params.a * Real.exp (table1Params.a * table1Params.b) *
      Real.exp (-table1Params.b * elevationAngle z q1 (table1Params.wU 3))
    (∀ r : Fin 4, 1 + table1Params.a * Real.exp (table1Params.a * table1Params.b) *
        Real.exp (-table1Params.b * elevationAngle z q0 (table1Params.wU r)) ≤ xL0) ∧
      (∀ r : Fin 4, 1 + table1Params.a * Real.exp (table1Params.a * table1Params.b) *
        Real.exp (-table1Params.b * elevationAngle z q1 (table1Params.wU r)) ≤ xL1) ∧
      (1 / xL0) * losRate table1Params pB (dist3D z q0 (table1Params.wU 2)) <
        (1 / xL1) * losRate table1Params pB (dist3D z q1 (table1Params.wU 2)) ∧
      losProb table1Params.a table1Params.b (elevationAngle z q1 (table1Params.wU 2)) *
          losRate table1Params pB (dist3D z q1 (table1Params.wU 2)) <
        losProb table1Params.a table1Params.b (elevationAngle z q0 (table1Params.wU 2)) *
          losRate table1Params pB (dist3D z q0 (table1Params.wU 2)) :=
  shared_xL_surrogate_diverges_on_table1_values
    (by rw [table1Params_def]) (by rw [table1Params_def]) (by rw [table1Params_def])
    (by rw [table1Params_def]) table1Params_gamma

attribute [nolint defsWithUnderscore] table1DescentState table1ReversalState literalF2 literalF3
  literalF7 constraint15cSet

end Papers.arxiv_2406_01313
