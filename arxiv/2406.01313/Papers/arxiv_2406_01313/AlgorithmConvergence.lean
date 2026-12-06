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

public import Papers.arxiv_2406_01313.SubproblemSchedulingPower
public import Papers.arxiv_2406_01313.SubproblemTrajectory
public import Papers.arxiv_2406_01313.SystemModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real
import PaperLib.Optimization.Convex.TangentMinorant
import Papers.arxiv_2406_01313.LogRateConvexity
import Papers.arxiv_2406_01313.SCAInequalities

/-!
# Convergence Analysis of Algorithm 1 (`Section IV-E`, eqs. `(27)`–`(31)`)

This module formalizes the block-coordinate descent / successive convex approximation iteration
(Algorithm 1) and its convergence theorem from Section IV-E of *3D Trajectory Design for
Energy-constrained Aerial CRNs Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`) under
standard Lean axioms.

## Main declarations

- `IsAlg1Step1`, `IsAlg1Step1.to_IsFeasibleP0`, `bestBinarySchedule_isAlg1Step1`:
  user-scheduling step `P_{1.1}` (`(27)`), deriving feasibility, user avoidance, and
  non-decreasing rate lower bound from subproblem optimality.
- `IsAlg1Step2`, `IsAlg1Step2.to_IsFeasibleP0`, `exists_optimal_P21`, `exists_alg1Step2`:
  transmit-power optimization step `P_{2.1}` (`(28)`), with existence of an optimal power vector
  established via compactness of the feasible power polytope and continuity of `avgRateLB`.
- `IsAlg1Step3`, `IsAlg1Step3.of_optimal_P32Convex`, `IsAlg1Step3.to_IsFeasibleP0`:
  horizontal trajectory SCA step `P_{3.2}` (`(29)` `(a)`–`(b)`–`(c)`).
- `IsAlg1Step4`, `IsAlg1Step4.of_optimal_P42`, `IsAlg1Step4.to_IsFeasibleP0`:
  vertical trajectory SCA step `P_{4.2}` (`(30)` `(a)`–`(b)`–`(c)`).
- `IsAlg1FullIteration`, `IsAlg1Sequence`, `IsAlg1FullIteration.feasible_and_monotone`,
  `IsAlg1Sequence.feasible`, `IsAlg1Sequence.avoidsUsers`, `IsAlg1Sequence.monotone`,
  `IsAlg1Sequence.converges`, `IsAlg1Sequence.terminates_within_tol`:
  per-iteration monotonicity `(31)`, monotone convergence to a finite limit bounded by the global
  rate ceiling, and finite-step `ε`-termination.
- `exists_alg1_sequence_of_init`, `table1_alg1_strict_improvement_witness`:
  general sequence existence from any feasible user-avoiding state and a concrete strictly
  improving convergent trajectory starting from `table1HoverState` (Table II parameters).

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: Section IV-E, Algorithm 1 (`double.tex:765-783`), and
  convergence analysis (`(27)`–`(31)`, `double.tex:786-820`).

## Formalization Notes

- Uses the repaired subproblem formulations (`IsFeasibleP0`, `IsFeasibleP32Convex`,
  `IsFeasibleP42`) and explicitly updates elevation angles `Θ` by `(1a)`–`(1b)` in Step 3 (`(29)`)
  as well as Step 4 (`(30)`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_01313

/-! ### 1. Algorithm 1 Subproblem Update Predicates -/

/-- Step 1 of Algorithm 1 (`double.tex:770-771`, `(27)`): updates `alpha` to a binary optimal
solution of subproblem `P_{1.1}` while keeping `(pB, thetaBU, thetaBD, qB, vXY, zB, vZ)` fixed. -/
def IsAlg1Step1 {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) : Prop :=
  ∃ alpha1 eta1,
    s1 = {s0 with alpha := alpha1} ∧
      (∀ r n, alpha1 r n = 0 ∨ alpha1 r n = 1) ∧
      IsFeasibleP11 sys s0 alpha1 eta1 ∧
      ∀ alpha eta, IsFeasibleP11 sys s0 alpha eta → eta ≤ avgRateLB sys s1

/-- Definitional characterization of `IsAlg1Step1`. -/
theorem IsAlg1Step1_def {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) :
    IsAlg1Step1 sys s0 s1 ↔
      ∃ alpha1 eta1,
        s1 = {s0 with alpha := alpha1} ∧
          (∀ r n, alpha1 r n = 0 ∨ alpha1 r n = 1) ∧
          IsFeasibleP11 sys s0 alpha1 eta1 ∧
          ∀ alpha eta, IsFeasibleP11 sys s0 alpha eta → eta ≤ avgRateLB sys s1 := by
  rfl

/-- `bestBinarySchedule` realizes Step 1 of Algorithm 1 for any state `s0`. -/
theorem bestBinarySchedule_isAlg1Step1 {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R) :
    IsAlg1Step1 sys s0 {s0 with alpha := bestBinarySchedule sys s0} :=
  ⟨bestBinarySchedule sys s0, avgRateLB sys {s0 with alpha := bestBinarySchedule sys s0}, rfl,
    bestBinarySchedule_binary sys s0, bestBinarySchedule_feasibleP11 sys s0,
    fun _ _ h ↦ bestBinarySchedule_optimal_P11 sys s0 h⟩

/-- Step 1 (`(27)`) preserves `IsFeasibleP0` and `TrajAvoidsUsers`, and yields
`avgRateLB sys s0 ≤ avgRateLB sys s1` from `P_{1.1}` optimality and `h0.to_P11`. -/
theorem IsAlg1Step1.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R}
    {s0 s1 : CRNState sys.N R} (hstep : IsAlg1Step1 sys s0 s1)
    (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ avgRateLB sys s0 ≤ avgRateLB sys s1 := by
  rcases hstep with ⟨alpha1, _, rfl, hbin, h11, hopt⟩
  refine ⟨h0.with_alpha_feasible h11.alpha_sum_le hbin, htraj0.with_alpha alpha1, ?_⟩
  exact hopt s0.alpha (avgRateLB sys s0) h0.to_P11

/-- Step 2 of Algorithm 1 (`double.tex:772-773`, `(28)`): updates `pB` to an optimal solution of
subproblem `P_{2.1}` while keeping `(alpha, thetaBU, thetaBD, qB, vXY, zB, vZ)` fixed. -/
def IsAlg1Step2 {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) : Prop :=
  ∃ pB1 eta2,
    s1 = {s0 with pB := pB1} ∧
      IsFeasibleP21 sys s0 pB1 eta2 ∧
      ∀ pB eta, IsFeasibleP21 sys s0 pB eta → eta ≤ avgRateLB sys s1

/-- Definitional characterization of `IsAlg1Step2`. -/
theorem IsAlg1Step2_def {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) :
    IsAlg1Step2 sys s0 s1 ↔
      ∃ pB1 eta2,
        s1 = {s0 with pB := pB1} ∧
          IsFeasibleP21 sys s0 pB1 eta2 ∧
          ∀ pB eta, IsFeasibleP21 sys s0 pB eta → eta ≤ avgRateLB sys s1 := by
  rfl

/-- Step 2 (`(28)`) preserves `IsFeasibleP0` and `TrajAvoidsUsers`, and yields
`avgRateLB sys s0 ≤ avgRateLB sys s1` from `P_{2.1}` optimality and `h0.to_P21`. -/
theorem IsAlg1Step2.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R}
    {s0 s1 : CRNState sys.N R} (hstep : IsAlg1Step2 sys s0 s1)
    (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ avgRateLB sys s0 ≤ avgRateLB sys s1 := by
  rcases hstep with ⟨pB1, _, rfl, h21, hopt⟩
  refine ⟨h21.to_IsFeasibleP0 h0, htraj0.with_pB pB1, ?_⟩
  exact hopt s0.pB (avgRateLB sys s0) h0.to_P21

private lemma continuousOn_losRate_Ici {R : ℕ} (sys : SystemParams R) (d : ℝ)
    (hg : 0 ≤ sys.gamma) (hd : 0 ≤ d) :
    ContinuousOn (fun p ↦ losRate sys p d) (Set.Ici 0) := by
  have harg : Continuous (fun p : ℝ ↦ 1 + p * sys.gamma / d ^ sys.alphaL) :=
    continuous_const.add ((continuous_id.mul continuous_const).div_const _)
  have hmaps : Set.MapsTo (fun p : ℝ ↦ 1 + p * sys.gamma / d ^ sys.alphaL)
      (Set.Ici 0) ({0}ᶜ) := by
    intro p hp
    have hnonneg : 0 ≤ p * sys.gamma / d ^ sys.alphaL :=
      div_nonneg (mul_nonneg hp hg) (Real.rpow_nonneg hd _)
    have hpos : 0 < 1 + p * sys.gamma / d ^ sys.alphaL := by linarith
    exact hpos.ne'
  have hlog : ContinuousOn (fun p : ℝ ↦ Real.log (1 + p * sys.gamma / d ^ sys.alphaL))
      (Set.Ici 0) :=
    Real.continuousOn_log.comp harg.continuousOn hmaps
  have hdiv : ContinuousOn
      (fun p : ℝ ↦ Real.log (1 + p * sys.gamma / d ^ sys.alphaL) / Real.log 2) (Set.Ici 0) :=
    hlog.div_const (Real.log 2)
  refine hdiv.congr fun p _ ↦ ?_
  rw [losRate_def, Real.logb]

/-- Existence of a globally optimal transmit-power vector for subproblem `P_{2.1}` via compactness
of the feasible power set and continuity of `avgRateLB`. -/
theorem exists_optimal_P21 {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) :
    ∃ pB1,
      IsFeasibleP21 sys s0 pB1 (avgRateLB sys {s0 with pB := pB1}) ∧
        ∀ pB eta, IsFeasibleP21 sys s0 pB eta → eta ≤ avgRateLB sys {s0 with pB := pB1} := by
  let K : Set (Fin sys.N → ℝ) :=
    {pB | (∀ n, 0 ≤ pB n ∧ pB n ≤ sys.pBMax) ∧
      (∑ n : Fin sys.N, pB n) / sys.N ≤ sys.pBAve ∧
      ∀ n, interferenceAtPU sys {s0 with pB := pB} n ≤ sys.gammaThresh}
  let box : Set (Fin sys.N → ℝ) := Set.pi Set.univ fun _ : Fin sys.N ↦ Set.Icc 0 sys.pBMax
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let C1 : Set (Fin sys.N → ℝ) := {pB | (∑ n : Fin sys.N, pB n) / sys.N ≤ sys.pBAve}
  have hC1_closed : IsClosed C1 := by
    have hcont : Continuous fun pB : Fin sys.N → ℝ ↦ (∑ n : Fin sys.N, pB n) / sys.N :=
      (continuous_finsetSum _ fun n _ ↦ continuous_apply n).div_const _
    exact isClosed_le hcont continuous_const
  let C2 : Set (Fin sys.N → ℝ) :=
    ⋂ n : Fin sys.N, {pB | interferenceAtPU sys {s0 with pB := pB} n ≤ sys.gammaThresh}
  have hC2_closed : IsClosed C2 := by
    refine isClosed_iInter fun n ↦ ?_
    let c : ℝ :=
      losProb sys.a sys.b (s0.thetaBD n) *
          (sys.gamma / dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaL) +
        nlosProb sys.a sys.b (s0.thetaBD n) *
          (sys.gamma * sys.mu / dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaN)
    have heq : (fun pB : Fin sys.N → ℝ ↦ interferenceAtPU sys {s0 with pB := pB} n) =
        fun pB ↦ pB n * c := by
      ext pB
      exact interferenceAtPU_with_pB sys s0 pB n
    have hcont : Continuous fun pB : Fin sys.N → ℝ ↦
        interferenceAtPU sys {s0 with pB := pB} n := by
      rw [heq]
      exact (continuous_apply n).mul continuous_const
    exact isClosed_le hcont continuous_const
  have hK_eq : K = box ∩ (C1 ∩ C2) := by
    ext pB
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc,
      Set.mem_iInter, K, box, C1, C2]
  have hK_cpt : IsCompact K := by
    rw [hK_eq]
    exact hbox_cpt.inter_right (hC1_closed.inter hC2_closed)
  have hs0_mem : s0.pB ∈ K := by
    refine ⟨fun n ↦ ⟨h0.pB_nonneg n, h0.pB_le_max n⟩, h0.pB_avg_le, fun n ↦ ?_⟩
    simpa only [interferenceAtPU_def] using h0.interference_le n
  have hcont_obj :
      ContinuousOn (fun pB : Fin sys.N → ℝ ↦ avgRateLB sys {s0 with pB := pB}) K := by
    have hterm : ∀ n : Fin sys.N, ∀ r : Fin R, ContinuousOn
        (fun pB : Fin sys.N → ℝ ↦
          s0.alpha r n * (losProb sys.a sys.b (s0.thetaBU r n) *
            losRate sys (pB n) (dist3D (s0.zB n) (s0.qB n) (sys.wU r)))) K := by
      intro n r
      have hlos := (continuousOn_losRate_Ici sys (dist3D (s0.zB n) (s0.qB n) (sys.wU r))
        hphys.gamma_nonneg (dist3D_nonneg _ _ _)).comp
        ((continuous_apply n).continuousOn (s := K)) (fun pB hpB ↦ (hpB.1 n).1)
      exact continuousOn_const.mul (continuousOn_const.mul hlos)
    have hsum : ContinuousOn
        (fun pB : Fin sys.N → ℝ ↦
          (∑ n : Fin sys.N, ∑ r : Fin R, s0.alpha r n *
            (losProb sys.a sys.b (s0.thetaBU r n) *
              losRate sys (pB n) (dist3D (s0.zB n) (s0.qB n) (sys.wU r)))) / sys.N) K :=
      (continuousOn_finsetSum _ fun n _ ↦
        continuousOn_finsetSum _ fun r _ ↦ hterm n r).div_const _
    exact hsum.congr fun pB _ ↦ avgRateLB_with_pB sys s0 pB
  rcases hK_cpt.exists_isMaxOn ⟨s0.pB, hs0_mem⟩ hcont_obj with ⟨pB1, hpB1_K, hmax⟩
  refine ⟨pB1, ?_, fun pB eta h21 ↦ ?_⟩
  · rw [IsFeasibleP21_def]
    refine ⟨?_, hpB1_K.2.2, hpB1_K.1, hpB1_K.2.1⟩
    rw [avgRateLB_with_pB]
  · have hpB_K : pB ∈ K := ⟨fun n ↦ ⟨h21.pB_nonneg n, h21.pB_le_max n⟩,
      h21.pB_avg_le, h21.interference_le⟩
    exact h21.rate_le_avgRateLB.trans (hmax hpB_K)

/-- Existence of a Step 2 update for any `P₀`-feasible state under `sys.Physical`. -/
theorem exists_alg1Step2 {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) :
    ∃ pB1, IsAlg1Step2 sys s0 {s0 with pB := pB1} := by
  rcases exists_optimal_P21 sys s0 hphys h0 with ⟨pB1, h21, hopt⟩
  exact ⟨pB1, pB1, avgRateLB sys {s0 with pB := pB1}, rfl, h21, hopt⟩

/-- Step 3 of Algorithm 1 (`double.tex:774-775`, `(29)`): updates `(qB, vXY)` via a user-avoiding
feasible point of the convex inner tightening `P_{3.2}` achieving at least `avgRateLB sys s0`,
and recomputes elevation angles `(1a)`–`(1b)`. -/
def IsAlg1Step3 {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) : Prop :=
  ∃ qB1 vXY1 thetaBU1 thetaBD1 eta3 lambdaB1 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1 rD1,
    IsFeasibleP32Convex sys s0 qB1 vXY1 thetaBU1 thetaBD1 eta3 lambdaB1 xL1 pL1 pN1 phiBD1
      tRL1 tDL1 tDN1 rD1 ∧
      (∀ n r, qB1 n ≠ sys.wU r) ∧
      avgRateLB sys s0 ≤ eta3 ∧
      s1 =
        { alpha := s0.alpha
          pB := s0.pB
          thetaBU := fun r n ↦ elevationAngle (s0.zB n) (qB1 n) (sys.wU r)
          thetaBD := fun n ↦ elevationAngle (s0.zB n) (qB1 n) sys.wD
          qB := qB1
          vXY := vXY1
          zB := s0.zB
          vZ := s0.vZ }

/-- Definitional characterization of `IsAlg1Step3`. -/
theorem IsAlg1Step3_def {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) :
    IsAlg1Step3 sys s0 s1 ↔
      ∃ qB1 vXY1 thetaBU1 thetaBD1 eta3 lambdaB1 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1 rD1,
        IsFeasibleP32Convex sys s0 qB1 vXY1 thetaBU1 thetaBD1 eta3 lambdaB1 xL1 pL1 pN1 phiBD1
          tRL1 tDL1 tDN1 rD1 ∧
          (∀ n r, qB1 n ≠ sys.wU r) ∧
          avgRateLB sys s0 ≤ eta3 ∧
          s1 =
            { alpha := s0.alpha
              pB := s0.pB
              thetaBU := fun r n ↦ elevationAngle (s0.zB n) (qB1 n) (sys.wU r)
              thetaBD := fun n ↦ elevationAngle (s0.zB n) (qB1 n) sys.wD
              qB := qB1
              vXY := vXY1
              zB := s0.zB
              vZ := s0.vZ } := by
  rfl

/-- Any user-avoiding maximizer of `IsFeasibleP32Convex` realizes Step 3 of Algorithm 1 via
`h0.to_P32Convex`. -/
theorem IsAlg1Step3.of_optimal_P32Convex {R : ℕ} {sys : SystemParams R}
    {s0 : CRNState sys.N R} (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0)
    (htraj0 : TrajAvoidsUsers sys s0.qB)
    {qB1 vXY1 : Fin sys.N → EuclideanSpace ℝ (Fin 2)}
    {thetaBU1 : Fin R → Fin sys.N → ℝ} {thetaBD1 : Fin sys.N → ℝ} {eta3 : ℝ}
    {lambdaB1 : Fin sys.N → ℝ} {xL1 : Fin R → Fin sys.N → ℝ}
    {pL1 pN1 phiBD1 : Fin sys.N → ℝ} {tRL1 : Fin R → Fin sys.N → ℝ}
    {tDL1 tDN1 rD1 : Fin sys.N → ℝ}
    (hc : IsFeasibleP32Convex sys s0 qB1 vXY1 thetaBU1 thetaBD1 eta3 lambdaB1 xL1 pL1 pN1 phiBD1
      tRL1 tDL1 tDN1 rD1)
    (huser : ∀ n r, qB1 n ≠ sys.wU r)
    (hmax : ∀ qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD tRL tDL tDN rD,
      IsFeasibleP32Convex sys s0 qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD
        tRL tDL tDN rD → eta ≤ eta3) :
    IsAlg1Step3 sys s0
      { alpha := s0.alpha
        pB := s0.pB
        thetaBU := fun r n ↦ elevationAngle (s0.zB n) (qB1 n) (sys.wU r)
        thetaBD := fun n ↦ elevationAngle (s0.zB n) (qB1 n) sys.wD
        qB := qB1
        vXY := vXY1
        zB := s0.zB
        vZ := s0.vZ } := by
  have heta : avgRateLB sys s0 ≤ eta3 :=
    hmax _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h0.to_P32Convex hphys htraj0)
  exact ⟨qB1, vXY1, thetaBU1, thetaBD1, eta3, lambdaB1, xL1, pL1, pN1, phiBD1, tRL1, tDL1,
    tDN1, rD1, hc, huser, heta, rfl⟩

/-- Canonical self-step realization of Step 3 at any `P₀`-feasible user-avoiding state `s0`. -/
theorem IsAlg1Step3.of_self {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    IsAlg1Step3 sys s0 s0 := by
  refine ⟨s0.qB, s0.vXY, s0.thetaBU, s0.thetaBD, avgRateLB sys s0,
    fun n ↦ canonicalLambdaB sys (s0.vXY n), canonicalXRL sys s0, canonicalPL sys s0,
    canonicalPN sys s0, s0.thetaBD, canonicalTRL sys s0, canonicalTDL sys s0,
    canonicalTDN sys s0, fun n ↦ ‖s0.qB n - sys.wD‖,
    h0.to_P32Convex hphys htraj0, htraj0.ne_wU, le_rfl, ?_⟩
  exact CRNState.ext rfl rfl (funext fun r ↦ funext fun n ↦ h0.thetaBU_eq r n)
    (funext fun n ↦ h0.thetaBD_eq n) rfl rfl rfl rfl

/-- Step 3 (`(29)` `(a)`–`(b)`–`(c)`) preserves `IsFeasibleP0` and `TrajAvoidsUsers`, and yields
`avgRateLB sys s0 ≤ avgRateLB sys s1` via `IsFeasibleP32Convex.to_IsFeasibleP0`. -/
theorem IsAlg1Step3.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R}
    {s0 s1 : CRNState sys.N R} (hstep : IsAlg1Step3 sys s0 s1) (hphys : sys.Physical)
    (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ avgRateLB sys s0 ≤ avgRateLB sys s1 := by
  rcases hstep with ⟨qB1, vXY1, thetaBU1, thetaBD1, eta3, lambdaB1, xL1, pL1, pN1, phiBD1,
    tRL1, tDL1, tDN1, rD1, hc, huser, heta, hs1⟩
  subst hs1
  obtain ⟨hp0, htraj1, heta_le⟩ := hc.to_IsFeasibleP0 hphys h0 htraj0 huser
  exact ⟨hp0, htraj1, heta.trans heta_le⟩

/-- Step 4 of Algorithm 1 (`double.tex:776`, `(30)`): updates `(zB, vZ)` via a feasible point of
`P_{4.2}` achieving at least `avgRateLB sys s0`, and recomputes elevation angles `(1a)`–`(1b)`. -/
def IsAlg1Step4 {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) : Prop :=
  ∃ zB1 vZ1 thetaBU1 thetaBD1 eta4 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1,
    IsFeasibleP42 sys s0 zB1 vZ1 thetaBU1 thetaBD1 eta4 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1 ∧
      avgRateLB sys s0 ≤ eta4 ∧
      s1 =
        { alpha := s0.alpha
          pB := s0.pB
          thetaBU := fun r n ↦ elevationAngle (zB1 n) (s0.qB n) (sys.wU r)
          thetaBD := fun n ↦ elevationAngle (zB1 n) (s0.qB n) sys.wD
          qB := s0.qB
          vXY := s0.vXY
          zB := zB1
          vZ := vZ1 }

/-- Definitional characterization of `IsAlg1Step4`. -/
theorem IsAlg1Step4_def {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R) :
    IsAlg1Step4 sys s0 s1 ↔
      ∃ zB1 vZ1 thetaBU1 thetaBD1 eta4 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1,
        IsFeasibleP42 sys s0 zB1 vZ1 thetaBU1 thetaBD1 eta4 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1 ∧
          avgRateLB sys s0 ≤ eta4 ∧
          s1 =
            { alpha := s0.alpha
              pB := s0.pB
              thetaBU := fun r n ↦ elevationAngle (zB1 n) (s0.qB n) (sys.wU r)
              thetaBD := fun n ↦ elevationAngle (zB1 n) (s0.qB n) sys.wD
              qB := s0.qB
              vXY := s0.vXY
              zB := zB1
              vZ := vZ1 } := by
  rfl

/-- Any maximizer of `IsFeasibleP42` realizes Step 4 of Algorithm 1 via `h0.to_P42`. -/
theorem IsAlg1Step4.of_optimal_P42 {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0)
    {zB1 vZ1 : Fin sys.N → ℝ} {thetaBU1 : Fin R → Fin sys.N → ℝ}
    {thetaBD1 : Fin sys.N → ℝ} {eta4 : ℝ} {xL1 : Fin R → Fin sys.N → ℝ}
    {pL1 pN1 phiBD1 : Fin sys.N → ℝ} {tRL1 : Fin R → Fin sys.N → ℝ}
    {tDL1 tDN1 : Fin sys.N → ℝ}
    (hp42 : IsFeasibleP42 sys s0 zB1 vZ1 thetaBU1 thetaBD1 eta4 xL1 pL1 pN1 phiBD1 tRL1 tDL1 tDN1)
    (hmax : ∀ zB vZ thetaBU thetaBD eta xL pL pN phiBD tRL tDL tDN,
      IsFeasibleP42 sys s0 zB vZ thetaBU thetaBD eta xL pL pN phiBD tRL tDL tDN → eta ≤ eta4) :
    IsAlg1Step4 sys s0
      { alpha := s0.alpha
        pB := s0.pB
        thetaBU := fun r n ↦ elevationAngle (zB1 n) (s0.qB n) (sys.wU r)
        thetaBD := fun n ↦ elevationAngle (zB1 n) (s0.qB n) sys.wD
        qB := s0.qB
        vXY := s0.vXY
        zB := zB1
        vZ := vZ1 } := by
  have heta : avgRateLB sys s0 ≤ eta4 :=
    hmax _ _ _ _ _ _ _ _ _ _ _ _ (h0.to_P42 hphys)
  exact ⟨zB1, vZ1, thetaBU1, thetaBD1, eta4, xL1, pL1, pN1, phiBD1, tRL1, tDL1, tDN1,
    hp42, heta, rfl⟩

/-- Canonical self-step realization of Step 4 at any `P₀`-feasible state `s0`. -/
theorem IsAlg1Step4.of_self {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) :
    IsAlg1Step4 sys s0 s0 := by
  refine ⟨s0.zB, s0.vZ, s0.thetaBU, s0.thetaBD, avgRateLB sys s0,
    canonicalXRL sys s0, canonicalPL sys s0, canonicalPN sys s0, s0.thetaBD,
    canonicalTRL sys s0, canonicalTDL sys s0, canonicalTDN sys s0,
    h0.to_P42 hphys, le_rfl, ?_⟩
  exact CRNState.ext rfl rfl (funext fun r ↦ funext fun n ↦ h0.thetaBU_eq r n)
    (funext fun n ↦ h0.thetaBD_eq n) rfl rfl rfl rfl

/-- Step 4 (`(30)` `(a)`–`(b)`–`(c)`) preserves `IsFeasibleP0` and `TrajAvoidsUsers`, and yields
`avgRateLB sys s0 ≤ avgRateLB sys s1` via `IsFeasibleP42.to_IsFeasibleP0`. -/
theorem IsAlg1Step4.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R}
    {s0 s1 : CRNState sys.N R} (hstep : IsAlg1Step4 sys s0 s1) (hphys : sys.Physical)
    (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ avgRateLB sys s0 ≤ avgRateLB sys s1 := by
  rcases hstep with ⟨zB1, vZ1, thetaBU1, thetaBD1, eta4, xL1, pL1, pN1, phiBD1,
    tRL1, tDL1, tDN1, hp42, heta, hs1⟩
  subst hs1
  obtain ⟨hp0, htraj1, heta_le⟩ := hp42.to_IsFeasibleP0 hphys h0 htraj0
  exact ⟨hp0, htraj1, heta.trans heta_le⟩

/-! ### 2. Full Iteration, Sequences, and Convergence Theorem (Section IV-E, `(31)`) -/

/-- One full four-block outer iteration of Algorithm 1 (`double.tex:770-777`, `(31)`). -/
def IsAlg1FullIteration {R : ℕ} (sys : SystemParams R) (s0 s4 : CRNState sys.N R) : Prop :=
  ∃ s1 s2 s3,
    IsAlg1Step1 sys s0 s1 ∧
      IsAlg1Step2 sys s1 s2 ∧
      IsAlg1Step3 sys s2 s3 ∧
      IsAlg1Step4 sys s3 s4

/-- Definitional characterization of `IsAlg1FullIteration`. -/
theorem IsAlg1FullIteration_def {R : ℕ} (sys : SystemParams R)
    (s0 s4 : CRNState sys.N R) :
    IsAlg1FullIteration sys s0 s4 ↔
      ∃ s1 s2 s3,
        IsAlg1Step1 sys s0 s1 ∧
          IsAlg1Step2 sys s1 s2 ∧
          IsAlg1Step3 sys s2 s3 ∧
          IsAlg1Step4 sys s3 s4 := by
  rfl

/-- Sequence of iterates produced by Algorithm 1 starting from a feasible user-avoiding state. -/
def IsAlg1Sequence {R : ℕ} (sys : SystemParams R) (seq : ℕ → CRNState sys.N R) : Prop :=
  IsFeasibleP0 sys (seq 0) ∧
    TrajAvoidsUsers sys (seq 0).qB ∧
    ∀ k : ℕ, IsAlg1FullIteration sys (seq k) (seq (k + 1))

/-- Definitional characterization of `IsAlg1Sequence`. -/
theorem IsAlg1Sequence_def {R : ℕ} (sys : SystemParams R) (seq : ℕ → CRNState sys.N R) :
    IsAlg1Sequence sys seq ↔
      IsFeasibleP0 sys (seq 0) ∧
        TrajAvoidsUsers sys (seq 0).qB ∧
        ∀ k : ℕ, IsAlg1FullIteration sys (seq k) (seq (k + 1)) := by
  rfl

/-- Single-iteration invariance and monotonicity `(31)`: one full iteration of Algorithm 1
preserves `IsFeasibleP0`, `TrajAvoidsUsers`, and `avgRateLB sys s0 ≤ avgRateLB sys s4`. -/
theorem IsAlg1FullIteration.feasible_and_monotone {R : ℕ} {sys : SystemParams R}
    {s0 s4 : CRNState sys.N R} (hiter : IsAlg1FullIteration sys s0 s4)
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP0 sys s4 ∧ TrajAvoidsUsers sys s4.qB ∧ avgRateLB sys s0 ≤ avgRateLB sys s4 := by
  rcases hiter with ⟨s1, s2, s3, hs1, hs2, hs3, hs4⟩
  obtain ⟨h1, htraj1, hr1⟩ := hs1.to_IsFeasibleP0 h0 htraj0
  obtain ⟨h2, htraj2, hr2⟩ := hs2.to_IsFeasibleP0 h1 htraj1
  obtain ⟨h3, htraj3, hr3⟩ := hs3.to_IsFeasibleP0 hphys h2 htraj2
  obtain ⟨h4, htraj4, hr4⟩ := hs4.to_IsFeasibleP0 hphys h3 htraj3
  exact ⟨h4, htraj4, hr1.trans (hr2.trans (hr3.trans hr4))⟩

/-- Every iterate in an Algorithm 1 sequence satisfies `IsFeasibleP0` and `TrajAvoidsUsers`. -/
theorem IsAlg1Sequence.feasible_and_avoidsUsers {R : ℕ} {sys : SystemParams R}
    {seq : ℕ → CRNState sys.N R} (hseq : IsAlg1Sequence sys seq) (hphys : sys.Physical) :
    ∀ k : ℕ, IsFeasibleP0 sys (seq k) ∧ TrajAvoidsUsers sys (seq k).qB := by
  intro k
  induction k with
  | zero => exact ⟨hseq.1, hseq.2.1⟩
  | succ k ih =>
    obtain ⟨hk, htk, _⟩ := (hseq.2.2 k).feasible_and_monotone hphys ih.1 ih.2
    exact ⟨hk, htk⟩

/-- Every iterate in an Algorithm 1 sequence satisfies `IsFeasibleP0`. -/
theorem IsAlg1Sequence.feasible {R : ℕ} {sys : SystemParams R}
    {seq : ℕ → CRNState sys.N R} (hseq : IsAlg1Sequence sys seq) (hphys : sys.Physical)
    (k : ℕ) : IsFeasibleP0 sys (seq k) :=
  (hseq.feasible_and_avoidsUsers hphys k).1

/-- Every iterate in an Algorithm 1 sequence satisfies `TrajAvoidsUsers`. -/
theorem IsAlg1Sequence.avoidsUsers {R : ℕ} {sys : SystemParams R}
    {seq : ℕ → CRNState sys.N R} (hseq : IsAlg1Sequence sys seq) (hphys : sys.Physical)
    (k : ℕ) : TrajAvoidsUsers sys (seq k).qB :=
  (hseq.feasible_and_avoidsUsers hphys k).2

/-- Monotonicity of the objective values `k ↦ avgRateLB sys (seq k)` along Algorithm 1. -/
theorem IsAlg1Sequence.monotone {R : ℕ} {sys : SystemParams R}
    {seq : ℕ → CRNState sys.N R} (hseq : IsAlg1Sequence sys seq) (hphys : sys.Physical) :
    Monotone (fun k ↦ avgRateLB sys (seq k)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  exact ((hseq.2.2 k).feasible_and_monotone hphys (hseq.feasible hphys k)
    (hseq.avoidsUsers hphys k)).2.2

/-- **Main Convergence Theorem** (`Section IV-E`, `double.tex:811-817`): every Algorithm 1
sequence produces a monotonically non-decreasing sequence of objective values converging to a
finite limit `L` bounded above by `log₂(1 + P_B^{max} γ / H_{min}^{α_L})`. -/
theorem IsAlg1Sequence.converges {R : ℕ} {sys : SystemParams R}
    {seq : ℕ → CRNState sys.N R} (hseq : IsAlg1Sequence sys seq) (hphys : sys.Physical) :
    ∃ L ≤ Real.logb 2 (1 + sys.pBMax * sys.gamma / sys.hMin ^ sys.alphaL),
      Filter.Tendsto (fun k ↦ avgRateLB sys (seq k)) Filter.atTop (nhds L) := by
  set U := Real.logb 2 (1 + sys.pBMax * sys.gamma / sys.hMin ^ sys.alphaL)
  have hle : ∀ k : ℕ, avgRateLB sys (seq k) ≤ U :=
    fun k ↦ (hseq.feasible hphys k).avgRateLB_le_upperBound hphys
  have hmono : Monotone (fun k ↦ avgRateLB sys (seq k)) := hseq.monotone hphys
  have hbdd : BddAbove (Set.range fun k ↦ avgRateLB sys (seq k)) :=
    ⟨U, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  exact ⟨⨆ k, avgRateLB sys (seq k), ciSup_le hle, tendsto_atTop_ciSup hmono hbdd⟩

/-- Finite-step `ε`-termination guarantee for Algorithm 1 (`double.tex:768-769, 820`): for any
tolerance `ε > 0`, consecutive rate increments eventually drop below `ε`. -/
theorem IsAlg1Sequence.terminates_within_tol {R : ℕ} {sys : SystemParams R}
    {seq : ℕ → CRNState sys.N R} (hseq : IsAlg1Sequence sys seq) (hphys : sys.Physical)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ K : ℕ, ∀ k ≥ K, avgRateLB sys (seq (k + 1)) - avgRateLB sys (seq k) ≤ eps := by
  rcases hseq.converges hphys with ⟨L, _, htend⟩
  have hcauchy : CauchySeq (fun k ↦ avgRateLB sys (seq k)) := htend.cauchySeq
  rcases Metric.cauchySeq_iff.mp hcauchy eps heps with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  have hdist : dist (avgRateLB sys (seq (k + 1))) (avgRateLB sys (seq k)) < eps :=
    hK (k + 1) (Nat.le_succ_of_le hk) k hk
  rw [Real.dist_eq] at hdist
  exact (le_abs_self _).trans hdist.le

/-! ### 3. General Sequence Existence and Table-II Strict Improvement Witness -/

/-- Existence of a valid full iteration of Algorithm 1 from any `P₀`-feasible user-avoiding state
under `sys.Physical`. -/
theorem exists_alg1_full_iteration {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    ∃ s4, IsAlg1FullIteration sys s0 s4 ∧ IsFeasibleP0 sys s4 ∧ TrajAvoidsUsers sys s4.qB := by
  let s1 := {s0 with alpha := bestBinarySchedule sys s0}
  have hs1 : IsAlg1Step1 sys s0 s1 := bestBinarySchedule_isAlg1Step1 sys s0
  obtain ⟨h1, htraj1, _⟩ := hs1.to_IsFeasibleP0 h0 htraj0
  obtain ⟨pB2, hs2⟩ := exists_alg1Step2 sys s1 hphys h1
  let s2 := {s1 with pB := pB2}
  obtain ⟨h2, htraj2, _⟩ := hs2.to_IsFeasibleP0 h1 htraj1
  have hs3 : IsAlg1Step3 sys s2 s2 := IsAlg1Step3.of_self hphys h2 htraj2
  have hs4 : IsAlg1Step4 sys s2 s2 := IsAlg1Step4.of_self hphys h2
  exact ⟨s2, ⟨s1, s2, s2, hs1, hs2, hs3, hs4⟩, h2, htraj2⟩

/-- For every physically valid system and every `P₀`-feasible user-avoiding initial state `s0`,
there exists an Algorithm 1 sequence starting at `s0`. -/
theorem exists_alg1_sequence_of_init {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    ∃ seq : ℕ → CRNState sys.N R, seq 0 = s0 ∧ IsAlg1Sequence sys seq := by
  let V := {s : CRNState sys.N R // IsFeasibleP0 sys s ∧ TrajAvoidsUsers sys s.qB}
  let step : V → V := fun x ↦
    let h := exists_alg1_full_iteration hphys x.2.1 x.2.2
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  let seqV : ℕ → V := Nat.rec ⟨s0, h0, htraj0⟩ fun _ x ↦ step x
  refine ⟨fun k ↦ (seqV k).1, rfl, h0, htraj0, fun k ↦ ?_⟩
  exact (Classical.choose_spec (exists_alg1_full_iteration hphys (seqV k).2.1 (seqV k).2.2)).1

private lemma two_le_ten_rpow_nine_tenths : (2 : ℝ) ≤ (10 : ℝ) ^ ((9 : ℝ) / 10) := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
  have hrpow : ((10 : ℝ) ^ ((9 : ℝ) / 10)) ^ (10 : ℕ) = (10 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hrpow]
  norm_num

private lemma table1Params_alphaL : table1Params.alphaL = 11 / 5 := by
  rw [table1Params_def]

private lemma table1Params_alphaN : table1Params.alphaN = 7 / 2 := by
  rw [table1Params_def]

private lemma table1Params_mu : table1Params.mu = (10 : ℝ)⁻¹ ^ 2 := by
  rw [table1Params_def]

private lemma table1Params_pBMax : table1Params.pBMax = 2 / 5 := by
  rw [table1Params_def]

private lemma table1Params_pBAve : table1Params.pBAve = 1 / 10 := by
  rw [table1Params_def]

private lemma table1Params_gammaThresh :
    table1Params.gammaThresh = (10 : ℝ) ^ (-(121 : ℝ) / 10) := by
  rw [table1Params_def]

private lemma table1HoverState_pB (n : Fin table1Params.N) :
    table1HoverState.pB n = (10 : ℝ)⁻¹ ^ 18 := by
  rw [table1HoverState_def]

private lemma table1HoverState_zB (n : Fin table1Params.N) :
    table1HoverState.zB n = 30 := by
  rw [table1HoverState_def]

private lemma table1_doublePower_feasibleP21 (s1 : CRNState table1Params.N 4)
    (hpB : s1.pB = table1HoverState.pB) (hzB : s1.zB = table1HoverState.zB)
    (halpha : ∀ r n, 0 ≤ s1.alpha r n) (hrate : 0 < avgRateLB table1Params s1) :
    let pB' : Fin table1Params.N → ℝ := fun _ ↦ 2 * (10 : ℝ)⁻¹ ^ 18
    IsFeasibleP21 table1Params s1 pB' (avgRateLB table1Params {s1 with pB := pB'}) ∧
      avgRateLB table1Params s1 < avgRateLB table1Params {s1 with pB := pB'} := by
  intro pB'
  have hz30 : ∀ n : Fin table1Params.N, s1.zB n = 30 := fun n ↦ by
    rw [congrFun hzB n, table1HoverState_zB]
  have hp18 : ∀ n : Fin table1Params.N, s1.pB n = (10 : ℝ)⁻¹ ^ 18 := fun n ↦ by
    rw [congrFun hpB n, table1HoverState_pB]
  have hinterf : ∀ n : Fin table1Params.N,
      interferenceAtPU table1Params {s1 with pB := pB'} n ≤ table1Params.gammaThresh := by
    intro n
    rw [interferenceAtPU_def]
    set d := dist3D (s1.zB n) (s1.qB n) table1Params.wD
    have hd_ge : (30 : ℝ) ≤ d := by
      dsimp only [d]
      rw [hz30 n]
      exact z_le_dist3D (by norm_num) _ _
    have hd_ge1 : (1 : ℝ) ≤ d := by linarith
    have h900_L : (900 : ℝ) ≤ d ^ table1Params.alphaL := by
      have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
      have hexp : d ^ (2 : ℝ) ≤ d ^ table1Params.alphaL :=
        Real.rpow_le_rpow_of_exponent_le hd_ge1 (by rw [table1Params_alphaL]; norm_num)
      linarith [show (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) by norm_num]
    have h900_N : (900 : ℝ) ≤ d ^ table1Params.alphaN := by
      have hsq : (30 : ℝ) ^ (2 : ℝ) ≤ d ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hd_ge (by norm_num)
      have hexp : d ^ (2 : ℝ) ≤ d ^ table1Params.alphaN :=
        Real.rpow_le_rpow_of_exponent_le hd_ge1 (by rw [table1Params_alphaN]; norm_num)
      linarith [show (900 : ℝ) = (30 : ℝ) ^ (2 : ℝ) by norm_num]
    have hpB_gamma : pB' n * table1Params.gamma = 2 * (10 : ℝ)⁻¹ ^ 11 := by
      rw [table1Params_gamma]
      change (2 * (10 : ℝ)⁻¹ ^ 18) * (10 : ℝ) ^ 7 = 2 * (10 : ℝ)⁻¹ ^ 11
      norm_num
    have hL_le : pB' n * table1Params.gamma / d ^ table1Params.alphaL ≤
        2 * (10 : ℝ)⁻¹ ^ 13 := by
      rw [hpB_gamma]
      calc 2 * (10 : ℝ)⁻¹ ^ 11 / d ^ table1Params.alphaL
          ≤ 2 * (10 : ℝ)⁻¹ ^ 11 / 900 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h900_L
        _ ≤ 2 * (10 : ℝ)⁻¹ ^ 13 := by norm_num
    have hN_le : pB' n * table1Params.gamma * table1Params.mu / d ^ table1Params.alphaN ≤
        2 * (10 : ℝ)⁻¹ ^ 13 := by
      rw [hpB_gamma, table1Params_mu]
      calc 2 * (10 : ℝ)⁻¹ ^ 11 * ((10 : ℝ)⁻¹ ^ 2) / d ^ table1Params.alphaN
          ≤ 2 * (10 : ℝ)⁻¹ ^ 11 * ((10 : ℝ)⁻¹ ^ 2) / 900 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h900_N
        _ ≤ 2 * (10 : ℝ)⁻¹ ^ 13 := by norm_num
    have hprobL : 0 ≤ losProb table1Params.a table1Params.b (s1.thetaBD n) :=
      (losProb_pos table1Params_physical.a_pos.le).le
    have hprobN : 0 ≤ nlosProb table1Params.a table1Params.b (s1.thetaBD n) :=
      nlosProb_nonneg table1Params_physical.a_pos.le
    have hcomb : losProb table1Params.a table1Params.b (s1.thetaBD n) *
          (pB' n * table1Params.gamma / d ^ table1Params.alphaL) +
        nlosProb table1Params.a table1Params.b (s1.thetaBD n) *
          (pB' n * table1Params.gamma * table1Params.mu / d ^ table1Params.alphaN) ≤
        2 * (10 : ℝ)⁻¹ ^ 13 := by
      calc _ ≤ losProb table1Params.a table1Params.b (s1.thetaBD n) * (2 * (10 : ℝ)⁻¹ ^ 13) +
            nlosProb table1Params.a table1Params.b (s1.thetaBD n) * (2 * (10 : ℝ)⁻¹ ^ 13) :=
          add_le_add (mul_le_mul_of_nonneg_left hL_le hprobL)
            (mul_le_mul_of_nonneg_left hN_le hprobN)
        _ = (losProb table1Params.a table1Params.b (s1.thetaBD n) +
              nlosProb table1Params.a table1Params.b (s1.thetaBD n)) * (2 * (10 : ℝ)⁻¹ ^ 13) := by
          ring
        _ = 2 * (10 : ℝ)⁻¹ ^ 13 := by rw [losProb_add_nlosProb, one_mul]
    have hthresh : 2 * (10 : ℝ)⁻¹ ^ 13 ≤ table1Params.gammaThresh := by
      rw [table1Params_gammaThresh]
      have hpow : (10 : ℝ)⁻¹ ^ 13 = (10 : ℝ) ^ (-13 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), inv_pow]
        norm_num
      have hsplit : (10 : ℝ) ^ (-(121 : ℝ) / 10) =
          (10 : ℝ) ^ ((9 : ℝ) / 10) * (10 : ℝ) ^ (-13 : ℝ) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        norm_num
      rw [hpow, hsplit]
      exact mul_le_mul_of_nonneg_right two_le_ten_rpow_nine_tenths (by positivity)
    exact hcomb.trans hthresh
  have hp21 : IsFeasibleP21 table1Params s1 pB'
      (avgRateLB table1Params {s1 with pB := pB'}) := by
    rw [IsFeasibleP21_def]
    refine ⟨?_, hinterf, fun _ ↦ ⟨by positivity, ?_⟩, ?_⟩
    · rw [avgRateLB_with_pB]
    · rw [table1Params_pBMax]
      norm_num
    · rw [table1Params_pBAve]
      dsimp only [pB']
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, table1Params_N,
        nsmul_eq_mul]
      norm_num
  have hlt : avgRateLB table1Params s1 < avgRateLB table1Params {s1 with pB := pB'} := by
    have hpos_slot : ∀ r : Fin 4, ∀ n : Fin table1Params.N,
        slotRateLB table1Params s1 r n < slotRateLB table1Params {s1 with pB := pB'} r n := by
      intro r n
      rw [slotRateLB_def, slotRateLB_with_pB]
      refine mul_lt_mul_of_pos_left ?_ (losProb_pos table1Params_physical.a_pos.le)
      rw [losRate_def, losRate_def, Real.logb, Real.logb]
      refine div_lt_div_of_pos_right (Real.log_lt_log ?_ ?_) (Real.log_pos one_lt_two)
      · have hd_pos : 0 < dist3D (s1.zB n) (s1.qB n) (table1Params.wU r) :=
          dist3D_pos_of_z_pos (by rw [hz30 n]; norm_num) _ _
        have hpow_pos : 0 < dist3D (s1.zB n) (s1.qB n) (table1Params.wU r) ^
            table1Params.alphaL :=
          Real.rpow_pos_of_pos hd_pos _
        have hp_nonneg : 0 ≤ s1.pB n := by
          rw [hp18 n]
          positivity
        have hterm : 0 ≤ s1.pB n * table1Params.gamma /
            dist3D (s1.zB n) (s1.qB n) (table1Params.wU r) ^ table1Params.alphaL :=
          div_nonneg (mul_nonneg hp_nonneg table1Params_physical.gamma_nonneg) hpow_pos.le
        linarith
      · have hd_pos : 0 < dist3D (s1.zB n) (s1.qB n) (table1Params.wU r) :=
          dist3D_pos_of_z_pos (by rw [hz30 n]; norm_num) _ _
        have hpow_pos : 0 < dist3D (s1.zB n) (s1.qB n) (table1Params.wU r) ^
            table1Params.alphaL :=
          Real.rpow_pos_of_pos hd_pos _
        have hgamma_pos : 0 < table1Params.gamma := by
          rw [table1Params_gamma]
          positivity
        have hp_lt : s1.pB n < pB' n := by
          rw [hp18 n]
          norm_num [pB']
        have hnum_lt : s1.pB n * table1Params.gamma < pB' n * table1Params.gamma :=
          mul_lt_mul_of_pos_right hp_lt hgamma_pos
        linarith [div_lt_div_of_pos_right hnum_lt hpow_pos]
    have hpos_alpha : ∃ n0 : Fin table1Params.N, ∃ r0 : Fin 4, 0 < s1.alpha r0 n0 := by
      by_contra! hzero
      have hzero_eq : ∀ n r, s1.alpha r n = 0 :=
        fun n r ↦ le_antisymm (hzero n r) (halpha r n)
      have havg0 : avgRateLB table1Params s1 = 0 := by
        simp [avgRateLB_def, sumSlotRateLB_def, hzero_eq]
      linarith
    rcases hpos_alpha with ⟨n0, r0, hr0_pos⟩
    have hN_pos : (0 : ℝ) < table1Params.N := table1Params_physical.N_pos_real
    rw [avgRateLB_def, avgRateLB_def]
    refine div_lt_div_of_pos_right ?_ hN_pos
    refine Finset.sum_lt_sum (fun n _ ↦ ?_) ⟨n0, Finset.mem_univ n0, ?_⟩
    · rw [sumSlotRateLB_def, sumSlotRateLB_def]
      exact Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (hpos_slot r n).le (halpha r n)
    · rw [sumSlotRateLB_def, sumSlotRateLB_def]
      exact Finset.sum_lt_sum
        (fun r _ ↦ mul_le_mul_of_nonneg_left (hpos_slot r n0).le (halpha r n0))
        ⟨r0, Finset.mem_univ r0, mul_lt_mul_of_pos_left (hpos_slot r0 n0) hr0_pos⟩
  exact ⟨hp21, hlt⟩

/-- Any full iteration of Algorithm 1 starting from `table1HoverState` achieves a strict
improvement in `avgRateLB table1Params`. -/
theorem IsAlg1FullIteration.strict_improvement_of_table1HoverState
    {s4 : CRNState table1Params.N 4}
    (hiter : IsAlg1FullIteration table1Params table1HoverState s4) :
    avgRateLB table1Params table1HoverState < avgRateLB table1Params s4 := by
  rcases hiter with ⟨s1, s2, s3, hs1, hs2, hs3, hs4⟩
  obtain ⟨h1, htraj1, hr1⟩ :=
    hs1.to_IsFeasibleP0 table1HoverState_feasible table1HoverState_avoids_users
  have hr1_pos : 0 < avgRateLB table1Params s1 :=
    lt_of_lt_of_le table1HoverState_avgRateLB_pos hr1
  rcases hs1 with ⟨alpha1, _, hs1_eq, _, _, _⟩
  have hpB1 : s1.pB = table1HoverState.pB := by rw [hs1_eq]
  have hzB1 : s1.zB = table1HoverState.zB := by rw [hs1_eq]
  obtain ⟨hp21', hlt_p21⟩ := table1_doublePower_feasibleP21 s1 hpB1 hzB1
    h1.alpha_nonneg hr1_pos
  have hopt_s2 : avgRateLB table1Params {s1 with pB := fun _ ↦ 2 * (10 : ℝ)⁻¹ ^ 18} ≤
      avgRateLB table1Params s2 := by
    rcases hs2 with ⟨_, _, _, _, hopt⟩
    exact hopt _ _ hp21'
  obtain ⟨h2, htraj2, _⟩ := hs2.to_IsFeasibleP0 h1 htraj1
  obtain ⟨h3, htraj3, hr3⟩ := hs3.to_IsFeasibleP0 table1Params_physical h2 htraj2
  obtain ⟨_, _, hr4⟩ := hs4.to_IsFeasibleP0 table1Params_physical h3 htraj3
  exact lt_of_le_of_lt hr1 (lt_of_lt_of_le hlt_p21 (hopt_s2.trans (hr3.trans hr4)))

/-- Concrete Table-II witness exhibiting an Algorithm 1 sequence starting at `table1HoverState`
with strict objective improvement in the first iteration and monotone convergence to a finite
limit bounded by the global rate ceiling. -/
theorem table1_alg1_strict_improvement_witness :
    ∃ seq : ℕ → CRNState table1Params.N 4,
      seq 0 = table1HoverState ∧
        IsAlg1Sequence table1Params seq ∧
        avgRateLB table1Params (seq 0) < avgRateLB table1Params (seq 1) ∧
        ∃ L ≤ Real.logb 2
            (1 + table1Params.pBMax * table1Params.gamma /
              table1Params.hMin ^ table1Params.alphaL),
          Filter.Tendsto (fun k ↦ avgRateLB table1Params (seq k)) Filter.atTop (nhds L) := by
  obtain ⟨seq, h0_eq, hseq⟩ := exists_alg1_sequence_of_init table1Params_physical
    table1HoverState_feasible table1HoverState_avoids_users
  have hstrict : avgRateLB table1Params (seq 0) < avgRateLB table1Params (seq 1) := by
    rw [h0_eq]
    have hiter := hseq.2.2 0
    rw [h0_eq] at hiter
    exact hiter.strict_improvement_of_table1HoverState
  exact ⟨seq, h0_eq, hseq, hstrict, hseq.converges table1Params_physical⟩

attribute [nolint defsWithUnderscore] IsAlg1Step1 IsAlg1Step2 IsAlg1Step3 IsAlg1Step4
  IsAlg1FullIteration IsAlg1Sequence

end Papers.arxiv_2406_01313
