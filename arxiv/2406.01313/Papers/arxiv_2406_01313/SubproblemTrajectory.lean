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

public import Papers.arxiv_2406_01313.LogRateConvexity
public import Papers.arxiv_2406_01313.SCAInequalities
public import Papers.arxiv_2406_01313.SystemModel

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Optimization.Convex.TangentMinorant

/-!
# Trajectory Subproblems `P_{3.2}` and `P_{4.2}`

This module formalizes Sections IV-C and IV-D of *3D Trajectory Design for Energy-constrained Aerial
CRNs Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`) under standard Lean axioms.

## Main declarations

- `canonicalXRL`, `canonicalTRL`, `canonicalTDL`, `canonicalTDN`, `canonicalPL`, `canonicalPN`,
  `p32ObjLB`: canonical expansion slacks and surrogate objective `\bar{\Phi}_2` with user-indexed
  slacks `x_{r,L}[n]`.
- `IsFeasibleP32`, `IsFeasibleP32Convex`, `IsFeasibleP32Convex.to_IsFeasibleP32`,
  `IsFeasibleP32Convex.convex_comb`, `convex_feasibleSetP32Convex`, `IsFeasibleP0.to_P32Convex`,
  `IsFeasibleP0.to_P32`, `IsFeasibleP32.to_IsFeasibleP0`, `IsFeasibleP32Convex.to_IsFeasibleP0`:
  literal and convexified horizontal trajectory subproblems `P_{3.2}`.
- `IsFeasibleP42`, `IsFeasibleP42.convex_comb`, `convex_feasibleSetP42`, `IsFeasibleP0.to_P42`,
  `IsFeasibleP42.to_IsFeasibleP0`: vertical trajectory subproblem `P_{4.2}`.
- `subproblemTrajectory_witness`: Table II witness verifying canonical slacks at
  `table1HoverState` satisfy both `IsFeasibleP32Convex` and `IsFeasibleP42`.

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: Sections IV-C and IV-D (`(14a)`–`(26b)`)
  and steps `(a)`–`(c)` of `(29)`–`(30)`.

## Formalization Notes

- Repairs the non-convex `(16c)` constraint in `P_{3.2}` via radial
  slack `rD` (`IsFeasibleP32Convex`) and indexes `x_{r,L}[n]` by user `r` in `(19b)`; see
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_01313

open Set

/-! ### 1. Canonical Expansion Slacks and Surrogate Objective `\bar{\Phi}_2` -/

/-- Canonical user-indexed LoS inverse-probability slack `x_{r,L}^{(κ)}[n]`. -/
noncomputable def canonicalXRL {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) : ℝ :=
  1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * s0.thetaBU r n)

/-- Definitional unfolding of `canonicalXRL`. -/
theorem canonicalXRL_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) :
    canonicalXRL sys s0 r n =
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * s0.thetaBU r n) := by rfl

/-- Strict positivity of `canonicalXRL` for `0 ≤ sys.a`. -/
theorem canonicalXRL_pos {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (ha : 0 ≤ sys.a) (r : Fin R) (n : Fin sys.N) :
    0 < canonicalXRL sys s0 r n := by
  rw [canonicalXRL_def]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (Real.exp_pos (-sys.b * s0.thetaBU r n)).le)

/-- Canonical distance-power slack `t_{r,L}^{(κ)}[n] = d_{BU_r}[n]^{α_L}`. -/
noncomputable def canonicalTRL {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) : ℝ :=
  dist3D (s0.zB n) (s0.qB n) (sys.wU r) ^ sys.alphaL

/-- Definitional unfolding of `canonicalTRL`. -/
theorem canonicalTRL_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) :
    canonicalTRL sys s0 r n = dist3D (s0.zB n) (s0.qB n) (sys.wU r) ^ sys.alphaL := by rfl

/-- Strict positivity of `canonicalTRL` when `0 < s0.zB n`. -/
theorem canonicalTRL_pos {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) (hz : 0 < s0.zB n) :
    0 < canonicalTRL sys s0 r n := by
  rw [canonicalTRL_def]
  exact Real.rpow_pos_of_pos (dist3D_pos_of_z_pos hz (s0.qB n) (sys.wU r)) _

/-- Canonical primary-user LoS distance-power slack `t_{D,L}^{(κ)}[n]`. -/
noncomputable def canonicalTDL {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) : ℝ :=
  dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaL

/-- Definitional unfolding of `canonicalTDL`. -/
theorem canonicalTDL_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) :
    canonicalTDL sys s0 n = dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaL := by rfl

/-- Strict positivity of `canonicalTDL` when `0 < s0.zB n`. -/
theorem canonicalTDL_pos {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) (hz : 0 < s0.zB n) :
    0 < canonicalTDL sys s0 n := by
  rw [canonicalTDL_def]
  exact Real.rpow_pos_of_pos (dist3D_pos_of_z_pos hz (s0.qB n) sys.wD) _

/-- Canonical primary-user NLoS distance-power slack `t_{D,N}^{(κ)}[n]`. -/
noncomputable def canonicalTDN {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) : ℝ :=
  dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaN

/-- Definitional unfolding of `canonicalTDN`. -/
theorem canonicalTDN_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) :
    canonicalTDN sys s0 n = dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaN := by rfl

/-- Strict positivity of `canonicalTDN` when `0 < s0.zB n`. -/
theorem canonicalTDN_pos {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) (hz : 0 < s0.zB n) :
    0 < canonicalTDN sys s0 n := by
  rw [canonicalTDN_def]
  exact Real.rpow_pos_of_pos (dist3D_pos_of_z_pos hz (s0.qB n) sys.wD) _

/-- Canonical primary-user inverse LoS probability slack `p_L^{(κ)}[n]`. -/
noncomputable def canonicalPL {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) : ℝ :=
  (losProb sys.a sys.b (s0.thetaBD n))⁻¹

/-- Definitional unfolding of `canonicalPL`. -/
theorem canonicalPL_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) :
    canonicalPL sys s0 n = (losProb sys.a sys.b (s0.thetaBD n))⁻¹ := by rfl

/-- Strict positivity of `canonicalPL` for `0 ≤ sys.a`. -/
theorem canonicalPL_pos {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (ha : 0 ≤ sys.a) (n : Fin sys.N) :
    0 < canonicalPL sys s0 n := by
  rw [canonicalPL_def]
  exact inv_pos.mpr (@losProb_pos sys.a sys.b (s0.thetaBD n) ha)

/-- Exponential representation of `canonicalPL`. -/
theorem canonicalPL_eq {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) :
    canonicalPL sys s0 n =
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * s0.thetaBD n) := by
  rw [canonicalPL_def, losProb_eq_inv sys.a sys.b (s0.thetaBD n), inv_inv]

/-- Canonical primary-user inverse NLoS probability slack `p_N^{(κ)}[n]`. -/
noncomputable def canonicalPN {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) : ℝ :=
  (nlosProb sys.a sys.b (s0.thetaBD n))⁻¹

/-- Definitional unfolding of `canonicalPN`. -/
theorem canonicalPN_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (n : Fin sys.N) :
    canonicalPN sys s0 n = (nlosProb sys.a sys.b (s0.thetaBD n))⁻¹ := by rfl

/-- Strict positivity of `canonicalPN` for `0 < sys.a`. -/
theorem canonicalPN_pos {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (ha : 0 < sys.a) (n : Fin sys.N) :
    0 < canonicalPN sys s0 n := by
  rw [canonicalPN_def]
  exact inv_pos.mpr (@nlosProb_pos sys.a sys.b (s0.thetaBD n) ha)

/-- Exponential representation of `canonicalPN` for `0 < sys.a`. -/
theorem canonicalPN_eq {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (ha : 0 < sys.a) (n : Fin sys.N) :
    canonicalPN sys s0 n =
      1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) * Real.exp (sys.b * s0.thetaBD n) := by
  rw [canonicalPN_def, @nlosProb_eq_inv sys.a sys.b (s0.thetaBD n) ha, inv_inv]

/-- First-order Taylor surrogate objective `\bar{\Phi}_2` from `(22b)` with repaired user-indexed
slacks `x_{r,L}[n]` and `t_{r,L}[n]`. -/
noncomputable def p32ObjLB {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (xL0 tRL0 xL tRL : Fin R → Fin sys.N → ℝ) : ℝ :=
  (∑ n : Fin sys.N, ∑ r : Fin R,
    s0.alpha r n *
      rateSlackTaylor (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n) (xL r n) (tRL r n)) /
    sys.N

/-- Definitional unfolding of `p32ObjLB`. -/
theorem p32ObjLB_def {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (xL0 tRL0 xL tRL : Fin R → Fin sys.N → ℝ) :
    p32ObjLB sys s0 xL0 tRL0 xL tRL =
      (∑ n : Fin sys.N, ∑ r : Fin R,
        s0.alpha r n *
          rateSlackTaylor (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n) (xL r n) (tRL r n)) /
        sys.N := by rfl

/-- At the canonical expansion slacks of `s0`, `p32ObjLB` recovers `avgRateLB sys s0`
(step `(a)` of `(29)` and `(30)`). -/
@[simp]
theorem p32ObjLB_canonical_self {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R) :
    p32ObjLB sys s0 (canonicalXRL sys s0) (canonicalTRL sys s0)
      (canonicalXRL sys s0) (canonicalTRL sys s0) = avgRateLB sys s0 := by
  rw [p32ObjLB_def, avgRateLB_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sumSlotRateLB_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [rateSlackTaylor_self (s0.pB n * sys.gamma), slotRateLB_def, losProb_eq_inv, losRate_def,
    logRateKernel_def, one_div, canonicalXRL_def, canonicalTRL_def]

private lemma p32ObjLB_affine {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (xL0 tRL0 xL₁ tRL₁ xL₂ tRL₂ : Fin R → Fin sys.N → ℝ) {a b : ℝ} (hab : a + b = 1) :
    p32ObjLB sys s0 xL0 tRL0 (a • xL₁ + b • xL₂) (a • tRL₁ + b • tRL₂) =
      a * p32ObjLB sys s0 xL0 tRL0 xL₁ tRL₁ + b * p32ObjLB sys s0 xL0 tRL0 xL₂ tRL₂ := by
  simp only [p32ObjLB_def]
  have hterm : ∀ n r,
      rateSlackTaylor (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n)
          ((a • xL₁ + b • xL₂) r n) ((a • tRL₁ + b • tRL₂) r n) =
        a * rateSlackTaylor (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n) (xL₁ r n) (tRL₁ r n) +
          b * rateSlackTaylor (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n)
            (xL₂ r n) (tRL₂ r n) := by
    intro n r
    simp only [rateSlackTaylor_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set k := logRateKernel (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n)
    set c₁ := -(s0.pB n * sys.gamma / (Real.log 2 * xL0 r n * tRL0 r n ^ 2 *
      (1 + s0.pB n * sys.gamma / tRL0 r n)))
    set c₂ := -(k / xL0 r n)
    calc k + c₁ * (a * tRL₁ r n + b * tRL₂ r n - tRL0 r n) +
          c₂ * (a * xL₁ r n + b * xL₂ r n - xL0 r n)
        = (a + b) * k + c₁ * (a * tRL₁ r n + b * tRL₂ r n - (a + b) * tRL0 r n) +
            c₂ * (a * xL₁ r n + b * xL₂ r n - (a + b) * xL0 r n) := by
          simp only [hab, one_mul]
      _ = a * (k + c₁ * (tRL₁ r n - tRL0 r n) + c₂ * (xL₁ r n - xL0 r n)) +
            b * (k + c₁ * (tRL₂ r n - tRL0 r n) + c₂ * (xL₂ r n - xL0 r n)) := by ring
  have hsum : ∀ n : Fin sys.N,
      (∑ r : Fin R,
        s0.alpha r n *
          rateSlackTaylor (s0.pB n * sys.gamma) (xL0 r n) (tRL0 r n)
            ((a • xL₁ + b • xL₂) r n) ((a • tRL₁ + b • tRL₂) r n)) =
      a * (∑ r : Fin R, s0.alpha r n * rateSlackTaylor (s0.pB n * sys.gamma)
        (xL0 r n) (tRL0 r n) (xL₁ r n) (tRL₁ r n)) +
      b * (∑ r : Fin R, s0.alpha r n * rateSlackTaylor (s0.pB n * sys.gamma)
        (xL0 r n) (tRL0 r n) (xL₂ r n) (tRL₂ r n)) := by
    intro n
    simp_rw [hterm, mul_add, mul_left_comm (s0.alpha _ _) a, mul_left_comm (s0.alpha _ _) b,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma p32ObjLB_le_avgRateLB {R : ℕ} (sys : SystemParams R) (s0 s1 : CRNState sys.N R)
    (hphys : sys.Physical) (halpha_nonneg : ∀ r n, 0 ≤ s0.alpha r n)
    (halpha_eq : ∀ r n, s1.alpha r n = s0.alpha r n) (hpB_nonneg : ∀ n, 0 ≤ s0.pB n)
    (hpB_eq : ∀ n, s1.pB n = s0.pB n)
    (hd : ∀ r n, 0 < dist3D (s1.zB n) (s1.qB n) (sys.wU r))
    (htheta_eq : ∀ r n, s1.thetaBU r n = elevationAngle (s1.zB n) (s1.qB n) (sys.wU r))
    {xL0 tRL0 xL tRL thetaBU : Fin R → Fin sys.N → ℝ}
    (hx0 : ∀ r n, 0 < xL0 r n) (ht0 : ∀ r n, 0 < tRL0 r n)
    (hx : ∀ r n, 0 < xL r n) (ht : ∀ r n, 0 < tRL r n)
    (h19b : ∀ r n,
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * thetaBU r n) ≤ xL r n)
    (h19c : ∀ r n, thetaBU r n ≤ elevationAngle (s1.zB n) (s1.qB n) (sys.wU r))
    (h19d : ∀ r n, (‖s1.qB n - sys.wU r‖ ^ 2 + s1.zB n ^ 2) ^ (sys.alphaL / 2) ≤ tRL r n) :
    p32ObjLB sys s0 xL0 tRL0 xL tRL ≤ avgRateLB sys s1 := by
  rw [p32ObjLB_def, avgRateLB_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [sumSlotRateLB_def]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [halpha_eq r n, ← hpB_eq n]
  refine mul_le_mul_of_nonneg_left ?_ (halpha_nonneg r n)
  exact rateSlackTaylor_le_slotRateLB sys s1 r n hphys.a_pos.le hphys.b_pos.le
    hphys.gamma_nonneg (hpB_eq n ▸ hpB_nonneg n) (hd r n) (hx0 r n) (ht0 r n)
    (hx r n) (ht r n) (h19b r n) (h19c r n) (htheta_eq r n) (h19d r n)

/-! ### 2. Subproblem 3 (`P_{3.2}`): Horizontal Trajectory & Velocity -/

/-- Feasibility predicate for `P_{3.2}` (`double.tex:684-689`) with repaired user-indexed
slacks `x_{r,L}[n]` and constraint `(16c)`. -/
structure IsFeasibleP32 {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (qB vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2))
    (thetaBU : Fin R → Fin sys.N → ℝ) (thetaBD : Fin sys.N → ℝ) (eta : ℝ)
    (lambdaB : Fin sys.N → ℝ) (xL : Fin R → Fin sys.N → ℝ)
    (pL pN phiBD : Fin sys.N → ℝ) (tRL : Fin R → Fin sys.N → ℝ)
    (tDL tDN : Fin sys.N → ℝ) : Prop where
  /-- `(22b)` Surrogate rate lower bound `η ≤ \bar{\Phi}_2`. -/
  obj_ge : eta ≤ p32ObjLB sys s0 (canonicalXRL sys s0) (canonicalTRL sys s0) xL tRL
  /-- `(10f)` Periodic horizontal boundary condition. -/
  qB_periodic : ∀ h0 : 0 < sys.N,
    qB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = qB ⟨0, h0⟩
  /-- `(10g)` Repaired signed horizontal kinematic equation. -/
  qB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    qB ⟨n.1 + 1, hn⟩ - qB n = sys.deltaT • vXY n
  /-- `(10h)` Horizontal speed bound. -/
  vXY_norm_le : ∀ n : Fin sys.N, ‖vXY n‖ ≤ sys.vMax
  /-- `(10i)` Horizontal acceleration bound. -/
  vXY_accel_le : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    ‖vXY ⟨n.1 + 1, hn⟩ - vXY n‖ ≤ sys.deltaT * sys.aMax
  /-- `(14a)` Horizontal propulsion power budget in slack `λ_B[n]`. -/
  horPower_avg_le :
    (∑ n : Fin sys.N,
      (sys.p0 * (1 + 3 * ‖vXY n‖ ^ 2 / sys.uTip ^ 2) +
        (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖vXY n‖ ^ 3 +
        sys.p1 * lambdaB n)) / sys.N ≤ sys.pHorAve
  /-- `(15)` Positivity and SCA lower bound for `λ_B[n]`. -/
  lambdaB_sca : ∀ n : Fin sys.N,
    0 < lambdaB n ∧
      1 / lambdaB n ^ 2 ≤
        lambdaScaRHS sys.v0 (canonicalLambdaB sys (s0.vXY n)) (lambdaB n) (s0.vXY n) (vXY n)
  /-- Positivity of primary-user LoS probability slack `p_L[n]`. -/
  pL_pos : ∀ n : Fin sys.N, 0 < pL n
  /-- Positivity of primary-user NLoS probability slack `p_N[n]`. -/
  pN_pos : ∀ n : Fin sys.N, 0 < pN n
  /-- Positivity of primary-user LoS distance-power slack `t_{D,L}[n]`. -/
  tDL_pos : ∀ n : Fin sys.N, 0 < tDL n
  /-- Positivity of primary-user NLoS distance-power slack `t_{D,N}[n]`. -/
  tDN_pos : ∀ n : Fin sys.N, 0 < tDN n
  /-- `(16a)` Primary-user interference temperature slack inequality. -/
  interference_slack : ∀ n : Fin sys.N,
    s0.pB n * sys.gamma / (pL n * tDL n) +
      s0.pB n * sys.gamma * sys.mu / (pN n * tDN n) ≤ sys.gammaThresh
  /-- `(16c)` Primary-user elevation angle relaxation. -/
  thetaBD_le : ∀ n : Fin sys.N, elevationAngle (s0.zB n) (qB n) sys.wD ≤ thetaBD n
  /-- `(18a)` SCA upper bound on `p_L[n]`. -/
  pL_sca : ∀ n : Fin sys.N,
    pL n ≤ 1 + sys.a * Real.exp (sys.a * sys.b) * scaF1 sys.b (s0.thetaBD n) (thetaBD n)
  /-- `(18b)` Repaired SCA upper bound on `p_N[n]`. -/
  pN_sca : ∀ n : Fin sys.N,
    pN n ≤ 1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) * scaF2Corr sys.b (s0.thetaBD n) (phiBD n)
  /-- `(18c)` SCA lower bound on `φ_{BD}[n]`. -/
  phiBD_sca : ∀ n : Fin sys.N,
    phiBD n ≤ (180 / Real.pi) * scaArctanHorTaylor (s0.zB n) sys.wD (s0.qB n) (qB n)
  /-- `(18d)` Repaired SCA upper bound on `t_{D,L}[n]`. -/
  tDL_sca : ∀ n : Fin sys.N,
    tDL n ≤ scaF3Corr sys.alphaL sys.wD (s0.zB n) (s0.qB n) (qB n)
  /-- `(18d)` Repaired SCA upper bound on `t_{D,N}[n]`. -/
  tDN_sca : ∀ n : Fin sys.N,
    tDN n ≤ scaF3Corr sys.alphaN sys.wD (s0.zB n) (s0.qB n) (qB n)
  /-- `(19b)` Positivity and repaired user-indexed LoS slack `x_{r,L}[n]`. -/
  xL_ge : ∀ r : Fin R, ∀ n : Fin sys.N,
    0 < xL r n ∧
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * thetaBU r n) ≤ xL r n
  /-- `(19d)` Positivity and distance-power slack `t_{r,L}[n]`. -/
  tRL_ge : ∀ r : Fin R, ∀ n : Fin sys.N,
    0 < tRL r n ∧
      (‖qB n - sys.wU r‖ ^ 2 + s0.zB n ^ 2) ^ (sys.alphaL / 2) ≤ tRL r n
  /-- `(20)` SCA upper bound on `θ_{BU_r}[n]`. -/
  thetaBU_sca : ∀ r : Fin R, ∀ n : Fin sys.N,
    thetaBU r n ≤ (180 / Real.pi) * scaArctanHorTaylor (s0.zB n) (sys.wU r) (s0.qB n) (qB n)

/-- Convex inner tightening of `P_{3.2}`, replacing non-convex `(16c)`
with radial slack `0 < rD[n] ≤ normSubTaylor sys.wD (s0.qB n) (qB n)` and
`(180 / π) * arctan(z_B[n] / rD[n]) ≤ θ_{BD}[n]`. -/
structure IsFeasibleP32Convex {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (qB vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2))
    (thetaBU : Fin R → Fin sys.N → ℝ) (thetaBD : Fin sys.N → ℝ) (eta : ℝ)
    (lambdaB : Fin sys.N → ℝ) (xL : Fin R → Fin sys.N → ℝ)
    (pL pN phiBD : Fin sys.N → ℝ) (tRL : Fin R → Fin sys.N → ℝ)
    (tDL tDN rD : Fin sys.N → ℝ) : Prop where
  /-- `(22b)` Surrogate rate lower bound `η ≤ \bar{\Phi}_2`. -/
  obj_ge : eta ≤ p32ObjLB sys s0 (canonicalXRL sys s0) (canonicalTRL sys s0) xL tRL
  /-- `(10f)` Periodic horizontal boundary condition. -/
  qB_periodic : ∀ h0 : 0 < sys.N,
    qB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = qB ⟨0, h0⟩
  /-- `(10g)` Repaired signed horizontal kinematic equation. -/
  qB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    qB ⟨n.1 + 1, hn⟩ - qB n = sys.deltaT • vXY n
  /-- `(10h)` Horizontal speed bound. -/
  vXY_norm_le : ∀ n : Fin sys.N, ‖vXY n‖ ≤ sys.vMax
  /-- `(10i)` Horizontal acceleration bound. -/
  vXY_accel_le : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    ‖vXY ⟨n.1 + 1, hn⟩ - vXY n‖ ≤ sys.deltaT * sys.aMax
  /-- `(14a)` Horizontal propulsion power budget in slack `λ_B[n]`. -/
  horPower_avg_le :
    (∑ n : Fin sys.N,
      (sys.p0 * (1 + 3 * ‖vXY n‖ ^ 2 / sys.uTip ^ 2) +
        (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖vXY n‖ ^ 3 +
        sys.p1 * lambdaB n)) / sys.N ≤ sys.pHorAve
  /-- `(15)` Positivity and SCA lower bound for `λ_B[n]`. -/
  lambdaB_sca : ∀ n : Fin sys.N,
    0 < lambdaB n ∧
      1 / lambdaB n ^ 2 ≤
        lambdaScaRHS sys.v0 (canonicalLambdaB sys (s0.vXY n)) (lambdaB n) (s0.vXY n) (vXY n)
  /-- Positivity of primary-user LoS probability slack `p_L[n]`. -/
  pL_pos : ∀ n : Fin sys.N, 0 < pL n
  /-- Positivity of primary-user NLoS probability slack `p_N[n]`. -/
  pN_pos : ∀ n : Fin sys.N, 0 < pN n
  /-- Positivity of primary-user LoS distance-power slack `t_{D,L}[n]`. -/
  tDL_pos : ∀ n : Fin sys.N, 0 < tDL n
  /-- Positivity of primary-user NLoS distance-power slack `t_{D,N}[n]`. -/
  tDN_pos : ∀ n : Fin sys.N, 0 < tDN n
  /-- `(16a)` Primary-user interference temperature slack inequality. -/
  interference_slack : ∀ n : Fin sys.N,
    s0.pB n * sys.gamma / (pL n * tDL n) +
      s0.pB n * sys.gamma * sys.mu / (pN n * tDN n) ≤ sys.gammaThresh
  /-- `(18a)` SCA upper bound on `p_L[n]`. -/
  pL_sca : ∀ n : Fin sys.N,
    pL n ≤ 1 + sys.a * Real.exp (sys.a * sys.b) * scaF1 sys.b (s0.thetaBD n) (thetaBD n)
  /-- `(18b)` Repaired SCA upper bound on `p_N[n]`. -/
  pN_sca : ∀ n : Fin sys.N,
    pN n ≤ 1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) * scaF2Corr sys.b (s0.thetaBD n) (phiBD n)
  /-- `(18c)` SCA lower bound on `φ_{BD}[n]`. -/
  phiBD_sca : ∀ n : Fin sys.N,
    phiBD n ≤ (180 / Real.pi) * scaArctanHorTaylor (s0.zB n) sys.wD (s0.qB n) (qB n)
  /-- `(18d)` Repaired SCA upper bound on `t_{D,L}[n]`. -/
  tDL_sca : ∀ n : Fin sys.N,
    tDL n ≤ scaF3Corr sys.alphaL sys.wD (s0.zB n) (s0.qB n) (qB n)
  /-- `(18d)` Repaired SCA upper bound on `t_{D,N}[n]`. -/
  tDN_sca : ∀ n : Fin sys.N,
    tDN n ≤ scaF3Corr sys.alphaN sys.wD (s0.zB n) (s0.qB n) (qB n)
  /-- `(19b)` Positivity and repaired user-indexed LoS slack `x_{r,L}[n]`. -/
  xL_ge : ∀ r : Fin R, ∀ n : Fin sys.N,
    0 < xL r n ∧
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * thetaBU r n) ≤ xL r n
  /-- `(19d)` Positivity and distance-power slack `t_{r,L}[n]`. -/
  tRL_ge : ∀ r : Fin R, ∀ n : Fin sys.N,
    0 < tRL r n ∧
      (‖qB n - sys.wU r‖ ^ 2 + s0.zB n ^ 2) ^ (sys.alphaL / 2) ≤ tRL r n
  /-- `(20)` SCA upper bound on `θ_{BU_r}[n]`. -/
  thetaBU_sca : ∀ r : Fin R, ∀ n : Fin sys.N,
    thetaBU r n ≤ (180 / Real.pi) * scaArctanHorTaylor (s0.zB n) (sys.wU r) (s0.qB n) (qB n)
  /-- Strict positivity of radial primary-user distance slack `r_D[n]`. -/
  rD_pos : ∀ n : Fin sys.N, 0 < rD n
  /-- Linear tangent lower bound `r_D[n] ≤ normSubTaylor w_D (q_B^{(κ)}[n]) (q_B[n])`. -/
  rD_le_taylor : ∀ n : Fin sys.N, rD n ≤ Optimization.normSubTaylor sys.wD (s0.qB n) (qB n)
  /-- Convex elevation bound `(180 / π) * arctan(z_B[n] / r_D[n]) ≤ θ_{BD}[n]`. -/
  thetaBD_ge_arctan_rD : ∀ n : Fin sys.N,
    (180 / Real.pi) * Real.arctan (s0.zB n / rD n) ≤ thetaBD n

/-- Any feasible point of the convex inner tightening `IsFeasibleP32Convex` avoids the primary
user `w_D` horizontally. -/
theorem IsFeasibleP32Convex.qB_ne_wD {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    {qB vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2)}
    {thetaBU : Fin R → Fin sys.N → ℝ} {thetaBD : Fin sys.N → ℝ} {eta : ℝ}
    {lambdaB : Fin sys.N → ℝ} {xL : Fin R → Fin sys.N → ℝ}
    {pL pN phiBD : Fin sys.N → ℝ} {tRL : Fin R → Fin sys.N → ℝ}
    {tDL tDN rD : Fin sys.N → ℝ}
    (hqD0 : ∀ n, s0.qB n ≠ sys.wD)
    (hc : IsFeasibleP32Convex sys s0 qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD
      tRL tDL tDN rD)
    (n : Fin sys.N) :
    qB n ≠ sys.wD := by
  have hnorm : 0 < ‖qB n - sys.wD‖ :=
    (hc.rD_pos n).trans_le ((hc.rD_le_taylor n).trans (Optimization.normSubTaylor_le (hqD0 n) _))
  exact sub_ne_zero.mp (norm_pos_iff.mp hnorm)

/-- Any feasible point of `IsFeasibleP32Convex` satisfies `IsFeasibleP32`. -/
theorem IsFeasibleP32Convex.to_IsFeasibleP32 {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    {qB vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2)}
    {thetaBU : Fin R → Fin sys.N → ℝ} {thetaBD : Fin sys.N → ℝ} {eta : ℝ}
    {lambdaB : Fin sys.N → ℝ} {xL : Fin R → Fin sys.N → ℝ}
    {pL pN phiBD : Fin sys.N → ℝ} {tRL : Fin R → Fin sys.N → ℝ}
    {tDL tDN rD : Fin sys.N → ℝ}
    (hz0 : ∀ n, 0 ≤ s0.zB n) (hqD0 : ∀ n, s0.qB n ≠ sys.wD)
    (hc : IsFeasibleP32Convex sys s0 qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD
      tRL tDL tDN rD) :
    IsFeasibleP32 sys s0 qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD tRL tDL tDN := by
  refine
    { obj_ge := hc.obj_ge
      qB_periodic := hc.qB_periodic
      qB_step := hc.qB_step
      vXY_norm_le := hc.vXY_norm_le
      vXY_accel_le := hc.vXY_accel_le
      horPower_avg_le := hc.horPower_avg_le
      lambdaB_sca := hc.lambdaB_sca
      pL_pos := hc.pL_pos
      pN_pos := hc.pN_pos
      tDL_pos := hc.tDL_pos
      tDN_pos := hc.tDN_pos
      interference_slack := hc.interference_slack
      thetaBD_le := fun n ↦ ?_
      pL_sca := hc.pL_sca
      pN_sca := hc.pN_sca
      phiBD_sca := hc.phiBD_sca
      tDL_sca := hc.tDL_sca
      tDN_sca := hc.tDN_sca
      xL_ge := hc.xL_ge
      tRL_ge := hc.tRL_ge
      thetaBU_sca := hc.thetaBU_sca }
  have hr : rD n ≤ ‖qB n - sys.wD‖ :=
    (hc.rD_le_taylor n).trans (Optimization.normSubTaylor_le (hqD0 n) (qB n))
  have hdiv : s0.zB n / ‖qB n - sys.wD‖ ≤ s0.zB n / rD n :=
    div_le_div_of_nonneg_left (hz0 n) (hc.rD_pos n) hr
  have harc : Real.arctan (s0.zB n / ‖qB n - sys.wD‖) ≤ Real.arctan (s0.zB n / rD n) :=
    Real.arctan_strictMono.monotone hdiv
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  rw [elevationAngle_def]
  exact (mul_le_mul_of_nonneg_left harc hpi).trans (hc.thetaBD_ge_arctan_rD n)

private lemma pos_convex_comb {x₁ x₂ a b : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * x₁ + b * x₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]
    exact hx₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx₁) (mul_nonneg hb hx₂.le)

private lemma invMulKernel_convex_comb {c₁ c₂ p₁ p₂ t₁ t₂ q₁ q₂ s₁ s₂ T a b : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hp₁ : 0 < p₁) (ht₁ : 0 < t₁) (hp₂ : 0 < p₂) (ht₂ : 0 < t₂)
    (hq₁ : 0 < q₁) (hs₁ : 0 < s₁) (hq₂ : 0 < q₂) (hs₂ : 0 < s₂)
    (h1 : c₁ / (p₁ * t₁) + c₂ / (q₁ * s₁) ≤ T)
    (h2 : c₁ / (p₂ * t₂) + c₂ / (q₂ * s₂) ≤ T)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c₁ / ((a * p₁ + b * p₂) * (a * t₁ + b * t₂)) +
      c₂ / ((a * q₁ + b * q₂) * (a * s₁ + b * s₂)) ≤ T := by
  have hp1m : (!₂[p₁, t₁] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant :=
    (mem_posQuadrant_iff _).mpr ⟨hp₁, ht₁⟩
  have hp2m : (!₂[p₂, t₂] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant :=
    (mem_posQuadrant_iff _).mpr ⟨hp₂, ht₂⟩
  have hcA := (convexOn_invMulKernel2D hc₁).2 hp1m hp2m ha hb hab
  have hq1m : (!₂[q₁, s₁] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant :=
    (mem_posQuadrant_iff _).mpr ⟨hq₁, hs₁⟩
  have hq2m : (!₂[q₂, s₂] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant :=
    (mem_posQuadrant_iff _).mpr ⟨hq₂, hs₂⟩
  have hcB := (convexOn_invMulKernel2D hc₂).2 hq1m hq2m ha hb hab
  simp only [invMulKernel_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hcA hcB
  have hcomb : a * (c₁ / (p₁ * t₁) + c₂ / (q₁ * s₁)) +
      b * (c₁ / (p₂ * t₂) + c₂ / (q₂ * s₂)) ≤ a * T + b * T :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hT : a * T + b * T = T := by
    calc a * T + b * T = (a + b) * T := by ring
      _ = T := by rw [hab, one_mul]
  linarith

private lemma convex_comb_const (c a b : ℝ) (hab : a + b = 1) : a * c + b * c = c := by
  calc a * c + b * c = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

private lemma affine_le_comb {k m x₀ p₁ p₂ x₁ x₂ a b : ℝ}
    (h1 : p₁ ≤ k + m * (x₁ - x₀)) (h2 : p₂ ≤ k + m * (x₂ - x₀))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * p₁ + b * p₂ ≤ k + m * (a * x₁ + b * x₂ - x₀) := by
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (k + m * (x₁ - x₀)) + b * (k + m * (x₂ - x₀)) =
      k + m * (a * x₁ + b * x₂ - x₀) := by
    calc _ = (a + b) * k + m * (a * x₁ + b * x₂ - (a + b) * x₀) := by ring
      _ = _ := by simp only [hab, one_mul]
  exact hcomb.trans_eq hrhs

private lemma expAffineTaylor_le_comb {c k d x₀ p₁ p₂ t₁ t₂ a b : ℝ}
    (h1 : p₁ ≤ 1 + c * Optimization.expAffineTaylor k d x₀ t₁)
    (h2 : p₂ ≤ 1 + c * Optimization.expAffineTaylor k d x₀ t₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * p₁ + b * p₂ ≤ 1 + c * Optimization.expAffineTaylor k d x₀ (a * t₁ + b * t₂) := by
  simp only [Optimization.expAffineTaylor_def] at h1 h2 ⊢
  set e := Real.exp (k * x₀ + d)
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (1 + c * (e + k * e * (t₁ - x₀))) + b * (1 + c * (e + k * e * (t₂ - x₀))) =
      1 + c * (e + k * e * (a * t₁ + b * t₂ - x₀)) := by
    calc _ = (a + b) + c * ((a + b) * e + k * e * (a * t₁ + b * t₂ - (a + b) * x₀)) := by ring
      _ = _ := by simp only [hab, one_mul]
  exact hcomb.trans_eq hrhs

private lemma inner_affine_le_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c s : ℝ} {v q0 q₁ q₂ : E} {p₁ p₂ a b : ℝ}
    (h1 : p₁ ≤ c + s * inner ℝ v (q₁ - q0)) (h2 : p₂ ≤ c + s * inner ℝ v (q₂ - q0))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * p₁ + b * p₂ ≤ c + s * inner ℝ v (a • q₁ + b • q₂ - q0) := by
  have hsub : a • q₁ + b • q₂ - q0 = a • (q₁ - q0) + b • (q₂ - q0) := by
    calc a • q₁ + b • q₂ - q0
        = a • q₁ + b • q₂ - (a + b) • q0 := by rw [hab, one_smul]
      _ = a • (q₁ - q0) + b • (q₂ - q0) := by module
  rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hrhs : a * (c + s * inner ℝ v (q₁ - q0)) + b * (c + s * inner ℝ v (q₂ - q0)) =
      c + s * (a * inner ℝ v (q₁ - q0) + b * inner ℝ v (q₂ - q0)) := by
    calc _ = (a + b) * c + s * (a * inner ℝ v (q₁ - q0) + b * inner ℝ v (q₂ - q0)) := by ring
      _ = _ := by rw [hab, one_mul]
  exact hcomb.trans_eq hrhs

private lemma xL_ge_convex_comb {R : ℕ} (sys : SystemParams R) (hphys : sys.Physical)
    {x₁ x₂ t₁ t₂ a b : ℝ}
    (h1 : 0 < x₁ ∧ 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * t₁) ≤ x₁)
    (h2 : 0 < x₂ ∧ 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * t₂) ≤ x₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x₁ + b * x₂ ∧
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * (a * t₁ + b * t₂)) ≤
        a * x₁ + b * x₂ := by
  refine ⟨pos_convex_comb h1.1 h2.1 ha hb hab, ?_⟩
  have hexp : Real.exp (-sys.b * (a * t₁ + b * t₂)) ≤
      a * Real.exp (-sys.b * t₁) + b * Real.exp (-sys.b * t₂) := by
    simpa [smul_eq_mul] using
      (Optimization.convexOn_exp_affine (-sys.b) 0).2 (mem_univ t₁) (mem_univ t₂) ha hb hab
  have hc : 0 ≤ sys.a * Real.exp (sys.a * sys.b) :=
    mul_nonneg hphys.a_pos.le (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hexp hc
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)
  have hlhs : a * (1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * t₁)) +
      b * (1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * t₂)) =
      1 + sys.a * Real.exp (sys.a * sys.b) *
        (a * Real.exp (-sys.b * t₁) + b * Real.exp (-sys.b * t₂)) := by
    calc _ = (a + b) + sys.a * Real.exp (sys.a * sys.b) *
          (a * Real.exp (-sys.b * t₁) + b * Real.exp (-sys.b * t₂)) := by ring
      _ = _ := by rw [hab]
  linarith

private lemma horPropPower_convex_comb {R : ℕ} (sys : SystemParams R) (hphys : sys.Physical)
    (v₁ v₂ : Fin sys.N → EuclideanSpace ℝ (Fin 2)) (lam₁ lam₂ : Fin sys.N → ℝ)
    (h1 :
      (∑ n : Fin sys.N,
        (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
          sys.p1 * lam₁ n)) / sys.N ≤ sys.pHorAve)
    (h2 :
      (∑ n : Fin sys.N,
        (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
          sys.p1 * lam₂ n)) / sys.N ≤ sys.pHorAve)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (∑ n : Fin sys.N,
      (sys.p0 * (1 + 3 * ‖(a • v₁ + b • v₂) n‖ ^ 2 / sys.uTip ^ 2) +
        (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖(a • v₁ + b • v₂) n‖ ^ 3 +
        sys.p1 * (a • lam₁ + b • lam₂) n)) / sys.N ≤ sys.pHorAve := by
  have hterm : ∀ n : Fin sys.N,
      sys.p0 * (1 + 3 * ‖(a • v₁ + b • v₂) n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖(a • v₁ + b • v₂) n‖ ^ 3 +
          sys.p1 * (a • lam₁ + b • lam₂) n ≤
        a * (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
            (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
            sys.p1 * lam₁ n) +
          b * (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
            (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
            sys.p1 * lam₂ n) := by
    intro n
    have htri : ‖a • v₁ n + b • v₂ n‖ ≤ a * ‖v₁ n‖ + b * ‖v₂ n‖ := by
      calc ‖a • v₁ n + b • v₂ n‖ ≤ ‖a • v₁ n‖ + ‖b • v₂ n‖ := norm_add_le _ _
        _ = a * ‖v₁ n‖ + b * ‖v₂ n‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • v₁ n + b • v₂ n‖ ^ 2 ≤ a * ‖v₁ n‖ ^ 2 + b * ‖v₂ n‖ ^ 2 := by
      have hid : (a + b) * (a * ‖v₁ n‖ ^ 2 + b * ‖v₂ n‖ ^ 2) - (a * ‖v₁ n‖ + b * ‖v₂ n‖) ^ 2 =
          a * b * (‖v₁ n‖ - ‖v₂ n‖) ^ 2 := by ring
      rw [hab, one_mul] at hid
      have h2 : (a * ‖v₁ n‖ + b * ‖v₂ n‖) ^ 2 ≤ a * ‖v₁ n‖ ^ 2 + b * ‖v₂ n‖ ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖v₁ n‖ - ‖v₂ n‖))]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h2
    have hcube : ‖a • v₁ n + b • v₂ n‖ ^ 3 ≤ a * ‖v₁ n‖ ^ 3 + b * ‖v₂ n‖ ^ 3 := by
      have hid : (a + b) ^ 2 * (a * ‖v₁ n‖ ^ 3 + b * ‖v₂ n‖ ^ 3) -
          (a * ‖v₁ n‖ + b * ‖v₂ n‖) ^ 3 =
          a * b * (‖v₁ n‖ - ‖v₂ n‖) ^ 2 *
            (a * (2 * ‖v₁ n‖ + ‖v₂ n‖) + b * (‖v₁ n‖ + 2 * ‖v₂ n‖)) := by ring
      rw [hab, one_pow, one_mul] at hid
      have hpos : 0 ≤ a * b * (‖v₁ n‖ - ‖v₂ n‖) ^ 2 *
          (a * (2 * ‖v₁ n‖ + ‖v₂ n‖) + b * (‖v₁ n‖ + 2 * ‖v₂ n‖)) :=
        mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
          (add_nonneg (mul_nonneg ha (by linarith [norm_nonneg (v₁ n), norm_nonneg (v₂ n)]))
            (mul_nonneg hb (by linarith [norm_nonneg (v₁ n), norm_nonneg (v₂ n)])))
      have h3 : (a * ‖v₁ n‖ + b * ‖v₂ n‖) ^ 3 ≤ a * ‖v₁ n‖ ^ 3 + b * ‖v₂ n‖ ^ 3 := by linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 3).trans h3
    have hc1 : 0 ≤ sys.p0 * 3 / sys.uTip ^ 2 :=
      div_nonneg (mul_nonneg hphys.p0_nonneg (by norm_num)) (sq_nonneg _)
    have hc2 : 0 ≤ (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hphys.d0_nonneg)
        hphys.rhoAir_nonneg) hphys.sRotor_nonneg) hphys.aDisc_nonneg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1eq : sys.p0 * (1 + 3 * ‖a • v₁ n + b • v₂ n‖ ^ 2 / sys.uTip ^ 2) =
        sys.p0 + (sys.p0 * 3 / sys.uTip ^ 2) * ‖a • v₁ n + b • v₂ n‖ ^ 2 := by ring
    have h2eq :
        a * (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
            (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
            sys.p1 * lam₁ n) +
          b * (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
            (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
            sys.p1 * lam₂ n) =
        (a * sys.p0 + b * sys.p0) +
          (sys.p0 * 3 / sys.uTip ^ 2) * (a * ‖v₁ n‖ ^ 2 + b * ‖v₂ n‖ ^ 2) +
          ((1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc) *
            (a * ‖v₁ n‖ ^ 3 + b * ‖v₂ n‖ ^ 3) +
          sys.p1 * (a * lam₁ n + b * lam₂ n) := by ring
    rw [h1eq, h2eq, convex_comb_const sys.p0 a b hab]
    linarith [mul_le_mul_of_nonneg_left hsq hc1, mul_le_mul_of_nonneg_left hcube hc2]
  have hsum_le :
      (∑ n : Fin sys.N,
        (sys.p0 * (1 + 3 * ‖(a • v₁ + b • v₂) n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖(a • v₁ + b • v₂) n‖ ^ 3 +
          sys.p1 * (a • lam₁ + b • lam₂) n)) ≤
      a * (∑ n : Fin sys.N, (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
          sys.p1 * lam₁ n)) +
        b * (∑ n : Fin sys.N, (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
          sys.p1 * lam₂ n)) := by
    calc _ ≤ ∑ n : Fin sys.N,
          (a * (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
              (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
              sys.p1 * lam₁ n) +
            b * (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
              (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
              sys.p1 * lam₂ n)) := Finset.sum_le_sum fun n _ ↦ hterm n
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hdiv := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg sys.N)
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlhs :
      (a * ∑ n : Fin sys.N, (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
          sys.p1 * lam₁ n) +
        b * ∑ n : Fin sys.N, (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
          sys.p1 * lam₂ n)) / sys.N =
      a * ((∑ n : Fin sys.N, (sys.p0 * (1 + 3 * ‖v₁ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₁ n‖ ^ 3 +
          sys.p1 * lam₁ n)) / sys.N) +
        b * ((∑ n : Fin sys.N, (sys.p0 * (1 + 3 * ‖v₂ n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v₂ n‖ ^ 3 +
          sys.p1 * lam₂ n)) / sys.N) := by ring
  linarith [convex_comb_const sys.pHorAve a b hab]

private lemma canonical_interference_slack {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (h0 : IsFeasibleP0 sys s0) (n : Fin sys.N) :
    s0.pB n * sys.gamma / (canonicalPL sys s0 n * canonicalTDL sys s0 n) +
      s0.pB n * sys.gamma * sys.mu / (canonicalPN sys s0 n * canonicalTDN sys s0 n) ≤
        sys.gammaThresh := by
  have hinterf := h0.interference_le n
  rw [interferenceAtPU_def] at hinterf
  have heq :
      s0.pB n * sys.gamma / (canonicalPL sys s0 n * canonicalTDL sys s0 n) +
        s0.pB n * sys.gamma * sys.mu / (canonicalPN sys s0 n * canonicalTDN sys s0 n) =
      losProb sys.a sys.b (s0.thetaBD n) *
          (s0.pB n * sys.gamma / dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaL) +
        nlosProb sys.a sys.b (s0.thetaBD n) *
          (s0.pB n * sys.gamma * sys.mu / dist3D (s0.zB n) (s0.qB n) sys.wD ^ sys.alphaN) := by
    simp only [canonicalPL_def, canonicalPN_def, canonicalTDL_def, canonicalTDN_def,
      div_eq_mul_inv, mul_inv, inv_inv]
    ring
  exact heq.le.trans hinterf

private lemma pL_le_exp_of_sca {R : ℕ} (sys : SystemParams R) (hphys : sys.Physical)
    {theta0 theta1 thetaBD pL : ℝ} (hpL : pL ≤ 1 + sys.a * Real.exp (sys.a * sys.b) *
      scaF1 sys.b theta0 thetaBD) (hle : theta1 ≤ thetaBD) :
    pL ≤ 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * theta1) := by
  have hexp2 : Real.exp (-sys.b * thetaBD) ≤ Real.exp (-sys.b * theta1) :=
    Real.exp_le_exp.mpr (by nlinarith [hphys.b_pos, hle])
  have hexp : scaF1 sys.b theta0 thetaBD ≤ Real.exp (-sys.b * theta1) :=
    (scaF1_le_exp sys.b theta0 thetaBD).trans hexp2
  have hc : 0 ≤ sys.a * Real.exp (sys.a * sys.b) :=
    mul_nonneg hphys.a_pos.le (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left hexp hc]

private lemma pN_le_exp_of_sca {R : ℕ} (sys : SystemParams R) (hphys : sys.Physical)
    {theta0 phiBD pN : ℝ} (hpN : pN ≤ 1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) *
      scaF2Corr sys.b theta0 phiBD) :
    pN ≤ 1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) * Real.exp (sys.b * phiBD) := by
  have hc : 0 ≤ sys.a⁻¹ * Real.exp (-sys.a * sys.b) :=
    mul_nonneg (inv_nonneg.mpr hphys.a_pos.le) (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left (scaF2Corr_le_exp sys.b theta0 phiBD) hc]

/-- Convex-combination closure for `IsFeasibleP32Convex`. -/
theorem IsFeasibleP32Convex.convex_comb {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (hpB : ∀ n, 0 ≤ s0.pB n) (hzB : ∀ n, 0 ≤ s0.zB n)
    {qB₁ qB₂ vXY₁ vXY₂ : Fin sys.N → EuclideanSpace ℝ (Fin 2)}
    {thetaBU₁ thetaBU₂ : Fin R → Fin sys.N → ℝ} {thetaBD₁ thetaBD₂ : Fin sys.N → ℝ}
    {eta₁ eta₂ : ℝ} {lambdaB₁ lambdaB₂ : Fin sys.N → ℝ}
    {xL₁ xL₂ : Fin R → Fin sys.N → ℝ} {pL₁ pL₂ pN₁ pN₂ phiBD₁ phiBD₂ : Fin sys.N → ℝ}
    {tRL₁ tRL₂ : Fin R → Fin sys.N → ℝ} {tDL₁ tDL₂ tDN₁ tDN₂ rD₁ rD₂ : Fin sys.N → ℝ}
    (h1 : IsFeasibleP32Convex sys s0 qB₁ vXY₁ thetaBU₁ thetaBD₁ eta₁ lambdaB₁ xL₁ pL₁ pN₁
      phiBD₁ tRL₁ tDL₁ tDN₁ rD₁)
    (h2 : IsFeasibleP32Convex sys s0 qB₂ vXY₂ thetaBU₂ thetaBD₂ eta₂ lambdaB₂ xL₂ pL₂ pN₂
      phiBD₂ tRL₂ tDL₂ tDN₂ rD₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleP32Convex sys s0 (a • qB₁ + b • qB₂) (a • vXY₁ + b • vXY₂)
      (a • thetaBU₁ + b • thetaBU₂) (a • thetaBD₁ + b • thetaBD₂) (a * eta₁ + b * eta₂)
      (a • lambdaB₁ + b • lambdaB₂) (a • xL₁ + b • xL₂) (a • pL₁ + b • pL₂)
      (a • pN₁ + b • pN₂) (a • phiBD₁ + b • phiBD₂) (a • tRL₁ + b • tRL₂)
      (a • tDL₁ + b • tDL₂) (a • tDN₁ + b • tDN₂) (a • rD₁ + b • rD₂) := by
  refine
    { obj_ge := ?_
      qB_periodic := fun h0 ↦ ?_
      qB_step := fun n hn ↦ ?_
      vXY_norm_le := fun n ↦ ?_
      vXY_accel_le := fun n hn ↦ ?_
      horPower_avg_le := horPropPower_convex_comb sys hphys vXY₁ vXY₂ lambdaB₁ lambdaB₂
        h1.horPower_avg_le h2.horPower_avg_le ha hb hab
      lambdaB_sca := fun n ↦
        convex_lambdaScaSet sys.v0 (canonicalLambdaB sys (s0.vXY n)) (s0.vXY n)
          (show (lambdaB₁ n, vXY₁ n) ∈ _ from h1.lambdaB_sca n)
          (show (lambdaB₂ n, vXY₂ n) ∈ _ from h2.lambdaB_sca n) ha hb hab
      pL_pos := fun n ↦ pos_convex_comb (h1.pL_pos n) (h2.pL_pos n) ha hb hab
      pN_pos := fun n ↦ pos_convex_comb (h1.pN_pos n) (h2.pN_pos n) ha hb hab
      tDL_pos := fun n ↦ pos_convex_comb (h1.tDL_pos n) (h2.tDL_pos n) ha hb hab
      tDN_pos := fun n ↦ pos_convex_comb (h1.tDN_pos n) (h2.tDN_pos n) ha hb hab
      interference_slack := fun n ↦ invMulKernel_convex_comb
        (mul_nonneg (hpB n) hphys.gamma_nonneg)
        (mul_nonneg (mul_nonneg (hpB n) hphys.gamma_nonneg) hphys.mu_nonneg)
        (h1.pL_pos n) (h1.tDL_pos n) (h2.pL_pos n) (h2.tDL_pos n)
        (h1.pN_pos n) (h1.tDN_pos n) (h2.pN_pos n) (h2.tDN_pos n)
        (h1.interference_slack n) (h2.interference_slack n) ha hb hab
      pL_sca := fun n ↦ ?_
      pN_sca := fun n ↦ ?_
      phiBD_sca := fun n ↦
        convex_hypograph_scaArctanHorTaylor (hzB n) sys.wD (s0.qB n)
          (show (phiBD₁ n, qB₁ n) ∈ _ from h1.phiBD_sca n)
          (show (phiBD₂ n, qB₂ n) ∈ _ from h2.phiBD_sca n) ha hb hab
      tDL_sca := fun n ↦ ?_
      tDN_sca := fun n ↦ ?_
      xL_ge := fun r n ↦ xL_ge_convex_comb sys hphys (h1.xL_ge r n) (h2.xL_ge r n) ha hb hab
      tRL_ge := fun r n ↦ ?_
      thetaBU_sca := fun r n ↦
        convex_hypograph_scaArctanHorTaylor (hzB n) (sys.wU r) (s0.qB n)
          (show (thetaBU₁ r n, qB₁ n) ∈ _ from h1.thetaBU_sca r n)
          (show (thetaBU₂ r n, qB₂ n) ∈ _ from h2.thetaBU_sca r n) ha hb hab
      rD_pos := fun n ↦ pos_convex_comb (h1.rD_pos n) (h2.rD_pos n) ha hb hab
      rD_le_taylor := fun n ↦ ?_
      thetaBD_ge_arctan_rD := fun n ↦ ?_ }
  · rw [p32ObjLB_affine sys s0 (canonicalXRL sys s0) (canonicalTRL sys s0)
      xL₁ tRL₁ xL₂ tRL₂ hab]
    exact add_le_add (mul_le_mul_of_nonneg_left h1.obj_ge ha)
      (mul_le_mul_of_nonneg_left h2.obj_ge hb)
  · simp only [Pi.add_apply, Pi.smul_apply, h1.qB_periodic h0, h2.qB_periodic h0]
  · simp only [Pi.add_apply, Pi.smul_apply]
    calc (a • qB₁ ⟨n.1 + 1, hn⟩ + b • qB₂ ⟨n.1 + 1, hn⟩) - (a • qB₁ n + b • qB₂ n)
        = a • (qB₁ ⟨n.1 + 1, hn⟩ - qB₁ n) + b • (qB₂ ⟨n.1 + 1, hn⟩ - qB₂ n) := by module
      _ = a • (sys.deltaT • vXY₁ n) + b • (sys.deltaT • vXY₂ n) := by
        rw [h1.qB_step n hn, h2.qB_step n hn]
      _ = sys.deltaT • (a • vXY₁ n + b • vXY₂ n) := by module
  · simp only [Pi.add_apply, Pi.smul_apply]
    calc ‖a • vXY₁ n + b • vXY₂ n‖ ≤ ‖a • vXY₁ n‖ + ‖b • vXY₂ n‖ := norm_add_le _ _
      _ = a * ‖vXY₁ n‖ + b * ‖vXY₂ n‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * sys.vMax + b * sys.vMax := add_le_add
        (mul_le_mul_of_nonneg_left (h1.vXY_norm_le n) ha)
        (mul_le_mul_of_nonneg_left (h2.vXY_norm_le n) hb)
      _ = sys.vMax := convex_comb_const sys.vMax a b hab
  · simp only [Pi.add_apply, Pi.smul_apply]
    have hdiff : (a • vXY₁ ⟨n.1 + 1, hn⟩ + b • vXY₂ ⟨n.1 + 1, hn⟩) -
        (a • vXY₁ n + b • vXY₂ n) =
        a • (vXY₁ ⟨n.1 + 1, hn⟩ - vXY₁ n) + b • (vXY₂ ⟨n.1 + 1, hn⟩ - vXY₂ n) := by module
    rw [hdiff]
    calc ‖a • (vXY₁ ⟨n.1 + 1, hn⟩ - vXY₁ n) + b • (vXY₂ ⟨n.1 + 1, hn⟩ - vXY₂ n)‖
        ≤ ‖a • (vXY₁ ⟨n.1 + 1, hn⟩ - vXY₁ n)‖ +
          ‖b • (vXY₂ ⟨n.1 + 1, hn⟩ - vXY₂ n)‖ := norm_add_le _ _
      _ = a * ‖vXY₁ ⟨n.1 + 1, hn⟩ - vXY₁ n‖ + b * ‖vXY₂ ⟨n.1 + 1, hn⟩ - vXY₂ n‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (sys.deltaT * sys.aMax) + b * (sys.deltaT * sys.aMax) := add_le_add
        (mul_le_mul_of_nonneg_left (h1.vXY_accel_le n hn) ha)
        (mul_le_mul_of_nonneg_left (h2.vXY_accel_le n hn) hb)
      _ = sys.deltaT * sys.aMax := convex_comb_const (sys.deltaT * sys.aMax) a b hab
  · simp only [scaF1_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact expAffineTaylor_le_comb (scaF1_def _ _ _ ▸ h1.pL_sca n)
      (scaF1_def _ _ _ ▸ h2.pL_sca n) ha hb hab
  · simp only [scaF2Corr_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact expAffineTaylor_le_comb (scaF2Corr_def _ _ _ ▸ h1.pN_sca n)
      (scaF2Corr_def _ _ _ ▸ h2.pN_sca n) ha hb hab
  · simp only [scaF3Corr_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact inner_affine_le_comb (scaF3Corr_def _ _ _ _ _ ▸ h1.tDL_sca n)
      (scaF3Corr_def _ _ _ _ _ ▸ h2.tDL_sca n) ha hb hab
  · simp only [scaF3Corr_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact inner_affine_le_comb (scaF3Corr_def _ _ _ _ _ ▸ h1.tDN_sca n)
      (scaF3Corr_def _ _ _ _ _ ▸ h2.tDN_sca n) ha hb hab
  · refine ⟨pos_convex_comb (h1.tRL_ge r n).1 (h2.tRL_ge r n).1 ha hb hab, ?_⟩
    have hconv := (convexOn_dist3D_rpow hphys.one_le_alphaL (s0.zB n) (sys.wU r)).2
      (mem_univ (qB₁ n)) (mem_univ (qB₂ n)) ha hb hab
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.tRL_ge r n).2 ha)
      (mul_le_mul_of_nonneg_left (h2.tRL_ge r n).2 hb)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconv hcomb ⊢
    exact hconv.trans hcomb
  · simp only [Optimization.normSubTaylor_def, div_eq_inv_mul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact inner_affine_le_comb
      (by simpa [Optimization.normSubTaylor_def, div_eq_inv_mul] using h1.rD_le_taylor n)
      (by simpa [Optimization.normSubTaylor_def, div_eq_inv_mul] using h2.rD_le_taylor n)
      ha hb hab
  · have hconv := (Optimization.convexOn_arctan_div_Ioi (hzB n)).2
      (mem_Ioi.mpr (h1.rD_pos n)) (mem_Ioi.mpr (h2.rD_pos n)) ha hb hab
    have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
    have hmul := mul_le_mul_of_nonneg_left hconv hpi
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.thetaBD_ge_arctan_rD n) ha)
      (mul_le_mul_of_nonneg_left (h2.thetaBD_ge_arctan_rD n) hb)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmul hcomb ⊢
    linarith

/-- Joint convexity of the feasible set of `IsFeasibleP32Convex`. -/
theorem convex_feasibleSetP32Convex {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (hphys : sys.Physical) (hpB : ∀ n, 0 ≤ s0.pB n) (hzB : ∀ n, 0 ≤ s0.zB n) :
    Convex ℝ
      {x :
        (((Fin sys.N → EuclideanSpace ℝ (Fin 2)) ×
            (Fin sys.N → EuclideanSpace ℝ (Fin 2))) ×
          ((Fin R → Fin sys.N → ℝ) × (Fin sys.N → ℝ))) ×
        (((ℝ × (Fin sys.N → ℝ)) × ((Fin R → Fin sys.N → ℝ) ×
            ((Fin sys.N → ℝ) × (Fin sys.N → ℝ)))) ×
          (((Fin sys.N → ℝ) × (Fin R → Fin sys.N → ℝ)) ×
            ((Fin sys.N → ℝ) × ((Fin sys.N → ℝ) × (Fin sys.N → ℝ))))) |
        IsFeasibleP32Convex sys s0
          x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2
          x.2.1.1.1 x.2.1.1.2 x.2.1.2.1 x.2.1.2.2.1 x.2.1.2.2.2
          x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2} := by
  intro x hx y hy a b ha hb hab
  exact hx.convex_comb hphys hpB hzB hy ha hb hab

/-- Step `(a)` of `(29)` for `P_{3.2}`: canonical expansion slacks at a feasible state `s0`
satisfy `IsFeasibleP32Convex` with objective `eta = avgRateLB sys s0`. -/
theorem IsFeasibleP0.to_P32Convex {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP32Convex sys s0 s0.qB s0.vXY s0.thetaBU s0.thetaBD (avgRateLB sys s0)
      (fun n ↦ canonicalLambdaB sys (s0.vXY n))
      (canonicalXRL sys s0) (canonicalPL sys s0) (canonicalPN sys s0) s0.thetaBD
      (canonicalTRL sys s0) (canonicalTDL sys s0) (canonicalTDN sys s0)
      (fun n ↦ ‖s0.qB n - sys.wD‖) := by
  have hz_pos : ∀ n, 0 < s0.zB n := fun n ↦ lt_of_lt_of_le hphys.hMin_pos (h0.zB_ge_hMin n)
  refine
    { obj_ge := (p32ObjLB_canonical_self sys s0).ge
      qB_periodic := h0.qB_periodic
      qB_step := h0.qB_step
      vXY_norm_le := h0.vXY_norm_le
      vXY_accel_le := h0.vXY_accel_le
      horPower_avg_le := ?_
      lambdaB_sca := fun n ↦ ⟨canonicalLambdaB_pos sys _, ?_⟩
      pL_pos := fun n ↦ canonicalPL_pos sys s0 hphys.a_pos.le n
      pN_pos := fun n ↦ canonicalPN_pos sys s0 hphys.a_pos n
      tDL_pos := fun n ↦ canonicalTDL_pos sys s0 n (hz_pos n)
      tDN_pos := fun n ↦ canonicalTDN_pos sys s0 n (hz_pos n)
      interference_slack := canonical_interference_slack sys s0 h0
      pL_sca := fun n ↦ by rw [canonicalPL_eq, scaF1_self]
      pN_sca := fun n ↦ by rw [canonicalPN_eq sys s0 hphys.a_pos n, scaF2Corr_self]
      phiBD_sca := fun n ↦ by rw [scaArctanHorTaylor_self, ← elevationAngle_def, h0.thetaBD_eq n]
      tDL_sca := fun n ↦ (scaF3Corr_self sys.alphaL sys.wD (s0.zB n) (s0.qB n)).ge
      tDN_sca := fun n ↦ (scaF3Corr_self sys.alphaN sys.wD (s0.zB n) (s0.qB n)).ge
      xL_ge := fun r n ↦ ⟨canonicalXRL_pos sys s0 hphys.a_pos.le r n, by rw [canonicalXRL_def]⟩
      tRL_ge := fun r n ↦ ⟨canonicalTRL_pos sys s0 r n (hz_pos n),
        by rw [canonicalTRL_def, dist3D_rpow_eq]⟩
      thetaBU_sca := fun r n ↦ by
        rw [scaArctanHorTaylor_self, ← elevationAngle_def, h0.thetaBU_eq r n]
      rD_pos := fun n ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (htraj.ne_wD n))
      rD_le_taylor := fun n ↦ (Optimization.normSubTaylor_self sys.wD (s0.qB n)).ge
      thetaBD_ge_arctan_rD := fun n ↦ by rw [← elevationAngle_def, h0.thetaBD_eq n] }
  · have hpow := h0.horPower_avg_le
    simp only [horPropPower_eq_canonicalLambdaB] at hpow
    exact hpow
  · rw [lambdaScaRHS_self, canonicalLambdaB_sq_eq_inv]

/-- Canonical expansion slacks at a feasible state `s0` satisfy `IsFeasibleP32`. -/
theorem IsFeasibleP0.to_P32 {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj : TrajAvoidsUsers sys s0.qB) :
    IsFeasibleP32 sys s0 s0.qB s0.vXY s0.thetaBU s0.thetaBD (avgRateLB sys s0)
      (fun n ↦ canonicalLambdaB sys (s0.vXY n))
      (canonicalXRL sys s0) (canonicalPL sys s0) (canonicalPN sys s0) s0.thetaBD
      (canonicalTRL sys s0) (canonicalTDL sys s0) (canonicalTDN sys s0) :=
  (h0.to_P32Convex hphys htraj).to_IsFeasibleP32
    (fun n ↦ (hphys.hMin_pos.le.trans (h0.zB_ge_hMin n))) htraj.ne_wD

/-- Step `(c)` of `(29)` for `P_{3.2}`: updating `(q_B, v_{xy})` and resetting elevation angles
by `(1a)`–`(1b)` preserves `IsFeasibleP0` and guarantees `eta ≤ avgRateLB sys s1`. -/
theorem IsFeasibleP32.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB)
    {qB vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2)}
    {thetaBU : Fin R → Fin sys.N → ℝ} {thetaBD : Fin sys.N → ℝ} {eta : ℝ}
    {lambdaB : Fin sys.N → ℝ} {xL : Fin R → Fin sys.N → ℝ}
    {pL pN phiBD : Fin sys.N → ℝ} {tRL : Fin R → Fin sys.N → ℝ}
    {tDL tDN : Fin sys.N → ℝ}
    (hp32 : IsFeasibleP32 sys s0 qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD tRL tDL tDN)
    (htraj : TrajAvoidsUsers sys qB) :
    let s1 : CRNState sys.N R :=
      { alpha := s0.alpha
        pB := s0.pB
        thetaBU := fun r n ↦ elevationAngle (s0.zB n) (qB n) (sys.wU r)
        thetaBD := fun n ↦ elevationAngle (s0.zB n) (qB n) sys.wD
        qB := qB
        vXY := vXY
        zB := s0.zB
        vZ := s0.vZ }
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ eta ≤ avgRateLB sys s1 := by
  intro s1
  have hz_pos : ∀ n, 0 < s0.zB n := fun n ↦ lt_of_lt_of_le hphys.hMin_pos (h0.zB_ge_hMin n)
  have h1alphaN : 1 ≤ sys.alphaN := hphys.one_le_alphaL.trans hphys.alphaL_le_alphaN
  have hs1 : IsFeasibleP0 sys s1 :=
    { pB_nonneg := h0.pB_nonneg
      pB_le_max := h0.pB_le_max
      pB_avg_le := h0.pB_avg_le
      horPower_avg_le := horPropPower_avg_le_of_lambda_slacks sys hphys.p1_nonneg vXY lambdaB
        (fun n ↦ (hp32.lambdaB_sca n).1)
        (fun n ↦ (hp32.lambdaB_sca n).2.trans (lambdaScaRHS_le _ _ _ _ _))
        hp32.horPower_avg_le
      verPower_avg_le := h0.verPower_avg_le
      qB_periodic := hp32.qB_periodic
      qB_step := hp32.qB_step
      vXY_norm_le := hp32.vXY_norm_le
      vXY_accel_le := hp32.vXY_accel_le
      zB_periodic := h0.zB_periodic
      zB_step := h0.zB_step
      vZ_abs_le := h0.vZ_abs_le
      zB_ge_hMin := h0.zB_ge_hMin
      zB_le_hMax := h0.zB_le_hMax
      thetaBU_eq := fun _ _ ↦ rfl
      thetaBD_eq := fun _ ↦ rfl
      alpha_sum_le := h0.alpha_sum_le
      alpha_binary := h0.alpha_binary
      interference_le := fun n ↦
        interference_le_of_slacks sys s1 n hphys.a_pos hphys.b_pos.le
          hphys.gamma_nonneg hphys.mu_nonneg (h0.pB_nonneg n)
          (hp32.pL_pos n) (hp32.pN_pos n) (hp32.tDL_pos n) (hp32.tDN_pos n)
          (phiBD := phiBD n) (hp32.interference_slack n)
          (pL_le_exp_of_sca sys hphys (hp32.pL_sca n) (hp32.thetaBD_le n)) le_rfl
          (pN_le_exp_of_sca sys hphys (hp32.pN_sca n))
          (le_elevationAngle_of_le_scaArctanHorTaylor (hz_pos n) (htraj0.ne_wD n)
            (htraj.ne_wD n) (hp32.phiBD_sca n))
          ((hp32.tDL_sca n).trans (scaF3Corr_le hphys.one_le_alphaL sys.wD (s0.zB n)
            (s0.qB n) (qB n)))
          ((hp32.tDN_sca n).trans (scaF3Corr_le h1alphaN sys.wD (s0.zB n)
            (s0.qB n) (qB n))) }
  have heta : eta ≤ avgRateLB sys s1 :=
    hp32.obj_ge.trans (p32ObjLB_le_avgRateLB sys s0 s1 hphys h0.alpha_nonneg
      (fun _ _ ↦ rfl) h0.pB_nonneg (fun _ ↦ rfl)
      (fun _ n ↦ dist3D_pos_of_z_pos (hz_pos n) _ _) (fun _ _ ↦ rfl)
      (fun r n ↦ canonicalXRL_pos sys s0 hphys.a_pos.le r n)
      (fun r n ↦ canonicalTRL_pos sys s0 r n (hz_pos n))
      (fun r n ↦ (hp32.xL_ge r n).1) (fun r n ↦ (hp32.tRL_ge r n).1)
      (fun r n ↦ (hp32.xL_ge r n).2)
      (fun r n ↦ le_elevationAngle_of_le_scaArctanHorTaylor (hz_pos n) (htraj0.ne_wU n r)
        (htraj.ne_wU n r) (hp32.thetaBU_sca r n))
      (fun r n ↦ (hp32.tRL_ge r n).2))
  exact ⟨hs1, htraj, heta⟩

/-- Feasibility preservation and objective lower bound from `IsFeasibleP32Convex` to `P₀`. -/
theorem IsFeasibleP32Convex.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R}
    {s0 : CRNState sys.N R} (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0)
    (htraj0 : TrajAvoidsUsers sys s0.qB)
    {qB vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2)}
    {thetaBU : Fin R → Fin sys.N → ℝ} {thetaBD : Fin sys.N → ℝ} {eta : ℝ}
    {lambdaB : Fin sys.N → ℝ} {xL : Fin R → Fin sys.N → ℝ}
    {pL pN phiBD : Fin sys.N → ℝ} {tRL : Fin R → Fin sys.N → ℝ}
    {tDL tDN rD : Fin sys.N → ℝ}
    (hc : IsFeasibleP32Convex sys s0 qB vXY thetaBU thetaBD eta lambdaB xL pL pN phiBD
      tRL tDL tDN rD)
    (huser : ∀ n r, qB n ≠ sys.wU r) :
    let s1 : CRNState sys.N R :=
      { alpha := s0.alpha
        pB := s0.pB
        thetaBU := fun r n ↦ elevationAngle (s0.zB n) (qB n) (sys.wU r)
        thetaBD := fun n ↦ elevationAngle (s0.zB n) (qB n) sys.wD
        qB := qB
        vXY := vXY
        zB := s0.zB
        vZ := s0.vZ }
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ eta ≤ avgRateLB sys s1 :=
  (hc.to_IsFeasibleP32 (fun n ↦ hphys.hMin_pos.le.trans (h0.zB_ge_hMin n))
    htraj0.ne_wD).to_IsFeasibleP0 hphys h0 htraj0
    ((TrajAvoidsUsers_iff sys qB).mpr ⟨huser, hc.qB_ne_wD htraj0.ne_wD⟩)

/-! ### 3. Subproblem 4 (`P_{4.2}`): Vertical Trajectory & Velocity -/

/-- Feasibility predicate for `P_{4.2}` (`double.tex:742-747`) with repaired user-indexed
slacks `x_{r,L}[n]` and SCA bounds `scaF6`, `scaF7`. -/
structure IsFeasibleP42 {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (zB vZ : Fin sys.N → ℝ) (thetaBU : Fin R → Fin sys.N → ℝ)
    (thetaBD : Fin sys.N → ℝ) (eta : ℝ) (xL : Fin R → Fin sys.N → ℝ)
    (pL pN phiBD : Fin sys.N → ℝ) (tRL : Fin R → Fin sys.N → ℝ)
    (tDL tDN : Fin sys.N → ℝ) : Prop where
  /-- `(26b)` Surrogate rate lower bound `η ≤ \bar{\Phi}_2`. -/
  obj_ge : eta ≤ p32ObjLB sys s0 (canonicalXRL sys s0) (canonicalTRL sys s0) xL tRL
  /-- `(10e)` Average vertical propulsion power budget. -/
  verPower_avg_le : (∑ n : Fin sys.N, verPropPower sys (vZ n)) / sys.N ≤ sys.pVerAve
  /-- `(10j)` Periodic vertical boundary condition. -/
  zB_periodic : ∀ h0 : 0 < sys.N,
    zB ⟨sys.N - 1, Nat.sub_lt h0 Nat.one_pos⟩ = zB ⟨0, h0⟩
  /-- `(10k)` Repaired signed vertical kinematic equation. -/
  zB_step : ∀ (n : Fin sys.N) (hn : n.1 + 1 < sys.N),
    zB ⟨n.1 + 1, hn⟩ - zB n = sys.deltaT * vZ n
  /-- `(10l)` Vertical speed bound. -/
  vZ_abs_le : ∀ n : Fin sys.N, |vZ n| ≤ sys.vZMax
  /-- `(10m)` Minimum altitude bound. -/
  zB_ge_hMin : ∀ n : Fin sys.N, sys.hMin ≤ zB n
  /-- `(10m)` Maximum altitude bound. -/
  zB_le_hMax : ∀ n : Fin sys.N, zB n ≤ sys.hMax
  /-- Positivity of primary-user LoS probability slack `p_L[n]`. -/
  pL_pos : ∀ n : Fin sys.N, 0 < pL n
  /-- Positivity of primary-user NLoS probability slack `p_N[n]`. -/
  pN_pos : ∀ n : Fin sys.N, 0 < pN n
  /-- Positivity of primary-user LoS distance-power slack `t_{D,L}[n]`. -/
  tDL_pos : ∀ n : Fin sys.N, 0 < tDL n
  /-- Positivity of primary-user NLoS distance-power slack `t_{D,N}[n]`. -/
  tDN_pos : ∀ n : Fin sys.N, 0 < tDN n
  /-- `(16a)` Primary-user interference temperature slack inequality. -/
  interference_slack : ∀ n : Fin sys.N,
    s0.pB n * sys.gamma / (pL n * tDL n) +
      s0.pB n * sys.gamma * sys.mu / (pN n * tDN n) ≤ sys.gammaThresh
  /-- `(16e)` Primary-user elevation angle lower relaxation. -/
  phiBD_le : ∀ n : Fin sys.N, phiBD n ≤ elevationAngle (zB n) (s0.qB n) sys.wD
  /-- `(18a)` SCA upper bound on `p_L[n]`. -/
  pL_sca : ∀ n : Fin sys.N,
    pL n ≤ 1 + sys.a * Real.exp (sys.a * sys.b) * scaF1 sys.b (s0.thetaBD n) (thetaBD n)
  /-- `(18b)` Repaired SCA upper bound on `p_N[n]`. -/
  pN_sca : ∀ n : Fin sys.N,
    pN n ≤ 1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) * scaF2Corr sys.b (s0.thetaBD n) (phiBD n)
  /-- `(19b)` Positivity and repaired user-indexed LoS slack `x_{r,L}[n]`. -/
  xL_ge : ∀ r : Fin R, ∀ n : Fin sys.N,
    0 < xL r n ∧
      1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * thetaBU r n) ≤ xL r n
  /-- `(19c)` Elevation angle lower relaxation for cognitive users. -/
  thetaBU_le : ∀ r : Fin R, ∀ n : Fin sys.N,
    thetaBU r n ≤ elevationAngle (zB n) (s0.qB n) (sys.wU r)
  /-- `(19d)` Positivity and distance-power slack `t_{r,L}[n]`. -/
  tRL_ge : ∀ r : Fin R, ∀ n : Fin sys.N,
    0 < tRL r n ∧
      (‖s0.qB n - sys.wU r‖ ^ 2 + zB n ^ 2) ^ (sys.alphaL / 2) ≤ tRL r n
  /-- `(25a)` Vertical SCA upper bound on `t_{D,L}[n]`. -/
  tDL_sca : ∀ n : Fin sys.N,
    tDL n ≤ scaF6 sys.alphaL ‖s0.qB n - sys.wD‖ (s0.zB n) (zB n)
  /-- `(25a)` Vertical SCA upper bound on `t_{D,N}[n]`. -/
  tDN_sca : ∀ n : Fin sys.N,
    tDN n ≤ scaF6 sys.alphaN ‖s0.qB n - sys.wD‖ (s0.zB n) (zB n)
  /-- `(25b)` Vertical SCA lower bound on `θ_{BD}[n]`. -/
  thetaBD_sca : ∀ n : Fin sys.N,
    (180 / Real.pi) * scaF7 ‖s0.qB n - sys.wD‖ (s0.zB n) (zB n) ≤ thetaBD n

/-- Convex-combination closure for `IsFeasibleP42`. -/
theorem IsFeasibleP42.convex_comb {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (hpB : ∀ n, 0 ≤ s0.pB n) (htraj0 : TrajAvoidsUsers sys s0.qB)
    {zB₁ zB₂ vZ₁ vZ₂ : Fin sys.N → ℝ} {thetaBU₁ thetaBU₂ : Fin R → Fin sys.N → ℝ}
    {thetaBD₁ thetaBD₂ : Fin sys.N → ℝ} {eta₁ eta₂ : ℝ}
    {xL₁ xL₂ : Fin R → Fin sys.N → ℝ} {pL₁ pL₂ pN₁ pN₂ phiBD₁ phiBD₂ : Fin sys.N → ℝ}
    {tRL₁ tRL₂ : Fin R → Fin sys.N → ℝ} {tDL₁ tDL₂ tDN₁ tDN₂ : Fin sys.N → ℝ}
    (h1 : IsFeasibleP42 sys s0 zB₁ vZ₁ thetaBU₁ thetaBD₁ eta₁ xL₁ pL₁ pN₁ phiBD₁
      tRL₁ tDL₁ tDN₁)
    (h2 : IsFeasibleP42 sys s0 zB₂ vZ₂ thetaBU₂ thetaBD₂ eta₂ xL₂ pL₂ pN₂ phiBD₂
      tRL₂ tDL₂ tDN₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleP42 sys s0 (a • zB₁ + b • zB₂) (a • vZ₁ + b • vZ₂)
      (a • thetaBU₁ + b • thetaBU₂) (a • thetaBD₁ + b • thetaBD₂) (a * eta₁ + b * eta₂)
      (a • xL₁ + b • xL₂) (a • pL₁ + b • pL₂) (a • pN₁ + b • pN₂)
      (a • phiBD₁ + b • phiBD₂) (a • tRL₁ + b • tRL₂)
      (a • tDL₁ + b • tDL₂) (a • tDN₁ + b • tDN₂) := by
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  have hz1_nonneg : ∀ n, 0 ≤ zB₁ n := fun n ↦ hphys.hMin_pos.le.trans (h1.zB_ge_hMin n)
  have hz2_nonneg : ∀ n, 0 ≤ zB₂ n := fun n ↦ hphys.hMin_pos.le.trans (h2.zB_ge_hMin n)
  refine
    { obj_ge := ?_
      verPower_avg_le := ?_
      zB_periodic := fun h0 ↦ ?_
      zB_step := fun n hn ↦ ?_
      vZ_abs_le := fun n ↦ ?_
      zB_ge_hMin := fun n ↦ ?_
      zB_le_hMax := fun n ↦ ?_
      pL_pos := fun n ↦ pos_convex_comb (h1.pL_pos n) (h2.pL_pos n) ha hb hab
      pN_pos := fun n ↦ pos_convex_comb (h1.pN_pos n) (h2.pN_pos n) ha hb hab
      tDL_pos := fun n ↦ pos_convex_comb (h1.tDL_pos n) (h2.tDL_pos n) ha hb hab
      tDN_pos := fun n ↦ pos_convex_comb (h1.tDN_pos n) (h2.tDN_pos n) ha hb hab
      interference_slack := fun n ↦ invMulKernel_convex_comb
        (mul_nonneg (hpB n) hphys.gamma_nonneg)
        (mul_nonneg (mul_nonneg (hpB n) hphys.gamma_nonneg) hphys.mu_nonneg)
        (h1.pL_pos n) (h1.tDL_pos n) (h2.pL_pos n) (h2.tDL_pos n)
        (h1.pN_pos n) (h1.tDN_pos n) (h2.pN_pos n) (h2.tDN_pos n)
        (h1.interference_slack n) (h2.interference_slack n) ha hb hab
      phiBD_le := fun n ↦ ?_
      pL_sca := fun n ↦ ?_
      pN_sca := fun n ↦ ?_
      xL_ge := fun r n ↦ xL_ge_convex_comb sys hphys (h1.xL_ge r n) (h2.xL_ge r n) ha hb hab
      thetaBU_le := fun r n ↦ ?_
      tRL_ge := fun r n ↦ ?_
      tDL_sca := fun n ↦ ?_
      tDN_sca := fun n ↦ ?_
      thetaBD_sca := fun n ↦ ?_ }
  · rw [p32ObjLB_affine sys s0 (canonicalXRL sys s0) (canonicalTRL sys s0)
      xL₁ tRL₁ xL₂ tRL₂ hab]
    exact add_le_add (mul_le_mul_of_nonneg_left h1.obj_ge ha)
      (mul_le_mul_of_nonneg_left h2.obj_ge hb)
  · have hterm : ∀ n : Fin sys.N,
        verPropPower sys ((a • vZ₁ + b • vZ₂) n) ≤
          a * verPropPower sys (vZ₁ n) + b * verPropPower sys (vZ₂ n) := by
      intro n
      simp only [verPropPower_eq_mul_max, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hmax : max (a * vZ₁ n + b * vZ₂ n) 0 ≤ a * max (vZ₁ n) 0 + b * max (vZ₂ n) 0 := by
        refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
          (mul_nonneg hb (le_max_right _ _)))
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      linarith [mul_le_mul_of_nonneg_left hmax hphys.weight_nonneg]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ hterm n
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hdiv := div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg sys.N)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1.verPower_avg_le ha)
      (mul_le_mul_of_nonneg_left h2.verPower_avg_le hb)
    have hlhs : (a * ∑ n : Fin sys.N, verPropPower sys (vZ₁ n) +
        b * ∑ n : Fin sys.N, verPropPower sys (vZ₂ n)) / sys.N =
        a * ((∑ n : Fin sys.N, verPropPower sys (vZ₁ n)) / sys.N) +
          b * ((∑ n : Fin sys.N, verPropPower sys (vZ₂ n)) / sys.N) := by ring
    linarith [convex_comb_const sys.pVerAve a b hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1.zB_periodic h0, h2.zB_periodic h0]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * zB₁ ⟨n.1 + 1, hn⟩ + b * zB₂ ⟨n.1 + 1, hn⟩ - (a * zB₁ n + b * zB₂ n)
        = a * (zB₁ ⟨n.1 + 1, hn⟩ - zB₁ n) + b * (zB₂ ⟨n.1 + 1, hn⟩ - zB₂ n) := by ring
      _ = a * (sys.deltaT * vZ₁ n) + b * (sys.deltaT * vZ₂ n) := by
        rw [h1.zB_step n hn, h2.zB_step n hn]
      _ = sys.deltaT * (a * vZ₁ n + b * vZ₂ n) := by ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * vZ₁ n + b * vZ₂ n| ≤ |a * vZ₁ n| + |b * vZ₂ n| := abs_add_le _ _
      _ = a * |vZ₁ n| + b * |vZ₂ n| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * sys.vZMax + b * sys.vZMax := add_le_add
        (mul_le_mul_of_nonneg_left (h1.vZ_abs_le n) ha)
        (mul_le_mul_of_nonneg_left (h2.vZ_abs_le n) hb)
      _ = sys.vZMax := convex_comb_const sys.vZMax a b hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.zB_ge_hMin n) ha)
      (mul_le_mul_of_nonneg_left (h2.zB_ge_hMin n) hb)
    linarith [convex_comb_const sys.hMin a b hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.zB_le_hMax n) ha)
      (mul_le_mul_of_nonneg_left (h2.zB_le_hMax n) hb)
    linarith [convex_comb_const sys.hMax a b hab]
  · have hr : 0 < ‖s0.qB n - sys.wD‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (htraj0.ne_wD n))
    have hconc := (concaveOn_arctan_div_const hr).2 (mem_Ici.mpr (hz1_nonneg n))
      (mem_Ici.mpr (hz2_nonneg n)) ha hb hab
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.phiBD_le n) ha)
      (mul_le_mul_of_nonneg_left (h2.phiBD_le n) hb)
    simp only [elevationAngle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc hcomb ⊢
    linarith [mul_le_mul_of_nonneg_left hconc hpi]
  · simp only [scaF1_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact expAffineTaylor_le_comb (scaF1_def _ _ _ ▸ h1.pL_sca n)
      (scaF1_def _ _ _ ▸ h2.pL_sca n) ha hb hab
  · simp only [scaF2Corr_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact expAffineTaylor_le_comb (scaF2Corr_def _ _ _ ▸ h1.pN_sca n)
      (scaF2Corr_def _ _ _ ▸ h2.pN_sca n) ha hb hab
  · have hr : 0 < ‖s0.qB n - sys.wU r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (htraj0.ne_wU n r))
    have hconc := (concaveOn_arctan_div_const hr).2 (mem_Ici.mpr (hz1_nonneg n))
      (mem_Ici.mpr (hz2_nonneg n)) ha hb hab
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.thetaBU_le r n) ha)
      (mul_le_mul_of_nonneg_left (h2.thetaBU_le r n) hb)
    simp only [elevationAngle_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc hcomb ⊢
    linarith [mul_le_mul_of_nonneg_left hconc hpi]
  · refine ⟨pos_convex_comb (h1.tRL_ge r n).1 (h2.tRL_ge r n).1 ha hb hab, ?_⟩
    have hconv := (convexOn_sq_add_sq_rpow hphys.one_le_alphaL ‖s0.qB n - sys.wU r‖).2
      (mem_univ (zB₁ n)) (mem_univ (zB₂ n)) ha hb hab
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (h1.tRL_ge r n).2 ha)
      (mul_le_mul_of_nonneg_left (h2.tRL_ge r n).2 hb)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconv hcomb ⊢
    exact hconv.trans hcomb
  · simp only [scaF6_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact affine_le_comb (scaF6_def _ _ _ _ ▸ h1.tDL_sca n)
      (scaF6_def _ _ _ _ ▸ h2.tDL_sca n) ha hb hab
  · simp only [scaF6_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact affine_le_comb (scaF6_def _ _ _ _ ▸ h1.tDN_sca n)
      (scaF6_def _ _ _ _ ▸ h2.tDN_sca n) ha hb hab
  · have h1' := h1.thetaBD_sca n
    have h2' := h2.thetaBD_sca n
    simp only [scaF7_def] at h1' h2'
    simp only [scaF7_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1' ha) (mul_le_mul_of_nonneg_left h2' hb)
    set r := ‖s0.qB n - sys.wD‖
    set z0 := s0.zB n
    set c := 180 / Real.pi
    have hlhs : c * (Real.arctan (z0 / r) + r * (a * zB₁ n + b * zB₂ n - z0) / (r ^ 2 + z0 ^ 2)) =
        a * (c * (Real.arctan (z0 / r) + r * (zB₁ n - z0) / (r ^ 2 + z0 ^ 2))) +
        b * (c * (Real.arctan (z0 / r) + r * (zB₂ n - z0) / (r ^ 2 + z0 ^ 2))) := by
      calc
        _ = (a + b) * (c * Real.arctan (z0 / r)) +
              c * r * (a * zB₁ n + b * zB₂ n - (a + b) * z0) / (r ^ 2 + z0 ^ 2) := by
            simp only [hab, one_mul]
            ring
        _ = _ := by ring
    exact hlhs.trans_le hcomb

/-- Joint convexity of the feasible set of `IsFeasibleP42`. -/
theorem convex_feasibleSetP42 {R : ℕ} (sys : SystemParams R) (s0 : CRNState sys.N R)
    (hphys : sys.Physical) (hpB : ∀ n, 0 ≤ s0.pB n) (htraj0 : TrajAvoidsUsers sys s0.qB) :
    Convex ℝ
      {x :
        (((Fin sys.N → ℝ) × (Fin sys.N → ℝ)) ×
          ((Fin R → Fin sys.N → ℝ) × (Fin sys.N → ℝ))) ×
        (((ℝ × (Fin R → Fin sys.N → ℝ)) × ((Fin sys.N → ℝ) × (Fin sys.N → ℝ))) ×
          (((Fin sys.N → ℝ) × (Fin R → Fin sys.N → ℝ)) ×
            ((Fin sys.N → ℝ) × (Fin sys.N → ℝ)))) |
        IsFeasibleP42 sys s0
          x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2
          x.2.1.1.1 x.2.1.1.2 x.2.1.2.1 x.2.1.2.2
          x.2.2.1.1 x.2.2.1.2 x.2.2.2.1 x.2.2.2.2} := by
  intro x hx y hy a b ha hb hab
  exact hx.convex_comb hphys hpB htraj0 hy ha hb hab

/-- Step `(a)` of `(30)` for `P_{4.2}`: canonical expansion slacks at a feasible state `s0`
satisfy `IsFeasibleP42` with objective `eta = avgRateLB sys s0`. -/
theorem IsFeasibleP0.to_P42 {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) :
    IsFeasibleP42 sys s0 s0.zB s0.vZ s0.thetaBU s0.thetaBD (avgRateLB sys s0)
      (canonicalXRL sys s0) (canonicalPL sys s0) (canonicalPN sys s0) s0.thetaBD
      (canonicalTRL sys s0) (canonicalTDL sys s0) (canonicalTDN sys s0) := by
  have hz_pos : ∀ n, 0 < s0.zB n := fun n ↦ lt_of_lt_of_le hphys.hMin_pos (h0.zB_ge_hMin n)
  exact
    { obj_ge := (p32ObjLB_canonical_self sys s0).ge
      verPower_avg_le := h0.verPower_avg_le
      zB_periodic := h0.zB_periodic
      zB_step := h0.zB_step
      vZ_abs_le := h0.vZ_abs_le
      zB_ge_hMin := h0.zB_ge_hMin
      zB_le_hMax := h0.zB_le_hMax
      pL_pos := fun n ↦ canonicalPL_pos sys s0 hphys.a_pos.le n
      pN_pos := fun n ↦ canonicalPN_pos sys s0 hphys.a_pos n
      tDL_pos := fun n ↦ canonicalTDL_pos sys s0 n (hz_pos n)
      tDN_pos := fun n ↦ canonicalTDN_pos sys s0 n (hz_pos n)
      interference_slack := canonical_interference_slack sys s0 h0
      phiBD_le := fun n ↦ (h0.thetaBD_eq n).le
      pL_sca := fun n ↦ by rw [canonicalPL_eq, scaF1_self]
      pN_sca := fun n ↦ by rw [canonicalPN_eq sys s0 hphys.a_pos n, scaF2Corr_self]
      xL_ge := fun r n ↦ ⟨canonicalXRL_pos sys s0 hphys.a_pos.le r n, by rw [canonicalXRL_def]⟩
      thetaBU_le := fun r n ↦ (h0.thetaBU_eq r n).le
      tRL_ge := fun r n ↦ ⟨canonicalTRL_pos sys s0 r n (hz_pos n),
        by rw [canonicalTRL_def, dist3D_rpow_eq]⟩
      tDL_sca := fun n ↦ by rw [scaF6_self, canonicalTDL_def, dist3D_def, add_comm (s0.zB n ^ 2)]
      tDN_sca := fun n ↦ by rw [scaF6_self, canonicalTDN_def, dist3D_def, add_comm (s0.zB n ^ 2)]
      thetaBD_sca := fun n ↦ by rw [scaF7_self, ← elevationAngle_def, h0.thetaBD_eq n] }

/-- Step `(c)` of `(30)` for `P_{4.2}`: updating `(z_B, v_z)` and resetting elevation angles by
`(1a)`–`(1b)` preserves `IsFeasibleP0` and guarantees `eta ≤ avgRateLB sys s1`. -/
theorem IsFeasibleP42.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R} {s0 : CRNState sys.N R}
    (hphys : sys.Physical) (h0 : IsFeasibleP0 sys s0) (htraj0 : TrajAvoidsUsers sys s0.qB)
    {zB vZ : Fin sys.N → ℝ} {thetaBU : Fin R → Fin sys.N → ℝ}
    {thetaBD : Fin sys.N → ℝ} {eta : ℝ} {xL : Fin R → Fin sys.N → ℝ}
    {pL pN phiBD : Fin sys.N → ℝ} {tRL : Fin R → Fin sys.N → ℝ}
    {tDL tDN : Fin sys.N → ℝ}
    (hp42 : IsFeasibleP42 sys s0 zB vZ thetaBU thetaBD eta xL pL pN phiBD tRL tDL tDN) :
    let s1 : CRNState sys.N R :=
      { alpha := s0.alpha
        pB := s0.pB
        thetaBU := fun r n ↦ elevationAngle (zB n) (s0.qB n) (sys.wU r)
        thetaBD := fun n ↦ elevationAngle (zB n) (s0.qB n) sys.wD
        qB := s0.qB
        vXY := s0.vXY
        zB := zB
        vZ := vZ }
    IsFeasibleP0 sys s1 ∧ TrajAvoidsUsers sys s1.qB ∧ eta ≤ avgRateLB sys s1 := by
  intro s1
  have hz0_nonneg : ∀ n, 0 ≤ s0.zB n := fun n ↦ hphys.hMin_pos.le.trans (h0.zB_ge_hMin n)
  have hz1_pos : ∀ n, 0 < zB n := fun n ↦ lt_of_lt_of_le hphys.hMin_pos (hp42.zB_ge_hMin n)
  have h1alphaN : 1 ≤ sys.alphaN := hphys.one_le_alphaL.trans hphys.alphaL_le_alphaN
  have hs1 : IsFeasibleP0 sys s1 :=
    { pB_nonneg := h0.pB_nonneg
      pB_le_max := h0.pB_le_max
      pB_avg_le := h0.pB_avg_le
      horPower_avg_le := h0.horPower_avg_le
      verPower_avg_le := hp42.verPower_avg_le
      qB_periodic := h0.qB_periodic
      qB_step := h0.qB_step
      vXY_norm_le := h0.vXY_norm_le
      vXY_accel_le := h0.vXY_accel_le
      zB_periodic := hp42.zB_periodic
      zB_step := hp42.zB_step
      vZ_abs_le := hp42.vZ_abs_le
      zB_ge_hMin := hp42.zB_ge_hMin
      zB_le_hMax := hp42.zB_le_hMax
      thetaBU_eq := fun _ _ ↦ rfl
      thetaBD_eq := fun _ ↦ rfl
      alpha_sum_le := h0.alpha_sum_le
      alpha_binary := h0.alpha_binary
      interference_le := fun n ↦
        interference_le_of_slacks sys s1 n hphys.a_pos hphys.b_pos.le
          hphys.gamma_nonneg hphys.mu_nonneg (h0.pB_nonneg n)
          (hp42.pL_pos n) (hp42.pN_pos n) (hp42.tDL_pos n) (hp42.tDN_pos n)
          (phiBD := phiBD n) (hp42.interference_slack n)
          (pL_le_exp_of_sca sys hphys (hp42.pL_sca n)
            (elevationAngle_le_of_scaF7_le (htraj0.ne_wD n) (hz0_nonneg n) (hz1_pos n).le
              (hp42.thetaBD_sca n)))
          le_rfl (pN_le_exp_of_sca sys hphys (hp42.pN_sca n)) (hp42.phiBD_le n)
          ((hp42.tDL_sca n).trans (scaF6_le hphys.one_le_alphaL _ (s0.zB n) (zB n)))
          ((hp42.tDN_sca n).trans (scaF6_le h1alphaN _ (s0.zB n) (zB n))) }
  have heta : eta ≤ avgRateLB sys s1 :=
    hp42.obj_ge.trans (p32ObjLB_le_avgRateLB sys s0 s1 hphys h0.alpha_nonneg
      (fun _ _ ↦ rfl) h0.pB_nonneg (fun _ ↦ rfl)
      (fun _ n ↦ dist3D_pos_of_z_pos (hz1_pos n) _ _) (fun _ _ ↦ rfl)
      (fun r n ↦ canonicalXRL_pos sys s0 hphys.a_pos.le r n)
      (fun r n ↦ canonicalTRL_pos sys s0 r n (lt_of_lt_of_le hphys.hMin_pos (h0.zB_ge_hMin n)))
      (fun r n ↦ (hp42.xL_ge r n).1) (fun r n ↦ (hp42.tRL_ge r n).1)
      (fun r n ↦ (hp42.xL_ge r n).2) hp42.thetaBU_le (fun r n ↦ (hp42.tRL_ge r n).2))
  exact ⟨hs1, htraj0, heta⟩

/-! ### 4. Table II Non-Vacuity Witness -/

/-- Non-vacuity witness on Table II (`table1Params`, `table1HoverState`) verifying that the
canonical expansion slacks satisfy both `IsFeasibleP32Convex` and `IsFeasibleP42`. -/
theorem subproblemTrajectory_witness :
    IsFeasibleP32Convex table1Params table1HoverState
      table1HoverState.qB table1HoverState.vXY table1HoverState.thetaBU table1HoverState.thetaBD
      (avgRateLB table1Params table1HoverState)
      (fun n ↦ canonicalLambdaB table1Params (table1HoverState.vXY n))
      (canonicalXRL table1Params table1HoverState)
      (canonicalPL table1Params table1HoverState)
      (canonicalPN table1Params table1HoverState)
      table1HoverState.thetaBD
      (canonicalTRL table1Params table1HoverState)
      (canonicalTDL table1Params table1HoverState)
      (canonicalTDN table1Params table1HoverState)
      (fun n ↦ ‖table1HoverState.qB n - table1Params.wD‖) ∧
    IsFeasibleP42 table1Params table1HoverState
      table1HoverState.zB table1HoverState.vZ table1HoverState.thetaBU table1HoverState.thetaBD
      (avgRateLB table1Params table1HoverState)
      (canonicalXRL table1Params table1HoverState)
      (canonicalPL table1Params table1HoverState)
      (canonicalPN table1Params table1HoverState)
      table1HoverState.thetaBD
      (canonicalTRL table1Params table1HoverState)
      (canonicalTDL table1Params table1HoverState)
      (canonicalTDN table1Params table1HoverState) :=
  ⟨table1HoverState_feasible.to_P32Convex table1Params_physical table1HoverState_avoids_users,
    table1HoverState_feasible.to_P42 table1Params_physical⟩

attribute [nolint defsWithUnderscore] canonicalXRL canonicalTRL canonicalTDL canonicalTDN
  canonicalPL canonicalPN p32ObjLB

end Papers.arxiv_2406_01313
