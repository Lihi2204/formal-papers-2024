/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Aravind, Debasish Chatterjee, Ashish
   Cherukuri, "Distributed alternating gradient descent for convex semi-infinite programs over a
   network", arXiv:2408.11937, https://arxiv.org/abs/2408.11937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11937.ConsensusAndOptimality
public import Papers.arxiv_2408_11937.Defs
public import Papers.arxiv_2408_11937.LocalStepAndBall
public import Papers.arxiv_2408_11937.NetworkConsensus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous

/-!
# Section 4.1 Numerical Instance, Joint Non-Vacuity, and `lem:sum_grad` Counterexample

Concrete instantiation of the 10-node, 2-dimensional distributed convex semi-infinite program
(`\eqref{eq:sip_numerical}` in `S4_Simulations.tex:10-27`) over a 10-node lazy directed cycle
network, establishing joint intended-domain non-vacuity of all problem, regularity, network, and
Algorithm 1 execution hypotheses of `arXiv:2408.11937` under standard Lean axioms, together with
the counterexample for inequality `eq:pgd2` (`S3_Lemmas.tex:174`) outside `𝔹^k_i`:

- **Problem data** (`S4_Simulations.tex:10-27`): `simOptCoeffA`, `simOptCoeffB`, `simOptCoeffC`,
  box decision domain `simOptDomain = [-5, 5]²`, uncountably infinite constraint index box
  `simOptConstraintIndex = [0.5, 2.5] × [1, 3]`, nonsmooth local objectives `simOptLocalObj`,
  explicit subgradient oracle `simOptSubgrad`, quadratic-linear semi-infinite constraint
  `simOptConstraint`, and assembled `simOptSIP : DistConvexSIP 10 2 2`.
- **SIP and regularity verification**: `simOptSIP_isConvexSIPProblem`, `simOptSIP_slater_point`,
  `simOptSIP_regularityAssumptions` (`F_𝕏 = 4`, `G_𝕏 = 26`), and `simOptSIP_optimizerSet_nonempty`.
- **Lazy cycle network**: `simCycleMatrix` and `simCycleNetwork : TimeVaryingNetwork 10`, proving
  `simCycleNetwork_assumptions` (`ε = 1 / 2`, `T = 1`) and `simCycleNetwork_hasSelfLoops`.
- **Joint execution existence & concrete bounds**: `simOptSIP_joint_execution_nonvacuous`,
  constructing a valid `DAGDExecution simOptSIP simCycleNetwork 4 (4 / simOptSIP.diameter) K`
  initialized at `(0, 0)` for every horizon `K : ℕ`, and `simOptSIP_concrete_guarantees`
  instantiating the inner-iteration bound and `O(1 / √K)` feasibility decay on `simOptSIP`.
- **Counterexample for `eq:pgd2` outside `𝔹^k_i` (`README.md#formalization-notes`)**:
  `counterexample_pgd2_outside_ball`.
-/

@[expose] public section

open Filter Set BigOperators Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2408_11937

/-! ### 1. Section 4.1 distributed convex semi-infinite program data -/

/-- Node objective parameter vector `a = (-2, 3, -3, -5, -1, 0, 4, 2, -4, 1)` in
`\eqref{eq:sip_numerical}` (`S4_Simulations.tex:24`). -/
def simOptCoeffA : Fin 10 → ℝ := ![-2, 3, -3, -5, -1, 0, 4, 2, -4, 1]

/-- Node objective parameter vector `b = (2, -2, 3, 5, 1, 0, -1, -3, 4, -4)` in
`\eqref{eq:sip_numerical}` (`S4_Simulations.tex:25`). -/
def simOptCoeffB : Fin 10 → ℝ := ![2, -2, 3, 5, 1, 0, -1, -3, 4, -4]

/-- Node objective offset vector `c = (7, 3, 5, 1, 9, 11, 10, 14, 2.5, 12.5)` in
`\eqref{eq:sip_numerical}` (`S4_Simulations.tex:26`). -/
def simOptCoeffC : Fin 10 → ℝ := ![7, 3, 5, 1, 9, 11, 10, 14, 2.5, 12.5]

/-- Decision domain `𝕏 = [-5, 5]² ⊂ ℝ²` in `\eqref{eq:sip_numerical}` (`S4_Simulations.tex:15`). -/
def simOptDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-5 : ℝ) 5 ∧ x 1 ∈ Set.Icc (-5 : ℝ) 5}

/-- Uncountably infinite constraint index set `𝕌 = [0.5, 2.5] × [1, 3] ⊂ ℝ²` in
`\eqref{eq:sip_numerical}` (`S4_Simulations.tex:16`). -/
def simOptConstraintIndex : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Set.Icc (0.5 : ℝ) 2.5 ∧ u 1 ∈ Set.Icc (1 : ℝ) 3}

/-- Nonsmooth local objective `F_i(x) = 0.1 (x_0 - a_i)² + 0.1 (x_1 - b_i)² + |x_0 + x_1 - 4| - c_i`
for node `i ∈ Fin 10` (`S4_Simulations.tex:13`). -/
def simOptLocalObj (i : Fin 10) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  0.1 * (x 0 - simOptCoeffA i) ^ 2 + 0.1 * (x 1 - simOptCoeffB i) ^ 2 +
    |x 0 + x 1 - 4| - simOptCoeffC i

/-- Explicit subgradient `ζ_{i, x} ∈ ∂F_i(x)` of `simOptLocalObj i` at `x`, choosing subgradient
sign `1` when `0 ≤ x_0 + x_1 - 4` and `-1` otherwise for `|x_0 + x_1 - 4|`. -/
noncomputable def simOptSubgrad (i : Fin 10) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let s : ℝ := if 0 ≤ x 0 + x 1 - 4 then 1 else -1
  WithLp.toLp 2 ![0.2 * (x 0 - simOptCoeffA i) + s, 0.2 * (x 1 - simOptCoeffB i) + s]

/-- Semi-infinite constraint function `f(x, u) = u_0 x_0² + u_1 x_1 - 4` in
`\eqref{eq:sip_numerical}` (`S4_Simulations.tex:16`). -/
def simOptConstraint (x u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * (x 0) ^ 2 + u 1 * x 1 - 4

/-- Assembled 10-node, 2-dimensional distributed convex SIP from Section 4.1
(`\eqref{eq:sip_numerical}`). -/
noncomputable def simOptSIP : DistConvexSIP 10 2 2 where
  X := simOptDomain
  F := simOptLocalObj
  Uset := simOptConstraintIndex
  f := simOptConstraint
  ζ := simOptSubgrad

/-! ### 2. Structural properties of the Section 4.1 domain, objectives, and constraint -/

private lemma inner_euclid2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_euclid2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma simOptCoeff_bounds (i : Fin 10) :
    -5 ≤ simOptCoeffA i ∧ simOptCoeffA i ≤ 5 ∧
      -5 ≤ simOptCoeffB i ∧ simOptCoeffB i ≤ 5 ∧
      -3 ≤ simOptCoeffA i + simOptCoeffB i ∧ simOptCoeffA i + simOptCoeffB i ≤ 3 := by
  fin_cases i <;> simp [simOptCoeffA, simOptCoeffB] <;> norm_num

private lemma simOptDomain_properties :
    (interior simOptDomain).Nonempty ∧ IsCompact simOptDomain ∧ Convex ℝ simOptDomain := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hint : (interior simOptDomain).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Ioo (-5 : ℝ) 5 ∧ x 1 ∈ Set.Ioo (-5 : ℝ) 5}
    have hU_open : IsOpen U :=
      (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)
    refine ⟨WithLp.toLp 2 ![0, 0], mem_interior.mpr ⟨U, fun x hx ↦
      ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩, hU_open, by simp [U]⟩⟩
  have hclosed : IsClosed simOptDomain :=
    (isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)
  have hbdd : Bornology.IsBounded simOptDomain := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨8, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 8 ^ 2 := by
      rw [norm_sq_euclid2]
      have hx0 := hx.1; have hx1 := hx.2
      simp only [Set.mem_Icc] at hx0 hx1
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hconv : Convex ℝ simOptDomain := by
    rintro x hx y hy a b ha hb hab
    simp only [simOptDomain, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
      ⟨by nlinarith [hx.2.1, hy.2.1], by nlinarith [hx.2.2, hy.2.2]⟩⟩
  exact ⟨hint, Metric.isCompact_of_isClosed_isBounded hclosed hbdd, hconv⟩

private lemma simOptConstraintIndex_properties :
    simOptConstraintIndex.Nonempty ∧ IsCompact simOptConstraintIndex := by
  have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hne : simOptConstraintIndex.Nonempty :=
    ⟨WithLp.toLp 2 ![1, 2], by simp [simOptConstraintIndex]; norm_num⟩
  have hclosed : IsClosed simOptConstraintIndex :=
    (isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)
  have hbdd : Bornology.IsBounded simOptConstraintIndex := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨4, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖u‖ ^ 2 ≤ 4 ^ 2 := by
      rw [norm_sq_euclid2]
      have hu0 := hu.1; have hu1 := hu.2
      simp only [Set.mem_Icc] at hu0 hu1
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  exact ⟨hne, Metric.isCompact_of_isClosed_isBounded hclosed hbdd⟩

/-- Global Hilbert subgradient inequality for `simOptLocalObj i`: for all `x, y ∈ ℝ²`,
`F_i(x) + ⟪ζ_{i, x}, y - x⟫ ≤ F_i(y)`. -/
theorem simOptLocalObj_subgradient (i : Fin 10) (x y : EuclideanSpace ℝ (Fin 2)) :
    simOptLocalObj i x + ⟪simOptSubgrad i x, y - x⟫_ℝ ≤ simOptLocalObj i y := by
  set s : ℝ := if 0 ≤ x 0 + x 1 - 4 then 1 else -1
  have hinner : ⟪simOptSubgrad i x, y - x⟫_ℝ =
      (0.2 * (x 0 - simOptCoeffA i) + s) * (y 0 - x 0) +
        (0.2 * (x 1 - simOptCoeffB i) + s) * (y 1 - x 1) := by
    rw [inner_euclid2]
    simp [simOptSubgrad, s]
  have hq0 : 0.1 * (x 0 - simOptCoeffA i) ^ 2 +
      (0.2 * (x 0 - simOptCoeffA i)) * (y 0 - x 0) ≤ 0.1 * (y 0 - simOptCoeffA i) ^ 2 := by
    nlinarith [sq_nonneg ((y 0 - simOptCoeffA i) - (x 0 - simOptCoeffA i))]
  have hq1 : 0.1 * (x 1 - simOptCoeffB i) ^ 2 +
      (0.2 * (x 1 - simOptCoeffB i)) * (y 1 - x 1) ≤ 0.1 * (y 1 - simOptCoeffB i) ^ 2 := by
    nlinarith [sq_nonneg ((y 1 - simOptCoeffB i) - (x 1 - simOptCoeffB i))]
  have habs : |x 0 + x 1 - 4| + s * ((y 0 - x 0) + (y 1 - x 1)) ≤ |y 0 + y 1 - 4| := by
    by_cases h0 : 0 ≤ x 0 + x 1 - 4
    · have hs : s = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)
      rw [hs, abs_of_nonneg h0]
      linarith [le_abs_self (y 0 + y 1 - 4)]
    · have hs : s = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)
      rw [hs, abs_of_neg (not_le.mp h0)]
      linarith [neg_le_abs (y 0 + y 1 - 4)]
  simp only [simOptLocalObj]
  rw [hinner]
  linarith

/-- Explicit gradient `∇_x f(x, u) = (2 u_0 x_0, u_1)` of `simOptConstraint`. -/
theorem simOptConstraint_gradient (x u : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ simOptConstraint y u) x ∧
      gradient (fun y ↦ simOptConstraint y u) x = WithLp.toLp 2 ![2 * u 0 * x 0, u 1] := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1
  let gvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * u 0 * x 0, u 1]
  have hd_raw : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ u 0 * (y 0) ^ 2 + u 1 * y 1 - 4)
      ((u 0 • ((2 • (L0 x) ^ (2 - 1)) • L0)) + (u 1 • L1)) x :=
    (((L0.hasFDerivAt.pow 2).const_mul (u 0)).add (L1.hasFDerivAt.const_mul (u 1))).sub_const 4
  have hlin_eq : ((u 0 • ((2 • (L0 x) ^ (2 - 1)) • L0)) + (u 1 • L1)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gvec := by
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      InnerProductSpace.toDual_apply_apply]
    rw [inner_euclid2]
    simp [L0, L1, gvec]
    ring
  have hfderiv : HasFDerivAt (fun y ↦ simOptConstraint y u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) gvec) x := by
    simpa only [simOptConstraint, hlin_eq] using hd_raw
  refine ⟨hfderiv.differentiableAt, ?_⟩
  simpa [gvec] using hfderiv.hasGradientAt.gradient

private lemma simOptConstraint_grad_inner_le {u : EuclideanSpace ℝ (Fin 2)} (hu0 : 0 ≤ u 0)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    simOptConstraint x u + ⟪gradient (fun w ↦ simOptConstraint w u) x, y - x⟫_ℝ ≤
      simOptConstraint y u := by
  rw [(simOptConstraint_gradient x u).2, inner_euclid2]
  simp only [simOptConstraint, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (y 0 - x 0)]

/-! ### 3. Verification of `IsConvexSIPProblem` and `RegularityAssumptions` -/

/-- **Problem verification**: `simOptSIP` satisfies all problem conditions `(1a)`–`(1d)` of
`IsConvexSIPProblem`. -/
theorem simOptSIP_isConvexSIPProblem : IsConvexSIPProblem simOptSIP := by
  rw [isConvexSIPProblem_def]
  obtain ⟨hint, hcompX, hconvX⟩ := simOptDomain_properties
  obtain ⟨hneU, hcompU⟩ := simOptConstraintIndex_properties
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  refine ⟨⟨hint, hcompX, hconvX⟩, fun i ↦ ?_, ⟨hneU, hcompU⟩, ?_⟩
  · have hsub : Optimization.IsSubdifferentiableOn simOptDomain (simOptLocalObj i) :=
      fun x _ ↦ ⟨simOptSubgrad i x,
        Optimization.mem_hilbertSubdiff_iff.mpr (simOptLocalObj_subgradient i x)⟩
    exact ⟨hsub.convexOn hconvX, fun x hx ↦
      (Optimization.mem_subdiffOn_iff hx).mpr fun y _ ↦ simOptLocalObj_subgradient i x y⟩
  · refine ⟨?_, fun u hu ↦ ?_⟩
    · have hcont : Continuous (Function.uncurry simOptConstraint) := by
        have heq : Function.uncurry simOptConstraint =
            fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              p.2 0 * (p.1 0) ^ 2 + p.2 1 * p.1 1 - 4 := rfl
        rw [heq]
        exact (((hc0.comp continuous_snd).mul ((hc0.comp continuous_fst).pow 2)).add
          ((hc1.comp continuous_snd).mul (hc1.comp continuous_fst))).sub continuous_const
      exact hcont.continuousOn
    · have hu0 : 0 ≤ u 0 := by
        have := hu.1; simp only [Set.mem_Icc] at this; linarith
      have hconv_u : ConvexOn ℝ Set.univ (fun x ↦ simOptConstraint x u) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        simp only [simOptConstraint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hsq : u 0 * (a * x 0 + b * y 0) ^ 2 ≤
            a * (u 0 * (x 0) ^ 2) + b * (u 0 * (y 0) ^ 2) := by
          have hid : a * (u 0 * (x 0) ^ 2) + b * (u 0 * (y 0) ^ 2) -
              u 0 * (a * x 0 + b * y 0) ^ 2 =
              u 0 * (a * (1 - a) * (x 0) ^ 2 + b * (1 - b) * (y 0) ^ 2 -
                2 * a * b * x 0 * y 0) := by ring
          have h1a : 1 - a = b := by linarith
          have h1b : 1 - b = a := by linarith
          rw [h1a, h1b] at hid
          have hpos : 0 ≤ u 0 * (a * b * (x 0 - y 0) ^ 2) := by positivity
          linarith [show a * b * (x 0) ^ 2 + b * a * (y 0) ^ 2 - 2 * a * b * x 0 * y 0 =
            a * b * (x 0 - y 0) ^ 2 by ring]
        nlinarith [show a * (u 1 * x 1 - 4) + b * (u 1 * y 1 - 4) =
          u 1 * (a * x 1 + b * y 1) - 4 * (a + b) by ring]
      have hgrad_decomp : (fun x ↦ gradient (fun y ↦ simOptConstraint y u) x) =
          fun x ↦ (2 * u 0 * x 0) • WithLp.toLp 2 ![(1 : ℝ), 0] + WithLp.toLp 2 ![0, u 1] := by
        ext x j
        rw [(simOptConstraint_gradient x u).2]
        fin_cases j <;> simp
      have hgrad_cont : Continuous (fun x ↦ gradient (fun y ↦ simOptConstraint y u) x) := by
        rw [hgrad_decomp]
        exact ((continuous_const.mul hc0).smul continuous_const).add continuous_const
      exact ⟨hconv_u, fun x ↦ (simOptConstraint_gradient x u).1, hgrad_cont⟩

/-- Slater point witness `x̄ = (0, 0) ∈ 𝔽` with `f((0, 0), u) = -4 < 0` for all `u ∈ 𝕌`. -/
theorem simOptSIP_slater_point :
    WithLp.toLp 2 ![(0 : ℝ), 0] ∈ simOptSIP.feasibleSet ∧
      ∀ u ∈ simOptSIP.Uset, simOptSIP.f (WithLp.toLp 2 ![(0 : ℝ), 0]) u < 0 := by
  have hlt : ∀ u ∈ simOptSIP.Uset, simOptSIP.f (WithLp.toLp 2 ![(0 : ℝ), 0]) u < 0 := fun u _ ↦ by
    simp [simOptSIP, simOptConstraint]
  refine ⟨⟨?_, fun u hu ↦ (hlt u hu).le⟩, hlt⟩
  simp [simOptSIP, simOptDomain]

/-- **Regularity verification**: `simOptSIP` satisfies Assumptions `(A1)`–`(A3)` with explicit
subgradient bound `F_𝕏 = 4` and constraint gradient bound `G_𝕏 = 26`. -/
theorem simOptSIP_regularityAssumptions : RegularityAssumptions simOptSIP 4 26 := by
  rw [regularityAssumptions_def]
  refine ⟨⟨WithLp.toLp 2 ![0, 0], simOptSIP_slater_point⟩,
    ⟨by norm_num, fun i x hx ↦ ?_⟩, ⟨by norm_num, fun x hx u hu ↦ ?_⟩⟩
  · have hsq : ‖simOptSIP.ζ i x‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
      rw [norm_sq_euclid2]
      obtain ⟨ha0, ha1, hb0, hb1, hab0, hab1⟩ := simOptCoeff_bounds i
      have hx0 := hx.1; have hx1 := hx.2
      simp only [Set.mem_Icc] at hx0 hx1
      set u0 : ℝ := 0.2 * (x 0 - simOptCoeffA i)
      set u1 : ℝ := 0.2 * (x 1 - simOptCoeffB i)
      have hu0_lo : -2 ≤ u0 := by dsimp [u0]; linarith
      have hu0_hi : u0 ≤ 2 := by dsimp [u0]; linarith
      have hu1_lo : -2 ≤ u1 := by dsimp [u1]; linarith
      have hu1_hi : u1 ≤ 2 := by dsimp [u1]; linarith
      have hsum_lo : -2.6 ≤ u0 + u1 := by dsimp [u0, u1]; linarith
      have hsum_hi : u0 + u1 ≤ 2.6 := by dsimp [u0, u1]; linarith
      simp only [simOptSIP, simOptSubgrad, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h0 : 0 ≤ x 0 + x 1 - 4
      · simp only [h0, ↓reduceIte]
        nlinarith [sq_nonneg u0, sq_nonneg u1]
      · simp only [h0, ↓reduceIte]
        nlinarith [sq_nonneg u0, sq_nonneg u1]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  · have hsq : ‖gradient (fun y ↦ simOptSIP.f y u) x‖ ^ 2 ≤ (26 : ℝ) ^ 2 := by
      have hg := (simOptConstraint_gradient x u).2
      change ‖gradient (fun y ↦ simOptConstraint y u) x‖ ^ 2 ≤ (26 : ℝ) ^ 2
      rw [hg, norm_sq_euclid2]
      have hx0 := hx.1; have hu0 := hu.1; have hu1 := hu.2
      simp only [Set.mem_Icc] at hx0 hu0 hu1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hprod_lo : -25 ≤ 2 * u 0 * x 0 := by nlinarith
      have hprod_hi : 2 * u 0 * x 0 ≤ 25 := by nlinarith
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq

/-! ### 4. 10-node lazy directed cycle communication network -/

/-- Doubly stochastic transition matrix of the 10-node lazy directed cycle (`A_{ii} = 1/2`,
`A_{i, i+1} = 1/2`). -/
noncomputable def simCycleMatrix : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ if j = i ∨ j = i + 1 then (1 / 2 : ℝ) else 0

/-- Time-invariant 10-node lazy directed cycle network from Section 4.1
(`S4_Simulations.tex:29`). -/
noncomputable def simCycleNetwork : TimeVaryingNetwork 10 where
  A _ := simCycleMatrix

/-- `simCycleMatrix` is doubly stochastic. -/
theorem simCycleMatrix_mem_doublyStochastic : simCycleMatrix ∈ doublyStochastic ℝ (Fin 10) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · dsimp [simCycleMatrix]; split_ifs <;> norm_num
  · fin_cases i <;> simp [simCycleMatrix, Fin.sum_univ_succ] <;> norm_num
  · fin_cases j <;> simp [simCycleMatrix, Fin.sum_univ_succ] <;> norm_num

/-- `simCycleNetwork` satisfies network assumptions `(G1)`–`(G3)` with `ε = 1 / 2` and `T = 1`. -/
theorem simCycleNetwork_assumptions : NetworkAssumptions simCycleNetwork (1 / 2) 1 := by
  rw [networkAssumptions_def]
  refine ⟨fun _ _ ↦ simCycleMatrix_mem_doublyStochastic,
    ⟨by norm_num, by norm_num, fun _ _ i j hij ↦ ?_⟩, ⟨Nat.zero_lt_one, fun k _ i j ↦ ?_⟩⟩
  · dsimp [simCycleNetwork, simCycleMatrix] at hij ⊢
    split_ifs at hij ⊢ with h
    · exact le_rfl
    · simp at hij
  · have hstep : ∀ (u : Fin 10) (d : ℕ),
        Relation.ReflTransGen
          (fun a b ↦ (a, b) ∈ ⋃ τ ∈ Finset.range 1, simCycleNetwork.edgeSet (k + τ))
          u (u + Fin.ofNat 10 d) := by
      intro u d
      induction d with
      | zero => simpa [Fin.ofNat] using Relation.ReflTransGen.refl
      | succ m ih =>
        have hedge : (u + Fin.ofNat 10 m, u + Fin.ofNat 10 (m + 1)) ∈
            ⋃ τ ∈ Finset.range 1, simCycleNetwork.edgeSet (k + τ) := by
          simp only [Finset.range_one, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
            exists_eq_left, TimeVaryingNetwork.mem_edgeSet_iff, simCycleNetwork,
            simCycleMatrix, Matrix.of_apply]
          have heq : u + Fin.ofNat 10 (m + 1) = (u + Fin.ofNat 10 m) + 1 := by
            ext
            simp only [Fin.ofNat, Fin.val_add]
            omega
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Or.inr heq))]
          norm_num
        exact Relation.ReflTransGen.tail ih hedge
    have hdiff : i + Fin.ofNat 10 (j - i).val = j := by
      have hval : Fin.ofNat 10 (j - i).val = j - i :=
        Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt (j - i).isLt])
      rw [hval, add_sub_cancel]
    simpa only [hdiff] using hstep i (j - i).val

/-- Every node in `simCycleNetwork` has a self-loop weight `a^k_{ii} = 1 / 2 ≥ 1 / 2`. -/
theorem simCycleNetwork_hasSelfLoops : HasSelfLoops simCycleNetwork (1 / 2) := fun _ _ i ↦ by
  simp [simCycleNetwork, simCycleMatrix]

/-! ### 5. Joint intended-domain non-vacuity and Algorithm 1 execution existence -/

/-- Diameter bounds `4 < simOptSIP.diameter` for the Section 4.1 decision box `[-5, 5]²`. -/
theorem simOptSIP_diameter_gt_four : 4 < simOptSIP.diameter := by
  let xLo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-5, -5]
  let xHi : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 5]
  have hxLo : xLo ∈ simOptSIP.X := by simp [xLo, simOptSIP, simOptDomain]
  have hxHi : xHi ∈ simOptSIP.X := by simp [xHi, simOptSIP, simOptDomain]
  have hdist_sq : (14 : ℝ) ^ 2 < dist xLo xHi ^ 2 := by
    rw [dist_eq_norm, norm_sq_euclid2]
    simp only [xLo, xHi, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hdist_gt : 4 < dist xLo xHi := by
    have h14 : (14 : ℝ) < dist xLo xHi :=
      lt_of_pow_lt_pow_left₀ 2 dist_nonneg hdist_sq
    linarith
  rw [DistConvexSIP.diameter_def]
  exact hdist_gt.trans_le
    (Metric.dist_le_diam_of_mem simOptSIP_isConvexSIPProblem.1.2.1.isBounded hxLo hxHi)

section JointExecution

private lemma simOpt_maxConstraint_le_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ simOptSIP.X)
    {b : ℝ} : simOptSIP.maxConstraint x ≤ b ↔ ∀ u ∈ simOptSIP.Uset, simOptSIP.f x u ≤ b := by
  rw [DistConvexSIP.maxConstraint_def]
  exact Optimization.supEnvelope_le_iff (Φ := fun u y ↦ simOptSIP.f y u)
    simOptSIP_isConvexSIPProblem.2.2.1.1 simOptSIP_isConvexSIPProblem.2.2.1.2
    (simOptSIP_isConvexSIPProblem.2.2.2.1.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hu ↦ ⟨hx, hu⟩)

private lemma simOpt_exists_nearby_feasible {k : ℕ} (hk : 1 ≤ k)
    {y : EuclideanSpace ℝ (Fin 2)} (hyX : y ∈ simOptSIP.X)
    (hy_tol : simOptSIP.maxConstraint y ≤ feasTol k) :
    ∃ ν ∈ simOptSIP.feasibleSet, ‖ν - y‖ ≤ feasTol k / (4 / simOptSIP.diameter) := by
  have hdiam_gt : 4 < simOptSIP.diameter := simOptSIP_diameter_gt_four
  have hG0_pos : 0 < 4 / simOptSIP.diameter := by positivity
  have hG0_lt_one : 4 / simOptSIP.diameter < 1 := (div_lt_one (by linarith)).mpr hdiam_gt
  have hη_pos : 0 < feasTol k := by
    rw [feasTol_def]; exact div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hη_le_one : feasTol k ≤ 1 := by
    rw [feasTol_def, div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  have hη_div : feasTol k ≤ feasTol k / (4 / simOptSIP.diameter) :=
    (le_div_iff₀ hG0_pos).mpr (by nlinarith)
  have hmax_all : ∀ u ∈ simOptSIP.Uset, simOptSIP.f y u ≤ feasTol k :=
    (simOpt_maxConstraint_le_iff hyX).mp hy_tol
  have hy0 := hyX.1; have hy1 := hyX.2
  simp only [Set.mem_Icc] at hy0 hy1
  by_cases hy1_ge : -4 ≤ y 1
  · let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0, y 1 - feasTol k]
    have hν_feas : ν ∈ simOptSIP.feasibleSet := by
      refine ⟨?_, fun u hu ↦ ?_⟩
      · simp only [simOptSIP, simOptDomain, ν, Set.mem_ofPred_eq, Set.mem_Icc,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨hy0, ⟨by linarith, by linarith⟩⟩
      · have hfu := hmax_all u hu
        have hu1 := hu.2
        simp only [Set.mem_Icc] at hu1
        simp only [simOptSIP, simOptConstraint, ν, Matrix.cons_val_zero,
          Matrix.cons_val_one] at hfu ⊢
        nlinarith
    have hdist_sq : ‖ν - y‖ ^ 2 ≤ (feasTol k) ^ 2 := by
      rw [norm_sq_euclid2]
      simp only [ν, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
    exact ⟨ν, hν_feas, (le_of_pow_le_pow_left₀ (by norm_num) hη_pos.le hdist_sq).trans hη_div⟩
  · push Not at hy1_ge
    by_cases hquad_le : 2.5 * (y 0) ^ 2 ≤ 8
    · refine ⟨y, ⟨hyX, fun u hu ↦ ?_⟩, by simpa using div_nonneg hη_pos.le hG0_pos.le⟩
      have hu0 := hu.1; have hu1 := hu.2
      simp only [Set.mem_Icc] at hu0 hu1
      simp only [simOptSIP, simOptConstraint]
      nlinarith [sq_nonneg (y 0)]
    · push Not at hquad_le
      let s0 : ℝ := if 0 ≤ y 0 then 1 else -1
      let ν : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 0 - s0 * feasTol k, y 1]
      have hy0_abs : 1.7 < |y 0| := by
        have hsq_gt : (1.7 : ℝ) ^ 2 < (y 0) ^ 2 := by linarith
        have hsq_abs : (1.7 : ℝ) ^ 2 < |y 0| ^ 2 := by simpa [sq_abs] using hsq_gt
        exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg (y 0)) hsq_abs
      have hν_feas : ν ∈ simOptSIP.feasibleSet := by
        refine ⟨?_, fun u hu ↦ ?_⟩
        · simp only [simOptSIP, simOptDomain, ν, Set.mem_ofPred_eq, Set.mem_Icc,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          refine ⟨⟨?_, ?_⟩, hy1⟩
          · by_cases h0 : 0 ≤ y 0
            · have hs0 : s0 = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)
              have hy0_gt : 1.7 < y 0 := by rwa [abs_of_nonneg h0] at hy0_abs
              rw [hs0]; linarith
            · have hs0 : s0 = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)
              rw [hs0]; linarith
          · by_cases h0 : 0 ≤ y 0
            · have hs0 : s0 = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)
              rw [hs0]; linarith
            · have hs0 : s0 = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)
              have hy0_lt : y 0 < -1.7 := by
                have := hy0_abs; rw [abs_of_neg (not_le.mp h0)] at this; linarith
              rw [hs0]; linarith
        · have hfu := hmax_all u hu
          have hu0 := hu.1
          simp only [Set.mem_Icc] at hu0
          have hsq_drop : (y 0 - s0 * feasTol k) ^ 2 ≤ (y 0) ^ 2 - 2 * feasTol k := by
            by_cases h0 : 0 ≤ y 0
            · have hs0 : s0 = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)
              have hy0_gt : 1.7 < y 0 := by rwa [abs_of_nonneg h0] at hy0_abs
              rw [hs0]; nlinarith
            · have hs0 : s0 = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)
              have hy0_lt : y 0 < -1.7 := by
                have := hy0_abs; rw [abs_of_neg (not_le.mp h0)] at this; linarith
              rw [hs0]; nlinarith
          simp only [simOptSIP, simOptConstraint, ν, Matrix.cons_val_zero,
            Matrix.cons_val_one] at hfu ⊢
          nlinarith
      have hdist_sq : ‖ν - y‖ ^ 2 ≤ (feasTol k) ^ 2 := by
        rw [norm_sq_euclid2]
        simp only [ν, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases h0 : 0 ≤ y 0
        · have hs0 : s0 = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h h0)
          rw [hs0]; nlinarith
        · have hs0 : s0 = -1 := ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h)
          rw [hs0]; nlinarith
      exact ⟨ν, hν_feas, (le_of_pow_le_pow_left₀ (by norm_num) hη_pos.le hdist_sq).trans hη_div⟩

private noncomputable def simOptInnerTrace (z : EuclideanSpace ℝ (Fin 2)) (hzX : z ∈ simOptSIP.X)
    (k : ℕ) :
    ℕ → {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) //
      p.1 ∈ innerBall simOptSIP z (outerStepSize simOptSIP.diameter k)
        (feasTol k) 4 (4 / simOptSIP.diameter) ∧
      p.2 ∈ simOptSIP.activeConstraintSet p.1}
  | 0 | 1 =>
    let hne_act : (simOptSIP.activeConstraintSet z).Nonempty := by
      rw [DistConvexSIP.activeConstraintSet_def]
      exact Optimization.nonempty_activeSupSet simOptSIP_isConvexSIPProblem.2.2.1.1
        simOptSIP_isConvexSIPProblem.2.2.1.2
        (simOptSIP_isConvexSIPProblem.2.2.2.1.comp
          (continuous_const.prodMk continuous_id).continuousOn fun _ hu ↦ ⟨hzX, hu⟩)
    ⟨(z, hne_act.choose),
      ⟨(mem_innerBall_iff _ _ _ _ _ _ _).mpr ⟨hzX, by
          have hdiam_pos : 0 < simOptSIP.diameter := by linarith [simOptSIP_diameter_gt_four]
          have hr_nn : 0 ≤ outerStepSize simOptSIP.diameter k * 4 +
              feasTol k / (4 / simOptSIP.diameter) := by
            rw [outerStepSize_def, feasTol_def]; positivity
          simp [hr_nn]⟩, hne_act.choose_spec⟩⟩
  | ℓ + 2 =>
    let prev := simOptInnerTrace z hzX k (ℓ + 1)
    let z_next := Optimization.metricProj
      (innerBall simOptSIP z (outerStepSize simOptSIP.diameter k)
        (feasTol k) 4 (4 / simOptSIP.diameter))
      (prev.1.1 - polyakStepSize simOptSIP prev.1.1 prev.1.2 •
        gradient (fun w ↦ simOptSIP.f w prev.1.2) prev.1.1)
    have hz_next_B : z_next ∈ innerBall simOptSIP z (outerStepSize simOptSIP.diameter k)
        (feasTol k) 4 (4 / simOptSIP.diameter) := by
      have hdiam_pos : 0 < simOptSIP.diameter := by linarith [simOptSIP_diameter_gt_four]
      have hr_nn : 0 ≤ outerStepSize simOptSIP.diameter k * 4 +
          feasTol k / (4 / simOptSIP.diameter) := by
        rw [outerStepSize_def, feasTol_def]; positivity
      have hBeq : innerBall simOptSIP z (outerStepSize simOptSIP.diameter k)
          (feasTol k) 4 (4 / simOptSIP.diameter) =
          simOptSIP.X ∩ Metric.closedBall z
            (outerStepSize simOptSIP.diameter k * 4 +
              feasTol k / (4 / simOptSIP.diameter)) := by
        ext w; simp [mem_innerBall_iff, Metric.mem_closedBall, dist_eq_norm]
      refine Optimization.metricProj_mem
        ⟨z, (mem_innerBall_iff _ _ _ _ _ _ _).mpr ⟨hzX, by simp [hr_nn]⟩⟩ ?_ ?_ _
      · rw [hBeq]
        exact simOptSIP_isConvexSIPProblem.1.2.1.isClosed.inter Metric.isClosed_closedBall
      · rw [hBeq]
        exact simOptSIP_isConvexSIPProblem.1.2.2.inter (convex_closedBall z _)
    have hne_act : (simOptSIP.activeConstraintSet z_next).Nonempty := by
      rw [DistConvexSIP.activeConstraintSet_def]
      exact Optimization.nonempty_activeSupSet simOptSIP_isConvexSIPProblem.2.2.1.1
        simOptSIP_isConvexSIPProblem.2.2.1.2
        (simOptSIP_isConvexSIPProblem.2.2.2.1.comp
          (continuous_const.prodMk continuous_id).continuousOn fun _ hu ↦ ⟨hz_next_B.1, hu⟩)
    ⟨(z_next, hne_act.choose), ⟨hz_next_B, hne_act.choose_spec⟩⟩

private lemma simOpt_inner_terminates {k : ℕ} (hk : 1 ≤ k) {z : EuclideanSpace ℝ (Fin 2)}
    (hzX : z ∈ simOptSIP.X) {ν : EuclideanSpace ℝ (Fin 2)}
    (hν_ball : ν ∈ innerBall simOptSIP z (outerStepSize simOptSIP.diameter k)
      (feasTol k) 4 (4 / simOptSIP.diameter) ∩ simOptSIP.feasibleSet) :
    ∃ r : ℕ, simOptSIP.f ((simOptInnerTrace z hzX k (r + 1)).1.1)
      ((simOptInnerTrace z hzX k (r + 1)).1.2) ≤ feasTol (k + 1) := by
  by_contra hnot; push Not at hnot
  have hη_next_pos : 0 < feasTol (k + 1) := by
    rw [feasTol_def]; exact div_pos zero_lt_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
  have hstep_sq : ∀ r : ℕ,
      (simOptSIP.f ((simOptInnerTrace z hzX k (r + 1)).1.1)
        ((simOptInnerTrace z hzX k (r + 1)).1.2)) ^ 2 / (26 : ℝ) ^ 2 ≤
        ‖ν - (simOptInnerTrace z hzX k (r + 1)).1.1‖ ^ 2 -
          ‖ν - (simOptInnerTrace z hzX k (r + 2)).1.1‖ ^ 2 := by
    intro r
    set zc := (simOptInnerTrace z hzX k (r + 1)).1.1
    set uc := (simOptInnerTrace z hzX k (r + 1)).1.2
    set zn := (simOptInnerTrace z hzX k (r + 2)).1.1
    set g := gradient (fun w ↦ simOptSIP.f w uc) zc
    set η := polyakStepSize simOptSIP zc uc
    have hzcX : zc ∈ simOptSIP.X := (simOptInnerTrace z hzX k (r + 1)).2.1.1
    have hucU : uc ∈ simOptSIP.Uset := (simOptInnerTrace z hzX k (r + 1)).2.2.1
    have hf_pos : 0 < simOptSIP.f zc uc := hη_next_pos.trans (hnot r)
    have huc0 : 0 ≤ uc 0 := by have := hucU.1; simp only [Set.mem_Icc] at this; linarith
    have hgrad_ineq : simOptSIP.f zc uc + ⟪g, ν - zc⟫_ℝ ≤ simOptSIP.f ν uc :=
      simOptConstraint_grad_inner_le huc0 zc ν
    have hfν_le : simOptSIP.f ν uc ≤ 0 := hν_ball.2.2 uc hucU
    have hinner_le : ⟪g, ν - zc⟫_ℝ ≤ -simOptSIP.f zc uc := by linarith
    have hg_pos : 0 < ‖g‖ := by
      have h1 : 0 < ⟪g, zc - ν⟫_ℝ := by
        have : ⟪g, zc - ν⟫_ℝ = -⟪g, ν - zc⟫_ℝ := by rw [← inner_neg_right, neg_sub]
        linarith
      by_contra h0; push Not at h0
      have h2 := real_inner_le_norm g (zc - ν)
      rw [le_antisymm h0 (norm_nonneg g), zero_mul] at h2
      linarith
    have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hg_pos
    have hη_pos : 0 < η := div_pos hf_pos hg_sq_pos
    have hproj : ‖zn - ν‖ ≤ ‖(zc - η • g) - ν‖ := by
      change ‖Optimization.metricProj
        (innerBall simOptSIP z (outerStepSize simOptSIP.diameter k)
          (feasTol k) 4 (4 / simOptSIP.diameter))
        (zc - η • g) - ν‖ ≤ ‖(zc - η • g) - ν‖
      simpa [Optimization.projSubgradStep_def] using
        Optimization.norm_projSubgradStep_sub_le η g zc hν_ball.1
    have hproj_sq : ‖ν - zn‖ ^ 2 ≤ ‖(ν - zc) + η • g‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (ν - zn), norm_nonneg ((ν - zc) + η • g)]) (by
        rw [norm_sub_rev ν zn, show (ν - zc) + η • g = -((zc - η • g) - ν) by abel, norm_neg]
        exact hproj)
    have hexp : ‖(ν - zc) + η • g‖ ^ 2 =
        ‖ν - zc‖ ^ 2 + 2 * η * ⟪g, ν - zc⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
        real_inner_smul_right, real_inner_comm (ν - zc) g]; ring
    have hpolyak_id : 2 * η * (-simOptSIP.f zc uc) + η ^ 2 * ‖g‖ ^ 2 =
        -((simOptSIP.f zc uc) ^ 2 / ‖g‖ ^ 2) := by
      dsimp [η]; rw [polyakStepSize_def]
      change 2 * (simOptSIP.f zc uc / ‖g‖ ^ 2) * (-simOptSIP.f zc uc) +
        (simOptSIP.f zc uc / ‖g‖ ^ 2) ^ 2 * ‖g‖ ^ 2 = -((simOptSIP.f zc uc) ^ 2 / ‖g‖ ^ 2)
      field_simp [hg_sq_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left hinner_le (by positivity : 0 ≤ 2 * η)
    have hg_le_26 : ‖g‖ ≤ 26 := simOptSIP_regularityAssumptions.2.2.2 zc hzcX uc hucU
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hg_sq_pos
      (sq_le_sq' (by linarith [norm_nonneg g]) hg_le_26)).trans (by linarith)
  set c := (feasTol (k + 1)) ^ 2 / (26 : ℝ) ^ 2
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos hη_next_pos) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖ν - z‖ ^ 2 / c)
  have htel : ∀ m : ℕ,
      ∑ r ∈ Finset.range m,
        (‖ν - (simOptInnerTrace z hzX k (r + 1)).1.1‖ ^ 2 -
          ‖ν - (simOptInnerTrace z hzX k (r + 2)).1.1‖ ^ 2) =
        ‖ν - z‖ ^ 2 - ‖ν - (simOptInnerTrace z hzX k (m + 1)).1.1‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp [simOptInnerTrace]
    | succ s ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : (N : ℝ) * c ≤ ‖ν - z‖ ^ 2 := by
    calc (N : ℝ) * c = ∑ _r ∈ Finset.range N, c := by simp
      _ ≤ ∑ r ∈ Finset.range N,
            (‖ν - (simOptInnerTrace z hzX k (r + 1)).1.1‖ ^ 2 -
              ‖ν - (simOptInnerTrace z hzX k (r + 2)).1.1‖ ^ 2) :=
          Finset.sum_le_sum fun r _ ↦ (div_le_div_of_nonneg_right
            (sq_le_sq' (by linarith [hη_next_pos, hnot r]) (hnot r).le)
            (by norm_num)).trans (hstep_sq r)
      _ = ‖ν - z‖ ^ 2 - ‖ν - (simOptInnerTrace z hzX k (N + 1)).1.1‖ ^ 2 := htel N
      _ ≤ ‖ν - z‖ ^ 2 := by
          linarith [sq_nonneg ‖ν - (simOptInnerTrace z hzX k (N + 1)).1.1‖]
  linarith [(div_lt_iff₀ hc_pos).mp hN]

private structure SimOptPartialExec (M : ℕ) where
  x : ℕ → Fin 10 → EuclideanSpace ℝ (Fin 2)
  y : ℕ → Fin 10 → EuclideanSpace ℝ (Fin 2)
  z : ℕ → Fin 10 → EuclideanSpace ℝ (Fin 2)
  u : ℕ → Fin 10 → EuclideanSpace ℝ (Fin 2)
  θ : Fin 10 → ℕ → ℕ
  zbar : Fin 10 → ℕ → ℕ → EuclideanSpace ℝ (Fin 2)
  ubar : Fin 10 → ℕ → ℕ → EuclideanSpace ℝ (Fin 2)
  x_inv : ∀ k ∈ Finset.Icc 1 (M + 1), ∀ i : Fin 10,
    x k i ∈ simOptSIP.X ∧ simOptSIP.maxConstraint (x k i) ≤ feasTol k
  consensus_step : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10,
    y k i = ∑ j : Fin 10, simCycleNetwork.A k i j • x k j
  outer_step : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10,
    z k i = Optimization.metricProj simOptSIP.X
      (y k i - outerStepSize simOptSIP.diameter k • simOptSIP.ζ i (y k i))
  outer_active : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10,
    u k i ∈ simOptSIP.activeConstraintSet (z k i)
  inner_init_z : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10, zbar i k 1 = z k i
  inner_init_u : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10, ubar i k 1 = u k i
  inner_guard : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    feasTol (k + 1) < simOptSIP.f (zbar i k ℓ) (ubar i k ℓ)
  inner_step : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    zbar i k (ℓ + 1) = Optimization.metricProj
      (innerBall simOptSIP (z k i) (outerStepSize simOptSIP.diameter k)
        (feasTol k) 4 (4 / simOptSIP.diameter))
      (zbar i k ℓ - polyakStepSize simOptSIP (zbar i k ℓ) (ubar i k ℓ) •
        gradient (fun w ↦ simOptSIP.f w (ubar i k ℓ)) (zbar i k ℓ))
  inner_active : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10, ∀ ℓ ∈ Finset.Icc 1 (θ i k),
    ubar i k (ℓ + 1) ∈ simOptSIP.activeConstraintSet (zbar i k (ℓ + 1))
  inner_exit : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10,
    simOptSIP.f (zbar i k (θ i k + 1)) (ubar i k (θ i k + 1)) ≤ feasTol (k + 1)
  next_iterate : ∀ k ∈ Finset.Icc 1 M, ∀ i : Fin 10, x (k + 1) i = zbar i k (θ i k + 1)

private noncomputable def extendSimOptPartialExec {M : ℕ} (prev : SimOptPartialExec M) :
    SimOptPartialExec (M + 1) := by
  classical
  let k := M + 1
  have hdiam_pos : 0 < simOptSIP.diameter := by linarith [simOptSIP_diameter_gt_four]
  have hA : simCycleNetwork.A k ∈ doublyStochastic ℝ (Fin 10) :=
    simCycleNetwork_assumptions.1 k (by omega)
  have hx_inv : ∀ j : Fin 10, prev.x k j ∈ simOptSIP.X ∧
      simOptSIP.maxConstraint (prev.x k j) ≤ feasTol k :=
    prev.x_inv k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  let y_k : Fin 10 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ ∑ j : Fin 10, simCycleNetwork.A k i j • prev.x k j
  have hyX : ∀ i : Fin 10, y_k i ∈ simOptSIP.X := fun i ↦
    simOptSIP_isConvexSIPProblem.1.2.2.sum_mem
      (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
      (sum_row_of_mem_doublyStochastic hA i) (fun j _ ↦ (hx_inv j).1)
  have hy_tol : ∀ i : Fin 10, simOptSIP.maxConstraint (y_k i) ≤ feasTol k := fun i ↦ by
    rw [simOpt_maxConstraint_le_iff (hyX i)]
    intro u hu
    have hsum := (simOptSIP_isConvexSIPProblem.2.2.2.2 u hu).1.map_sum_le (p := prev.x k)
      (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA)
      (sum_row_of_mem_doublyStochastic hA i) (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul] at hsum
    calc simOptSIP.f (y_k i) u ≤
          ∑ j : Fin 10, simCycleNetwork.A k i j * simOptSIP.f (prev.x k j) u := hsum
      _ ≤ ∑ j : Fin 10, simCycleNetwork.A k i j * feasTol k := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left
            ((simOpt_maxConstraint_le_iff (hx_inv j).1).mp (hx_inv j).2 u hu)
            (nonneg_of_mem_doublyStochastic hA)
      _ = feasTol k := by rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hA i, one_mul]
  let z_k : Fin 10 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    Optimization.metricProj simOptSIP.X
      (y_k i - outerStepSize simOptSIP.diameter k • simOptSIP.ζ i (y_k i))
  have hzX : ∀ i : Fin 10, z_k i ∈ simOptSIP.X := fun i ↦
    Optimization.metricProj_mem (simOptSIP_isConvexSIPProblem.1.1.mono interior_subset)
      simOptSIP_isConvexSIPProblem.1.2.1.isClosed simOptSIP_isConvexSIPProblem.1.2.2 _
  have hz_dist : ∀ i : Fin 10, ‖y_k i - z_k i‖ ≤ outerStepSize simOptSIP.diameter k * 4 := by
    intro i
    set t_k := outerStepSize simOptSIP.diameter k
    set g_i := simOptSIP.ζ i (y_k i)
    have ht_nn : 0 ≤ t_k := by dsimp [t_k]; rw [outerStepSize_def]; positivity
    have hvi : ⟪(y_k i - t_k • g_i) - z_k i, y_k i - z_k i⟫_ℝ ≤ 0 :=
      Optimization.inner_sub_metricProj_le_zero
        (simOptSIP_isConvexSIPProblem.1.1.mono interior_subset)
        simOptSIP_isConvexSIPProblem.1.2.1.isClosed simOptSIP_isConvexSIPProblem.1.2.2
        (y_k i - t_k • g_i) (hyX i)
    have hexp : ⟪(y_k i - t_k • g_i) - z_k i, y_k i - z_k i⟫_ℝ =
        ‖y_k i - z_k i‖ ^ 2 - t_k * ⟪g_i, y_k i - z_k i⟫_ℝ := by
      rw [show (y_k i - t_k • g_i) - z_k i = (y_k i - z_k i) - t_k • g_i by abel,
        inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
    have hcs : t_k * ⟪g_i, y_k i - z_k i⟫_ℝ ≤ t_k * (‖g_i‖ * ‖y_k i - z_k i‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm g_i (y_k i - z_k i)) ht_nn
    have h1 : ‖y_k i - z_k i‖ ≤ t_k * ‖g_i‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (y_k i - z_k i)) with h0 | hpos
      · rw [← h0]; exact mul_nonneg ht_nn (norm_nonneg g_i)
      · exact le_of_mul_le_mul_right (by linarith) hpos
    exact h1.trans (mul_le_mul_of_nonneg_left
      (simOptSIP_regularityAssumptions.2.1.2 i (y_k i) (hyX i)) ht_nn)
  let tr := fun i : Fin 10 ↦ simOptInnerTrace (z_k i) (hzX i) k
  have hterm : ∀ i : Fin 10, ∃ r : ℕ,
      simOptSIP.f ((tr i (r + 1)).1.1) ((tr i (r + 1)).1.2) ≤ feasTol (k + 1) := by
    intro i
    obtain ⟨ν, hν_feas, hν_dist⟩ := simOpt_exists_nearby_feasible (by omega) (hyX i) (hy_tol i)
    refine simOpt_inner_terminates (by omega) (hzX i) ⟨⟨hν_feas.1, ?_⟩, hν_feas⟩
    calc ‖ν - z_k i‖ = ‖(y_k i - z_k i) - (y_k i - ν)‖ := by congr 1; abel
      _ ≤ ‖y_k i - z_k i‖ + ‖y_k i - ν‖ := norm_sub_le _ _
      _ ≤ outerStepSize simOptSIP.diameter k * 4 + feasTol k / (4 / simOptSIP.diameter) := by
          rw [norm_sub_rev (y_k i) ν]; exact add_le_add (hz_dist i) hν_dist
  let θ_k : Fin 10 → ℕ := fun i ↦ Nat.find (hterm i)
  refine
    { x := fun j ↦ if j = M + 2 then fun i ↦ (tr i (θ_k i + 1)).1.1 else prev.x j,
      y := fun j ↦ if j = M + 1 then y_k else prev.y j,
      z := fun j ↦ if j = M + 1 then z_k else prev.z j,
      u := fun j ↦ if j = M + 1 then fun i ↦ (tr i 1).1.2 else prev.u j,
      θ := fun i j ↦ if j = M + 1 then θ_k i else prev.θ i j,
      zbar := fun i j ℓ ↦ if j = M + 1 then (tr i ℓ).1.1 else prev.zbar i j ℓ,
      ubar := fun i j ℓ ↦ if j = M + 1 then (tr i ℓ).1.2 else prev.ubar i j ℓ,
      x_inv := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        by_cases hjm : j = M + 2
        · subst hjm; simp only [↓reduceIte]
          refine ⟨(tr i (θ_k i + 1)).2.1.1, ?_⟩
          rw [DistConvexSIP.maxConstraint_def, ← (tr i (θ_k i + 1)).2.2.2]
          exact Nat.find_spec (hterm i)
        · simp only [hjm, ↓reduceIte]; exact prev.x_inv j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i,
      consensus_step := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        by_cases hjm : j = M + 1
        · subst hjm; simp [y_k, k]
        · have hne : j ≠ M + 2 := by omega
          simp [hjm, hne, prev.consensus_step j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      outer_step := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp [z_k, y_k, k]
        · simp [hjm, prev.outer_step j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      outer_active := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte]; exact (tr i 1).2.2
        · simp [hjm, prev.outer_active j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      inner_init_z := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp [tr, simOptInnerTrace]
        · simp [hjm, prev.inner_init_z j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      inner_init_u := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp
        · simp [hjm, prev.inner_init_u j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      inner_guard := fun j hj i ℓ hℓ ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte] at hℓ ⊢
          obtain ⟨hℓ1, hℓθ⟩ := Finset.mem_Icc.mp hℓ
          obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
          have hlt := Nat.find_min (hterm i) (by omega : r < θ_k i); push Not at hlt; exact hlt
        · simp only [hjm, ↓reduceIte] at hℓ ⊢
          exact prev.inner_guard j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i ℓ hℓ,
      inner_step := fun j hj i ℓ hℓ ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte] at hℓ ⊢
          obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by have := (Finset.mem_Icc.mp hℓ).1; omega⟩
          rfl
        · simp only [hjm, ↓reduceIte] at hℓ ⊢
          exact prev.inner_step j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i ℓ hℓ,
      inner_active := fun j hj i ℓ hℓ ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte] at hℓ ⊢; exact (tr i (ℓ + 1)).2.2
        · simp only [hjm, ↓reduceIte] at hℓ ⊢
          exact prev.inner_active j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i ℓ hℓ,
      inner_exit := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp only [↓reduceIte]; exact Nat.find_spec (hterm i)
        · simp [hjm, prev.inner_exit j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i],
      next_iterate := fun j hj i ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; by_cases hjm : j = M + 1
        · subst hjm; simp
        · simp [hjm, prev.next_iterate j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) i] }

private noncomputable def buildSimOptPartialExec : ∀ M : ℕ, SimOptPartialExec M
  | 0 =>
    let x0 : Fin 10 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, 0]
    { x := fun _ ↦ x0, y := fun _ ↦ x0, z := fun _ ↦ x0, u := fun _ _ ↦ 0,
      θ := fun _ _ ↦ 0, zbar := fun i _ _ ↦ x0 i, ubar := fun _ _ _ ↦ 0,
      x_inv := fun k hk i ↦ by
        have hk1 : k = 1 := by have := Finset.mem_Icc.mp hk; omega
        subst hk1
        refine ⟨simOptSIP_slater_point.1.1, ?_⟩
        have hle0 : simOptSIP.maxConstraint (x0 i) ≤ 0 :=
          (simOpt_maxConstraint_le_iff simOptSIP_slater_point.1.1).mpr simOptSIP_slater_point.1.2
        exact hle0.trans (by simp [feasTol_def])
      consensus_step := fun _ hk ↦ by simp at hk,
      outer_step := fun _ hk ↦ by simp at hk,
      outer_active := fun _ hk ↦ by simp at hk,
      inner_init_z := fun _ hk ↦ by simp at hk,
      inner_init_u := fun _ hk ↦ by simp at hk,
      inner_guard := fun _ hk ↦ by simp at hk,
      inner_step := fun _ hk ↦ by simp at hk,
      inner_active := fun _ hk ↦ by simp at hk,
      inner_exit := fun _ hk ↦ by simp at hk,
      next_iterate := fun _ hk ↦ by simp at hk }
  | M + 1 => extendSimOptPartialExec (buildSimOptPartialExec M)

private lemma buildSimOptPartialExec_init (M : ℕ) (i : Fin 10) :
    (buildSimOptPartialExec M).x 1 i = WithLp.toLp 2 ![0, 0] := by
  induction M with
  | zero => rfl
  | succ m ih =>
    rw [buildSimOptPartialExec]
    simp [extendSimOptPartialExec, ih]

end JointExecution

/-- **Joint intended-domain non-vacuity (`S4_Simulations.tex`, Section 4.1)**: the 10-node
distributed convex SIP `simOptSIP` and 10-node lazy cycle network `simCycleNetwork` simultaneously
satisfy `IsConvexSIPProblem`, `RegularityAssumptions`, `NetworkAssumptions`, `HasSelfLoops`, and
admit a valid `DAGDExecution` initialized at `(0, 0)` for every horizon `K : ℕ`. -/
theorem simOptSIP_joint_execution_nonvacuous (K : ℕ) :
    IsConvexSIPProblem simOptSIP ∧
      RegularityAssumptions simOptSIP 4 26 ∧
      NetworkAssumptions simCycleNetwork (1 / 2) 1 ∧
      HasSelfLoops simCycleNetwork (1 / 2) ∧
      ∃ exec : DAGDExecution simOptSIP simCycleNetwork 4 (4 / simOptSIP.diameter) K,
        ∀ i : Fin 10, exec.x 1 i = WithLp.toLp 2 ![0, 0] := by
  let pe := buildSimOptPartialExec K
  refine ⟨simOptSIP_isConvexSIPProblem, simOptSIP_regularityAssumptions,
    simCycleNetwork_assumptions, simCycleNetwork_hasSelfLoops,
    { x := pe.x, y := pe.y, z := pe.z, u := pe.u, θ := pe.θ, zbar := pe.zbar, ubar := pe.ubar,
      init_mem := fun i ↦ (pe.x_inv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) i).1,
      consensus_step := pe.consensus_step, outer_step := pe.outer_step,
      outer_active := pe.outer_active, inner_init_z := pe.inner_init_z,
      inner_init_u := pe.inner_init_u, inner_guard := pe.inner_guard, inner_step := pe.inner_step,
      inner_active := pe.inner_active, inner_exit := pe.inner_exit,
      next_iterate := pe.next_iterate },
    buildSimOptPartialExec_init K⟩

/-- **Existence of global optimizer for `simOptSIP`**: by compactness of `simOptSIP.feasibleSet`
and continuity of `simOptSIP.totalObj`, `simOptSIP.optimizerSet` is nonempty. -/
theorem simOptSIP_optimizerSet_nonempty : (simOptSIP.optimizerSet).Nonempty := by
  have hfeas_ne : simOptSIP.feasibleSet.Nonempty := ⟨_, simOptSIP_slater_point.1⟩
  have hcompX : IsCompact simOptDomain := simOptDomain_properties.2.1
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfeas_cl : IsClosed simOptSIP.feasibleSet := by
    have heq : simOptSIP.feasibleSet =
        simOptDomain ∩ ⋂ u ∈ simOptConstraintIndex, {x | simOptConstraint x u ≤ 0} := by
      ext x; simp [DistConvexSIP.feasibleSet_def, simOptSIP]
    rw [heq]
    exact hcompX.isClosed.inter (isClosed_biInter fun u _ ↦
      isClosed_le (((continuous_const.mul (hc0.pow 2)).add
        (continuous_const.mul hc1)).sub continuous_const) continuous_const)
  have hfeas_comp : IsCompact simOptSIP.feasibleSet :=
    hcompX.of_isClosed_subset hfeas_cl fun _ hx ↦ hx.1
  have hobj_cont : Continuous simOptSIP.totalObj := by
    have hsum : ∀ s : Finset (Fin 10), Continuous fun x ↦ ∑ i ∈ s, simOptLocalObj i x := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a t hat ih =>
        have hterm : Continuous (simOptLocalObj a) :=
          (((continuous_const.mul ((hc0.sub continuous_const).pow 2)).add
            (continuous_const.mul ((hc1.sub continuous_const).pow 2))).add
            ((hc0.add hc1).sub continuous_const).abs).sub continuous_const
        have heq : (fun x ↦ ∑ i ∈ insert a t, simOptLocalObj i x) =
            fun x ↦ simOptLocalObj a x + ∑ i ∈ t, simOptLocalObj i x :=
          funext fun x ↦ Finset.sum_insert hat
        rw [heq]; exact hterm.add ih
    have htot : simOptSIP.totalObj = fun x ↦ ∑ i : Fin 10, simOptLocalObj i x :=
      funext fun x ↦ DistConvexSIP.totalObj_def simOptSIP x
    rw [htot]; exact hsum Finset.univ
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hfeas_comp.exists_isMinOn hfeas_ne hobj_cont.continuousOn
  exact ⟨xStar, hxStar_mem, hxStar_min⟩

/-- **Concrete inner-loop and feasibility bounds on `simOptSIP`** (`S4_Simulations.tex`, §4.1):
for any horizon `K ≥ 4`, the concrete execution `exec` constructed in
`simOptSIP_joint_execution_nonvacuous` satisfies both the uniform inner-loop iteration cap and the
`O(1 / √K)` constraint-violation bound `(2 ln 2) / ((2 - √2) √K)`. -/
theorem simOptSIP_concrete_guarantees {K : ℕ} (hK : 4 ≤ K) :
    ∃ (exec : DAGDExecution simOptSIP simCycleNetwork 4 (4 / simOptSIP.diameter) K)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      xStar ∈ simOptSIP.optimizerSet ∧
      (∀ k ∈ averagingWindow K, ∀ j : Fin 10,
        (exec.θ j k : ℝ) ≤
          2 * (26 : ℝ) ^ 2 * (simOptSIP.diameter * 4 + 1 / (4 / simOptSIP.diameter)) ^ 2) ∧
      ∀ i : Fin 10,
        simOptSIP.maxConstraint (exec.output i) ≤
          (2 * Real.log 2) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ)) := by
  obtain ⟨pe, _⟩ : ∃ pe, pe = buildSimOptPartialExec K := ⟨_, rfl⟩
  let exec : DAGDExecution simOptSIP simCycleNetwork 4 (4 / simOptSIP.diameter) K :=
    { x := pe.x, y := pe.y, z := pe.z, u := pe.u, θ := pe.θ, zbar := pe.zbar, ubar := pe.ubar,
      init_mem := fun i ↦ (pe.x_inv 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) i).1,
      consensus_step := pe.consensus_step, outer_step := pe.outer_step,
      outer_active := pe.outer_active, inner_init_z := pe.inner_init_z,
      inner_init_u := pe.inner_init_u, inner_guard := pe.inner_guard, inner_step := pe.inner_step,
      inner_active := pe.inner_active, inner_exit := pe.inner_exit,
      next_iterate := pe.next_iterate }
  obtain ⟨xStar, hxStar⟩ := simOptSIP_optimizerSet_nonempty
  have hR_pos : 0 < simOptSIP.diameter := by linarith [simOptSIP_diameter_gt_four]
  have hG0_pos : 0 < 4 / simOptSIP.diameter := div_pos (by norm_num) hR_pos
  have hwin_sub : averagingWindow K ⊆ Finset.Icc 1 K := by
    rw [averagingWindow_def]; intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have h2m_pos : 0 < 2 - Real.sqrt 2 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine ⟨exec, xStar, hxStar, fun k hk j ↦ ?_, fun i ↦ ?_⟩
  · have hk_full := hwin_sub hk
    have hk_leK : k ≤ K := (Finset.mem_Icc.mp hk_full).2
    have hk_succ : k ∈ Finset.Icc 1 (K + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk_full).1, by omega⟩
    have hyX : exec.y k j ∈ simOptSIP.X := by
      rw [exec.consensus_step k hk_full j]
      exact simOptSIP_isConvexSIPProblem.1.2.2.sum_mem
        (fun _ _ ↦ nonneg_of_mem_doublyStochastic (simCycleNetwork_assumptions.1 k
          (Finset.mem_Icc.mp hk_full).1))
        (sum_row_of_mem_doublyStochastic (simCycleNetwork_assumptions.1 k
          (Finset.mem_Icc.mp hk_full).1) j)
        (fun r _ ↦ (pe.x_inv k hk_succ r).1)
    have hy_tol : simOptSIP.maxConstraint (exec.y k j) ≤ feasTol k := by
      have hconv_max : ConvexOn ℝ simOptSIP.X simOptSIP.maxConstraint := by
        have heq : simOptSIP.maxConstraint =
            fun x ↦ Optimization.supEnvelope simOptSIP.Uset (fun u y ↦ simOptSIP.f y u) x :=
          funext fun x ↦ DistConvexSIP.maxConstraint_def simOptSIP x
        rw [heq]
        exact Optimization.convexOn_supEnvelope simOptSIP_isConvexSIPProblem.1.2.2
          simOptSIP_isConvexSIPProblem.2.2.1.1 simOptSIP_isConvexSIPProblem.2.2.1.2
          (fun u hu ↦ (simOptSIP_isConvexSIPProblem.2.2.2.2 u hu).1.subset
            (Set.subset_univ _) simOptSIP_isConvexSIPProblem.1.2.2)
          (fun x hx ↦ ((simOptSIP_isConvexSIPProblem.2.2.2.1).comp
            (ContinuousOn.prodMk continuousOn_const continuousOn_id)
            (fun _ hu ↦ Set.mk_mem_prod hx hu)))
      rw [exec.consensus_step k hk_full j]
      have hmap := hconv_max.map_sum_le
        (fun _ _ ↦ nonneg_of_mem_doublyStochastic (simCycleNetwork_assumptions.1 k
          (Finset.mem_Icc.mp hk_full).1))
        (sum_row_of_mem_doublyStochastic (simCycleNetwork_assumptions.1 k
          (Finset.mem_Icc.mp hk_full).1) j)
        (fun r _ ↦ (pe.x_inv k hk_succ r).1)
      simp only [smul_eq_mul] at hmap
      calc simOptSIP.maxConstraint (∑ r : Fin 10, simCycleNetwork.A k j r • exec.x k r)
          ≤ ∑ r : Fin 10, simCycleNetwork.A k j r * simOptSIP.maxConstraint (exec.x k r) := hmap
        _ ≤ ∑ r : Fin 10, simCycleNetwork.A k j r * feasTol k :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (pe.x_inv k hk_succ r).2
              (nonneg_of_mem_doublyStochastic (simCycleNetwork_assumptions.1 k
                (Finset.mem_Icc.mp hk_full).1))
        _ = feasTol k := by
            rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic
              (simCycleNetwork_assumptions.1 k (Finset.mem_Icc.mp hk_full).1) j, one_mul]
    obtain ⟨ν, hν_feas, hν_dist⟩ :=
      simOpt_exists_nearby_feasible (Finset.mem_Icc.mp hk_full).1 hyX hy_tol
    have hz_dist : ‖exec.y k j - exec.z k j‖ ≤ outerStepSize simOptSIP.diameter k * 4 :=
      (lemma_loc_consensus_step_bound simOptSIP_isConvexSIPProblem simOptSIP_regularityAssumptions
        (fun m hm ↦ simCycleNetwork_assumptions.1 m (Finset.mem_Icc.mp hm).1)
        exec
        (fun m hm r ↦ (pe.x_inv m (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hm).1, by have := (Finset.mem_Icc.mp hm).2; omega⟩) r).1)
        hk_full j).2
    have hν_ball : ν ∈ innerBall simOptSIP (exec.z k j) (outerStepSize simOptSIP.diameter k)
        (feasTol k) 4 (4 / simOptSIP.diameter) ∩ simOptSIP.feasibleSet := by
      refine ⟨⟨hν_feas.1, ?_⟩, hν_feas⟩
      calc ‖ν - exec.z k j‖ = ‖(exec.y k j - exec.z k j) - (exec.y k j - ν)‖ := by congr 1; abel
        _ ≤ ‖exec.y k j - exec.z k j‖ + ‖exec.y k j - ν‖ := norm_sub_le _ _
        _ ≤ outerStepSize simOptSIP.diameter k * 4 + feasTol k / (4 / simOptSIP.diameter) := by
            rw [norm_sub_rev (exec.y k j) ν]; exact add_le_add hz_dist hν_dist
    have hmax := (prop_maxstep_inner_iter_bound simOptSIP_isConvexSIPProblem
      simOptSIP_regularityAssumptions hG0_pos exec hk_full j hν_ball).2
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_full).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [feasTol_def, feasTol_def, outerStepSize_def] at hmax
    have hid :
        ((26 : ℝ) ^ 2 / (1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2) *
          (simOptSIP.diameter / Real.sqrt (k : ℝ) * 4 +
            1 / Real.sqrt (k : ℝ) / (4 / simOptSIP.diameter)) ^ 2 =
          2 * (26 : ℝ) ^ 2 * (simOptSIP.diameter * 4 + 1 / (4 / simOptSIP.diameter)) ^ 2 *
            (((k : ℝ) + 1) / (2 * (k : ℝ))) := by
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      rw [_root_.one_div_pow, hsq1,
        show (simOptSIP.diameter / Real.sqrt (k : ℝ) * 4 +
          1 / Real.sqrt (k : ℝ) / (4 / simOptSIP.diameter)) ^ 2 =
          (simOptSIP.diameter * 4 + 1 / (4 / simOptSIP.diameter)) ^ 2 /
            Real.sqrt (k : ℝ) ^ 2 by ring, hsq2]
      field_simp [hG0_pos.ne', hk_pos.ne']
    have hratio : ((k : ℝ) + 1) / (2 * (k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    exact hmax.trans_eq hid |>.trans (mul_le_of_le_one_right (by positivity) hratio)
  · let R : ℝ := simOptSIP.diameter
    set S_t : ℝ := ∑ k ∈ averagingWindow K, outerStepSize R k
    have hSt_eq : S_t = R * ∑ k ∈ averagingWindow K, 1 / Real.sqrt (k : ℝ) := by
      dsimp [S_t]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [outerStepSize_def, div_eq_mul_inv, one_div]
    have hSt_lb : R * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ) ≤ S_t := by
      rw [hSt_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_inv_sqrt_averagingWindow_ge (by omega)) hR_pos.le
    have hSt_pos : 0 < S_t := lt_of_lt_of_le (by positivity) hSt_lb
    have hw_nn : ∀ k ∈ averagingWindow K, 0 ≤ S_t⁻¹ * outerStepSize R k :=
      fun k _ ↦ mul_nonneg (inv_nonneg.mpr hSt_pos.le) (by rw [outerStepSize_def]; positivity)
    have hw_sum : ∑ k ∈ averagingWindow K, S_t⁻¹ * outerStepSize R k = 1 := by
      rw [← Finset.mul_sum, inv_mul_cancel₀ hSt_pos.ne']
    have hconv_max : ConvexOn ℝ simOptSIP.X simOptSIP.maxConstraint := by
      have heq : simOptSIP.maxConstraint =
          fun x ↦ Optimization.supEnvelope simOptSIP.Uset (fun u y ↦ simOptSIP.f y u) x :=
        funext fun x ↦ DistConvexSIP.maxConstraint_def simOptSIP x
      rw [heq]
      exact Optimization.convexOn_supEnvelope simOptSIP_isConvexSIPProblem.1.2.2
        simOptSIP_isConvexSIPProblem.2.2.1.1 simOptSIP_isConvexSIPProblem.2.2.1.2
        (fun u hu ↦ (simOptSIP_isConvexSIPProblem.2.2.2.2 u hu).1.subset
          (Set.subset_univ _) simOptSIP_isConvexSIPProblem.1.2.2)
        (fun x hx ↦ ((simOptSIP_isConvexSIPProblem.2.2.2.1).comp
          (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          (fun _ hu ↦ Set.mk_mem_prod hx hu)))
    have hout_eq : exec.output i =
        ∑ k ∈ averagingWindow K, (S_t⁻¹ * outerStepSize R k) • exec.x (k + 1) i := by
      rw [DAGDExecution.output_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
    rw [hout_eq]
    have hmap := hconv_max.map_sum_le hw_nn hw_sum fun k hk ↦
      (pe.x_inv (k + 1) (by
        have := Finset.mem_Icc.mp (hwin_sub hk); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i).1
    simp only [smul_eq_mul] at hmap
    have hsum_feas :
        ∑ k ∈ averagingWindow K,
          (S_t⁻¹ * outerStepSize R k) * simOptSIP.maxConstraint (exec.x (k + 1) i) ≤
          S_t⁻¹ * (R * (2 * Real.log 2)) := by
      have hterm_k : ∀ k ∈ averagingWindow K,
          (S_t⁻¹ * outerStepSize R k) * simOptSIP.maxConstraint (exec.x (k + 1) i) ≤
            S_t⁻¹ * (R * ((1 : ℝ) / (k : ℝ))) := by
        intro k hk
        have hk_full := hwin_sub hk
        have hk_pos : (0 : ℝ) < (k : ℝ) :=
          Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk_full).1; omega)
        have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hinv : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (k : ℝ) :=
          one_div_le_one_div_of_le hsk_pos (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k))
        have hterm : outerStepSize R k * feasTol (k + 1) ≤ R * ((1 : ℝ) / (k : ℝ)) := by
          rw [outerStepSize_def, feasTol_def]
          calc (R / Real.sqrt (k : ℝ)) * (1 / Real.sqrt ((k + 1 : ℕ) : ℝ))
              ≤ (R / Real.sqrt (k : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv (div_nonneg hR_pos.le hsk_pos.le)
            _ = R * ((1 : ℝ) / (k : ℝ)) := by
                rw [div_mul_div_comm, mul_one, ← sq, Real.sq_sqrt hk_pos.le, mul_one_div]
        have hfeas_succ : simOptSIP.maxConstraint (exec.x (k + 1) i) ≤ feasTol (k + 1) :=
          (pe.x_inv (k + 1) (by
            have := Finset.mem_Icc.mp hk_full; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩) i).2
        exact (mul_le_mul_of_nonneg_left hfeas_succ (hw_nn k hk)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hSt_pos.le))
      calc ∑ k ∈ averagingWindow K,
            (S_t⁻¹ * outerStepSize R k) * simOptSIP.maxConstraint (exec.x (k + 1) i)
          ≤ ∑ k ∈ averagingWindow K, S_t⁻¹ * (R * ((1 : ℝ) / (k : ℝ))) :=
            Finset.sum_le_sum hterm_k
        _ = S_t⁻¹ * (R * ∑ k ∈ averagingWindow K, (1 : ℝ) / (k : ℝ)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ S_t⁻¹ * (R * (2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_inv_averagingWindow_le_two_log_two hK) hR_pos.le)
              (inv_nonneg.mpr hSt_pos.le)
    have hinv_le : S_t⁻¹ ≤ (R * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hSt_lb
    have hlog_nn : 0 ≤ 2 * Real.log 2 := by
      positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hquot :
        (R * (2 - Real.sqrt 2) * Real.sqrt (K : ℝ))⁻¹ * (R * (2 * Real.log 2)) =
          (2 * Real.log 2) / ((2 - Real.sqrt 2) * Real.sqrt (K : ℝ)) := by
      rw [inv_mul_eq_div, div_eq_div_iff (by positivity) (by positivity)]
      ring
    exact hmap.trans (hsum_feas.trans
      ((mul_le_mul_of_nonneg_right hinv_le (mul_nonneg hR_pos.le hlog_nn)).trans_eq hquot))

/-- **Counterexample for `eq:pgd2` (`S3_Lemmas.tex:174`) at `x* ∉ 𝔹^k_i`**
(`README.md#formalization-notes`): on
`𝕏 = [-2, 2] ⊂ ℝ` with `𝕌 = {0}`, `f(x, 0) = x`, `F_1(x) = x` (`x* = -2 ∈ 𝕏*`), `z = 1`, and
`𝔹 = [1/2, 3/2]`, the Polyak projection `z_next = metricProj 𝔹 (1 - 1 • 1) = 1/2` violates
`2 t̄ ⟪∇_x f(1, 0), 1 - x*⟫ ≤ ‖x* - 1‖² - ‖x* - z_next‖² + t̄² ‖∇_x f(1, 0)‖²` (`6 > 15 / 4`). -/
theorem counterexample_pgd2_outside_ball :
    ∃ (P : DistConvexSIP 1 1 1) (xStar z zNext : EuclideanSpace ℝ (Fin 1))
      (B : Set (EuclideanSpace ℝ (Fin 1))),
      IsConvexSIPProblem P ∧
      RegularityAssumptions P 1 1 ∧
      xStar ∈ P.optimizerSet ∧
      z ∈ B ∧
      B ⊆ P.X ∧
      xStar ∉ B ∧
      zNext = Optimization.metricProj B
        (z - polyakStepSize P z 0 • gradient (fun w ↦ P.f w 0) z) ∧
      ‖xStar - z‖ ^ 2 - ‖xStar - zNext‖ ^ 2 +
          (polyakStepSize P z 0) ^ 2 * ‖gradient (fun w ↦ P.f w 0) z‖ ^ 2 <
        2 * polyakStepSize P z 0 * ⟪gradient (fun w ↦ P.f w 0) z, z - xStar⟫_ℝ := by
  let X1 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2}
  let B1 : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)}
  let P : DistConvexSIP 1 1 1 :=
    { X := X1, F := fun _ x ↦ x 0, Uset := {0}, f := fun x _ ↦ x 0,
      ζ := fun _ _ ↦ WithLp.toLp 2 ![1] }
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-2]
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let zNext : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hX_conv : Convex ℝ X1 := fun x hx y hy a b ha hb hab ↦ by
    simp only [X1, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hX_comp : IsCompact X1 := by
    have hcl : IsClosed X1 := isClosed_Icc.preimage hc0
    have hbdd : Bornology.IsBounded X1 := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
      refine ⟨2, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hx.1, hx.2]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have hX_int : (interior X1).Nonempty := by
    refine ⟨(0 : EuclideanSpace ℝ (Fin 1)), mem_interior.mpr
      ⟨{x | x 0 ∈ Set.Ioo (-2 : ℝ) 2}, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩,
        isOpen_Ioo.preimage hc0, by simp⟩⟩
  let e1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hlin : ∀ (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)),
      P.f w u = ⟪e1, w⟫_ℝ := fun _ w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [P, e1, dotProduct]
  have hgrad_f : ∀ (u : EuclideanSpace ℝ (Fin 1)) (x : EuclideanSpace ℝ (Fin 1)),
      gradient (fun w ↦ P.f w u) x = e1 := fun u x ↦ by
    have hfderiv : HasFDerivAt (fun w ↦ P.f w u) (InnerProductSpace.toDual ℝ _ e1) x := by
      have heq : (fun w ↦ P.f w u) = ⇑(InnerProductSpace.toDual ℝ _ e1) :=
        funext fun w ↦ by rw [hlin u w, InnerProductSpace.toDual_apply_apply]
      rw [heq]; exact (InnerProductSpace.toDual ℝ _ e1).hasFDerivAt
    exact (hfderiv.hasGradientAt.gradient).trans
      ((InnerProductSpace.toDual ℝ _).symm_apply_apply e1)
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [e1]
  have hsip : IsConvexSIPProblem P := by
    refine ⟨⟨hX_int, hX_comp, hX_conv⟩, fun _ ↦ ⟨⟨hX_conv, fun x _ y _ a b _ _ _ ↦ by
        simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
      fun x hx ↦ (Optimization.mem_subdiffOn_iff hx).mpr fun y _ ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [P, dotProduct]⟩,
      ⟨Set.singleton_nonempty 0, isCompact_singleton⟩,
      (hc0.comp continuous_fst).continuousOn,
      fun u _ ↦ ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
          simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
        fun x ↦ by
          rw [funext (hlin u)]; exact (InnerProductSpace.toDual ℝ _ e1).differentiableAt,
        by simp_rw [hgrad_f u]; exact continuous_const⟩⟩
  have hreg : RegularityAssumptions P 1 1 :=
    ⟨⟨xStar, ⟨⟨by simp [P, X1, xStar], fun _ _ ↦ by simp [P, xStar]⟩,
        fun _ _ ↦ by simp [P, xStar]⟩⟩,
      ⟨zero_le_one, fun _ _ _ ↦ by simp [P, show WithLp.toLp 2 ![1] = e1 from rfl, he1_norm]⟩,
      ⟨zero_le_one, fun x _ u _ ↦ by rw [hgrad_f u x, he1_norm]⟩⟩
  have hxStar_opt : xStar ∈ P.optimizerSet := by
    refine ⟨⟨by simp [P, X1, xStar], fun _ _ ↦ by simp [P, xStar]⟩, fun y hy ↦ ?_⟩
    simp only [DistConvexSIP.totalObj_def, Fin.sum_univ_one, P, xStar, Matrix.cons_val_zero]
    exact hy.1.1
  have hB1_ne : B1.Nonempty := ⟨z, by simp [B1, z]; norm_num⟩
  have hB1_cl : IsClosed B1 := isClosed_Icc.preimage hc0
  have hB1_conv : Convex ℝ B1 := fun x hx y hy a b ha hb hab ↦ by
    simp only [B1, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have hpoly : polyakStepSize P z 0 = 1 := by
    rw [polyakStepSize_def, hgrad_f 0 z, he1_norm]
    simp [P, z]
  have hproj : zNext = Optimization.metricProj B1
      (z - polyakStepSize P z 0 • gradient (fun w ↦ P.f w 0) z) := by
    rw [hpoly, hgrad_f 0 z, Optimization.eq_metricProj_iff hB1_ne hB1_cl hB1_conv]
    refine ⟨by simp [B1, zNext]; norm_num, fun y hy ↦ ?_⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      z, zNext, e1, Matrix.cons_val_zero, star_trivial]
    have hy1 : 1 / 2 ≤ y 0 := hy.1
    nlinarith
  refine ⟨P, xStar, z, zNext, B1, hsip, hreg, hxStar_opt,
    by simp [B1, z]; norm_num,
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    by simp [B1, xStar]; norm_num, hproj, ?_⟩
  rw [hpoly, hgrad_f 0 z, he1_norm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [EuclideanSpace.norm_sq_eq, dotProduct, Fin.sum_univ_one, PiLp.sub_apply,
    xStar, z, zNext, e1, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, star_trivial]
  norm_num

end Papers.arxiv_2408_11937
