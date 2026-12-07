module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijie Yuan, Ganzhao Yuan, Lei Sun, "Block
   Coordinate Descent Methods for Structured Nonconvex Optimization with Nonseparable
   Constraints: Optimality Conditions and Global Convergence", arXiv:2412.05918,
   https://arxiv.org/abs/2412.05918. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05918.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Optimality Analysis and Section 5 Counterexamples (`arXiv:2412.05918v2`)

This module formalizes Section 5 and Appendix A of Yuan–Yuan–Sun (`arXiv:2412.05918v2`),
proving the sound optimality implication (`\label{theo:optimality}` part (i)) and providing
standard-Lean-axioms formal disproofs of the three irreparably false Section 5 claims alongside a
concrete standing-hypothesis non-vacuity witness.

## Main declarations

* `isCWSPoint_of_isMinOn`: every feasible global minimizer with finite separable part is a
  coordinate-wise stationary (CWS) point (`\label{theo:optimality}` (i)).
* `nonvacuity_isStructuredProblem`: non-degenerate (`n = 3`, `k = 2`) Sparse Index Tracking (SIT)
  instance satisfying `IsStructuredProblem` with an explicit global minimizer `basisVec 0` that is
  both an `IsCWSPoint` (`θ = 1`) and an `IsCriticalPoint`.
* `not_lemma_rhobounded_global`, `not_lemma_rhobounded_pointwise`,
  `not_lemma_rhobounded_sitFeasible`, `not_lemma_rhobounded`: formal disproofs of
  `\label{lemma:rhobounded}` for `g x = -topSNorm 2 x` at the SIT CWS-point `basisVec 0`.
* `nonseparable_cws_witness`, `not_theo_descent`, `not_theo_descent_ereal`,
  `not_theo_descent_forall`: formal disproofs of `\label{theo:descent}` via a `n = 3`, `k = 2`
  nonseparable-constraint counterexample where `xddot = 0` is a CWS-point.
* `not_theo_optimality_two`, `not_theo_optimality_two_forall`: formal disproofs of
  `\label{theo:optimality}` part (ii) on the same nonseparable-constraint counterexample via
  `VariationalAnalysis.mem_innerLimitingNormalCone_submodule_iff`.

## Source correspondence

* `\label{theo:optimality}` (i): `isCWSPoint_of_isMinOn`.
* `\label{lemma:rhobounded}`: `not_lemma_rhobounded_global`,
  `not_lemma_rhobounded_pointwise`, `not_lemma_rhobounded_sitFeasible`, `not_lemma_rhobounded`.
* `\label{theo:descent}`: `nonseparable_cws_witness`,
  `not_theo_descent`, `not_theo_descent_ereal`, `not_theo_descent_forall`.
* `\label{theo:optimality}` (ii): `not_theo_optimality_two`,
  `not_theo_optimality_two_forall`.

## Formalization Notes

Three compiled claims in Section 5 (`arXiv:2412.05918v2`) are irreparably false under all
standing and local hypotheses:
1. `\label{lemma:rhobounded}`: `-‖x‖_{[s]}` fails locally `ρ`-bounded nonconvexity at the SIT
   CWS-point `basisVec 0` for every finite `ρ : ℝ`, even restricted to `sitFeasible 3`.
2. `\label{theo:descent}`: a CWS-point for `k < n` need not satisfy the global quadratic growth
   bound along a joint feasible direction `d ∈ Ω - xddot` when `u` is nonseparable.
3. `\label{theo:optimality}` (ii): a CWS-point for `k < n` need not be a critical point under a
   nonseparable coupling constraint, even when `g = 0` is `0`-bounded nonconvex.
-/

public section

open Finset Function
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2412_05918

section SoundOptimality

/-- Every feasible global minimizer `xbar` with `sepFun hCoord xbar ≠ ⊤` is a CWS-point for any
proximal parameter `θ ≥ 0` and block size `k` (`\label{theo:optimality}` part (i)). -/
theorem isCWSPoint_of_isMinOn {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {hCoord : Fin n → ℝ → EReal} {g u : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {θ : ℝ} {xbar : EuclideanSpace ℝ (Fin n)}
    (hf : HasBlockLipGrad f Q (feasibleSet u)) (hθ : 0 ≤ θ)
    (hxbar : xbar ∈ feasibleSet u) (hh : sepFun hCoord xbar ≠ ⊤)
    (hmin : ∀ y ∈ feasibleSet u, objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g y) :
    IsCWSPoint f hCoord g u Q θ k xbar := by
  rw [isCWSPoint_def]
  refine ⟨hxbar, hh, fun B hB d hd ↦ ?_⟩
  rw [surrogateM_zero, surrogateM_def]
  set y : EuclideanSpace ℝ (Fin n) := xbar + blockLiftVec B hB d
  have hobj : objectiveFun f hCoord g xbar ≤ objectiveFun f hCoord g y := hmin y hd
  rw [objectiveFun_def, objectiveFun_def] at hobj
  have hlip := (hasBlockLipGrad_def f Q (feasibleSet u)).1 hf xbar hxbar y hd
  have hsub : y - xbar = blockLiftVec B hB d := add_sub_cancel_left xbar _
  rw [hsub] at hlip
  rw [real_inner_comm, ← quadForm_blockSubmatrix Q B hB d, ← surrogateS_def] at hlip
  have hfl : (f y : EReal) ≤ (surrogateS f Q xbar B hB d : EReal) :=
    EReal.coe_le_coe_iff.2 hlip
  have hprox_nn : 0 ≤ (θ / 2 : ℝ) * ‖d‖ ^ 2 :=
    mul_nonneg (div_nonneg hθ zero_le_two) (sq_nonneg ‖d‖)
  have hprox : (0 : EReal) ≤ (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 hprox_nn
  have hstep1 :
      (f y : EReal) + sepFun hCoord y + (g y : EReal) ≤
        (surrogateS f Q xbar B hB d : EReal) + sepFun hCoord y + (g y : EReal) :=
    add_le_add (add_le_add hfl le_rfl) le_rfl
  have hstep2 :
      (surrogateS f Q xbar B hB d : EReal) + sepFun hCoord y + (g y : EReal) ≤
        (surrogateS f Q xbar B hB d : EReal) + sepFun hCoord y + (g y : EReal) +
          (((θ / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) := by
    simpa [add_zero] using
      add_le_add (le_rfl :
        (surrogateS f Q xbar B hB d : EReal) + sepFun hCoord y + (g y : EReal) ≤ _) hprox
  rw [objectiveFun_def]
  exact hobj.trans (hstep1.trans hstep2)

end SoundOptimality

section Helpers

private noncomputable def quadLinear {n : ℕ} (i₀ : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + c * x.ofLp i₀

private lemma quadLinear_apply {n : ℕ} (i₀ : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadLinear i₀ c x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + c * x.ofLp i₀ := by
  rw [quadLinear]

private lemma hasFDerivAt_quadLinear {n : ℕ} (i₀ : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (quadLinear i₀ c) (innerSL ℝ (x + c • basisVec i₀)) x := by
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
      (innerSL ℝ x) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2)
        (innerSL ℝ ((2 : ℝ) • x)) x := by
      convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
      ext v; simp
    convert hsq.const_mul (1 / 2 : ℝ) using 1
    ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c * z.ofLp i₀)
      (innerSL ℝ (c • basisVec i₀)) x := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ c * z.ofLp i₀) =
        ⇑(innerSL ℝ (c • basisVec i₀)) := by ext z; simp
    rw [heq]; exact (innerSL ℝ (c • basisVec i₀)).hasFDerivAt
  convert h1.add h2 using 1
  · ext z; rw [quadLinear_apply]; rfl
  · rw [map_add]

private lemma gradient_quadLinear {n : ℕ} (i₀ : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadLinear i₀ c) x = x + c • basisVec i₀ := by
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x + c • basisVec i₀) =
      innerSL ℝ (x + c • basisVec i₀) := by ext v; rfl
  have hgrad : HasGradientAt (quadLinear i₀ c) (x + c • basisVec i₀) x := by
    rw [hasGradientAt_iff_hasFDerivAt, hdual]; exact hasFDerivAt_quadLinear i₀ c x
  exact hgrad.gradient

private lemma contDiff_quadLinear {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    ContDiff ℝ 1 (quadLinear i₀ c) := by
  have heq : quadLinear i₀ c =
      fun z : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ‖z‖ ^ 2 + (innerSL ℝ (c • basisVec i₀)) z := by
    ext z; simp [quadLinear_apply]
  rw [heq]
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add (innerSL ℝ (c • basisVec i₀)).contDiff

private lemma convexOn_quadLinear {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    ConvexOn ℝ Set.univ (quadLinear i₀ c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, quadLinear_apply, PiLp.add_apply, PiLp.smul_apply]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right]
      simp only [starRingEnd_apply, star_trivial]
      have ha1 : a - a ^ 2 = a * b := by nlinarith
      have hb1 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    have hnn : 0 ≤ a * b * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  nlinarith

private lemma hasGlobalLipGrad_quadLinear {n : ℕ} (i₀ : Fin n) (c : ℝ) :
    HasGlobalLipGrad (quadLinear i₀ c) 1 := by
  rw [hasGlobalLipGrad_def]; intro x y
  rw [gradient_quadLinear, quadForm_one, quadLinear_apply, quadLinear_apply]
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have hy : y = x + (y - x) := (add_sub_cancel x y).symm
    conv_lhs => rw [hy, norm_add_sq_real]
  have hinner : ⟪x + c • basisVec i₀, y - x⟫_ℝ = ⟪x, y - x⟫_ℝ + c * (y.ofLp i₀ - x.ofLp i₀) := by
    rw [inner_add_left, real_inner_smul_left, basisVec_inner, PiLp.sub_apply]
  linarith

private lemma convex_epigraph_sitHCoord {n : ℕ} (i : Fin n) :
    Convex ℝ {p : ℝ × ℝ | sitHCoord i p.1 ≤ (p.2 : EReal)} := by
  have heq : {p : ℝ × ℝ | sitHCoord i p.1 ≤ (p.2 : EReal)} = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
    ext p; simp only [Set.mem_ofPred_eq, sitHCoord_def]
    by_cases hp : 0 ≤ p.1
    · rw [nonnegIndicatorCoord_of_nonneg hp, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ ⟨hp, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · rw [nonnegIndicatorCoord_of_neg (not_le.1 hp)]
      refine ⟨fun h ↦ ?_, fun ⟨h1, _⟩ ↦ absurd h1 hp⟩
      exact absurd (le_antisymm h le_top).symm (EReal.coe_ne_top p.2)
  rw [heq]; intro p hp q hq a b ha hb _
  exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2) (mul_nonneg hb hq.2)⟩

private lemma convex_epigraph_zero :
    Convex ℝ {p : ℝ × ℝ | (0 : EReal) ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb _
  rw [Set.mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢
  exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)

private lemma topSNorm_two_basisVec_zero :
    topSNorm 2 (basisVec (0 : Fin 3)) = 1 := by
  refine le_antisymm ?_ ?_
  · calc topSNorm 2 (basisVec (0 : Fin 3))
        ≤ ∑ i : Fin 3, |(basisVec (0 : Fin 3)).ofLp i| := topSNorm_le_l1 2 _
      _ = 1 := by simp [Fin.sum_univ_three]
  · calc (1 : ℝ) = ∑ i ∈ ({0} : Finset (Fin 3)), |(basisVec (0 : Fin 3)).ofLp i| := by simp
      _ ≤ topSNorm 2 (basisVec (0 : Fin 3)) := sum_abs_le_topSNorm 2 _ (by decide)

private lemma topSNorm_two_basisVec_add_smul (δ : ℝ) :
    topSNorm 2 (basisVec (0 : Fin 3) + δ • basisVec 1) = 1 + |δ| := by
  set y : EuclideanSpace ℝ (Fin 3) := basisVec (0 : Fin 3) + δ • basisVec 1
  have hy0 : y.ofLp 0 = 1 := by simp [y]
  have hy1 : y.ofLp 1 = δ := by simp [y]
  have hy2 : y.ofLp 2 = 0 := by simp [y]
  refine le_antisymm ?_ ?_
  · calc topSNorm 2 y ≤ ∑ i : Fin 3, |y.ofLp i| := topSNorm_le_l1 2 y
      _ = 1 + |δ| := by simp [Fin.sum_univ_three, hy0, hy1, hy2]
  · calc 1 + |δ| = ∑ i ∈ ({0, 1} : Finset (Fin 3)), |y.ofLp i| := by
          rw [Finset.sum_pair (by decide), hy0, hy1, abs_one]
      _ ≤ topSNorm 2 y := sum_abs_le_topSNorm 2 y (by decide)

private lemma topSNorm_two_convex_combo {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    topSNorm 2 ((1 - δ) • basisVec (0 : Fin 3) + δ • basisVec 1) = 1 := by
  set y : EuclideanSpace ℝ (Fin 3) := (1 - δ) • basisVec (0 : Fin 3) + δ • basisVec 1
  have hy0 : y.ofLp 0 = 1 - δ := by simp [y]
  have hy1 : y.ofLp 1 = δ := by simp [y]
  have hy2 : y.ofLp 2 = 0 := by simp [y]
  refine le_antisymm ?_ ?_
  · calc topSNorm 2 y ≤ ∑ i : Fin 3, |y.ofLp i| := topSNorm_le_l1 2 y
      _ = 1 := by
          simp [Fin.sum_univ_three, hy0, hy1, hy2, abs_of_nonneg (sub_nonneg.2 hδ1),
            abs_of_nonneg hδ0]
  · calc (1 : ℝ) = ∑ i ∈ ({0, 1} : Finset (Fin 3)), |y.ofLp i| := by
          rw [Finset.sum_pair (by decide), hy0, hy1, abs_of_nonneg (sub_nonneg.2 hδ1),
            abs_of_nonneg hδ0]; ring
      _ ≤ topSNorm 2 y := sum_abs_le_topSNorm 2 y (by decide)

end Helpers

section NonVacuity

/-- Standing-hypothesis non-vacuity witness on a non-degenerate (`n = 3`, `k = 2`) SIT instance
with `f x = (1 / 2) * ‖x‖ ^ 2 - 2 * x.ofLp 0`, `Q = 1`, `hCoord = sitHCoord`,
`g x = -topSNorm 2 x`, `u = sitConstraint`, and `xddot = basisVec 0`: satisfies
`IsStructuredProblem`, global optimality, `IsCWSPoint` (`θ = 1`), and `IsCriticalPoint`. -/
theorem nonvacuity_isStructuredProblem :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - 2 * x.ofLp 0
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ -topSNorm 2 x
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let xddot : EuclideanSpace ℝ (Fin 3) := basisVec 0
    IsStructuredProblem f sitHCoord g sitConstraint Q ∧
      xddot ∈ feasibleSet sitConstraint ∧
      (∀ y ∈ feasibleSet sitConstraint,
        objectiveFun f sitHCoord g xddot ≤ objectiveFun f sitHCoord g y) ∧
      IsCWSPoint f sitHCoord g sitConstraint Q 1 2 xddot ∧
      IsCriticalPoint f sitHCoord g sitConstraint xddot := by
  intro f g Q xddot
  have hf_eq : f = quadLinear (0 : Fin 3) (-2) := by
    ext x
    rw [quadLinear_apply]
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 - 2 * x.ofLp 0 = _
    ring
  have hprob : IsStructuredProblem f sitHCoord g sitConstraint Q := by
    refine ⟨fun _ t ↦ by rw [sitHCoord_def]; exact nonnegIndicatorCoord_ne_bot t, ?_, ?_, ?_,
      fun i ↦ convex_epigraph_sitHCoord i, (convexOn_topSNorm 2).neg⟩
    · rw [hf_eq]; exact convexOn_quadLinear 0 (-2)
    · rw [hf_eq]; exact contDiff_quadLinear 0 (-2)
    · rw [hf_eq]; exact (hasGlobalLipGrad_quadLinear 0 (-2)).hasBlockLipGrad _
  have hxddot_sit : xddot ∈ sitFeasible 3 := by
    rw [mem_sitFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [xddot], ?_⟩
    simp [xddot]
  have hxddot_feas : xddot ∈ feasibleSet sitConstraint :=
    sitFeasible_subset_feasibleSet hxddot_sit
  have hsep_xddot : sepFun sitHCoord xddot = 0 :=
    sepFun_sitHCoord_eq_zero_iff.2 (mem_sitFeasible_iff.1 hxddot_sit).1
  have hf_xddot : f xddot = -3 / 2 := by
    have hnorm : ‖xddot‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [xddot]
    change (1 / 2 : ℝ) * ‖xddot‖ ^ 2 - 2 * xddot.ofLp 0 = -3 / 2
    rw [hnorm]
    simp [xddot]
    norm_num
  have hg_xddot : g xddot = -1 := by
    change -topSNorm 2 (basisVec 0) = -1
    rw [topSNorm_two_basisVec_zero]
  have hobj_xddot : objectiveFun f sitHCoord g xddot = ((-5 / 2 : ℝ) : EReal) := by
    rw [objectiveFun_def, hf_xddot, hsep_xddot, hg_xddot, add_zero, ← EReal.coe_add]
    norm_num
  have hmin : ∀ y ∈ feasibleSet sitConstraint,
      objectiveFun f sitHCoord g xddot ≤ objectiveFun f sitHCoord g y := by
    intro y hy
    by_cases hy_nn : ∀ i : Fin 3, 0 ≤ y.ofLp i
    · have hsep_y : sepFun sitHCoord y = 0 := sepFun_sitHCoord_eq_zero_iff.2 hy_nn
      have hy_l1 : ∑ i : Fin 3, |y.ofLp i| = 1 := by
        simpa [sitConstraint_def, sub_eq_zero] using (mem_feasibleSet_iff.1 hy)
      have hy0_le : y.ofLp 0 ≤ 1 := by
        calc y.ofLp 0 ≤ |y.ofLp 0| := le_abs_self _
          _ ≤ ∑ i : Fin 3, |y.ofLp i| :=
              Finset.single_le_sum (fun i _ ↦ abs_nonneg (y.ofLp i)) (Finset.mem_univ 0)
          _ = 1 := hy_l1
      have hnorm_ge : (y.ofLp 0) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (y.ofLp i)) (Finset.mem_univ 0)
      have hquad_ge : -3 / 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2 - 2 * y.ofLp 0 := by
        have h1 : 0 ≤ (1 - y.ofLp 0) * (3 - y.ofLp 0) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      have htop_le : topSNorm 2 y ≤ 1 := (topSNorm_le_l1 2 y).trans_eq hy_l1
      have hreal : (-5 / 2 : ℝ) ≤ f y + g y := by
        change -5 / 2 ≤ ((1 / 2 : ℝ) * ‖y‖ ^ 2 - 2 * y.ofLp 0) + (-topSNorm 2 y)
        linarith
      rw [hobj_xddot, objectiveFun_def, hsep_y, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hreal
    · have hsep_top : sepFun sitHCoord y = ⊤ := by
        by_contra hne
        exact hy_nn (sepFun_sitHCoord_ne_top_iff.1 hne)
      rw [hobj_xddot, objectiveFun_def, hsep_top, EReal.coe_add_top, EReal.top_add_coe]
      exact le_top
  have hcws : IsCWSPoint f sitHCoord g sitConstraint Q 1 2 xddot :=
    isCWSPoint_of_isMinOn hprob.f_lip zero_le_one hxddot_feas (by simp [hsep_xddot]) hmin
  have hcrit : IsCriticalPoint f sitHCoord g sitConstraint xddot := by
    rw [isCriticalPoint_def]
    refine ⟨hxddot_feas, by simp [hsep_xddot], hprob.h_ne_bot, 0, ?_, -basisVec 0, ?_,
      (2 : ℝ) • basisVec 0, ?_, ?_⟩
    · rw [sepSubdiff_def, TauCeti.mem_subdifferential_iff]
      refine ⟨sepFun_ne_bot hprob.h_ne_bot xddot, by simp [hsep_xddot], fun y ↦ ?_⟩
      rw [hsep_xddot]
      simp only [map_zero, EReal.coe_zero, add_zero]
      rw [sepFun_def]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [sitHCoord_def]
      by_cases hi : 0 ≤ y.ofLp i
      · rw [nonnegIndicatorCoord_of_nonneg hi]
      · rw [nonnegIndicatorCoord_of_neg (not_le.1 hi)]; exact le_top
    · rw [mem_concaveSuperdiff_iff]
      intro y
      change -topSNorm 2 y ≤ -topSNorm 2 xddot + ⟪-basisVec 0, y - xddot⟫_ℝ
      rw [topSNorm_two_basisVec_zero, inner_neg_left, basisVec_inner, PiLp.sub_apply]
      have hx0 : xddot.ofLp 0 = 1 := by simp [xddot]
      have hy0 : y.ofLp 0 ≤ topSNorm 2 y := by
        calc y.ofLp 0 ≤ |y.ofLp 0| := le_abs_self _
          _ = ∑ i ∈ ({0} : Finset (Fin 3)), |y.ofLp i| := by simp
          _ ≤ topSNorm 2 y := sum_abs_le_topSNorm 2 y (by decide)
      linarith
    · refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _ ?_
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hxddot_feas, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩⟩
      have hy_l1 : ∑ i : Fin 3, |y.ofLp i| = 1 := by
        simpa [sitConstraint_def, sub_eq_zero] using (mem_feasibleSet_iff.1 hy)
      have hy0 : y.ofLp 0 ≤ 1 := by
        calc y.ofLp 0 ≤ |y.ofLp 0| := le_abs_self _
          _ ≤ ∑ i : Fin 3, |y.ofLp i| :=
              Finset.single_le_sum (fun i _ ↦ abs_nonneg (y.ofLp i)) (Finset.mem_univ 0)
          _ = 1 := hy_l1
      rw [real_inner_smul_left, basisVec_inner, PiLp.sub_apply]
      have hx0 : xddot.ofLp 0 = 1 := by simp [xddot]
      have hle0 : 2 * (y.ofLp 0 - xddot.ofLp 0) ≤ 0 := by linarith
      exact hle0.trans (mul_nonneg hε.le (norm_nonneg _))
    · have hgrad : gradient f xddot = xddot + (-2 : ℝ) • basisVec 0 := by
        rw [hf_eq]; exact gradient_quadLinear 0 (-2) xddot
      rw [hgrad]
      change (basisVec 0 + (-2 : ℝ) • basisVec 0) + 0 + (-basisVec 0) + (2 : ℝ) • basisVec 0 = 0
      rw [add_zero]
      module
  exact ⟨hprob, hxddot_feas, hmin, hcws, hcrit⟩

end NonVacuity

section LemmaRhoBoundedDisproofs

private lemma mem_clarkeGradSubdiff_neg_topSNorm_two :
    innerSL ℝ (-basisVec (0 : Fin 3) + basisVec 1) ∈
      VariationalAnalysis.clarkeSubdiff
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ -topSNorm 2 x) (basisVec 0) := by
  have hneg : (fun x : EuclideanSpace ℝ (Fin 3) ↦ -topSNorm 2 x) = -topSNorm 2 := by
    ext x; rfl
  rw [hneg, VariationalAnalysis.clarkeSubdiff_neg, Set.mem_neg]
  rw [VariationalAnalysis.clarkeSubdiff_eq_subdifferential_of_convexOn
    (convexOn_topSNorm 2) (lipschitzWith_topSNorm 2).continuous.continuousAt]
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (VariationalAnalysis.evalPairing _)
    (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  intro y _
  rw [VariationalAnalysis.evalPairing_apply, ← map_neg, innerSL_apply_apply,
    EReal.toReal_coe, EReal.toReal_coe]
  have h1 : topSNorm 2 (basisVec (0 : Fin 3)) = 1 := topSNorm_two_basisVec_zero
  have hinner : ⟪-(-basisVec (0 : Fin 3) + basisVec 1), y - basisVec 0⟫_ℝ =
      y.ofLp 0 - 1 - y.ofLp 1 := by
    rw [neg_add, neg_neg, inner_add_left, inner_neg_left, basisVec_inner, basisVec_inner,
      PiLp.sub_apply, PiLp.sub_apply]
    simp
    ring
  have h2 : y.ofLp 0 - y.ofLp 1 ≤ topSNorm 2 y := by
    calc y.ofLp 0 - y.ofLp 1
        ≤ |y.ofLp 0| + |y.ofLp 1| := by
            linarith [le_abs_self (y.ofLp 0), neg_le_abs (y.ofLp 1)]
      _ = ∑ i ∈ ({0, 1} : Finset (Fin 3)), |y.ofLp i| := by
          rw [Finset.sum_pair (by decide)]
      _ ≤ topSNorm 2 y := sum_abs_le_topSNorm 2 y (by decide)
  linarith

/-- Pointwise refutation of `\label{lemma:rhobounded}` at the SIT CWS-point `xddot = basisVec 0`:
for every `ρ : ℝ` and every vector `sg` representing a Clarke subgradient of
`x ↦ -topSNorm 2 x` at `xddot`, the local `ρ`-boundedness inequality fails at
`xddot ± δ • basisVec 1`. -/
theorem not_lemma_rhobounded_pointwise :
    let xddot : EuclideanSpace ℝ (Fin 3) := basisVec 0
    ∀ ρ : ℝ, ∀ sg : EuclideanSpace ℝ (Fin 3),
      innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ -topSNorm 2 x) xddot →
      ∃ y : EuclideanSpace ℝ (Fin 3),
        -topSNorm 2 xddot >
          -topSNorm 2 y + ⟪sg, xddot - y⟫_ℝ + (ρ / 2 : ℝ) * ‖xddot - y‖ ^ 2 := by
  intro xddot ρ sg _
  set δ : ℝ := 1 / (|ρ| + 2)
  have hδ_pos : 0 < δ := by positivity
  have hρδ : (ρ / 2 : ℝ) * δ < 1 := by
    have h1 : |ρ| * δ < 1 := by
      rw [show |ρ| * δ = |ρ| / (|ρ| + 2) by ring, div_lt_one (by positivity)]; linarith
    have h2 : (ρ / 2 : ℝ) * δ ≤ |ρ| * δ :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self ρ, abs_nonneg ρ]) hδ_pos.le
    exact h2.trans_lt h1
  set t : ℝ := if 0 ≤ sg.ofLp 1 then δ else -δ
  refine ⟨xddot + t • basisVec 1, ?_⟩
  have hnorm_e1 : ‖basisVec (1 : Fin 3)‖ = 1 := by
    have hsq : ‖basisVec (1 : Fin 3)‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp
    nlinarith [norm_nonneg (basisVec (1 : Fin 3))]
  have habs_t : |t| = δ := by
    by_cases hsg : 0 ≤ sg.ofLp 1 <;> simp [t, hsg, abs_of_pos hδ_pos]
  have hsub : xddot - (xddot + t • basisVec 1) = (-t) • basisVec 1 := by rw [neg_smul]; abel
  have hinner : ⟪sg, xddot - (xddot + t • basisVec 1)⟫_ℝ = (-t) * sg.ofLp 1 := by
    rw [hsub, inner_smul_right, inner_basisVec]
  have hprod_nonpos : (-t) * sg.ofLp 1 ≤ 0 := by
    by_cases hsg : 0 ≤ sg.ofLp 1
    · simp only [t, hsg, ↓reduceIte]; nlinarith
    · simp only [t, hsg, ↓reduceIte, neg_neg]
      exact mul_nonpos_of_nonneg_of_nonpos hδ_pos.le (not_le.1 hsg).le
  have hnorm : ‖xddot - (xddot + t • basisVec 1)‖ ^ 2 = δ ^ 2 := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, habs_t, hnorm_e1, mul_one]
  have htop_x : topSNorm 2 xddot = 1 := topSNorm_two_basisVec_zero
  have htop_y : topSNorm 2 (xddot + t • basisVec 1) = 1 + δ := by
    simpa [xddot, habs_t] using topSNorm_two_basisVec_add_smul t
  have hlt : (ρ / 2 : ℝ) * δ ^ 2 < δ := by
    rw [show (ρ / 2 : ℝ) * δ ^ 2 = ((ρ / 2 : ℝ) * δ) * δ by ring]; nlinarith
  rw [htop_x, htop_y, hinner, hnorm]
  linarith

/-- Feasible-set refutation of `\label{lemma:rhobounded}` at the SIT CWS-point `basisVec 0`:
for every `ρ : ℝ`, there exist `sg` with `innerSL ℝ sg` in the Clarke subdifferential of
`x ↦ -topSNorm 2 x` at `basisVec 0` and `y ∈ sitFeasible 3` violating the local `ρ`-boundedness
inequality. -/
theorem not_lemma_rhobounded_sitFeasible :
    let xddot : EuclideanSpace ℝ (Fin 3) := basisVec 0
    ∀ ρ : ℝ, ∃ sg : EuclideanSpace ℝ (Fin 3),
      innerSL ℝ sg ∈ VariationalAnalysis.clarkeSubdiff
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ -topSNorm 2 x) xddot ∧
      ∃ y ∈ sitFeasible 3,
        -topSNorm 2 xddot >
          -topSNorm 2 y + ⟪sg, xddot - y⟫_ℝ + (ρ / 2 : ℝ) * ‖xddot - y‖ ^ 2 := by
  intro xddot ρ
  refine ⟨-basisVec 0 + basisVec 1, mem_clarkeGradSubdiff_neg_topSNorm_two, ?_⟩
  set δ : ℝ := min (1 / 2 : ℝ) (1 / (|ρ| + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  set y : EuclideanSpace ℝ (Fin 3) := (1 - δ) • basisVec 0 + δ • basisVec 1
  have hy_feas : y ∈ sitFeasible 3 := by
    rw [mem_sitFeasible_iff]
    refine ⟨fun i ↦ ?_, by simp [y, Fin.sum_univ_three]⟩
    fin_cases i
    · simp [y]; linarith
    · simp [y, hδ_pos.le]
    · simp [y]
  refine ⟨y, hy_feas, ?_⟩
  have htop_x : topSNorm 2 xddot = 1 := topSNorm_two_basisVec_zero
  have htop_y : topSNorm 2 y = 1 := topSNorm_two_convex_combo hδ_pos.le hδ_le_one
  have hsub : xddot - y = δ • (basisVec 0 - basisVec 1) := by
    change basisVec 0 - ((1 - δ) • basisVec 0 + δ • basisVec 1) = δ • (basisVec 0 - basisVec 1)
    rw [sub_smul, one_smul, smul_sub]; abel
  have hnorm_diff : ‖basisVec (0 : Fin 3) - basisVec 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]; norm_num
  have hinner : ⟪-basisVec (0 : Fin 3) + basisVec 1, xddot - y⟫_ℝ = -2 * δ := by
    rw [hsub, inner_smul_right, show -basisVec (0 : Fin 3) + basisVec 1 =
      -(basisVec 0 - basisVec 1) by abel, inner_neg_left, real_inner_self_eq_norm_sq, hnorm_diff]
    ring
  have hnorm : ‖xddot - y‖ ^ 2 = 2 * δ ^ 2 := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_pow, hnorm_diff]; ring
  have hρδ : ρ * δ < 2 := by
    have h1 : |ρ| * δ < 1 := by
      calc |ρ| * δ ≤ |ρ| * (1 / (|ρ| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
        _ = |ρ| / (|ρ| + 1) := by ring
        _ < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h2 : ρ * δ ≤ |ρ| * δ := mul_le_mul_of_nonneg_right (le_abs_self ρ) hδ_pos.le
    linarith
  have hquad : -2 * δ + ρ * δ ^ 2 < 0 := by
    rw [show -2 * δ + ρ * δ ^ 2 = δ * (ρ * δ - 2) by ring]
    exact mul_neg_of_pos_of_neg hδ_pos (sub_neg.2 hρδ)
  rw [htop_x, htop_y, hinner, hnorm]; linarith

/-- Global refutation of `\label{lemma:rhobounded}`: `x ↦ -topSNorm 2 x` is not locally
`ρ`-bounded nonconvex for any `ρ : ℝ`. -/
theorem not_lemma_rhobounded_global :
    ¬ ∃ ρ : ℝ, IsLocallyRhoBounded (fun x : EuclideanSpace ℝ (Fin 3) ↦ -topSNorm 2 x) ρ := by
  rintro ⟨ρ, hρ⟩
  rw [isLocallyRhoBounded_iff] at hρ
  obtain ⟨sg, hsg, y, _, hlt⟩ := not_lemma_rhobounded_sitFeasible ρ
  exact absurd (hρ (basisVec 0) sg hsg y) (not_le.2 hlt)

/-- Full quantified disproof of `\label{lemma:rhobounded}` retaining all standing and local
hypotheses (`0 < s`, `s ≤ n`, `1 < k`, `k ≤ n`, `0 < θ`, `IsStructuredProblem`, `IsCWSPoint`). -/
theorem not_lemma_rhobounded :
    ¬ ∀ {n : ℕ} (s k : ℕ) (f u : EuclideanSpace ℝ (Fin n) → ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) (xddot : EuclideanSpace ℝ (Fin n)),
        0 < s → s ≤ n → 1 < k → k ≤ n → 0 < θ →
        IsStructuredProblem f sitHCoord (fun x ↦ -topSNorm s x) u Q →
        IsCWSPoint f sitHCoord (fun x ↦ -topSNorm s x) u Q θ k xddot →
        ∃ ρ : ℝ, IsLocallyRhoBounded (fun x : EuclideanSpace ℝ (Fin n) ↦ -topSNorm s x) ρ := by
  intro h
  obtain ⟨hprob, _, _, hcws, _⟩ := nonvacuity_isStructuredProblem
  exact not_lemma_rhobounded_global
    (h 2 2 _ sitConstraint 1 1 (basisVec 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hprob hcws)

end LemmaRhoBoundedDisproofs

section NonseparableCounterexamples

private lemma mem_feasibleSet_couple_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ feasibleSet
        (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (z.ofLp 0 - z.ofLp 1) ^ 2 + (z.ofLp 1 - z.ofLp 2) ^ 2) ↔
      x.ofLp 0 = x.ofLp 1 ∧ x.ofLp 1 = x.ofLp 2 := by
  rw [mem_feasibleSet_iff, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]

private lemma mem_feasibleSet_couple_iff_mem_span {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ feasibleSet
        (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (z.ofLp 0 - z.ofLp 1) ^ 2 + (z.ofLp 1 - z.ofLp 2) ^ 2) ↔
      x ∈ Submodule.span ℝ ({onesVec 3} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [mem_feasibleSet_couple_iff, Submodule.mem_span_singleton]
  refine ⟨fun ⟨h01, h12⟩ ↦ ⟨x.ofLp 0, by ext i; fin_cases i <;> simp [onesVec_apply, h01, h12]⟩,
    fun ⟨r, hr⟩ ↦ by rw [← hr]; simp [onesVec_apply]⟩

/-- Concrete `n = 3`, `k = 2` nonseparable-constraint witness where `xddot = 0` satisfies all
standing assumptions (`IsStructuredProblem`, `IsLocallyRhoBounded 0 0`) and is an `IsCWSPoint`
(`θ = 1`). -/
theorem nonseparable_cws_witness :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 10 * x.ofLp 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x.ofLp 0 - x.ofLp 1) ^ 2 + (x.ofLp 1 - x.ofLp 2) ^ 2
    IsStructuredProblem f (fun _ _ ↦ 0) 0 u 1 ∧
      IsLocallyRhoBounded (0 : EuclideanSpace ℝ (Fin 3) → ℝ) 0 ∧
      IsCWSPoint f (fun _ _ ↦ 0) 0 u 1 1 2 0 := by
  intro f u
  have hf_eq : f = quadLinear (0 : Fin 3) 10 := by ext x; rw [quadLinear_apply]
  have hprob : IsStructuredProblem f (fun _ _ ↦ 0) 0 u 1 := by
    refine ⟨fun _ _ ↦ by simp, ?_, ?_, ?_, fun _ ↦ convex_epigraph_zero,
      concaveOn_const _ convex_univ⟩
    · rw [hf_eq]; exact convexOn_quadLinear 0 10
    · rw [hf_eq]; exact contDiff_quadLinear 0 10
    · rw [hf_eq]; exact (hasGlobalLipGrad_quadLinear 0 10).hasBlockLipGrad _
  have hrho : IsLocallyRhoBounded (0 : EuclideanSpace ℝ (Fin 3) → ℝ) 0 := by
    rw [isLocallyRhoBounded_iff]; intro x sg hsg y
    rw [VariationalAnalysis.clarkeSubdiff_zero, Set.mem_singleton_iff] at hsg
    have hsg0 : sg = 0 := by simpa using congrArg (fun f ↦ f sg) hsg
    subst hsg0; simp
  have hx0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ feasibleSet u := by
    rw [mem_feasibleSet_couple_iff]; simp
  have hh0 : sepFun (fun (_ : Fin 3) (_ : ℝ) ↦ (0 : EReal)) 0 ≠ ⊤ := by
    rw [sepFun_def]; simp
  have hcws : IsCWSPoint f (fun _ _ ↦ 0) 0 u 1 1 2 0 := by
    rw [isCWSPoint_def]; refine ⟨hx0, hh0, fun B hB d hd ↦ ?_⟩
    rw [zero_add] at hd
    have hnot : ∃ j₀ : Fin 3, j₀ ∉ B := by
      by_contra hall; push Not at hall
      have hcard := Finset.card_le_card (fun j (_ : j ∈ Finset.univ) ↦ hall j)
      rw [Finset.card_fin, hB] at hcard; omega
    obtain ⟨j₀, hj₀⟩ := hnot
    have hj0_val : (blockLiftVec B hB d).ofLp j₀ = 0 := blockLiftVec_apply_of_notMem B hB d hj₀
    obtain ⟨h01, h12⟩ := mem_feasibleSet_couple_iff.1 hd
    have hall_zero : blockLiftVec B hB d = 0 := by
      ext i
      have hcoord0 : (blockLiftVec B hB d).ofLp 0 = 0 := by fin_cases j₀ <;> simp_all
      fin_cases i <;> simp_all
    have hd_zero : d = 0 := by
      calc d = blockRestrVec B hB (blockLiftVec B hB d) := (blockRestrVec_blockLiftVec B hB d).symm
        _ = blockRestrVec B hB 0 := by rw [hall_zero]
        _ = 0 := by ext i; simp [blockRestrVec_apply]
    subst hd_zero; exact le_rfl
  exact ⟨hprob, hrho, hcws⟩

private lemma euclOpNorm_one_fin3 : euclOpNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, euclOpNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp) ?_
  calc (1 : ℝ) = ‖(fun _ : Fin 3 ↦ (1 : ℝ)) 0‖ := norm_one.symm
    _ ≤ ‖fun _ : Fin 3 ↦ (1 : ℝ)‖ := norm_le_pi_norm (fun _ : Fin 3 ↦ (1 : ℝ)) 0

private lemma norm_sq_neg_onesVec3 : ‖-(onesVec 3)‖ ^ 2 = 3 := by
  rw [norm_neg, EuclideanSpace.real_norm_sq_eq]; simp [onesVec_apply]

private lemma nonseparable_descent_eval :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 10 * x.ofLp 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x.ofLp 0 - x.ofLp 1) ^ 2 + (x.ofLp 1 - x.ofLp 2) ^ 2
    0 + -onesVec 3 ∈ feasibleSet u ∧
      objectiveFun f (fun _ _ ↦ 0) 0 0 = 0 ∧
      objectiveFun f (fun _ _ ↦ 0) 0 (0 + -onesVec 3) = ((-17 / 2 : ℝ) : EReal) := by
  intro f u
  refine ⟨?_, ?_, ?_⟩
  · rw [zero_add, mem_feasibleSet_couple_iff]; simp [onesVec_apply]
  · rw [objectiveFun_def, sepFun_def]; simp [f]
  · rw [zero_add, objectiveFun_def, sepFun_def]
    have hfd : f (-onesVec 3) = -17 / 2 := by
      change (1 / 2 : ℝ) * ‖-onesVec 3‖ ^ 2 + 10 * (-onesVec 3).ofLp 0 = -17 / 2
      rw [norm_sq_neg_onesVec3]; simp [onesVec_apply]; norm_num
    simp [hfd]

/-- Real-valued refutation of `\label{theo:descent}` on the `n = 3`, `k = 2` nonseparable
counterexample (`nonseparable_cws_witness`) with feasible joint step `d = -onesVec 3`. -/
theorem not_theo_descent :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 10 * x.ofLp 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x.ofLp 0 - x.ofLp 1) ^ 2 + (x.ofLp 1 - x.ofLp 2) ^ 2
    ∃ d : EuclideanSpace ℝ (Fin 3),
      0 + d ∈ feasibleSet u ∧
        (objectiveFun f (fun _ _ ↦ 0) 0 0).toReal >
          (objectiveFun f (fun _ _ ↦ 0) 0 (0 + d)).toReal +
            ((euclOpNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) + 1 + 0) / 2) * ‖d‖ ^ 2 := by
  obtain ⟨hmem, h0, hd⟩ := nonseparable_descent_eval
  refine ⟨-onesVec 3, hmem, ?_⟩
  rw [h0, hd, euclOpNorm_one_fin3, norm_sq_neg_onesVec3]
  norm_num

/-- Extended-real refutation of `\label{theo:descent}` on `nonseparable_cws_witness` with
`d = -onesVec 3`. -/
theorem not_theo_descent_ereal :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 10 * x.ofLp 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x.ofLp 0 - x.ofLp 1) ^ 2 + (x.ofLp 1 - x.ofLp 2) ^ 2
    ∃ d : EuclideanSpace ℝ (Fin 3),
      0 + d ∈ feasibleSet u ∧
        ¬ (objectiveFun f (fun _ _ ↦ 0) 0 0 ≤
          objectiveFun f (fun _ _ ↦ 0) 0 (0 + d) +
            ((((euclOpNorm (1 : Matrix (Fin 3) (Fin 3) ℝ) + 1 + 0) / 2 : ℝ) *
              ‖d‖ ^ 2 : ℝ) : EReal)) := by
  obtain ⟨hmem, h0, hd⟩ := nonseparable_descent_eval
  refine ⟨-onesVec 3, hmem, ?_⟩
  rw [h0, hd, euclOpNorm_one_fin3, norm_sq_neg_onesVec3, ← EReal.coe_add,
    ← EReal.coe_zero, EReal.coe_le_coe_iff]
  norm_num

/-- Full quantified disproof of `\label{theo:descent}` retaining all standing and local
hypotheses (`1 < k`, `k ≤ n`, `0 < θ`, `IsStructuredProblem`, `IsLocallyRhoBounded`, `IsCWSPoint`,
and feasibility of `xddot + d`). -/
theorem not_theo_descent_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (θ ρ : ℝ)
        (xddot d : EuclideanSpace ℝ (Fin n)),
        1 < k → k ≤ n → 0 < θ →
        IsStructuredProblem f hCoord g u Q →
        IsLocallyRhoBounded g ρ →
        IsCWSPoint f hCoord g u Q θ k xddot →
        xddot + d ∈ feasibleSet u →
        objectiveFun f hCoord g xddot ≤
          objectiveFun f hCoord g (xddot + d) +
            ((((euclOpNorm Q + θ + ρ) / 2 : ℝ) * ‖d‖ ^ 2 : ℝ) : EReal) := by
  intro h
  obtain ⟨hprob, hrho, hcws⟩ := nonseparable_cws_witness
  obtain ⟨d, hd, hnot⟩ := not_theo_descent_ereal
  exact hnot (h 2 _ (fun _ _ ↦ 0) 0 _ 1 1 0 0 d (by norm_num) (by norm_num) (by norm_num)
    hprob hrho hcws hd)

/-- Disproof of `\label{theo:optimality}` part (ii) on `nonseparable_cws_witness`: `xddot = 0` is
a CWS-point (`θ = 1`, `k = 2`) for a `0`-bounded nonconvex problem, yet not a critical point. -/
theorem not_theo_optimality_two :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 10 * x.ofLp 0
    let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (x.ofLp 0 - x.ofLp 1) ^ 2 + (x.ofLp 1 - x.ofLp 2) ^ 2
    ¬ IsCriticalPoint f (fun _ _ ↦ 0) 0 u 0 := by
  intro f u hcrit
  rw [isCriticalPoint_def] at hcrit
  rcases hcrit with ⟨_, _, _, sh, hsh, sg, hsg, v, hv, hsum⟩
  have hsh0 : sh = 0 := by
    rw [sepSubdiff_def, TauCeti.mem_subdifferential_iff] at hsh
    have hle := hsh.2.2 sh
    rw [sepFun_def, sepFun_def] at hle
    simp only [Finset.sum_const_zero, zero_add, sub_zero, innerₗ_apply_apply,
      real_inner_self_eq_norm_sq] at hle
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))
  have hsg0 : sg = 0 := by
    rw [mem_concaveSuperdiff_iff] at hsg
    have hle := hsg (-sg)
    simp only [Pi.zero_apply, sub_zero, zero_add, inner_neg_right, real_inner_self_eq_norm_sq,
      Left.nonneg_neg_iff] at hle
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _)))
  have hgrad0 : gradient f 0 = (10 : ℝ) • basisVec 0 := by
    have hf_eq : f = quadLinear (0 : Fin 3) 10 := by ext x; rw [quadLinear_apply]
    rw [hf_eq, gradient_quadLinear 0 10 0, zero_add]
  have hv_eq : v = -(10 : ℝ) • basisVec 0 := by
    rw [hgrad0, hsh0, hsg0, add_zero, add_zero] at hsum; rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hsum
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ ({onesVec 3} : Set (EuclideanSpace ℝ (Fin 3)))
  have hfeas_eq : feasibleSet u = (W : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x; exact mem_feasibleSet_couple_iff_mem_span
  rw [hfeas_eq, VariationalAnalysis.mem_innerLimitingNormalCone_submodule_iff
    (Submodule.isClosed_of_finiteDimensional W)] at hv
  have horth : ⟪v, onesVec 3⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' W v).1 hv.2 (onesVec 3) (Submodule.subset_span rfl)
  rw [hv_eq, inner_smul_left, basisVec_inner] at horth
  simp [onesVec_apply] at horth

/-- Full quantified disproof of `\label{theo:optimality}` part (ii) retaining all standing and
local hypotheses (`1 < k`, `k ≤ n`, `0 < θ`, `IsStructuredProblem`, `IsLocallyRhoBounded`, and
`IsCWSPoint`). -/
theorem not_theo_optimality_two_forall :
    ¬ ∀ {n : ℕ} (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
        (hCoord : Fin n → ℝ → EReal) (g u : EuclideanSpace ℝ (Fin n) → ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (θ ρ : ℝ) (xddot : EuclideanSpace ℝ (Fin n)),
        1 < k → k ≤ n → 0 < θ →
        IsStructuredProblem f hCoord g u Q →
        IsLocallyRhoBounded g ρ →
        IsCWSPoint f hCoord g u Q θ k xddot →
        IsCriticalPoint f hCoord g u xddot := by
  intro h
  obtain ⟨hprob, hrho, hcws⟩ := nonseparable_cws_witness
  exact not_theo_optimality_two
    (h 2 _ (fun _ _ ↦ 0) 0 _ 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
      hprob hrho hcws)

end NonseparableCounterexamples

end Papers.arxiv_2412_05918
