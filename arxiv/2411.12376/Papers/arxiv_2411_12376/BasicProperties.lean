/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Leo Lehmann, "Convergence
   of Nonmonotone Proximal Gradient Methods under the Kurdyka-Lojasiewicz Property without a
   Global Lipschitz Assumption", arXiv:2411.12376, https://arxiv.org/abs/2411.12376. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12376.Definitions

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Basic Properties, Stepsize Lower Bound, and Global Subsequential Convergence

Formalizes Section 3 and the local stepsize lower bound of Section 4 of Kanzow and Lehmann
(`arXiv:2411.12376`):

1. **Proximal subproblem equivalence and compact-set local Lipschitzness**: exact algebraic
   equivalence between `subproblemObj` minimization and `VariationalAnalysis.highOrderProxOp φ 2`,
   plus the local-Lipschitz vs compact-set-Lipschitz characterization on proper spaces.
2. **Prox-boundedness and quantitative step bounds**: `VariationalAnalysis.highOrderProxThreshold
   φ 2 = ⊤` from the affine minorant of `φ`, nonemptiness of the quadratic proximal operator, a
   quantitative step-norm bound, and an explicit quadratic-descent acceptance threshold on convex
   balls.
3. **Basic algorithm properties**: finiteness and `R_k ≥ ψ(x^k)` (part (a)), monotonicity and
   quadratic descent inequality for `{R_k}` (part (b)), finite inner-loop termination (part (c)),
   and `‖x^{k+1} - x^k‖ → 0` (part (d)).
4. **Local stepsize lower bound and `ε > 0` termination impossibility**: uniform lower bound
   `γ_k ≥ γ_lb > 0` whenever `x^k ∈ closedBall xCenter ρ`, together with a formal proof that
   `0 < prm.eps` is incompatible with an infinite non-terminating trace having a cluster point.
5. **Global subsequential convergence**: every cluster point `x^*` of a generated sequence is
   M-stationary for `ψ`, with `{ψ(x^k)}` and `{R_k}` converging to `ψ(x^*)`.

## Main declarations

- `Papers.arxiv_2411_12376.subproblemObj`,
  `Papers.arxiv_2411_12376.mem_highOrderProxOp_two_subproblem_iff`,
  `Papers.arxiv_2411_12376.locallyLipschitz_iff_forall_isCompact_lipschitzOnWith`,
  `Papers.arxiv_2411_12376.highOrderProxThreshold_two_eq_top_of_affine_minorant`,
  `Papers.arxiv_2411_12376.nonempty_highOrderProxOp_two_of_isStandingAssumption`.
- `Papers.arxiv_2411_12376.knownProperties_a`, `Papers.arxiv_2411_12376.rVal_succ_le`,
  `Papers.arxiv_2411_12376.rVal_antitone`, `Papers.arxiv_2411_12376.rVal_bddBelow`,
  `Papers.arxiv_2411_12376.knownProperties_inner_loop_terminates`,
  `Papers.arxiv_2411_12376.tendsto_norm_succ_sub`.
- `Papers.arxiv_2411_12376.stepsize_lower_bound_on_closedBall`,
  `Papers.arxiv_2411_12376.not_isNonmonotoneProxGradSeq_of_eps_pos_of_mapClusterPt`,
  `Papers.arxiv_2411_12376.globConv_isMStationary`,
  `Papers.arxiv_2411_12376.globConv_tendsto_compositeObj`,
  `Papers.arxiv_2411_12376.globConv_tendsto_rVal`, `Papers.arxiv_2411_12376.globConv`.

## Source correspondence

- `convergence_theory_nonmonotone_prox_gradient2.tex` (`arXiv:2411.12376`):
  - `\eqref{Eq:k-subproblem}`, `\eqref{Eq:ProxIteration}`: `subproblemObj`,
    `mem_highOrderProxOp_two_subproblem_iff`.
  - Section 3 remarks: `locallyLipschitz_iff_forall_isCompact_lipschitzOnWith`,
    `locallyLipschitz_gradient_iff_forall_isCompact`,
    `highOrderProxThreshold_two_eq_top_of_affine_minorant`,
    `nonempty_highOrderProxOp_two_of_isStandingAssumption`.
  - `\label{Lem:KnownProperties}`, `\eqref{Eq:Rupdate}`, `\eqref{Eq:xdiff-conv}`:
    `knownProperties_a`, `rVal_succ_le`, `rVal_antitone`,
    `knownProperties_inner_loop_terminates`, `tendsto_norm_succ_sub`.
  - `\label{lemma:bs}`: `stepsize_lower_bound_on_closedBall`.
  - `\label{Thm:GlobConv}`: `globConv_isMStationary`, `globConv_tendsto_compositeObj`,
    `globConv_tendsto_rVal`, `globConv`.

## Formalization Notes

- Algorithm 3.2 (`Alg:NonmonotoneProxPoint`) specifies `ε > 0` while assuming line 5 never
  triggers (`not_isNonmonotoneProxGradSeq_of_eps_pos_of_mapClusterPt` shows that under
  Assumption 3.1 (`genas`), no infinite trace with a cluster point can exist when `0 < prm.eps`).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_12376

/-! ### Proximal Subproblem Equivalence and Local Lipschitz Characterization -/

section SubproblemAndLipschitz

/-- Quadratic proximal-gradient subproblem objective:
`x ↦ f(xk) + ⟪∇f(xk), x - xk⟫ + (1 / (2 γ)) ‖x - xk‖² + φ(x)`. -/
noncomputable def subproblemObj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) (γ : ℝ) (xk x : X) : EReal :=
  ((f xk + ⟪gradient f xk, x - xk⟫_ℝ + 1 / (2 * γ) * ‖x - xk‖ ^ 2 : ℝ) : EReal) + φ x

/-- Definitional unfolding of `subproblemObj`. -/
theorem subproblemObj_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) (γ : ℝ) :
    subproblemObj f φ γ = fun xk x ↦
      ((f xk + ⟪gradient f xk, x - xk⟫_ℝ + 1 / (2 * γ) * ‖x - xk‖ ^ 2 : ℝ) : EReal) + φ x :=
  rfl

/-- Pointwise evaluation of `subproblemObj`. -/
@[simp, grind =]
theorem subproblemObj_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) (γ : ℝ) (xk x : X) :
    subproblemObj f φ γ xk x =
      ((f xk + ⟪gradient f xk, x - xk⟫_ℝ + 1 / (2 * γ) * ‖x - xk‖ ^ 2 : ℝ) : EReal) + φ x :=
  rfl

private lemma norm_sub_smul_sq_div {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {γ : ℝ} (hγ : 0 < γ) (xk g x : X) :
    ‖(xk - γ • g) - x‖ ^ 2 / (2 * γ) =
      ⟪g, x - xk⟫_ℝ + 1 / (2 * γ) * ‖x - xk‖ ^ 2 + (γ / 2) * ‖g‖ ^ 2 := by
  have hrew : (xk - γ • g) - x = -(x - xk) - γ • g := by abel
  rw [hrew, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, inner_neg_left,
    inner_smul_right, real_inner_comm (x - xk) g]
  field_simp [hγ.ne']
  ring

private lemma subproblemObj_eq_highOrderProxObj_add {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (f : X → ℝ) (φ : X → EReal) {γ : ℝ} (hγ : 0 < γ)
    (xk x : X) :
    subproblemObj f φ γ xk x =
      VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) x +
        ((f xk - (γ / 2) * ‖gradient f xk‖ ^ 2 : ℝ) : EReal) := by
  have hsq : ‖(xk - γ • gradient f xk) - x‖ ^ (2 : ℝ) / (2 * γ) =
      ⟪gradient f xk, x - xk⟫_ℝ + 1 / (2 * γ) * ‖x - xk‖ ^ 2 + (γ / 2) * ‖gradient f xk‖ ^ 2 := by
    rw [Real.rpow_two]
    exact norm_sub_smul_sq_div hγ xk (gradient f xk) x
  rw [subproblemObj_apply, VariationalAnalysis.highOrderProxObj_apply, hsq]
  generalize φ x = w
  induction w with
  | bot => simp [EReal.bot_add]
  | top =>
    rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

private lemma ereal_add_coe_le_add_coe_iff (a b : EReal) (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add h (le_rfl : ((-c : ℝ) : EReal) ≤ ((-c : ℝ) : EReal))
    have hrew (z : EReal) : z + (c : EReal) + ((-c : ℝ) : EReal) = z := by
      induction z with
      | bot => simp
      | top => simp
      | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
    rwa [hrew a, hrew b] at h1
  · intro h
    exact add_le_add h le_rfl

/-- Equivalence between minimizing the quadratic proximal-gradient subproblem `subproblemObj`
and membership in the quadratic proximal operator `VariationalAnalysis.highOrderProxOp φ 2`. -/
theorem mem_highOrderProxOp_two_subproblem_iff {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal}
    {γ : ℝ} (hγ : 0 < γ) {xk y : X} :
    y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (xk - γ • gradient f xk) ↔
      subproblemObj f φ γ xk y ≠ ⊥ ∧ subproblemObj f φ γ xk y ≠ ⊤ ∧
        IsMinOn (subproblemObj f φ γ xk) Set.univ y := by
  let c : ℝ := f xk - (γ / 2) * ‖gradient f xk‖ ^ 2
  have hrew : ∀ z : X, subproblemObj f φ γ xk z =
      VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) z + (c : EReal) :=
    fun z ↦ subproblemObj_eq_highOrderProxObj_add f φ hγ xk z
  have hle_iff : ∀ u v : X, subproblemObj f φ γ xk u ≤ subproblemObj f φ γ xk v ↔
      VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) u ≤
        VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) v := fun u v ↦ by
    rw [hrew u, hrew v, ereal_add_coe_le_add_coe_iff]
  have hbot_iff : subproblemObj f φ γ xk y ≠ ⊥ ↔
      VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) y ≠ ⊥ := by
    rw [hrew y]
    exact ⟨fun h hb ↦ h (by rw [hb, EReal.bot_add]), fun h hb ↦ by
      rw [EReal.add_eq_bot_iff] at hb
      rcases hb with hb | hb
      · exact h hb
      · exact EReal.coe_ne_bot c hb⟩
  have htop_iff : subproblemObj f φ γ xk y ≠ ⊤ ↔
      VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) y ≠ ⊤ := by
    rw [hrew y]
    exact ⟨fun h ht ↦ h (by rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]), fun h ht ↦ by
      rw [EReal.add_eq_top_iff] at ht
      rcases ht with ht | ht
      · exact h ht.1
      · exact EReal.coe_ne_top c ht.2⟩
  constructor
  · intro hy
    have hmin := VariationalAnalysis.isMinOn_highOrderProxObj_of_mem_highOrderProxOp hy
    have hy_bot : VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) y ≠ ⊥ :=
      hy.2.2.symm ▸ hy.1
    have hy_top : VariationalAnalysis.highOrderProxObj φ 2 γ (xk - γ • gradient f xk) y ≠ ⊤ :=
      hy.2.2.symm ▸ hy.2.1
    refine ⟨hbot_iff.2 hy_bot, htop_iff.2 hy_top, isMinOn_univ_iff.2 fun z ↦ ?_⟩
    rw [hle_iff]
    exact isMinOn_univ_iff.1 hmin z
  · rintro ⟨hbot, htop, hmin⟩
    refine VariationalAnalysis.mem_highOrderProxOp_of_isMinOn
      (hbot_iff.1 hbot) (htop_iff.1 htop) (isMinOn_univ_iff.2 fun z ↦ ?_)
    rw [← hle_iff]
    exact isMinOn_univ_iff.1 hmin z

/-- Subproblem optimality comparison against an arbitrary point `z : X`. -/
theorem subproblemObj_le_of_mem_highOrderProxOp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal}
    {γ : ℝ} (hγ : 0 < γ) {xk y : X}
    (hy : y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (xk - γ • gradient f xk)) (z : X) :
    subproblemObj f φ γ xk y ≤ subproblemObj f φ γ xk z := by
  have hmin := ((mem_highOrderProxOp_two_subproblem_iff hγ).1 hy).2.2
  exact isMinOn_univ_iff.1 hmin z

/-- Quadratic proximal step inequality against the basepoint `xk`:
`⟪∇f(xk), y - xk⟫ + (1 / (2 γ)) ‖y - xk‖² + φ(y) ≤ φ(xk)`. -/
theorem subproblem_inner_le_of_mem_highOrderProxOp {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal}
    {γ : ℝ} (hγ : 0 < γ) {xk y : X}
    (hy : y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (xk - γ • gradient f xk)) :
    ((⟪gradient f xk, y - xk⟫_ℝ + 1 / (2 * γ) * ‖y - xk‖ ^ 2 : ℝ) : EReal) + φ y ≤ φ xk := by
  have hcomp := subproblemObj_le_of_mem_highOrderProxOp hγ hy xk
  simp only [subproblemObj_apply, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    inner_zero_right, add_zero] at hcomp
  have hrew : ((f xk + ⟪gradient f xk, y - xk⟫_ℝ + 1 / (2 * γ) * ‖y - xk‖ ^ 2 : ℝ) : EReal) + φ y =
      (((⟪gradient f xk, y - xk⟫_ℝ + 1 / (2 * γ) * ‖y - xk‖ ^ 2 : ℝ) : EReal) + φ y) +
        (f xk : EReal) := by
    generalize φ y = w
    induction w with
    | bot => simp [EReal.bot_add]
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  have hcomp' : (((⟪gradient f xk, y - xk⟫_ℝ + 1 / (2 * γ) * ‖y - xk‖ ^ 2 : ℝ) : EReal) + φ y) +
      (f xk : EReal) ≤ φ xk + (f xk : EReal) := by
    rwa [← hrew, add_comm (φ xk) (f xk : EReal)]
  exact (ereal_add_coe_le_add_coe_iff _ _ (f xk)).1 hcomp'

/-- Primal Fréchet subdifferential optimality rule for a quadratic proximal step:
`(1 / γ) • (xk - y) - gradient f xk ∈ VariationalAnalysis.innerFrechetSubdiff φ y`. -/
theorem sub_smul_sub_mem_innerFrechetSubdiff_of_mem_highOrderProxOp {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {f : X → ℝ} {φ : X → EReal} {γ : ℝ} (hγ : 0 < γ) {xk y : X}
    (hy : y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (xk - γ • gradient f xk)) :
    (1 / γ) • (xk - y) - gradient f xk ∈ VariationalAnalysis.innerFrechetSubdiff φ y := by
  have hmem := VariationalAnalysis.mem_frechetSubdiff_of_mem_highOrderProxOp one_lt_two hγ hy
  rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hmem
  have hvec : (1 / γ) • ((xk - γ • gradient f xk) - y) = (1 / γ) • (xk - y) - gradient f xk := by
    rw [show (xk - γ • gradient f xk) - y = (xk - y) - γ • gradient f xk by abel,
      smul_sub, smul_smul, one_div_mul_cancel hγ.ne', one_smul]
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, ← hvec, map_smul]
  exact hmem

/-- On any proper pseudometric space, local Lipschitz continuity is equivalent to Lipschitz
continuity on every compact subset. -/
theorem locallyLipschitz_iff_forall_isCompact_lipschitzOnWith {E F : Type*}
    [PseudoMetricSpace E] [ProperSpace E] [PseudoMetricSpace F] {g : E → F} :
    LocallyLipschitz g ↔ ∀ K : Set E, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L g K := by
  refine ⟨fun hg K hK ↦ hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK, fun hc x ↦ ?_⟩
  obtain ⟨L, hL⟩ := hc (Metric.closedBall x 1) (isCompact_closedBall x 1)
  exact ⟨L, Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, hL⟩

/-- Specialization of `locallyLipschitz_iff_forall_isCompact_lipschitzOnWith` to `gradient f` on a
finite-dimensional real inner product space. -/
theorem locallyLipschitz_gradient_iff_forall_isCompact {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {f : X → ℝ} :
    LocallyLipschitz (gradient f) ↔
      ∀ K : Set X, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L (gradient f) K :=
  locallyLipschitz_iff_forall_isCompact_lipschitzOnWith

end SubproblemAndLipschitz

/-! ### Prox-Boundedness, Step-Norm Bounds, and Acceptance Criteria -/

section StepNormAndAcceptance

private lemma compact_gradient_f_bounds {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {f : X → ℝ} (hf : ContDiff ℝ 1 f)
    (xCenter : X) (ρ : ℝ) :
    ∃ G F_low : ℝ, ∀ x ∈ Metric.closedBall xCenter ρ, ‖gradient f x‖ ≤ G ∧ F_low ≤ f x := by
  have hcomp : IsCompact (Metric.closedBall xCenter ρ) := isCompact_closedBall xCenter ρ
  obtain ⟨G, hG⟩ :=
    hcomp.bddAbove_image (hf.continuous_gradient one_ne_zero).norm.continuousOn
  obtain ⟨F_low, hF⟩ := hcomp.bddBelow_image hf.continuous.continuousOn
  exact ⟨G, F_low, fun x hx ↦ ⟨hG (mem_image_of_mem _ hx), hF (mem_image_of_mem _ hx)⟩⟩

/-- Every potential `φ` bounded below by an affine function `y ↦ ⟪aAff, y⟫ + bAff` has quadratic
prox-boundedness threshold `VariationalAnalysis.highOrderProxThreshold φ 2 = ⊤`. -/
theorem highOrderProxThreshold_two_eq_top_of_affine_minorant {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {φ : X → EReal} {aAff : X} {bAff : ℝ}
    (haff : ∀ y : X, ((⟪aAff, y⟫_ℝ + bAff : ℝ) : EReal) ≤ φ y) :
    VariationalAnalysis.highOrderProxThreshold φ 2 = ⊤ := by
  rw [VariationalAnalysis.highOrderProxThreshold_def, sSup_eq_top]
  intro b hb
  let γ : ℝ := b.toReal + 1
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hbr : b < ENNReal.ofReal γ := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (by dsimp [γ]; linarith)
  let c : ℝ := bAff - (γ / 2) * ‖aAff‖ ^ 2
  have hbot : (⊥ : EReal) < VariationalAnalysis.highOrderMoreauEnv φ 2 γ 0 := by
    refine (EReal.bot_lt_coe c).trans_le
      (VariationalAnalysis.le_highOrderMoreauEnv_iff.2 fun y ↦ ?_)
    rw [VariationalAnalysis.highOrderProxObj_apply]
    refine (?_ : (c : EReal) ≤ ((⟪aAff, y⟫_ℝ + bAff : ℝ) : EReal) +
        ((‖0 - y‖ ^ (2 : ℝ) / (2 * γ) : ℝ) : EReal)).trans (add_le_add (haff y) le_rfl)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, zero_sub, norm_neg, Real.rpow_two]
    have hcs : -(‖aAff‖ * ‖y‖) ≤ ⟪aAff, y⟫_ℝ := by
      have habs := abs_real_inner_le_norm aAff y
      linarith [(abs_le.1 habs).1]
    have hsq : 0 ≤ (1 / Real.sqrt (2 * γ) * ‖y‖ - Real.sqrt (γ / 2) * ‖aAff‖) ^ 2 := sq_nonneg _
    have hs1 : (1 / Real.sqrt (2 * γ)) ^ 2 = 1 / (2 * γ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hs2 : (Real.sqrt (γ / 2)) ^ 2 = γ / 2 := Real.sq_sqrt (by positivity)
    have hs12 : 2 * ((1 / Real.sqrt (2 * γ)) * Real.sqrt (γ / 2)) = 1 := by
      rw [one_div_mul_eq_div, ← Real.sqrt_div (by positivity),
        show (γ / 2) / (2 * γ) = 1 / 4 by field_simp [hγ.ne']; ring,
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    have hexp : 1 / (2 * γ) * ‖y‖ ^ 2 - ‖aAff‖ * ‖y‖ + (γ / 2) * ‖aAff‖ ^ 2 =
        (1 / Real.sqrt (2 * γ) * ‖y‖ - Real.sqrt (γ / 2) * ‖aAff‖) ^ 2 := by
      linear_combination -‖y‖ ^ 2 * hs1 - ‖aAff‖ ^ 2 * hs2 + (‖y‖ * ‖aAff‖) * hs12
    dsimp [c]
    linarith [show ‖y‖ ^ 2 / (2 * γ) = 1 / (2 * γ) * ‖y‖ ^ 2 by ring]
  exact ⟨ENNReal.ofReal γ, ⟨γ, hγ, rfl, 0, hbot⟩, hbr⟩

/-- Under `IsStandingAssumption` on a finite-dimensional space, `highOrderProxOp φ 2 γ x` is
nonempty for every `γ > 0` and every `x : X`. -/
theorem nonempty_highOrderProxOp_two_of_isStandingAssumption {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {f : X → ℝ} {φ : X → EReal}
    (hsa : IsStandingAssumption f φ) {γ : ℝ} (hγ : 0 < γ) (x : X) :
    (VariationalAnalysis.highOrderProxOp φ 2 γ x).Nonempty := by
  obtain ⟨aAff, bAff, haff⟩ := hsa.affine_lower_bound
  have hthresh : VariationalAnalysis.highOrderProxThreshold φ 2 = ⊤ :=
    highOrderProxThreshold_two_eq_top_of_affine_minorant haff
  exact VariationalAnalysis.nonempty_highOrderProxOp hsa.isProperPotential hsa.lowerSemicontinuous
    one_lt_two hγ (hthresh ▸ ENNReal.ofReal_lt_top) x

/-- Quantitative step-norm bound for a quadratic proximal iterate `y ∈ highOrderProxOp φ 2 γ
(x - γ • ∇f(x))` under an affine minorant `y ↦ ⟪aAff, y⟫ + bAff ≤ φ(y)`. -/
theorem norm_sub_le_of_mem_highOrderProxOp_of_affine_minorant {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal}
    {aAff : X} {bAff : ℝ} (haff : ∀ z : X, ((⟪aAff, z⟫_ℝ + bAff : ℝ) : EReal) ≤ φ z)
    {γ : ℝ} (hγ : 0 < γ) {x y : X} (hxbot : φ x ≠ ⊥) (hxtop : φ x ≠ ⊤)
    (hy : y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (x - γ • gradient f x)) :
    ‖y - x‖ ≤ 2 * γ * (‖gradient f x‖ + ‖aAff‖) +
      Real.sqrt (2 * γ * max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0) := by
  have hy_bot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hy
  have hy_top := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hy
  have hsub := subproblem_inner_le_of_mem_highOrderProxOp hγ hy
  have hreal_sub : ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * γ) * ‖y - x‖ ^ 2 + (φ y).toReal ≤
      (φ x).toReal := by
    conv_lhs at hsub =>
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add]
    conv_rhs at hsub => rw [← EReal.coe_toReal hxtop hxbot]
    exact EReal.coe_le_coe_iff.1 hsub
  have haff_y : ⟪aAff, y⟫_ℝ + bAff ≤ (φ y).toReal := by
    have h := haff y
    conv_rhs at h => rw [← EReal.coe_toReal hy_top hy_bot]
    exact EReal.coe_le_coe_iff.1 h
  have hsplit_aff : ⟪aAff, y⟫_ℝ = ⟪aAff, y - x⟫_ℝ + ⟪aAff, x⟫_ℝ := by
    rw [← inner_add_right, sub_add_cancel]
  have hcs1 : -⟪gradient f x, y - x⟫_ℝ ≤ ‖gradient f x‖ * ‖y - x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hcs2 : -⟪aAff, y - x⟫_ℝ ≤ ‖aAff‖ * ‖y - x‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  set A : ℝ := ‖gradient f x‖ + ‖aAff‖
  set B : ℝ := max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB_ge : (φ x).toReal - ⟪aAff, x⟫_ℝ - bAff ≤ B := le_max_left _ _
  have hquad_div : 1 / (2 * γ) * ‖y - x‖ ^ 2 ≤ A * ‖y - x‖ + B := by
    dsimp [A]
    linarith
  have hquad : ‖y - x‖ ^ 2 ≤ (2 * γ * A) * ‖y - x‖ + 2 * γ * B := by
    have hmul := mul_le_mul_of_nonneg_left hquad_div (mul_pos two_pos hγ).le
    rw [← mul_assoc, mul_one_div_cancel (mul_pos two_pos hγ).ne', one_mul] at hmul
    linarith
  by_contra! hlt
  set d : ℝ := ‖y - x‖
  set u : ℝ := 2 * γ * A
  set s : ℝ := Real.sqrt (2 * γ * B)
  have hu_nn : 0 ≤ u := mul_nonneg (mul_pos two_pos hγ).le hA_nn
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hds : s < d := lt_of_le_of_lt (le_add_of_nonneg_left hu_nn) hlt
  have hdu : s < d - u := by linarith
  have hsq_s : s * s < d * (d - u) := mul_lt_mul'' hds hdu hs_nn hs_nn
  have hs2 : s * s = 2 * γ * B := Real.mul_self_sqrt (mul_nonneg (mul_pos two_pos hγ).le hB_nn)
  rw [hs2] at hsq_s
  nlinarith

private lemma compositeObj_le_acceptance_of_lipschitzOnWith {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {φ : X → EReal} {K : Set X} {L : ℝ≥0}
    (hK : Convex ℝ K) (hf : ContDiff ℝ 1 f) (hL : LipschitzOnWith L (fderiv ℝ f) K)
    {x y : X} (hxK : x ∈ K) (hyK : y ∈ K) (hxbot : φ x ≠ ⊥) (hxtop : φ x ≠ ⊤)
    {R : ℝ} (hxR : compositeObj f φ x ≤ (R : EReal)) {γ α : ℝ} (hγ : 0 < γ) (hα : α < 1)
    (hLγ : (L : ℝ) * γ ≤ α)
    (hy : y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (x - γ • gradient f x)) :
    compositeObj f φ y ≤ ((R - (1 - α) / (2 * γ) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
  have hdesc := le_add_fderiv_add_div_two_of_lipschitzOnWith hK
    (fun z _ ↦ (hf.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt) hL hyK hxK
  rw [← toDual_gradient (f := f) (x := x), InnerProductSpace.toDual_apply_apply] at hdesc
  have hsub := subproblem_inner_le_of_mem_highOrderProxOp hγ hy
  have hy_bot := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hy
  have hy_top := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hy
  have hsub_real : ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * γ) * ‖y - x‖ ^ 2 + (φ y).toReal ≤
      (φ x).toReal := by
    conv_lhs at hsub => rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add]
    conv_rhs at hsub => rw [← EReal.coe_toReal hxtop hxbot]
    exact EReal.coe_le_coe_iff.1 hsub
  have hxR_real : f x + (φ x).toReal ≤ R := by
    rw [compositeObj_apply, ← EReal.coe_toReal hxtop hxbot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hxR
    exact hxR
  have hcoef : (L : ℝ) / 2 - 1 / (2 * γ) ≤ -((1 - α) / (2 * γ)) := by
    have hdiv : (L : ℝ) / 2 ≤ α / (2 * γ) := by
      rw [div_le_div_iff₀ two_pos (mul_pos two_pos hγ)]
      linarith
    linarith [show α / (2 * γ) - 1 / (2 * γ) = -((1 - α) / (2 * γ)) by ring]
  have hquad_le : ((L : ℝ) / 2 - 1 / (2 * γ)) * ‖y - x‖ ^ 2 ≤
      -((1 - α) / (2 * γ)) * ‖y - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hsum : f y + (φ y).toReal ≤ R - (1 - α) / (2 * γ) * ‖y - x‖ ^ 2 := by
    have h1α : 0 < 1 - α := sub_pos.2 hα
    linarith
  rw [compositeObj_apply, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hsum

private lemma compositeObj_le_acceptance_on_closedBall {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {f : X → ℝ} {φ : X → EReal}
    (hsa : IsStandingAssumption f φ) {xCenter : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hx_bound : ∃ G F_low : ℝ, ∀ x ∈ Metric.closedBall xCenter ρ,
      ‖gradient f x‖ ≤ G ∧ F_low ≤ f x)
    {R_up αMin αMax : ℝ} (hαMin : 0 < αMin) (hαMax : αMax < 1) :
    ∃ γ_thresh > (0 : ℝ), ∀ x ∈ Metric.closedBall xCenter ρ, ∀ R ≤ R_up,
      compositeObj f φ x ≤ (R : EReal) → φ x ≠ ⊥ → φ x ≠ ⊤ →
        ∀ γ ∈ Set.Ioc (0 : ℝ) γ_thresh, ∀ α ∈ Set.Icc αMin αMax, ∀ y : X,
          y ∈ VariationalAnalysis.highOrderProxOp φ 2 γ (x - γ • gradient f x) →
            compositeObj f φ y ≤ ((R - (1 - α) / (2 * γ) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
  obtain ⟨aAff, bAff, haff⟩ := hsa.affine_lower_bound
  obtain ⟨L, hL_pos, hL⟩ :=
    PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      (locallyLipschitz_gradient_iff_fderiv.1 hsa.locallyLipschitz_gradient)
      (isCompact_closedBall xCenter (2 * ρ))
  obtain ⟨G, F_low, hGF⟩ := hx_bound
  let A : ℝ := max G 0 + ‖aAff‖
  let B : ℝ := max (R_up - F_low + ‖aAff‖ * (‖xCenter‖ + ρ) - bAff) 0
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := le_max_right _ _
  let denom_step : ℝ := 2 * (A + 1) + Real.sqrt (2 * (B + 1)) + 1
  have hdenom_pos : 0 < denom_step := by dsimp [denom_step]; positivity
  let γ₁ : ℝ := min 1 ((ρ / denom_step) ^ 2)
  have hγ₁_pos : 0 < γ₁ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hρ hdenom_pos))
  let γ_thresh : ℝ := min γ₁ (αMin / (L : ℝ))
  have hγ_thresh_pos : 0 < γ_thresh := lt_min hγ₁_pos (div_pos hαMin hL_pos)
  refine ⟨γ_thresh, hγ_thresh_pos, fun x hx R hR_le hxR hxbot hxtop γ hγ α hα y hy ↦ ?_⟩
  have hγ_pos : 0 < γ := hγ.1
  have hγ_le_thresh : γ ≤ γ_thresh := hγ.2
  have hγ_le1 : γ ≤ 1 := hγ_le_thresh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ_le_rho : γ ≤ (ρ / denom_step) ^ 2 :=
    hγ_le_thresh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsqrt_γ : Real.sqrt γ ≤ ρ / denom_step := by
    have h1 := Real.sqrt_le_sqrt hγ_le_rho
    rwa [Real.sqrt_sq (div_pos hρ hdenom_pos).le] at h1
  have hγ_le_sqrt : γ ≤ Real.sqrt γ := by
    have hsq : Real.sqrt γ ≤ 1 := by
      have := Real.sqrt_le_sqrt hγ_le1
      rwa [Real.sqrt_one] at this
    calc γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ_pos.le).symm
      _ ≤ Real.sqrt γ * 1 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = Real.sqrt γ := mul_one _
  have hstep_norm :=
    norm_sub_le_of_mem_highOrderProxOp_of_affine_minorant haff hγ_pos hxbot hxtop hy
  have hAx : ‖gradient f x‖ + ‖aAff‖ ≤ A := by
    dsimp [A]; linarith [(hGF x hx).1, le_max_left G 0]
  have hBx : (φ x).toReal - ⟪aAff, x⟫_ℝ - bAff ≤ B := by
    have hxR_real : f x + (φ x).toReal ≤ R := by
      rw [compositeObj_apply, ← EReal.coe_toReal hxtop hxbot, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hxR
      exact hxR
    have hφ_le : (φ x).toReal ≤ R_up - F_low := by linarith [(hGF x hx).2, hR_le]
    have hx_norm : ‖x‖ ≤ ‖xCenter‖ + ρ := by
      have hd : ‖x - xCenter‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have htri : ‖x‖ ≤ ‖x - xCenter‖ + ‖xCenter‖ := by
        simpa using norm_add_le (x - xCenter) xCenter
      linarith
    have hcs_aff : -⟪aAff, x⟫_ℝ ≤ ‖aAff‖ * (‖xCenter‖ + ρ) := by
      calc -⟪aAff, x⟫_ℝ ≤ |⟪aAff, x⟫_ℝ| := neg_le_abs _
        _ ≤ ‖aAff‖ * ‖x‖ := abs_real_inner_le_norm aAff x
        _ ≤ ‖aAff‖ * (‖xCenter‖ + ρ) := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg _)
    exact (by linarith : (φ x).toReal - ⟪aAff, x⟫_ℝ - bAff ≤
      R_up - F_low + ‖aAff‖ * (‖xCenter‖ + ρ) - bAff).trans (le_max_left _ _)
  have hy_sub_x : ‖y - x‖ ≤ ρ := by
    have hB_bound : max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0 ≤ B := max_le hBx hB_nn
    have hpart1 : 2 * γ * (‖gradient f x‖ + ‖aAff‖) ≤ 2 * (A + 1) * Real.sqrt γ := by
      have h1 : 2 * γ * (‖gradient f x‖ + ‖aAff‖) ≤ 2 * γ * (A + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 2 * γ * (A + 1) ≤ 2 * Real.sqrt γ * (A + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_le_sqrt two_pos.le)
          (by linarith)
      linarith
    have hpart2 : Real.sqrt (2 * γ * max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0) ≤
        Real.sqrt (2 * (B + 1)) * Real.sqrt γ := by
      have hle : 2 * γ * max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0 ≤ 2 * (B + 1) * γ := by
        have h1 : max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0 ≤ B + 1 := by linarith
        nlinarith
      calc Real.sqrt (2 * γ * max ((φ x).toReal - ⟪aAff, x⟫_ℝ - bAff) 0)
          ≤ Real.sqrt (2 * (B + 1) * γ) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt (2 * (B + 1)) * Real.sqrt γ := Real.sqrt_mul (by positivity) γ
    have hcomb : ‖y - x‖ ≤ denom_step * Real.sqrt γ := by
      dsimp [denom_step]
      linarith
    have hmul : denom_step * Real.sqrt γ ≤ denom_step * (ρ / denom_step) :=
      mul_le_mul_of_nonneg_left hsqrt_γ hdenom_pos.le
    rw [mul_div_cancel₀ _ hdenom_pos.ne'] at hmul
    exact hcomb.trans hmul
  have hxK : x ∈ Metric.closedBall xCenter (2 * ρ) :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  have hyK : y ∈ Metric.closedBall xCenter (2 * ρ) := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx ⊢
    rw [show y - xCenter = (y - x) + (x - xCenter) by abel]
    exact (norm_add_le (y - x) (x - xCenter)).trans (by linarith)
  have hLγ : (L : ℝ) * γ ≤ α := by
    have hγ_L : γ ≤ αMin / (L : ℝ) := hγ_le_thresh.trans (min_le_right _ _)
    have h1 : (L : ℝ) * γ ≤ αMin := by
      rw [mul_comm, ← le_div_iff₀ hL_pos]
      exact hγ_L
    exact h1.trans hα.1
  exact compositeObj_le_acceptance_of_lipschitzOnWith (convex_closedBall xCenter (2 * ρ))
    hsa.contDiff hL hxK hyK hxbot hxtop hxR hγ_pos (hα.2.trans_lt hαMax) hLγ hy

end StepNormAndAcceptance

/-! ### Basic Properties of Generated Sequences -/

section KnownProperties

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {f : X → ℝ} {φ : X → EReal} {prm : ProxGradParams X} {tr : ProxGradTrace X}

/-- Along every trace `tr` satisfying `IsNonmonotoneProxGradSeq` under `IsStandingAssumption` and
`IsNonmonotoneProxGradParams`, `φ (tr.x k)` is finite and `compositeObj f φ (tr.x k) ≤ (tr.rVal k :
EReal)` for all `k ∈ ℕ`. -/
theorem knownProperties_a (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    (k : ℕ) :
    φ (tr.x k) ≠ ⊥ ∧ φ (tr.x k) ≠ ⊤ ∧ compositeObj f φ (tr.x k) ≤ (tr.rVal k : EReal) := by
  cases k with
  | zero =>
    have hbot : φ (tr.x 0) ≠ ⊥ := hsa.isProperPotential.ne_bot _
    have htop : φ (tr.x 0) ≠ ⊤ := by rw [htr.1]; exact hprm.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hbot, htop, ?_⟩
    rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, htr.1, htr.2.1]
  | succ k =>
    have hmem := htr.succ_mem_highOrderProxOp k
    have hbot : φ (tr.x (k + 1)) ≠ ⊥ := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hmem
    have htop : φ (tr.x (k + 1)) ≠ ⊤ := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hmem
    have hdesc := htr.compositeObj_succ_le k
    have hγ_pos : 0 < tr.gamma k := htr.gamma_pos hprm k
    have hα_lt : tr.alpha k < 1 := (htr.alpha_mem k).2.trans_lt hprm.2.2.2.2.2.1
    have hpen_nn : 0 ≤ (1 - tr.alpha k) / (2 * tr.gamma k) * ‖tr.x (k + 1) - tr.x k‖ ^ 2 :=
      mul_nonneg (div_pos (sub_pos.2 hα_lt) (mul_pos two_pos hγ_pos)).le (sq_nonneg _)
    have hψ_le_rk : f (tr.x (k + 1)) + (φ (tr.x (k + 1))).toReal ≤ tr.rVal k := by
      rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hdesc
      linarith
    have hp_mem := htr.p_succ_mem k
    have h1mp_nn : 0 ≤ 1 - tr.p (k + 1) := sub_nonneg.2 hp_mem.2
    have hr_ge : f (tr.x (k + 1)) + (φ (tr.x (k + 1))).toReal ≤ tr.rVal (k + 1) := by
      rw [htr.rVal_succ_eq k]
      nlinarith
    refine ⟨hbot, htop, ?_⟩
    rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hr_ge

/-- At every outer iterate `k`, `φ (tr.x k) ≠ ⊥`. -/
theorem phi_ne_bot (hsa : IsStandingAssumption f φ) (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) : φ (tr.x k) ≠ ⊥ :=
  (knownProperties_a hsa hprm htr k).1

/-- At every outer iterate `k`, `φ (tr.x k) ≠ ⊤`. -/
theorem phi_ne_top (hsa : IsStandingAssumption f φ) (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) : φ (tr.x k) ≠ ⊤ :=
  (knownProperties_a hsa hprm htr k).2.1

/-- At every outer iterate `k`, `compositeObj f φ (tr.x k) ≠ ⊥`. -/
theorem compositeObj_ne_bot (hsa : IsStandingAssumption f φ) (k : ℕ) :
    compositeObj f φ (tr.x k) ≠ ⊥ :=
  hsa.compositeObj_ne_bot (tr.x k)

/-- At every outer iterate `k`, `compositeObj f φ (tr.x k) ≠ ⊤`. -/
theorem compositeObj_ne_top (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    (k : ℕ) : compositeObj f φ (tr.x k) ≠ ⊤ :=
  compositeObj_ne_top_iff.2 (phi_ne_top hsa hprm htr k)

/-- Real-valued decomposition
`(compositeObj f φ (tr.x k)).toReal = f (tr.x k) + (φ (tr.x k)).toReal`. -/
theorem compositeObj_toReal_eq (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    (k : ℕ) :
    (compositeObj f φ (tr.x k)).toReal = f (tr.x k) + (φ (tr.x k)).toReal := by
  conv_lhs =>
    rw [compositeObj_apply, ← EReal.coe_toReal (phi_ne_top hsa hprm htr k)
      (phi_ne_bot hsa hprm htr k), ← EReal.coe_add, EReal.toReal_coe]

/-- Real-valued bound `(compositeObj f φ (tr.x k)).toReal ≤ tr.rVal k`. -/
theorem compositeObj_toReal_le_rVal (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    (k : ℕ) :
    (compositeObj f φ (tr.x k)).toReal ≤ tr.rVal k := by
  have h := (knownProperties_a hsa hprm htr k).2.2
  rw [← EReal.coe_toReal (compositeObj_ne_top hsa hprm htr k)
    (compositeObj_ne_bot hsa k), EReal.coe_le_coe_iff] at h
  exact h

/-- Reference value descent inequality:
`R_{k+1} ≤ R_k - p_min * ((1 - α_max) / (2 γ_max)) * ‖x^{k+1} - x^k‖²`. -/
theorem rVal_succ_le (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) (k : ℕ) :
    tr.rVal (k + 1) ≤ tr.rVal k -
      prm.pMin * ((1 - prm.alphaMax) / (2 * prm.gammaMax)) * ‖tr.x (k + 1) - tr.x k‖ ^ 2 := by
  have hmem := htr.succ_mem_highOrderProxOp k
  have hbot : φ (tr.x (k + 1)) ≠ ⊥ := VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp hmem
  have htop : φ (tr.x (k + 1)) ≠ ⊤ := VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp hmem
  have hdesc := htr.compositeObj_succ_le k
  rw [compositeObj_apply, ← EReal.coe_toReal htop hbot, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hdesc
  have hp_mem := htr.p_succ_mem k
  have hp_pos : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hp_nn : 0 ≤ tr.p (k + 1) := hp_pos.le.trans hp_mem.1
  have hα_pos : 0 < 1 - prm.alphaMax := sub_pos.2 hprm.2.2.2.2.2.1
  have hγMax_pos : 0 < prm.gammaMax := hprm.2.1.trans_le hprm.2.2.1
  have hγ_pos : 0 < tr.gamma k := htr.gamma_pos hprm k
  have hγ_le : tr.gamma k ≤ prm.gammaMax := htr.gamma_le_gammaMax hprm k
  have hα_le : tr.alpha k ≤ prm.alphaMax := (htr.alpha_mem k).2
  have hcoef : (1 - prm.alphaMax) / (2 * prm.gammaMax) ≤ (1 - tr.alpha k) / (2 * tr.gamma k) := by
    calc (1 - prm.alphaMax) / (2 * prm.gammaMax)
        ≤ (1 - tr.alpha k) / (2 * prm.gammaMax) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos two_pos hγMax_pos).le
      _ ≤ (1 - tr.alpha k) / (2 * tr.gamma k) :=
          div_le_div_of_nonneg_left (by linarith) (mul_pos two_pos hγ_pos) (by linarith)
  have hstep1 : tr.rVal (k + 1) ≤ tr.rVal k -
      tr.p (k + 1) * ((1 - tr.alpha k) / (2 * tr.gamma k) * ‖tr.x (k + 1) - tr.x k‖ ^ 2) := by
    rw [htr.rVal_succ_eq k]
    nlinarith
  have hstep2 : prm.pMin * ((1 - prm.alphaMax) / (2 * prm.gammaMax) *
        ‖tr.x (k + 1) - tr.x k‖ ^ 2) ≤
      tr.p (k + 1) * ((1 - tr.alpha k) / (2 * tr.gamma k) * ‖tr.x (k + 1) - tr.x k‖ ^ 2) := by
    refine mul_le_mul hp_mem.1 (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
      (mul_nonneg (div_pos hα_pos (mul_pos two_pos hγMax_pos)).le (sq_nonneg _)) hp_nn
  linarith

/-- The reference sequence `{R_k}` is monotonically decreasing (`Antitone`). -/
theorem rVal_antitone (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) : Antitone tr.rVal := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hp_pos : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hα_pos : 0 < 1 - prm.alphaMax := sub_pos.2 hprm.2.2.2.2.2.1
  have hγMax_pos : 0 < prm.gammaMax := hprm.2.1.trans_le hprm.2.2.1
  have hpen : 0 ≤ prm.pMin * ((1 - prm.alphaMax) / (2 * prm.gammaMax)) *
      ‖tr.x (k + 1) - tr.x k‖ ^ 2 :=
    mul_nonneg (mul_nonneg hp_pos.le (div_pos hα_pos (mul_pos two_pos hγMax_pos)).le) (sq_nonneg _)
  linarith [rVal_succ_le hprm htr k]

/-- `{R_k}` is bounded from below under `IsStandingAssumption`. -/
theorem rVal_bddBelow (hsa : IsStandingAssumption f φ) (hprm : IsNonmonotoneProxGradParams φ prm)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) : BddBelow (Set.range tr.rVal) := by
  obtain ⟨cLb, hc⟩ := hsa.bddBelow
  refine ⟨cLb, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hψ := hc (tr.x k)
  rw [← EReal.coe_toReal (compositeObj_ne_top hsa hprm htr k)
    (compositeObj_ne_bot hsa k), EReal.coe_le_coe_iff] at hψ
  exact hψ.trans (compositeObj_toReal_le_rVal hsa hprm htr k)

/-- Finite termination of the backtracking inner loop under `IsStandingAssumption` on a
finite-dimensional real inner product space, without requiring `x` to be non-stationary. -/
theorem knownProperties_inner_loop_terminates {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] {g : Y → ℝ} {ψ : Y → EReal}
    {qrm : ProxGradParams Y} (hsa : IsStandingAssumption g ψ)
    (hqrm : IsNonmonotoneProxGradParams ψ qrm) {x : Y} {R : ℝ} (hxbot : ψ x ≠ ⊥) (hxtop : ψ x ≠ ⊤)
    (hxR : compositeObj g ψ x ≤ (R : EReal)) {γSeq αSeq βSeq : ℕ → ℝ} {xTrial : ℕ → Y}
    (hγ0 : γSeq 0 ∈ Set.Icc qrm.gammaMin qrm.gammaMax)
    (hγ_step : ∀ t, γSeq (t + 1) = βSeq t * γSeq t)
    (hα : ∀ t, αSeq t ∈ Set.Icc qrm.alphaMin qrm.alphaMax)
    (hβ : ∀ t, βSeq t ∈ Set.Icc qrm.betaMin qrm.betaMax)
    (hxTrial : ∀ t, xTrial t ∈ VariationalAnalysis.highOrderProxOp ψ 2 (γSeq t)
      (x - γSeq t • gradient g x)) :
    ∃ t : ℕ, compositeObj g ψ (xTrial t) ≤
      ((R - (1 - αSeq t) / (2 * γSeq t) * ‖xTrial t - x‖ ^ 2 : ℝ) : EReal) := by
  have hγMin : 0 < qrm.gammaMin := hqrm.2.1
  have hαMin : 0 < qrm.alphaMin := hqrm.2.2.2.1
  have hαMax : qrm.alphaMax < 1 := hqrm.2.2.2.2.2.1
  have hβMin : 0 < qrm.betaMin := hqrm.2.2.2.2.2.2.1
  have hβMax : qrm.betaMax < 1 := hqrm.2.2.2.2.2.2.2.2.1
  have hβMax_nn : 0 ≤ qrm.betaMax := hβMin.le.trans hqrm.2.2.2.2.2.2.2.1
  obtain ⟨γ_thresh, hγ_thresh, hacc⟩ := compositeObj_le_acceptance_on_closedBall hsa zero_lt_one
    (compact_gradient_f_bounds hsa.contDiff x 1) (R_up := R) hαMin hαMax
  have hγ_bounds : ∀ t : ℕ, 0 < γSeq t ∧ γSeq t ≤ qrm.gammaMax * qrm.betaMax ^ t := by
    intro t
    induction t with
    | zero =>
      simpa using ⟨lt_of_lt_of_le hγMin hγ0.1, hγ0.2⟩
    | succ t ih =>
      rw [hγ_step t]
      refine ⟨mul_pos (lt_of_lt_of_le hβMin (hβ t).1) ih.1, ?_⟩
      calc βSeq t * γSeq t
          ≤ qrm.betaMax * (qrm.gammaMax * qrm.betaMax ^ t) :=
            mul_le_mul (hβ t).2 ih.2 ih.1.le hβMax_nn
        _ = qrm.gammaMax * qrm.betaMax ^ (t + 1) := by rw [pow_succ]; ring
  have hlim : Tendsto (fun t : ℕ ↦ qrm.gammaMax * qrm.betaMax ^ t) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβMax_nn hβMax).const_mul
      qrm.gammaMax
  obtain ⟨t, ht⟩ := (hlim.eventually (Iic_mem_nhds hγ_thresh)).exists
  have hγt_pos : 0 < γSeq t := (hγ_bounds t).1
  have hγt_le : γSeq t ≤ γ_thresh := (hγ_bounds t).2.trans ht
  exact ⟨t, hacc x (Metric.mem_closedBall_self zero_le_one) R le_rfl hxR hxbot hxtop
    (γSeq t) ⟨hγt_pos, hγt_le⟩ (αSeq t) (hα t) (xTrial t) (hxTrial t)⟩

/-- Consecutive iterate differences vanish along every trace under `IsStandingAssumption`:
`‖x^{k+1} - x^k‖ → 0`. -/
theorem tendsto_norm_succ_sub (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr) :
    Tendsto (fun k ↦ ‖tr.x (k + 1) - tr.x k‖) atTop (𝓝 0) := by
  have hr_lim : Tendsto tr.rVal atTop (𝓝 (⨅ k, tr.rVal k)) :=
    tendsto_atTop_ciInf (rVal_antitone hprm htr) (rVal_bddBelow hsa hprm htr)
  have hdiff_lim : Tendsto (fun k ↦ tr.rVal k - tr.rVal (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using hr_lim.sub (hr_lim.comp (tendsto_add_atTop_nat 1))
  set C : ℝ := prm.pMin * ((1 - prm.alphaMax) / (2 * prm.gammaMax))
  have hC_pos : 0 < C := by
    have hp := hprm.2.2.2.2.2.2.2.2.2.1
    have hα := sub_pos.2 hprm.2.2.2.2.2.1
    have hγ := hprm.2.1.trans_le hprm.2.2.1
    dsimp [C]; positivity
  have hsq_lim : Tendsto (fun k ↦ ‖tr.x (k + 1) - tr.x k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_div] using hdiff_lim.div_const C)
    rw [le_div_iff₀ hC_pos]
    linarith [rVal_succ_le hprm htr k]
  have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt_lim
  exact hsqrt_lim.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

end KnownProperties

/-! ### Stepsize Lower Bound, `ε > 0` Impossibility, and Subsequential Convergence -/

section StepsizeLowerBoundAndGlobConv

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {f : X → ℝ} {φ : X → EReal} {prm : ProxGradParams X} {tr : ProxGradTrace X}

/-- Uniform local stepsize lower bound on closed balls: for every center `xCenter` and radius
`ρ > 0`, there exists `gammaLb > 0` such that `gammaLb ≤ tr.gamma k` for all `k` with
`tr.x k ∈ Metric.closedBall xCenter ρ`. -/
theorem stepsize_lower_bound_on_closedBall (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    (xCenter : X) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ gammaLb > (0 : ℝ), ∀ k : ℕ, tr.x k ∈ Metric.closedBall xCenter ρ → gammaLb ≤ tr.gamma k := by
  obtain ⟨γ_thresh, hγ_thresh, hacc⟩ := compositeObj_le_acceptance_on_closedBall hsa hρ
    (compact_gradient_f_bounds hsa.contDiff xCenter ρ) (R_up := tr.rVal 0)
    hprm.2.2.2.1 hprm.2.2.2.2.2.1
  let gammaLb : ℝ := min prm.gammaMin (prm.betaMin * γ_thresh)
  have hgammaLb_pos : 0 < gammaLb :=
    lt_min hprm.2.1 (mul_pos hprm.2.2.2.2.2.2.1 hγ_thresh)
  refine ⟨gammaLb, hgammaLb_pos, fun k hkx ↦ ?_⟩
  cases hbc : tr.backtrackCount k with
  | zero =>
    exact (min_le_left _ _).trans (htr.gammaMin_le_gamma_of_backtrackCount_zero hbc)
  | succ t =>
    have hlt : t < tr.backtrackCount k := by omega
    have hk := htr.2.2 k
    have hfail := hk.2.2.2.1 t hlt
    have htrial := hk.2.2.1 t hlt.le
    have hγt_pos : 0 < tr.gammaTrial k t := htr.gammaTrial_pos hprm k t hlt.le
    have hγt_gt : γ_thresh < tr.gammaTrial k t := by
      by_contra! hle
      have hprop := knownProperties_a hsa hprm htr k
      have hR_le : tr.rVal k ≤ tr.rVal 0 := rVal_antitone hprm htr (Nat.zero_le k)
      have hle_acc := hacc (tr.x k) hkx (tr.rVal k) hR_le hprop.2.2 hprop.1 hprop.2.1
        (tr.gammaTrial k t) ⟨hγt_pos, hle⟩ (tr.alphaTrial k t) htrial.2.2.1 (tr.xTrial k t)
        htrial.1
      exact not_lt_of_ge hle_acc hfail.1
    have hβ_lb : prm.betaMin ≤ tr.betaTrial k t := htrial.2.2.2.1
    have hγ_eq : tr.gamma k = tr.betaTrial k t * tr.gammaTrial k t := by
      rw [hk.2.2.2.2.2.1, hbc, hfail.2]
    have hmul : prm.betaMin * γ_thresh ≤ tr.gamma k := by
      rw [hγ_eq]
      exact mul_le_mul hβ_lb hγt_gt.le hγ_thresh.le (hprm.2.2.2.2.2.2.1.le.trans hβ_lb)
    exact (min_le_right _ _).trans hmul

/-- Impossibility of infinite non-terminating accumulation under strictly positive stopping
tolerance: whenever `0 < prm.eps`, no trace satisfying `IsNonmonotoneProxGradSeq` under
`IsStandingAssumption` and `IsNonmonotoneProxGradParams` can admit a cluster point `xStar` (the
residual tends to `0` along any convergent subsequence). -/
theorem not_isNonmonotoneProxGradSeq_of_eps_pos_of_mapClusterPt (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (heps : 0 < prm.eps)
    (htr : IsNonmonotoneProxGradSeq f φ prm tr) {xStar : X}
    (hxStar : MapClusterPt xStar atTop tr.x) :
    False := by
  obtain ⟨gammaLb, hgammaLb, hlb⟩ :=
    stepsize_lower_bound_on_closedBall hsa hprm htr xStar zero_lt_one
  obtain ⟨L, _, hL⟩ :=
    PaperLib.Optimization.FirstOrder.exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact
      hsa.locallyLipschitz_gradient (isCompact_closedBall xStar 2)
  have hdiff_lim := tendsto_norm_succ_sub hsa hprm htr
  have hfreq : ∃ᶠ k in atTop, tr.x k ∈ Metric.closedBall xStar 1 :=
    hxStar.frequently (Metric.closedBall_mem_nhds xStar zero_lt_one)
  let C : ℝ := 1 / gammaLb + (L : ℝ)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hev1 : ∀ᶠ k in atTop, ‖tr.x (k + 1) - tr.x k‖ ≤ 1 :=
    hdiff_lim.eventually (Iic_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ k in atTop, C * ‖tr.x (k + 1) - tr.x k‖ ≤ prm.eps := by
    have hmul : Tendsto (fun k ↦ C * ‖tr.x (k + 1) - tr.x k‖) atTop (𝓝 0) := by
      simpa [mul_zero] using hdiff_lim.const_mul C
    exact hmul.eventually (Iic_mem_nhds heps)
  obtain ⟨k, hkx, hdiff_le1, hC_le⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
  have hxk2 : tr.x k ∈ Metric.closedBall xStar 2 :=
    Metric.closedBall_subset_closedBall (by norm_num) hkx
  have hxk1_2 : tr.x (k + 1) ∈ Metric.closedBall xStar 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hkx ⊢
    rw [show tr.x (k + 1) - xStar = (tr.x (k + 1) - tr.x k) + (tr.x k - xStar) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have hγk : gammaLb ≤ tr.gamma k := hlb k hkx
  have hres_lt := htr.eps_lt_residual k
  have htri : ‖(1 / tr.gamma k) • (tr.x (k + 1) - tr.x k) -
        gradient f (tr.x (k + 1)) + gradient f (tr.x k)‖ ≤
      (1 / tr.gamma k) * ‖tr.x (k + 1) - tr.x k‖ +
        ‖gradient f (tr.x (k + 1)) - gradient f (tr.x k)‖ := by
    rw [show (1 / tr.gamma k) • (tr.x (k + 1) - tr.x k) - gradient f (tr.x (k + 1)) +
        gradient f (tr.x k) =
      (1 / tr.gamma k) • (tr.x (k + 1) - tr.x k) +
        (-(gradient f (tr.x (k + 1)) - gradient f (tr.x k))) by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 (htr.gamma_pos hprm k).le)]
  have hlip_step : ‖gradient f (tr.x (k + 1)) - gradient f (tr.x k)‖ ≤
      (L : ℝ) * ‖tr.x (k + 1) - tr.x k‖ := by
    simpa [dist_eq_norm] using hL.dist_le_mul (tr.x (k + 1)) hxk1_2 (tr.x k) hxk2
  have hinv_le : 1 / tr.gamma k ≤ 1 / gammaLb := one_div_le_one_div_of_le hgammaLb hγk
  have hbound : ‖(1 / tr.gamma k) • (tr.x (k + 1) - tr.x k) -
        gradient f (tr.x (k + 1)) + gradient f (tr.x k)‖ ≤
      C * ‖tr.x (k + 1) - tr.x k‖ := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (tr.x (k + 1) - tr.x k))
    dsimp [C]
    linarith
  linarith

private lemma tendsto_compositeObj_toReal_rVal (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr) :
    Tendsto tr.rVal atTop (𝓝 (⨅ k, tr.rVal k)) ∧
      Tendsto (fun k ↦ (compositeObj f φ (tr.x k)).toReal) atTop (𝓝 (⨅ k, tr.rVal k)) := by
  have hr_lim : Tendsto tr.rVal atTop (𝓝 (⨅ k, tr.rVal k)) :=
    tendsto_atTop_ciInf (rVal_antitone hprm htr) (rVal_bddBelow hsa hprm htr)
  have hdiff_lim : Tendsto (fun k ↦ tr.rVal (k + 1) - tr.rVal k) atTop (𝓝 0) := by
    simpa [sub_self] using (hr_lim.comp (tendsto_add_atTop_nat 1)).sub hr_lim
  have hp_pos : 0 < prm.pMin := hprm.2.2.2.2.2.2.2.2.2.1
  have hgap_lim : Tendsto (fun k ↦ (compositeObj f φ (tr.x (k + 1))).toReal - tr.rVal k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa [zero_div] using hdiff_lim.norm.div_const prm.pMin)
    have hpk_ge : prm.pMin ≤ tr.p (k + 1) := (htr.p_succ_mem k).1
    have hpk_pos : 0 < tr.p (k + 1) := hp_pos.trans_le hpk_ge
    have hrel : tr.rVal (k + 1) - tr.rVal k =
        tr.p (k + 1) * ((compositeObj f φ (tr.x (k + 1))).toReal - tr.rVal k) := by
      rw [htr.rVal_succ_eq k, compositeObj_toReal_eq hsa hprm htr (k + 1)]
      ring
    rw [hrel]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hpk_pos, le_div_iff₀ hp_pos]
    calc |(compositeObj f φ (tr.x (k + 1))).toReal - tr.rVal k| * prm.pMin
        ≤ |(compositeObj f φ (tr.x (k + 1))).toReal - tr.rVal k| * tr.p (k + 1) :=
          mul_le_mul_of_nonneg_left hpk_ge (abs_nonneg _)
      _ = tr.p (k + 1) * |(compositeObj f φ (tr.x (k + 1))).toReal - tr.rVal k| := mul_comm _ _
  have hψ_succ : Tendsto (fun k ↦ (compositeObj f φ (tr.x (k + 1))).toReal) atTop
      (𝓝 (⨅ k, tr.rVal k)) := by
    simpa [sub_add_cancel] using hgap_lim.add hr_lim
  exact ⟨hr_lim, (tendsto_add_atTop_iff_nat 1).1 hψ_succ⟩

private lemma globConv_aux (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    φ xStar ≠ ⊥ ∧ φ xStar ≠ ⊤ ∧
      IsMStationary (compositeObj f φ) xStar ∧
      Tendsto (fun k ↦ (compositeObj f φ (tr.x k)).toReal) atTop
        (𝓝 (compositeObj f φ xStar).toReal) ∧
      Tendsto tr.rVal atTop (𝓝 (compositeObj f φ xStar).toReal) := by
  obtain ⟨σ, hσ_mono, hσ_lim⟩ := hxStar.tendsto_subseq
  have hdiff_lim := tendsto_norm_succ_sub hsa hprm htr
  have hy_sub_lim : Tendsto (fun k ↦ tr.x (σ k + 1) - tr.x (σ k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (hdiff_lim.comp hσ_mono.tendsto_atTop)
  have hy_lim : Tendsto (fun k ↦ tr.x (σ k + 1)) atTop (𝓝 xStar) := by
    have hsum := (hy_sub_lim.add hσ_lim).congr fun k ↦ show
        tr.x (σ k + 1) - tr.x (σ k) + (tr.x ∘ σ) k = tr.x (σ k + 1) by
      change tr.x (σ k + 1) - tr.x (σ k) + tr.x (σ k) = tr.x (σ k + 1)
      abel
    rwa [zero_add] at hsum
  obtain ⟨hr_lim, hψ_lim⟩ := tendsto_compositeObj_toReal_rVal hsa hprm htr
  set RStar : ℝ := ⨅ k, tr.rVal k
  have hψy_lim : Tendsto (fun k ↦ (compositeObj f φ (tr.x (σ k + 1))).toReal) atTop (𝓝 RStar) :=
    hψ_lim.comp ((tendsto_add_atTop_nat 1).comp hσ_mono.tendsto_atTop)
  have hψ_star_le : compositeObj f φ xStar ≤ (RStar : EReal) := by
    by_contra! hlt
    obtain ⟨r, hr_gt, hr_lt⟩ : ∃ r : ℝ, RStar < r ∧ (r : EReal) < compositeObj f φ xStar := by
      generalize compositeObj f φ xStar = w at hlt
      induction w with
      | bot => exact False.elim (not_lt_bot hlt)
      | top => exact ⟨RStar + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [EReal.coe_lt_coe_iff] at hlt
        exact ⟨(RStar + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hev_lsc := hy_lim.eventually (hsa.lowerSemicontinuous_compositeObj xStar (r : EReal) hr_lt)
    have hev_lt : ∀ᶠ k in atTop, (compositeObj f φ (tr.x (σ k + 1))).toReal < r :=
      hψy_lim.eventually (Iio_mem_nhds hr_gt)
    obtain ⟨k, hkl, hkr⟩ := (hev_lsc.and hev_lt).exists
    have hbot := hsa.compositeObj_ne_bot (tr.x (σ k + 1))
    have htop := compositeObj_ne_top hsa hprm htr (σ k + 1)
    rw [gt_iff_lt, ← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hkl
    linarith
  have hφ_star_bot : φ xStar ≠ ⊥ := hsa.isProperPotential.ne_bot xStar
  have hφ_star_top : φ xStar ≠ ⊤ := fun htop ↦ by
    rw [compositeObj_apply, htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hψ_star_le
    exact EReal.coe_ne_top RStar (top_le_iff.1 hψ_star_le)
  have hψ_star_bot : compositeObj f φ xStar ≠ ⊥ := hsa.compositeObj_ne_bot xStar
  have hψ_star_top : compositeObj f φ xStar ≠ ⊤ := compositeObj_ne_top_iff.2 hφ_star_top
  have hψ_star_toReal_le : (compositeObj f φ xStar).toReal ≤ RStar := by
    rw [← EReal.coe_toReal hψ_star_top hψ_star_bot, EReal.coe_le_coe_iff] at hψ_star_le
    exact hψ_star_le
  obtain ⟨gammaLb, hgammaLb, hlb⟩ :=
    stepsize_lower_bound_on_closedBall hsa hprm htr xStar zero_lt_one
  have hev_ball : ∀ᶠ k in atTop, tr.x (σ k) ∈ Metric.closedBall xStar 1 :=
    hσ_lim.eventually (Metric.closedBall_mem_nhds xStar zero_lt_one)
  have hev_prox : ∀ᶠ k in atTop,
      (φ (tr.x (σ k + 1))).toReal ≤
        (φ xStar).toReal - ⟪gradient f (tr.x (σ k)), tr.x (σ k + 1) - tr.x (σ k)⟫_ℝ +
          ⟪gradient f (tr.x (σ k)), xStar - tr.x (σ k)⟫_ℝ +
          1 / (2 * gammaLb) * ‖xStar - tr.x (σ k)‖ ^ 2 := by
    filter_upwards [hev_ball] with k hk_ball
    have hγk_pos := htr.gamma_pos hprm (σ k)
    have hγk_lb : gammaLb ≤ tr.gamma (σ k) := hlb (σ k) hk_ball
    have hsub := subproblemObj_le_of_mem_highOrderProxOp hγk_pos
      (htr.succ_mem_highOrderProxOp (σ k)) xStar
    have hbot1 := phi_ne_bot hsa hprm htr (σ k + 1)
    have htop1 := phi_ne_top hsa hprm htr (σ k + 1)
    simp only [subproblemObj_apply] at hsub
    conv_lhs at hsub => rw [← EReal.coe_toReal htop1 hbot1, ← EReal.coe_add]
    conv_rhs at hsub => rw [← EReal.coe_toReal hφ_star_top hφ_star_bot, ← EReal.coe_add]
    rw [EReal.coe_le_coe_iff] at hsub
    have hpen_nn : 0 ≤ 1 / (2 * tr.gamma (σ k)) * ‖tr.x (σ k + 1) - tr.x (σ k)‖ ^ 2 :=
      mul_nonneg (one_div_nonneg.2 (mul_pos two_pos hγk_pos).le) (sq_nonneg _)
    have hpen_ub : 1 / (2 * tr.gamma (σ k)) * ‖xStar - tr.x (σ k)‖ ^ 2 ≤
        1 / (2 * gammaLb) * ‖xStar - tr.x (σ k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (mul_pos two_pos hgammaLb) (by linarith)) (sq_nonneg _)
    linarith
  have hgrad_lim : Tendsto (fun k ↦ gradient f (tr.x (σ k))) atTop (𝓝 (gradient f xStar)) :=
    ((hsa.contDiff.continuous_gradient one_ne_zero).tendsto xStar).comp hσ_lim
  have hf_y_lim : Tendsto (fun k ↦ f (tr.x (σ k + 1))) atTop (𝓝 (f xStar)) :=
    (hsa.contDiff.continuous.tendsto xStar).comp hy_lim
  have hev_comp_ub : ∀ᶠ k in atTop,
      (compositeObj f φ (tr.x (σ k + 1))).toReal ≤
        f (tr.x (σ k + 1)) + (φ xStar).toReal -
          ⟪gradient f (tr.x (σ k)), tr.x (σ k + 1) - tr.x (σ k)⟫_ℝ +
          ⟪gradient f (tr.x (σ k)), xStar - tr.x (σ k)⟫_ℝ +
          1 / (2 * gammaLb) * ‖xStar - tr.x (σ k)‖ ^ 2 := by
    filter_upwards [hev_prox] with k hk
    rw [compositeObj_toReal_eq hsa hprm htr (σ k + 1)]
    linarith
  have hub_lim : Tendsto (fun k ↦
      f (tr.x (σ k + 1)) + (φ xStar).toReal -
        ⟪gradient f (tr.x (σ k)), tr.x (σ k + 1) - tr.x (σ k)⟫_ℝ +
        ⟪gradient f (tr.x (σ k)), xStar - tr.x (σ k)⟫_ℝ +
        1 / (2 * gammaLb) * ‖xStar - tr.x (σ k)‖ ^ 2)
      atTop (𝓝 (f xStar + (φ xStar).toReal)) := by
    have h1 : Tendsto (fun k ↦ ⟪gradient f (tr.x (σ k)), tr.x (σ k + 1) - tr.x (σ k)⟫_ℝ)
        atTop (𝓝 0) := by
      have h : Tendsto (fun k ↦ ⟪gradient f (tr.x (σ k)), tr.x (σ k + 1) - tr.x (σ k)⟫_ℝ)
          atTop (𝓝 ⟪gradient f xStar, (0 : X)⟫_ℝ) :=
        hgrad_lim.inner hy_sub_lim
      rwa [inner_zero_right] at h
    have h2 : Tendsto (fun k ↦ ⟪gradient f (tr.x (σ k)), xStar - tr.x (σ k)⟫_ℝ) atTop (𝓝 0) := by
      have h : Tendsto (fun k ↦ ⟪gradient f (tr.x (σ k)), xStar - tr.x (σ k)⟫_ℝ) atTop
          (𝓝 ⟪gradient f xStar, xStar - xStar⟫_ℝ) :=
        hgrad_lim.inner ((tendsto_const_nhds (x := xStar)).sub hσ_lim)
      rwa [sub_self, inner_zero_right] at h
    have h3 : Tendsto (fun k ↦ 1 / (2 * gammaLb) * ‖xStar - tr.x (σ k)‖ ^ 2) atTop (𝓝 0) := by
      have h := (((tendsto_const_nhds (x := xStar)).sub hσ_lim).norm.pow 2).const_mul
        (1 / (2 * gammaLb))
      rwa [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at h
    have hsum :=
      (((hf_y_lim.add (tendsto_const_nhds (x := (φ xStar).toReal))).sub h1).add h2).add h3
    rwa [sub_zero, add_zero, add_zero] at hsum
  have heq_star : (compositeObj f φ xStar).toReal = f xStar + (φ xStar).toReal := by
    conv_lhs =>
      rw [compositeObj_apply, ← EReal.coe_toReal hφ_star_top hφ_star_bot, ← EReal.coe_add,
        EReal.toReal_coe]
  have hR_le_ψ : RStar ≤ (compositeObj f φ xStar).toReal := by
    have hle : RStar - (f xStar + (φ xStar).toReal) ≤ 0 := by
      refine le_of_tendsto (hψy_lim.sub hub_lim) ?_
      filter_upwards [hev_comp_ub] with j hj
      linarith
    linarith
  have hR_eq : RStar = (compositeObj f φ xStar).toReal :=
    le_antisymm hR_le_ψ hψ_star_toReal_le
  have hφ_y_lim : Tendsto (fun k ↦ (φ (tr.x (σ k + 1))).toReal) atTop (𝓝 (φ xStar).toReal) := by
    have hsub := hψy_lim.sub hf_y_lim
    have heq_lim : RStar - f xStar = (φ xStar).toReal := by linarith [hR_eq, heq_star]
    rw [heq_lim] at hsub
    refine hsub.congr fun k ↦ ?_
    rw [compositeObj_toReal_eq hsa hprm htr (σ k + 1)]
    ring
  let d : ℕ → X := fun k ↦
    (1 / tr.gamma (σ k)) • (tr.x (σ k) - tr.x (σ k + 1)) - gradient f (tr.x (σ k))
  have hd_mem : ∀ k : ℕ, d k ∈ VariationalAnalysis.innerLimitingSubdiff φ (tr.x (σ k + 1)) := by
    intro k
    exact VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff φ (tr.x (σ k + 1))
      (sub_smul_sub_mem_innerFrechetSubdiff_of_mem_highOrderProxOp (htr.gamma_pos hprm (σ k))
        (htr.succ_mem_highOrderProxOp (σ k)))
  have hscaled_lim : Tendsto
      (fun k ↦ (1 / tr.gamma (σ k)) • (tr.x (σ k) - tr.x (σ k + 1))) atTop (𝓝 (0 : X)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa [mul_zero] using (hdiff_lim.comp hσ_mono.tendsto_atTop).const_mul (1 / gammaLb))
    filter_upwards [hev_ball] with k hk_ball
    have hγ_pos := htr.gamma_pos hprm (σ k)
    have hγ_lb : gammaLb ≤ tr.gamma (σ k) := hlb (σ k) hk_ball
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hγ_pos.le), norm_sub_rev]
    exact mul_le_mul_of_nonneg_right
      ((one_div_le_one_div_of_le hgammaLb hγ_lb).trans_eq (one_div gammaLb)) (norm_nonneg _)
  have hd_lim : Tendsto d atTop (𝓝 (-gradient f xStar)) := by
    have h := hscaled_lim.sub hgrad_lim
    rwa [zero_sub] at h
  have hmstat_φ : -(gradient f xStar) ∈ VariationalAnalysis.innerLimitingSubdiff φ xStar :=
    mem_innerLimitingSubdiff_of_tendsto hφ_star_bot hφ_star_top hd_mem hy_lim hφ_y_lim hd_lim
  have hmstat : IsMStationary (compositeObj f φ) xStar :=
    (isMStationary_composite_iff (hsa.contDiff.contDiffAt)).2 hmstat_φ
  refine ⟨hφ_star_bot, hφ_star_top, hmstat, ?_, ?_⟩
  · simpa [hR_eq] using hψ_lim
  · simpa [hR_eq] using hr_lim

/-- Under `IsStandingAssumption`, `φ xStar ≠ ⊥` at any point `xStar`. -/
theorem globConv_phi_ne_bot (hsa : IsStandingAssumption f φ) (xStar : X) :
    φ xStar ≠ ⊥ :=
  hsa.isProperPotential.ne_bot xStar

/-- At any accumulation point `xStar` of a generated trace under `IsStandingAssumption`,
`xStar ∈ dom(φ)` (i.e. `φ xStar ≠ ⊤`). -/
theorem globConv_phi_ne_top (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    φ xStar ≠ ⊤ :=
  (globConv_aux hsa hprm htr hxStar).2.1

/-- Every accumulation point `xStar` of a generated trace under `IsStandingAssumption` is an
M-stationary point of `ψ = f + φ`. -/
theorem globConv_isMStationary (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    IsMStationary (compositeObj f φ) xStar :=
  (globConv_aux hsa hprm htr hxStar).2.2.1

/-- Real-valued objective convergence at an accumulation point `xStar`: the composite objective
values `(compositeObj f φ (tr.x k)).toReal` converge to `(compositeObj f φ xStar).toReal`. -/
theorem globConv_tendsto_compositeObj (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    Tendsto (fun k ↦ (compositeObj f φ (tr.x k)).toReal) atTop
      (𝓝 (compositeObj f φ xStar).toReal) :=
  (globConv_aux hsa hprm htr hxStar).2.2.2.1

/-- Extended-real objective convergence at an accumulation point `xStar`:
`compositeObj f φ (tr.x k) → compositeObj f φ xStar` in `EReal`. -/
theorem globConv_tendsto_compositeObj_ereal (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    Tendsto (fun k ↦ compositeObj f φ (tr.x k)) atTop (𝓝 (compositeObj f φ xStar)) := by
  have haux := globConv_aux hsa hprm htr hxStar
  have hstar_bot : compositeObj f φ xStar ≠ ⊥ := hsa.compositeObj_ne_bot xStar
  have hstar_top : compositeObj f φ xStar ≠ ⊤ := compositeObj_ne_top_iff.2 haux.2.1
  have hcoe : Tendsto (fun k ↦ ((compositeObj f φ (tr.x k)).toReal : EReal)) atTop
      (𝓝 ((compositeObj f φ xStar).toReal : EReal)) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · induction a with
      | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
      | top => exact False.elim (not_top_lt ha)
      | coe r =>
        rw [EReal.coe_lt_coe_iff] at ha
        exact (haux.2.2.2.1.eventually (Ioi_mem_nhds ha)).mono fun _ hk ↦ EReal.coe_lt_coe_iff.2 hk
    · induction b with
      | bot => exact False.elim (not_lt_bot hb)
      | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
      | coe s =>
        rw [gt_iff_lt, EReal.coe_lt_coe_iff] at hb
        exact (haux.2.2.2.1.eventually (Iio_mem_nhds hb)).mono fun _ hk ↦ EReal.coe_lt_coe_iff.2 hk
  rw [EReal.coe_toReal hstar_top hstar_bot] at hcoe
  refine hcoe.congr fun k ↦ ?_
  exact EReal.coe_toReal (compositeObj_ne_top hsa hprm htr k) (compositeObj_ne_bot hsa k)

/-- Monotone convergence of reference values at an accumulation point `xStar`: `tr.rVal` decreases
monotonically (`Antitone`) to `(compositeObj f φ xStar).toReal`. -/
theorem globConv_tendsto_rVal (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    Antitone tr.rVal ∧ Tendsto tr.rVal atTop (𝓝 (compositeObj f φ xStar).toReal) :=
  ⟨rVal_antitone hprm htr, (globConv_aux hsa hprm htr hxStar).2.2.2.2⟩

/-- Subsequential global convergence under `IsStandingAssumption`: at any accumulation point
`xStar`, `xStar` is M-stationary for `ψ`, `(compositeObj f φ (tr.x k)).toReal →
(compositeObj f φ xStar).toReal`, and `tr.rVal` decreases monotonically to
`(compositeObj f φ xStar).toReal`. -/
theorem globConv (hsa : IsStandingAssumption f φ)
    (hprm : IsNonmonotoneProxGradParams φ prm) (htr : IsNonmonotoneProxGradSeq f φ prm tr)
    {xStar : X} (hxStar : MapClusterPt xStar atTop tr.x) :
    IsMStationary (compositeObj f φ) xStar ∧
      Tendsto (fun k ↦ (compositeObj f φ (tr.x k)).toReal) atTop
        (𝓝 (compositeObj f φ xStar).toReal) ∧
      Antitone tr.rVal ∧
      Tendsto tr.rVal atTop (𝓝 (compositeObj f φ xStar).toReal) :=
  let haux := globConv_aux hsa hprm htr hxStar
  ⟨haux.2.2.1, haux.2.2.2.1, rVal_antitone hprm htr, haux.2.2.2.2⟩

end StepsizeLowerBoundAndGlobConv

end Papers.arxiv_2411_12376
