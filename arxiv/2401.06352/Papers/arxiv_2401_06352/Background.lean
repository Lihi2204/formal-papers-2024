module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Liu, Chris Manzie, Peter M. Dower,
   "A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable Sets for
   Linear Time-Varying Systems", arXiv:2401.06352 (v2), https://arxiv.org/abs/2401.06352, DOI:
   https://doi.org/10.1109/TAC.2024.3512619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.ControlMayerComparison
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 2: Hamilton–Jacobi–Bellman Reachability and Viscosity Solution Foundations

This module formalizes Section 2 (`text/background.tex`) of Vincent Liu, Chris Manzie, and
Peter M. Dower, *A Hamilton-Jacobi-Bellman Approach to Ellipsoidal Approximations of Reachable
Sets for Linear Time-Varying Systems*, `arXiv:2401.06352v2`. All results are proved on the
canonical `PaperLib` carriers (`Dynamics.*` and `VariationalAnalysis.*`) under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2401.06352».hasConvexVelocitySetOn_controlAffine_euclidean`: Remark 1 (convexity
  of the velocity set for control-affine systems over convex control sets `U`).
* `Papers.«arxiv-2401.06352».hjb_eq_for_brs`: Theorem 1 (unique continuous viscosity solution
  `Dynamics.controlMayerValue` and zero-sublevel characterization of
  `Dynamics.backwardReachableSet`).
* `Papers.«arxiv-2401.06352».frs_eq_brs_reversed`: Lemma 1 (forward reachable sets via the
  time-reversed backward reachable set).
* `Papers.«arxiv-2401.06352».spacetimeFrechetSubdiff`,
  `Papers.«arxiv-2401.06352».spacetimeFrechetSuperdiff`: Definition 4 (Fréchet subdifferential and
  superdifferential on `WithLp 2 (ℝ × H)` via `EReal` `liminf`/`limsup`).
* `Papers.«arxiv-2401.06352».mem_spacetimeFrechetSubdiff_iff_exists_contDiff`,
  `Papers.«arxiv-2401.06352».mem_spacetimeFrechetSuperdiff_iff_exists_contDiff`: Lemma 2 (`C¹`
  touching-from-below / touching-from-above variational characterizations).
* `Papers.«arxiv-2401.06352».eq_of_mem_spacetimeFrechetSubdiff_of_mem_spacetimeFrechetSuperdiff`:
  uniqueness when both Fréchet subdifferential and superdifferential are nonempty
  (Cannarsa–Sinestrari Proposition 3.1.5, used in Section 3).
* `Papers.«arxiv-2401.06352».global_hjb_comparison`: Theorem 2 (global Crandall–Lions comparison on
  `closure ((0, T) ×ˢ univ)` for the backward HJB equation).

## Source correspondence

- `assumption: background: flow field conditions`: `Dynamics.IsControlFlowFieldOn`.
- `assumption: background: convex flow field`: `Dynamics.HasConvexVelocitySetOn`.
- `remark: background: convexity of control affine systems`:
  `hasConvexVelocitySetOn_controlAffine_euclidean`.
- `def: background: BRS`: `Dynamics.backwardReachableSet`.
- `theorem: background: HJB equation for BRS`: `hjb_eq_for_brs`.
- `def: background: FRS`: `Dynamics.forwardReachableSet`.
- `lemma: background: FRS from BRS`: `frs_eq_brs_reversed`.
- `def: background: visc supersolution and subsolution`:
  `Dynamics.IsBackwardHJBViscositySupersolOn`, `Dynamics.IsBackwardHJBViscositySubsolOn`,
  `Dynamics.IsBackwardHJBViscositySolOn`.
- `def: background: reg subdifferentials and superdifferentials`:
  `spacetimeFrechetSubdiff`, `spacetimeFrechetSuperdiff`.
- `lemma: background: variational description of sub and superdifferentials`:
  `mem_spacetimeFrechetSubdiff_iff_exists_contDiff`,
  `mem_spacetimeFrechetSuperdiff_iff_exists_contDiff`.
- `theorem: background: global comparison result`: `global_hjb_comparison`.

## Formalization notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2401_06352

open Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace Topology

/-! ### 2.1. HJB Reachability Analysis -/

section HJBReachability

/-- **Remark 1** (`remark: background: convexity of control affine systems`): any control-affine
system `f s x u = f₁ s x + F₂ s x u` with linear control matrix/operator `F₂ s x` and convex
control set `U` satisfies Assumption 2 (`Dynamics.HasConvexVelocitySetOn`). -/
theorem hasConvexVelocitySetOn_controlAffine_euclidean
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f₁ : ℝ → H → H} {F₂ : ℝ → H → (V →ₗ[ℝ] H)} {U : Set V} {T : ℝ}
    (hU : Convex ℝ U) :
    Dynamics.HasConvexVelocitySetOn (fun s x u ↦ f₁ s x + F₂ s x u) U 0 T :=
  Dynamics.hasConvexVelocitySetOn_controlAffine hU

/-- **Theorem 1** (`theorem: background: HJB equation for BRS`): under Assumptions 1 and 2 with
compact nonempty control set `U` and continuous terminal function `g : H → ℝ` defining
`X = {x | g x ≤ 0}`, the Mayer value function `v = Dynamics.controlMayerValue f U T g` is the
unique continuous viscosity solution to the backward HJB Cauchy problem on `(0, T) ×ˢ Set.univ`
with terminal condition `v T x = g x`, and for every `t ∈ [0, T]`,
`Dynamics.backwardReachableSet f U t T {x | g x ≤ 0} = {x | v t x ≤ 0}`. -/
theorem hjb_eq_for_brs
    {H U₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    (hconv : Dynamics.HasConvexVelocitySetOn f U 0 T)
    {g : H → ℝ} (hg : Continuous g) :
    let v := Dynamics.controlMayerValue f U T g
    ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : H, v T x = g x) ∧
      Dynamics.IsBackwardHJBViscositySolOn (Dynamics.mayerHamiltonian f U)
        (Ioo 0 T ×ˢ Set.univ) v ∧
      (∀ w : ℝ → H → ℝ,
        ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ Set.univ) →
        Dynamics.IsBackwardHJBViscositySolOn (Dynamics.mayerHamiltonian f U)
          (Ioo 0 T ×ˢ Set.univ) w →
        (∀ x : H, w T x = g x) →
        ∀ t ∈ Icc 0 T, ∀ x : H, w t x = v t x) ∧
      (∀ t ∈ Icc 0 T,
        Dynamics.backwardReachableSet f U t T {x | g x ≤ 0} = {x | v t x ≤ 0}) := by
  refine ⟨Dynamics.continuousOn_controlMayerValue hf hU_comp hU_ne hg,
    Dynamics.controlMayerValue_terminal f hU_ne T g,
    Dynamics.isBackwardHJBViscositySolOn_controlMayerValue hf hU_comp hU_ne hg,
    fun w hw_cont hw_sol hw_term ↦
      Dynamics.eq_controlMayerValue_of_isBackwardHJBViscositySolOn
        hf hU_comp hU_ne hg hw_cont hw_sol hw_term,
    fun t ht ↦ ?_⟩
  exact Dynamics.backwardReachableSet_eq_sublevel_controlMayerValue
    (hf.mono ht.1 ht.2 le_rfl) hU_comp hU_ne (hconv.mono ht.1 le_rfl) hg

/-- **Lemma 1** (`lemma: background: FRS from BRS`): for every `t ∈ [0, T]`, the forwards
reachable set `Dynamics.forwardReachableSet f U t T X` coincides with the backwards reachable set
of the time-reversed system `fun s y u ↦ -f (t + T - s) y u` on `[t, T]`. -/
theorem frs_eq_brs_reversed
    {E U₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace U₀] [TopologicalSpace.PseudoMetrizableSpace U₀]
    {f : ℝ → E → U₀ → E} {U : Set U₀} {t T Lf : ℝ}
    (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf) (hU_comp : IsCompact U)
    (ht : t ∈ Icc 0 T) (X : Set E) :
    Dynamics.forwardReachableSet f U t T X =
      Dynamics.backwardReachableSet (fun s y u ↦ -f (t + T - s) y u) U t T X :=
  Dynamics.forwardReachableSet_eq_backwardReachableSet_reverse
    (hf.mono ht.1 ht.2 le_rfl) hU_comp X

end HJBReachability

/-! ### 2.2. Fréchet Subdifferentials, Superdifferentials, and Global Comparison -/

section SubdifferentialsAndComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Definition 4** (Fréchet subdifferential in space-time,
`def: background: reg subdifferentials and superdifferentials`): the set of space-time vectors
`p ∈ WithLp 2 (ℝ × H)` with `liminf_{(t, x) → (t₀, x₀)} (v(t, x) - v(t₀, x₀) -
⟪p, (t, x) - (t₀, x₀)⟫) / ‖(t, x) - (t₀, x₀)‖ ≥ 0`. -/
noncomputable def spacetimeFrechetSubdiff (v : ℝ → H → ℝ) (t₀ : ℝ) (x₀ : H) :
    Set (WithLp 2 (ℝ × H)) :=
  {p | (0 : EReal) ≤
    Filter.liminf
      (fun q : WithLp 2 (ℝ × H) ↦
        (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
          ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
          ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
      (𝓝[≠] (WithLp.toLp 2 (t₀, x₀)))}

/-- Definitional unfolding of `spacetimeFrechetSubdiff`. -/
theorem spacetimeFrechetSubdiff_def (v : ℝ → H → ℝ) (t₀ : ℝ) (x₀ : H) :
    spacetimeFrechetSubdiff v t₀ x₀ =
      {p | (0 : EReal) ≤
        Filter.liminf
          (fun q : WithLp 2 (ℝ × H) ↦
            (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
              ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
              ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
          (𝓝[≠] (WithLp.toLp 2 (t₀, x₀)))} := by
  rfl

@[simp, grind =]
theorem mem_spacetimeFrechetSubdiff_iff {v : ℝ → H → ℝ} {t₀ : ℝ} {x₀ : H}
    {p : WithLp 2 (ℝ × H)} :
    p ∈ spacetimeFrechetSubdiff v t₀ x₀ ↔
      (0 : EReal) ≤
        Filter.liminf
          (fun q : WithLp 2 (ℝ × H) ↦
            (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
              ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
              ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
          (𝓝[≠] (WithLp.toLp 2 (t₀, x₀))) := by
  rfl

/-- **Definition 4** (Fréchet superdifferential in space-time,
`def: background: reg subdifferentials and superdifferentials`): the set of space-time vectors
`p ∈ WithLp 2 (ℝ × H)` with `limsup_{(t, x) → (t₀, x₀)} (v(t, x) - v(t₀, x₀) -
⟪p, (t, x) - (t₀, x₀)⟫) / ‖(t, x) - (t₀, x₀)‖ ≤ 0`. -/
noncomputable def spacetimeFrechetSuperdiff (v : ℝ → H → ℝ) (t₀ : ℝ) (x₀ : H) :
    Set (WithLp 2 (ℝ × H)) :=
  {p |
    Filter.limsup
      (fun q : WithLp 2 (ℝ × H) ↦
        (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
          ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
          ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
      (𝓝[≠] (WithLp.toLp 2 (t₀, x₀))) ≤ (0 : EReal)}

/-- Definitional unfolding of `spacetimeFrechetSuperdiff`. -/
theorem spacetimeFrechetSuperdiff_def (v : ℝ → H → ℝ) (t₀ : ℝ) (x₀ : H) :
    spacetimeFrechetSuperdiff v t₀ x₀ =
      {p |
        Filter.limsup
          (fun q : WithLp 2 (ℝ × H) ↦
            (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
              ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
              ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
          (𝓝[≠] (WithLp.toLp 2 (t₀, x₀))) ≤ (0 : EReal)} := by
  rfl

@[simp, grind =]
theorem mem_spacetimeFrechetSuperdiff_iff {v : ℝ → H → ℝ} {t₀ : ℝ} {x₀ : H}
    {p : WithLp 2 (ℝ × H)} :
    p ∈ spacetimeFrechetSuperdiff v t₀ x₀ ↔
      Filter.limsup
        (fun q : WithLp 2 (ℝ × H) ↦
          (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
            ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
            ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
        (𝓝[≠] (WithLp.toLp 2 (t₀, x₀))) ≤ (0 : EReal) := by
  rfl

private lemma diffQuot_neg (v : ℝ → H → ℝ) (t₀ : ℝ) (x₀ : H)
    (p q : WithLp 2 (ℝ × H)) :
    ((((-v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - -v t₀ x₀ -
      ⟪-p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
      ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal)) =
      -((((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
        ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
        ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal)) := by
  rw [← EReal.coe_neg]
  congr 1
  rw [inner_neg_left]
  ring

/-- `p ∈ D^+ v(t₀, x₀)` if and only if `-p ∈ D^- (-v)(t₀, x₀)`. -/
theorem mem_spacetimeFrechetSuperdiff_iff_neg_mem_subdiff {v : ℝ → H → ℝ} {t₀ : ℝ} {x₀ : H}
    {p : WithLp 2 (ℝ × H)} :
    p ∈ spacetimeFrechetSuperdiff v t₀ x₀ ↔
      -p ∈ spacetimeFrechetSubdiff (fun t x ↦ -v t x) t₀ x₀ := by
  rw [mem_spacetimeFrechetSuperdiff_iff, mem_spacetimeFrechetSubdiff_iff]
  let quot : WithLp 2 (ℝ × H) → EReal := fun q ↦
    (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
      ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) / ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal)
  let quotNeg : WithLp 2 (ℝ × H) → EReal := fun q ↦
    ((((-v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - -v t₀ x₀ -
      ⟪-p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) / ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
  have hconv : Filter.limsup quot (𝓝[≠] (WithLp.toLp 2 (t₀, x₀))) ≤ 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝[≠] (WithLp.toLp 2 (t₀, x₀)), quot q ≤ (ε : EReal) := by
    rw [Filter.limsup_le_iff]
    constructor
    · intro h ε hε
      exact (h (ε : EReal) (by exact_mod_cast hε)).mono fun q hq ↦ hq.le
    · intro h y hy
      cases y using EReal.rec with
      | bot => exact absurd hy not_lt_bot
      | top => exact Eventually.of_forall fun q ↦ EReal.coe_lt_top _
      | coe r =>
        have hr : 0 < r := by exact_mod_cast hy
        refine (h (r / 2) (half_pos hr)).mono fun q hq ↦ ?_
        exact hq.trans_lt (by exact_mod_cast half_lt_self hr)
  have hconv' : 0 ≤ Filter.liminf quotNeg (𝓝[≠] (WithLp.toLp 2 (t₀, x₀))) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝[≠] (WithLp.toLp 2 (t₀, x₀)),
        ((-ε : ℝ) : EReal) ≤ quotNeg q := by
    rw [Filter.le_liminf_iff]
    constructor
    · intro h ε hε
      exact (h ((-ε : ℝ) : EReal) (by exact_mod_cast neg_lt_zero.mpr hε)).mono fun q hq ↦ hq.le
    · intro h y hy
      cases y using EReal.rec with
      | bot => exact Eventually.of_forall fun q ↦ EReal.bot_lt_coe _
      | top => exact absurd hy not_top_lt
      | coe r =>
        have hr : r < 0 := by exact_mod_cast hy
        refine (h ((-r) / 2) (half_pos (neg_pos.mpr hr))).mono fun q hq ↦ ?_
        have hlt : (r : EReal) < ((-((-r) / 2) : ℝ) : EReal) := by
          exact_mod_cast (by linarith : r < -((-r) / 2))
        exact hlt.trans_le hq
  change Filter.limsup quot _ ≤ 0 ↔ 0 ≤ Filter.liminf quotNeg _
  rw [hconv, hconv']
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun q ↦ ?_)
  have hqn : quotNeg q = -quot q := diffQuot_neg v t₀ x₀ p q
  rw [hqn, EReal.coe_neg]
  exact EReal.neg_le_neg_iff.symm

/-- Equivalence between `spacetimeFrechetSubdiff v t₀ x₀` and
`VariationalAnalysis.innerFrechetSubdiff` on `WithLp 2 (ℝ × H)`. -/
theorem mem_spacetimeFrechetSubdiff_iff_mem_innerFrechetSubdiff
    {v : ℝ → H → ℝ} {t₀ : ℝ} {x₀ : H} {p : WithLp 2 (ℝ × H)} :
    p ∈ spacetimeFrechetSubdiff v t₀ x₀ ↔
      p ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun q : WithLp 2 (ℝ × H) ↦ (v (WithLp.ofLp q).1 (WithLp.ofLp q).2 : EReal))
        (WithLp.toLp 2 (t₀, x₀)) := by
  let vLp : WithLp 2 (ℝ × H) → ℝ := fun q ↦ v (WithLp.ofLp q).1 (WithLp.ofLp q).2
  let q₀ : WithLp 2 (ℝ × H) := WithLp.toLp 2 (t₀, x₀)
  rw [mem_spacetimeFrechetSubdiff_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  have hsub_iff : (0 : EReal) ≤
        Filter.liminf
          (fun q : WithLp 2 (ℝ × H) ↦
            (((v (WithLp.ofLp q).1 (WithLp.ofLp q).2 - v t₀ x₀ -
              ⟪p, q - WithLp.toLp 2 (t₀, x₀)⟫_ℝ) /
              ‖q - WithLp.toLp 2 (t₀, x₀)‖ : ℝ) : EReal))
          (𝓝[≠] q₀) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 q₀, vLp q₀ + ⟪p, q - q₀⟫_ℝ - ε * ‖q - q₀‖ ≤ vLp q := by
    rw [Filter.le_liminf_iff]
    constructor
    · intro h ε hε
      have hev := h ((-ε : ℝ) : EReal) (by exact_mod_cast neg_lt_zero.mpr hε)
      rw [eventually_nhdsWithin_iff] at hev
      refine hev.mono fun q hq ↦ ?_
      rcases eq_or_ne q q₀ with rfl | hne
      · simp
      · have hgt := hq hne
        rw [EReal.coe_lt_coe_iff] at hgt
        have hpos : 0 < ‖q - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hmul := (lt_div_iff₀ hpos).mp hgt
        change -ε * ‖q - q₀‖ < vLp q - vLp q₀ - ⟪p, q - q₀⟫_ℝ at hmul
        linarith
    · intro h y hy
      cases y using EReal.rec with
      | bot => exact Eventually.of_forall fun q ↦ EReal.bot_lt_coe _
      | top => exact absurd hy not_top_lt
      | coe r =>
        have hr : r < 0 := by exact_mod_cast hy
        have hε : 0 < (-r) / 2 := half_pos (neg_pos.mpr hr)
        rw [eventually_nhdsWithin_iff]
        refine (h ((-r) / 2) hε).mono fun q hq hne ↦ ?_
        have hpos : 0 < ‖q - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hdiv : -((-r) / 2) ≤ (vLp q - vLp q₀ - ⟪p, q - q₀⟫_ℝ) / ‖q - q₀‖ :=
          (le_div_iff₀ hpos).mpr (by linarith)
        have hlt : r < (vLp q - vLp q₀ - ⟪p, q - q₀⟫_ℝ) / ‖q - q₀‖ := by linarith
        simpa only [EReal.coe_lt_coe_iff] using hlt
  rw [hsub_iff]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun q ↦ ?_)
  simp [vLp, q₀, innerSL_apply_apply]

private lemma deriv_gradient_lp_eq_of_hasFDerivAt [CompleteSpace H] {ξ : ℝ × H → ℝ}
    {L : WithLp 2 (ℝ × H) →L[ℝ] ℝ} {t₀ : ℝ} {x₀ : H} {p : WithLp 2 (ℝ × H)}
    (hξ : HasFDerivAt (fun w : WithLp 2 (ℝ × H) ↦ ξ (WithLp.ofLp w)) L
      (WithLp.toLp 2 (t₀, x₀)))
    (hL : L = innerSL ℝ p) :
    WithLp.toLp 2 (deriv (fun τ ↦ ξ (τ, x₀)) t₀, gradient (fun x ↦ ξ (t₀, x)) x₀) = p := by
  let e : WithLp 2 (ℝ × H) ≃L[ℝ] ℝ × H := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H
  have hξ_prod : HasFDerivAt ξ (L.comp (e.symm : (ℝ × H) →L[ℝ] WithLp 2 (ℝ × H))) (t₀, x₀) := by
    have hcomp := hξ.comp (t₀, x₀) e.symm.hasFDerivAt
    simpa [Function.comp_def, e] using hcomp
  have ht : deriv (fun τ ↦ ξ (τ, x₀)) t₀ = (WithLp.ofLp p).1 := by
    have hline : HasDerivAt (fun τ : ℝ ↦ (τ, x₀)) ((1 : ℝ), (0 : H)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    have hd : deriv (fun τ ↦ ξ (τ, x₀)) t₀ = (L.comp (e.symm : (ℝ × H) →L[ℝ] WithLp 2 (ℝ × H)))
        ((1 : ℝ), (0 : H)) :=
      (hξ_prod.comp_hasDerivAt t₀ hline).deriv
    rw [hd, ContinuousLinearMap.comp_apply, hL, innerSL_apply_apply, WithLp.prod_inner_apply]
    simp [e]
  have hx : gradient (fun x ↦ ξ (t₀, x)) x₀ = (WithLp.ofLp p).2 := by
    have hline : HasFDerivAt (fun x : H ↦ (t₀, x)) (ContinuousLinearMap.inr ℝ ℝ H) x₀ := by
      have h1 : HasFDerivAt (fun _ : H ↦ t₀) (0 : H →L[ℝ] ℝ) x₀ := hasFDerivAt_const t₀ x₀
      have h2 : HasFDerivAt (fun x : H ↦ x) (ContinuousLinearMap.id ℝ H) x₀ := hasFDerivAt_id x₀
      convert h1.prodMk h2 using 1
      ext x <;> simp
    have hf : fderiv ℝ (fun x ↦ ξ (t₀, x)) x₀ = innerSL ℝ (WithLp.ofLp p).2 := by
      rw [show (fun x ↦ ξ (t₀, x)) = ξ ∘ (fun x ↦ (t₀, x)) from rfl,
        (hξ_prod.comp x₀ hline).fderiv]
      ext v
      simp [e, hL, innerSL_apply_apply, WithLp.prod_inner_apply]
    have hdual : (InnerProductSpace.toDual ℝ H).symm (innerSL ℝ (WithLp.ofLp p).2) =
        (WithLp.ofLp p).2 := by
      rw [show innerSL ℝ (WithLp.ofLp p).2 = InnerProductSpace.toDual ℝ H (WithLp.ofLp p).2
        from rfl, LinearIsometryEquiv.symm_apply_apply]
    simpa [gradient, hf] using hdual
  apply WithLp.ofLp_injective
  ext <;> simp [ht, hx]

/-- **Lemma 2 (subdifferential part)**
(`lemma: background: variational description of sub and superdifferentials`):
for open `Ω : Set (ℝ × H)` and `(t₀, x₀) ∈ Ω`, `p ∈ D^- v(t₀, x₀)` if and only if there exists
`ξ : ℝ × H → ℝ` with `ContDiffOn ℝ 1 ξ Ω`, `(ξ_t(t₀, x₀), ∇ξ(t₀, x₀)) = p`, and `v - ξ` attaining
a local minimum on `Ω` at `(t₀, x₀)`. -/
theorem mem_spacetimeFrechetSubdiff_iff_exists_contDiff [CompleteSpace H]
    {v : ℝ → H → ℝ} {Ω : Set (ℝ × H)} (hΩ : IsOpen Ω)
    {t₀ : ℝ} {x₀ : H} (hp₀ : (t₀, x₀) ∈ Ω) (p : WithLp 2 (ℝ × H)) :
    p ∈ spacetimeFrechetSubdiff v t₀ x₀ ↔
      ∃ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω ∧
        WithLp.toLp 2 (deriv (fun τ ↦ ξ (τ, x₀)) t₀, gradient (fun x ↦ ξ (t₀, x)) x₀) = p ∧
        IsLocalMinOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω (t₀, x₀) := by
  let e : WithLp 2 (ℝ × H) ≃L[ℝ] ℝ × H := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ H
  let vLp : WithLp 2 (ℝ × H) → EReal := fun w ↦ (v (WithLp.ofLp w).1 (WithLp.ofLp w).2 : EReal)
  let w₀ : WithLp 2 (ℝ × H) := WithLp.toLp 2 (t₀, x₀)
  rw [mem_spacetimeFrechetSubdiff_iff_mem_innerFrechetSubdiff]
  change p ∈ VariationalAnalysis.innerFrechetSubdiff vLp w₀ ↔ _
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_contDiff
    (f := vLp) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
  constructor
  · rintro ⟨U, h, hU, hh_c1, hh_eq, hh_grad, hh_le⟩
    let ξ : ℝ × H → ℝ := fun q ↦ h (e.symm q)
    refine ⟨ξ, (ContDiff.comp hh_c1 e.symm.contDiff).contDiffOn, ?_, ?_⟩
    · refine deriv_gradient_lp_eq_of_hasFDerivAt
        (L := InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H)) p) ?_ (by ext w; rfl)
      have hfd := hasGradientAt_iff_hasFDerivAt.mp hh_grad
      simpa [ξ, Function.comp_def, e] using hfd
    · have hpre : (fun q : ℝ × H ↦ e.symm q) ⁻¹' U ∈ 𝓝 (t₀, x₀) :=
        e.symm.continuous.continuousAt.preimage_mem_nhds hU
      change ∀ᶠ q in 𝓝[Ω] (t₀, x₀), v t₀ x₀ - ξ (t₀, x₀) ≤ v q.1 q.2 - ξ q
      filter_upwards [nhdsWithin_le_nhds hpre] with q hq
      have hle := EReal.coe_le_coe_iff.mp (hh_le (e.symm q) hq)
      simp only [EReal.toReal_coe, vLp, w₀] at hh_eq hle
      have hq_eq : e.symm q = WithLp.toLp 2 q :=
        WithLp.prodContinuousLinearEquiv_symm_apply 2 ℝ ℝ H q
      have h0_eq : e.symm (t₀, x₀) = WithLp.toLp 2 (t₀, x₀) :=
        WithLp.prodContinuousLinearEquiv_symm_apply 2 ℝ ℝ H (t₀, x₀)
      change v t₀ x₀ - h (e.symm (t₀, x₀)) ≤ v q.1 q.2 - h (e.symm q)
      rw [hq_eq, WithLp.ofLp_toLp] at hle
      rw [hq_eq, h0_eq]
      linarith
  · rintro ⟨ξ, hξ_c1, hgrad_p, hmin⟩
    have hξ_at : ContDiffAt ℝ 1 ξ (t₀, x₀) := hξ_c1.contDiffAt (hΩ.mem_nhds hp₀)
    have hmin_nhds : IsLocalMin (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) (t₀, x₀) :=
      hmin.filter_mono (nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hp₀)).ge
    have hξ_fd : HasFDerivAt ξ (fderiv ℝ ξ (t₀, x₀)) (t₀, x₀) :=
      (hξ_at.differentiableAt one_ne_zero).hasFDerivAt
    have hξ_lp : HasFDerivAt (fun w : WithLp 2 (ℝ × H) ↦ ξ (WithLp.ofLp w))
        ((fderiv ℝ ξ (t₀, x₀)).comp (e : WithLp 2 (ℝ × H) →L[ℝ] ℝ × H)) w₀ := by
      have hc := hξ_fd.comp w₀ e.hasFDerivAt
      simpa [Function.comp_def, e] using hc
    have hL_eq : (fderiv ℝ ξ (t₀, x₀)).comp (e : WithLp 2 (ℝ × H) →L[ℝ] ℝ × H) = innerSL ℝ p := by
      let q_deriv : WithLp 2 (ℝ × H) :=
        (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H))).symm
          ((fderiv ℝ ξ (t₀, x₀)).comp (e : WithLp 2 (ℝ × H) →L[ℝ] ℝ × H))
      have hq_eq : q_deriv = p := by
        rw [← hgrad_p]
        refine (deriv_gradient_lp_eq_of_hasFDerivAt hξ_lp ?_).symm
        ext w
        change _ = InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H)) q_deriv w
        simp [q_deriv]
      rw [← hq_eq]
      ext w
      change _ = InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × H)) q_deriv w
      simp [q_deriv]
    have hp_mem : p ∈ VariationalAnalysis.innerFrechetSubdiff vLp w₀ := by
      rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff,
        VariationalAnalysis.mem_frechetSubdiff_coe_iff]
      intro ε hε
      have hfd_p : HasFDerivAt (fun w : WithLp 2 (ℝ × H) ↦ ξ (WithLp.ofLp w)) (innerSL ℝ p) w₀ :=
        hL_eq ▸ hξ_lp
      have hmin_w : ∀ᶠ w in 𝓝 w₀, v t₀ x₀ - ξ (t₀, x₀) ≤
          v (WithLp.ofLp w).1 (WithLp.ofLp w).2 - ξ (WithLp.ofLp w) :=
        e.continuous.continuousAt.preimage_mem_nhds hmin_nhds
      filter_upwards [hmin_w, hfd_p.isLittleO.bound hε] with w hw_min hw_err
      rw [Real.norm_eq_abs] at hw_err
      have h_err1 := (abs_le.mp hw_err).1
      simp only [innerSL_apply_apply] at h_err1 ⊢
      change ξ (WithLp.ofLp w) - ξ (t₀, x₀) - ⟪p, w - w₀⟫_ℝ ≥ -(ε * ‖w - w₀‖) at h_err1
      change v t₀ x₀ - ξ (t₀, x₀) ≤ v (WithLp.ofLp w).1 (WithLp.ofLp w).2 - ξ (WithLp.ofLp w)
        at hw_min
      change v t₀ x₀ + ⟪p, w - w₀⟫_ℝ - ε * ‖w - w₀‖ ≤ v (WithLp.ofLp w).1 (WithLp.ofLp w).2
      linarith
    exact (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_contDiff
      (f := vLp) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp hp_mem

/-- **Lemma 2 (superdifferential part)**
(`lemma: background: variational description of sub and superdifferentials`):
for open `Ω : Set (ℝ × H)` and `(t₀, x₀) ∈ Ω`, `p ∈ D^+ v(t₀, x₀)` if and only if there exists
`ξ : ℝ × H → ℝ` with `ContDiffOn ℝ 1 ξ Ω`, `(ξ_t(t₀, x₀), ∇ξ(t₀, x₀)) = p`, and `v - ξ` attaining
a local maximum on `Ω` at `(t₀, x₀)`. -/
theorem mem_spacetimeFrechetSuperdiff_iff_exists_contDiff [CompleteSpace H]
    {v : ℝ → H → ℝ} {Ω : Set (ℝ × H)} (hΩ : IsOpen Ω)
    {t₀ : ℝ} {x₀ : H} (hp₀ : (t₀, x₀) ∈ Ω) (p : WithLp 2 (ℝ × H)) :
    p ∈ spacetimeFrechetSuperdiff v t₀ x₀ ↔
      ∃ ξ : ℝ × H → ℝ, ContDiffOn ℝ 1 ξ Ω ∧
        WithLp.toLp 2 (deriv (fun τ ↦ ξ (τ, x₀)) t₀, gradient (fun x ↦ ξ (t₀, x)) x₀) = p ∧
        IsLocalMaxOn (fun q : ℝ × H ↦ v q.1 q.2 - ξ q) Ω (t₀, x₀) := by
  rw [mem_spacetimeFrechetSuperdiff_iff_neg_mem_subdiff,
    mem_spacetimeFrechetSubdiff_iff_exists_contDiff hΩ hp₀ (-p)]
  constructor
  · rintro ⟨η, hη_c1, hη_p, hη_min⟩
    refine ⟨fun q ↦ -η q, ContDiffOn.neg hη_c1, ?_, ?_⟩
    · apply WithLp.ofLp_injective
      have h1 : deriv (fun τ ↦ -η (τ, x₀)) t₀ = -deriv (fun τ ↦ η (τ, x₀)) t₀ := deriv.neg
      have h2 : gradient (fun x ↦ -η (t₀, x)) x₀ = -gradient (fun x ↦ η (t₀, x)) x₀ := by
        simp [gradient]
      have hp1 : deriv (fun τ ↦ η (τ, x₀)) t₀ = -(WithLp.ofLp p).1 := by
        simpa using congrArg (fun z ↦ (WithLp.ofLp z).1) hη_p
      have hp2 : gradient (fun x ↦ η (t₀, x)) x₀ = -(WithLp.ofLp p).2 := by
        simpa using congrArg (fun z ↦ (WithLp.ofLp z).2) hη_p
      ext <;> simp [h1, h2, hp1, hp2]
    · change ∀ᶠ q in 𝓝[Ω] (t₀, x₀), v q.1 q.2 - -η q ≤ v t₀ x₀ - -η (t₀, x₀)
      filter_upwards [hη_min] with q hq
      change -v t₀ x₀ - η (t₀, x₀) ≤ -v q.1 q.2 - η q at hq
      linarith
  · rintro ⟨ξ, hξ_c1, hξ_p, hξ_max⟩
    refine ⟨fun q ↦ -ξ q, ContDiffOn.neg hξ_c1, ?_, ?_⟩
    · apply WithLp.ofLp_injective
      have h1 : deriv (fun τ ↦ -ξ (τ, x₀)) t₀ = -deriv (fun τ ↦ ξ (τ, x₀)) t₀ := deriv.neg
      have h2 : gradient (fun x ↦ -ξ (t₀, x)) x₀ = -gradient (fun x ↦ ξ (t₀, x)) x₀ := by
        simp [gradient]
      have hp1 : deriv (fun τ ↦ ξ (τ, x₀)) t₀ = (WithLp.ofLp p).1 := by
        simpa using congrArg (fun z ↦ (WithLp.ofLp z).1) hξ_p
      have hp2 : gradient (fun x ↦ ξ (t₀, x)) x₀ = (WithLp.ofLp p).2 := by
        simpa using congrArg (fun z ↦ (WithLp.ofLp z).2) hξ_p
      ext <;> simp [h1, h2, hp1, hp2]
    · change ∀ᶠ q in 𝓝[Ω] (t₀, x₀), -v t₀ x₀ - -ξ (t₀, x₀) ≤ -v q.1 q.2 - -ξ q
      filter_upwards [hξ_max] with q hq
      change v q.1 q.2 - ξ q ≤ v t₀ x₀ - ξ (t₀, x₀) at hq
      linarith

/-- **Cannarsa–Sinestrari Proposition 3.1.5**: if `p ∈ D^- v(t₀, x₀)` and `q ∈ D^+ v(t₀, x₀)`,
then `p = q`. Used in Lemmas 5 and 6 to show the Fréchet differentials collapse to `{0}` along the
truncation boundary. -/
theorem eq_of_mem_spacetimeFrechetSubdiff_of_mem_spacetimeFrechetSuperdiff
    {v : ℝ → H → ℝ} {t₀ : ℝ} {x₀ : H} {p q : WithLp 2 (ℝ × H)}
    (hp : p ∈ spacetimeFrechetSubdiff v t₀ x₀)
    (hq : q ∈ spacetimeFrechetSuperdiff v t₀ x₀) :
    p = q := by
  by_contra hne
  let d : WithLp 2 (ℝ × H) := p - q
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  rw [mem_spacetimeFrechetSubdiff_iff_mem_innerFrechetSubdiff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hp
  rw [mem_spacetimeFrechetSuperdiff_iff_neg_mem_subdiff,
    mem_spacetimeFrechetSubdiff_iff_mem_innerFrechetSubdiff,
    VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff] at hq
  let w₀ : WithLp 2 (ℝ × H) := WithLp.toLp 2 (t₀, x₀)
  have hbound : ∀ ε : ℝ, 0 < ε → ‖d‖ ≤ 2 * ε := by
    intro ε hε
    have hp_ev := hp ε hε
    have hq_ev := hq ε hε
    have ht_tend : Tendsto (fun h : ℝ ↦ w₀ + h • d) (𝓝[>] 0) (𝓝 w₀) := by
      have hcont : Continuous (fun h : ℝ ↦ w₀ + h • d) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have h0 : ContinuousAt (fun h : ℝ ↦ w₀ + h • d) 0 := hcont.continuousAt
      simpa only [zero_smul, add_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hev := (ht_tend.eventually (hp_ev.and hq_ev)).and self_mem_nhdsWithin
    obtain ⟨h, ⟨hhp, hhq⟩, hh_pos⟩ := hev.exists
    have hh0 : 0 < h := hh_pos
    have hdiff : w₀ + h • d - WithLp.toLp 2 (t₀, x₀) = h • d := by simp [w₀]
    simp only [innerSL_apply_apply, hdiff] at hhp hhq
    rw [norm_smul, Real.norm_of_nonneg hh0.le, inner_smul_right] at hhp
    rw [norm_smul, Real.norm_of_nonneg hh0.le, inner_neg_left, inner_smul_right] at hhq
    have hsum : h * ⟪d, d⟫_ℝ ≤ 2 * ε * (h * ‖d‖) := by
      have h1 : h * ⟪p, d⟫_ℝ - h * ⟪q, d⟫_ℝ = h * ⟪d, d⟫_ℝ := by
        rw [inner_sub_left]; ring
      linarith
    rw [real_inner_self_eq_norm_sq] at hsum
    have hmul : h * ‖d‖ * ‖d‖ ≤ h * ‖d‖ * (2 * ε) := by
      calc h * ‖d‖ * ‖d‖ = h * ‖d‖ ^ 2 := by ring
        _ ≤ 2 * ε * (h * ‖d‖) := hsum
        _ = h * ‖d‖ * (2 * ε) := by ring
    exact le_of_mul_le_mul_left hmul (mul_pos hh0 hd_pos)
  have hnorm_le_zero : ‖d‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    linarith [hbound (‖d‖ / 4) (by positivity)]
  exact absurd (le_antisymm hnorm_le_zero (norm_nonneg d)) hd_pos.ne'

/-- **Theorem 2** (`theorem: background: global comparison result`): for `0 < T`, any continuous
viscosity supersolution `v₁` and continuous viscosity subsolution `v₂` of the backward HJB equation
over `Ω = (0, T) ×ˢ Set.univ` satisfying `v₂ T x ≤ v₁ T x` for all `x : H` satisfy
`v₂ t x ≤ v₁ t x` for all `(t, x) ∈ closure Ω` (namely `Icc 0 T ×ˢ Set.univ`). -/
theorem global_hjb_comparison
    {U₀ : Type*} [FiniteDimensional ℝ H] [TopologicalSpace U₀]
    {f : ℝ → H → U₀ → H} {U : Set U₀} {T Lf : ℝ}
    (hT : 0 < T) (hf : Dynamics.IsControlFlowFieldOn f U 0 T Lf)
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty)
    {v₁ v₂ : ℝ → H → ℝ}
    (hv₁_cont : ContinuousOn (Function.uncurry v₁) (Icc 0 T ×ˢ Set.univ))
    (hv₂_cont : ContinuousOn (Function.uncurry v₂) (Icc 0 T ×ˢ Set.univ))
    (hv₁_super :
      Dynamics.IsBackwardHJBViscositySupersolOn (Dynamics.mayerHamiltonian f U)
        (Ioo 0 T ×ˢ Set.univ) v₁)
    (hv₂_sub :
      Dynamics.IsBackwardHJBViscositySubsolOn (Dynamics.mayerHamiltonian f U)
        (Ioo 0 T ×ˢ Set.univ) v₂)
    (hterm : ∀ x : H, v₂ T x ≤ v₁ T x) :
    ∀ p ∈ closure (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set H)), v₂ p.1 p.2 ≤ v₁ p.1 p.2 := by
  have hcl : closure (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set H)) = Icc 0 T ×ˢ Set.univ := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_univ]
  rw [hcl]
  intro p hp
  exact Dynamics.controlMayer_hjb_comparison hf hU_comp hU_ne hv₁_cont hv₂_cont
    hv₁_super hv₂_sub hterm p.1 hp.1 p.2

end SubdifferentialsAndComparison

end Papers.arxiv_2401_06352
