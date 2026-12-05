/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Problem Formulation, Regularity Assumptions, and Wirtinger Compositional Gradient

Formalizes Section II.A–C of
Pougkakiotis, Hashmi, and Kalogerias (`arXiv:2410.24154v1`):

1. **Two-stage stochastic problem**: second-stage objective `secondStageObj`, optimal value
   `secondStageVal`, solution set `secondStageArgMax`, first-stage objective `firstStageObj`,
   and two-stage optimal value `twoStageOptVal` on `EuclideanSpace ℝ (Fin S)` and
   `EuclideanSpace ℂ (Fin M_U)`.
2. **Measurable second-stage selection**: existence of Borel/product-measurable second-stage
   maximizers and distance-attaining maximizers via `TauCeti.exists_measurable_forall_mem`.
3. **Regularity assumptions**: `TwoStageAssumptions` (with open convex domain `U ⊇ Θ` and global
   channel Lipschitz bounds for unbounded Gaussian perturbations) and `LiteralTwoStageAssumptions`
   (matching the verbatim domain `Θ` in Assumption A).
4. **Wirtinger cogradient and compositional gradient (Lemma 1)**: `wirtingerCograd`, `compGrad`,
   the compositional gradient formula `hasGradientAt_compObj`, and the uniform Wirtinger cogradient
   bounds `exists_bound_wirtingerCograd` and `exists_bound_wirtingerCograd_literal`.

## Main declarations

- `ParamSpace`, `SignalSpace`, `secondStageObj`, `secondStageVal`, `secondStageArgMax`,
  `firstStageObj`, `twoStageOptVal`
- `secondStageArgMax_nonempty`, `isCompact_secondStageArgMax`,
  `exists_measurable_secondStageArgMax_near`
- `TwoStageAssumptions`, `LiteralTwoStageAssumptions`, `TwoStageAssumptions.toLiteral`
- `wirtingerCograd`, `channelJacRe`, `channelJacIm`, `compGrad`, `hasGradientAt_compObj`,
  `gradient_compObj`, `exists_bound_wirtingerCograd`, `exists_bound_wirtingerCograd_literal`

## Source correspondence

- `iZoSGA_TWC.tex:175-197` (`\eqref{eqn: two-stage problem}`, `\eqref{eqn: second-stage problem}`,
  `\eqref{eqn: first-stage problem}`): `secondStageObj`, `secondStageVal`, `secondStageArgMax`,
  `firstStageObj`, `twoStageOptVal`.
- `iZoSGA_TWC.tex:198-207` (`\label{assumption: two-stage problem}`, Assumption A):
  `TwoStageAssumptions`, `LiteralTwoStageAssumptions`.
- `iZoSGA_TWC.tex:213-226` (`\label{lemma: gradient of compositional}`, Lemma 1):
  `wirtingerCograd`, `compGrad`, `hasGradientAt_compObj`, `gradient_compObj`,
  `exists_bound_wirtingerCograd`, `exists_bound_wirtingerCograd_literal`.

## Formalization Notes

See `README.md#formalization-notes` and `DomainCounterexamples.lean` for boundary,
cross-Lipschitz, and Gaussian-tail counterexamples when conditions (A3)–(A4) are restricted
literally to `Θ`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2410_24154

/-! ### 1. Canonical Carriers and Two-Stage Problem Formulation -/

section ProblemFormulation

/-- Real parameter space `ℝ^S` equipped with the standard Euclidean inner product norm. -/
abbrev ParamSpace (S : ℕ) : Type := EuclideanSpace ℝ (Fin S)

/-- Complex beamforming and channel space `ℂ^{M_U}` equipped with the Hermitian inner product. -/
abbrev SignalSpace (M_U : ℕ) : Type := EuclideanSpace ℂ (Fin M_U)

variable {S M_U : ℕ} {Ω Ξ : Type*}

/-- Deterministic second-stage objective `G(W, θ, ω') = F(W, H(θ, ω'))`. -/
noncomputable def secondStageObj
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (W : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) : ℝ :=
  F W (H θ ω')

/-- Unfolding identity for `secondStageObj`. -/
theorem secondStageObj_def
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (W : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) :
    secondStageObj F H W θ ω' = F W (H θ ω') := by
  rw [secondStageObj]

/-- Evaluation lemma for `secondStageObj`. -/
@[simp]
theorem secondStageObj_apply
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (W : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) :
    secondStageObj F H W θ ω' = F W (H θ ω') := by
  rw [secondStageObj]

/-- Second-stage optimal value `sup_{W ∈ W_set} F(W, H(θ, ω'))` for a given `θ` and `ω'`. -/
noncomputable def secondStageVal
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : ℝ :=
  sSup ((fun W ↦ F W (H θ ω')) '' W_set)

/-- Unfolding identity for `secondStageVal`. -/
theorem secondStageVal_def
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) :
    secondStageVal F W_set H θ ω' = sSup ((fun W ↦ F W (H θ ω')) '' W_set) := by
  rw [secondStageVal]

/-- Second-stage optimal solution set `{W ∈ W_set | IsMaxOn (F · (H θ ω')) W_set W}`. -/
def secondStageArgMax
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : Set (SignalSpace M_U) :=
  {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H θ ω')) W_set W}

/-- Unfolding identity for `secondStageArgMax`. -/
theorem secondStageArgMax_def
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) :
    secondStageArgMax F W_set H θ ω' =
      {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H θ ω')) W_set W} := by
  rw [secondStageArgMax]

/-- Membership characterization for `secondStageArgMax`. -/
@[simp, grind =]
theorem mem_secondStageArgMax_iff
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W_set : Set (SignalSpace M_U)}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {θ : ParamSpace S} {ω' : Ω} {W : SignalSpace M_U} :
    W ∈ secondStageArgMax F W_set H θ ω' ↔
      W ∈ W_set ∧ IsMaxOn (fun W' ↦ F W' (H θ ω')) W_set W := by
  rw [secondStageArgMax_def]
  rfl

/-- First-stage expected objective `f(θ) = ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P`. -/
noncomputable def firstStageObj [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (θ : ParamSpace S) : ℝ :=
  ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P

/-- Unfolding identity for `firstStageObj`. -/
theorem firstStageObj_def [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (θ : ParamSpace S) :
    firstStageObj F W_set H P ω θ = ∫ ξ, secondStageVal F W_set H θ (ω ξ) ∂P := by
  rw [firstStageObj]

/-- Supremum `sup_{θ ∈ Θ} f(θ)` of the first-stage objective over `Θ`. -/
noncomputable def twoStageOptVal [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (Θ : Set (ParamSpace S))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) : ℝ :=
  sSup (firstStageObj F W_set H P ω '' Θ)

/-- Unfolding identity for `twoStageOptVal`. -/
theorem twoStageOptVal_def [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (Θ : Set (ParamSpace S))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) :
    twoStageOptVal F W_set Θ H P ω = sSup (firstStageObj F W_set H P ω '' Θ) := by
  rw [twoStageOptVal]

/-- Any second-stage maximizer attains `secondStageVal`. -/
theorem secondStageObj_eq_secondStageVal_of_mem
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W_set : Set (SignalSpace M_U)}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {θ : ParamSpace S} {ω' : Ω} {W : SignalSpace M_U}
    (hW : W ∈ secondStageArgMax F W_set H θ ω') :
    F W (H θ ω') = secondStageVal F W_set H θ ω' := by
  rw [secondStageVal_def]
  exact le_antisymm
    (le_csSup hW.2.bddAbove (Set.mem_image_of_mem _ hW.1))
    (csSup_le ⟨F W (H θ ω'), Set.mem_image_of_mem _ hW.1⟩
      (Set.forall_mem_image.2 fun W' hW' ↦ hW.2 hW'))

/-- Every feasible beamformer is bounded above in objective value by `secondStageVal` when
`secondStageArgMax` is nonempty. -/
theorem le_secondStageVal_of_mem
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W_set : Set (SignalSpace M_U)}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {θ : ParamSpace S} {ω' : Ω}
    (hne : (secondStageArgMax F W_set H θ ω').Nonempty)
    {W : SignalSpace M_U} (hW : W ∈ W_set) :
    F W (H θ ω') ≤ secondStageVal F W_set H θ ω' := by
  obtain ⟨Wstar, hWstar⟩ := hne
  rw [← secondStageObj_eq_secondStageVal_of_mem hWstar]
  exact hWstar.2 hW

/-- For compact nonempty `W_set` and continuous `F (·, H θ ω')`, `secondStageArgMax` is nonempty.
-/
theorem secondStageArgMax_nonempty
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W_set : Set (SignalSpace M_U)}
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {θ : ParamSpace S} {ω' : Ω}
    (hF_cont : Continuous (fun W ↦ F W (H θ ω'))) :
    (secondStageArgMax F W_set H θ ω').Nonempty := by
  obtain ⟨Wstar, hWstar_mem, hWstar_max⟩ :=
    hW_cpct.exists_isMaxOn hW_ne hF_cont.continuousOn
  exact ⟨Wstar, hWstar_mem, hWstar_max⟩

/-- For compact `W_set` and continuous `F (·, H θ ω')`, `secondStageArgMax` is compact. -/
theorem isCompact_secondStageArgMax
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W_set : Set (SignalSpace M_U)}
    (hW_cpct : IsCompact W_set)
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {θ : ParamSpace S} {ω' : Ω}
    (hF_cont : Continuous (fun W ↦ F W (H θ ω'))) :
    IsCompact (secondStageArgMax F W_set H θ ω') := by
  refine hW_cpct.of_isClosed_subset ?_ (fun _ h ↦ h.1)
  have heq : secondStageArgMax F W_set H θ ω' =
      W_set ∩ ⋂ W' ∈ W_set, {W : SignalSpace M_U | F W' (H θ ω') ≤ F W (H θ ω')} := by
    ext W
    simp [mem_secondStageArgMax_iff, isMaxOn_iff]
  rw [heq]
  exact hW_cpct.isClosed.inter (isClosed_biInter fun W' _ ↦
    isClosed_le continuous_const hF_cont)

/-- Joint continuity of `secondStageVal F W_set H θ ω'` in `z = H θ ω'` when `W_set` is nonempty
and compact and `F` is jointly continuous. -/
theorem continuous_sSup_image_of_isCompact
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    {W_set : Set (SignalSpace M_U)}
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set) :
    Continuous (fun z : SignalSpace M_U ↦ sSup ((fun W ↦ F W z) '' W_set)) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont_on : ContinuousOn (Function.uncurry F) (W_set ×ˢ Metric.closedBall z₀ 1) :=
    hF_cont.continuousOn
  have hunif : UniformContinuousOn (Function.uncurry F) (W_set ×ˢ Metric.closedBall z₀ 1) :=
    (hW_cpct.prod (isCompact_closedBall z₀ 1)).uniformContinuousOn_of_continuous hcont_on
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif ε hε
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun z hz ↦ ?_⟩
  have hz1 : z ∈ Metric.closedBall z₀ 1 :=
    Metric.mem_closedBall.2 (le_trans (le_of_lt hz) (min_le_right δ 1))
  have hz01 : z₀ ∈ Metric.closedBall z₀ 1 := Metric.mem_closedBall_self zero_le_one
  have hzδ : dist z z₀ < δ := lt_of_lt_of_le hz (min_le_left δ 1)
  have hpt : ∀ W ∈ W_set, |F W z - F W z₀| < ε := fun W hW ↦ by
    have hdist : dist (W, z) (W, z₀) < δ := by
      simpa [Prod.dist_eq, dist_self] using hzδ
    exact hδ (W, z) ⟨hW, hz1⟩ (W, z₀) ⟨hW, hz01⟩ hdist
  obtain ⟨W₁, hW₁, hmax₁⟩ :=
    hW_cpct.exists_isMaxOn hW_ne (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨W₀, hW₀, hmax₀⟩ :=
    hW_cpct.exists_isMaxOn hW_ne (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hs₁ : sSup ((fun W ↦ F W z) '' W_set) = F W₁ z :=
    le_antisymm (csSup_le ⟨F W₁ z, Set.mem_image_of_mem _ hW₁⟩
      (Set.forall_mem_image.2 fun W hW ↦ hmax₁ hW))
      (le_csSup hmax₁.bddAbove (Set.mem_image_of_mem _ hW₁))
  have hs₀ : sSup ((fun W ↦ F W z₀) '' W_set) = F W₀ z₀ :=
    le_antisymm (csSup_le ⟨F W₀ z₀, Set.mem_image_of_mem _ hW₀⟩
      (Set.forall_mem_image.2 fun W hW ↦ hmax₀ hW))
      (le_csSup hmax₀.bddAbove (Set.mem_image_of_mem _ hW₀))
  rw [hs₁, hs₀, Real.dist_eq, abs_lt]
  have h1 : F W₁ z - F W₀ z₀ < ε := by
    have hle : F W₁ z₀ ≤ F W₀ z₀ := hmax₀ hW₁
    have hab := (abs_lt.1 (hpt W₁ hW₁)).2
    linarith
  have h2 : -ε < F W₁ z - F W₀ z₀ := by
    have hle : F W₀ z ≤ F W₁ z := hmax₁ hW₀
    have hab := (abs_lt.1 (hpt W₀ hW₀)).1
    linarith
  exact ⟨h2, h1⟩

/-- **Measurable selection of second-stage maximizers near an oracle**: given measurable `H'`,
`Wtilde`, and `ε` such that `Metric.infDist (Wtilde x) (secondStageArgMax F W_set H' x) ≤ ε x`,
there exists a measurable selector `Wstar` with `Wstar x ∈ secondStageArgMax F W_set H' x` and
`‖Wtilde x - Wstar x‖ ≤ ε x` everywhere. -/
theorem exists_measurable_secondStageArgMax_near
    {α : Type*} [MeasurableSpace α]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    {W_set : Set (SignalSpace M_U)}
    (hW_ne : W_set.Nonempty) (hW_cpct : IsCompact W_set)
    {H' : α → SignalSpace M_U} (hH'_meas : Measurable H')
    {Wtilde : α → SignalSpace M_U} (hWtilde_meas : Measurable Wtilde)
    {ε : α → ℝ} (hε_meas : Measurable ε)
    (hdist : ∀ x, Metric.infDist (Wtilde x)
      {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H' x)) W_set W} ≤ ε x) :
    ∃ Wstar : α → SignalSpace M_U, Measurable Wstar ∧
      (∀ x, Wstar x ∈ {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H' x)) W_set W}) ∧
      (∀ x, ‖Wtilde x - Wstar x‖ ≤ ε x) := by
  let S : α → Set (SignalSpace M_U) := fun x ↦
    {W ∈ W_set | IsMaxOn (fun W' ↦ F W' (H' x)) W_set W}
  let Φ : α → Set (SignalSpace M_U) := fun x ↦
    {W ∈ S x | ‖Wtilde x - W‖ ≤ ε x}
  have hS_ne : ∀ x, (S x).Nonempty := fun x ↦
    hW_cpct.exists_isMaxOn hW_ne
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn |>.imp
      fun W hW ↦ ⟨hW.1, hW.2⟩
  have hS_cpct : ∀ x, IsCompact (S x) := fun x ↦ by
    refine hW_cpct.of_isClosed_subset ?_ (fun _ h ↦ h.1)
    have heq : S x = W_set ∩ ⋂ W' ∈ W_set,
        {W : SignalSpace M_U | F W' (H' x) ≤ F W (H' x)} := by
      ext W
      simp [S, isMaxOn_iff]
    rw [heq]
    exact hW_cpct.isClosed.inter (isClosed_biInter fun W' _ ↦
      isClosed_le continuous_const (hF_cont.comp (continuous_id.prodMk continuous_const)))
  have hΦ_ne : ∀ x, (Φ x).Nonempty := fun x ↦ by
    obtain ⟨Wstar, hWstar_mem, hWstar_dist⟩ :=
      (hS_cpct x).exists_infDist_eq_dist (hS_ne x) (Wtilde x)
    refine ⟨Wstar, hWstar_mem, ?_⟩
    rw [← dist_eq_norm, ← hWstar_dist]
    exact hdist x
  have hΦ_closed : ∀ x, IsClosed (Φ x) := fun x ↦
    (hS_cpct x).isClosed.inter
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const)
  have hΦ_effros : ∀ U : Set (SignalSpace M_U), IsOpen U →
      MeasurableSet {x | (Φ x ∩ U).Nonempty} := by
    intro U hU
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    let K : ℕ → ℕ → Set (SignalSpace M_U) := fun n m ↦
      C n ∩ compactCovering (SignalSpace M_U) m
    have hKc (n m : ℕ) : IsCompact (K n m) :=
      (isCompact_compactCovering (SignalSpace M_U) m).inter_left (hCc n)
    have heq : {x | (Φ x ∩ U).Nonempty} =
        ⋃ n : ℕ, ⋃ m : ℕ, {x | (Φ x ∩ K n m).Nonempty} := by
      ext x
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, ← Set.nonempty_iUnion,
        ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ, ← hCU]
    rw [heq]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun m ↦ ?_
    let A : Set (SignalSpace M_U × SignalSpace M_U × ℝ) :=
      {q | ∃ W ∈ W_set ∩ K n m,
        (∀ W' ∈ W_set, F W' q.1 ≤ F W q.1) ∧ ‖q.2.1 - W‖ ≤ q.2.2}
    have hA_closed : IsClosed A := by
      have hWK : IsCompact (W_set ∩ K n m) := hW_cpct.inter_right (hKc n m).isClosed
      have : CompactSpace ↥(W_set ∩ K n m) := isCompact_iff_compactSpace.1 hWK
      let B : Set ((SignalSpace M_U × SignalSpace M_U × ℝ) × ↥(W_set ∩ K n m)) :=
        {p | (∀ W' ∈ W_set, F W' p.1.1 ≤ F (p.2 : SignalSpace M_U) p.1.1) ∧
          ‖p.1.2.1 - (p.2 : SignalSpace M_U)‖ ≤ p.1.2.2}
      have hB_closed : IsClosed B := by
        have h1 : IsClosed {p : (SignalSpace M_U × SignalSpace M_U × ℝ) × ↥(W_set ∩ K n m) |
            ∀ W' ∈ W_set, F W' p.1.1 ≤ F (p.2 : SignalSpace M_U) p.1.1} := by
          have h1eq : {p : (SignalSpace M_U × SignalSpace M_U × ℝ) × ↥(W_set ∩ K n m) |
              ∀ W' ∈ W_set, F W' p.1.1 ≤ F (p.2 : SignalSpace M_U) p.1.1} =
              ⋂ W' ∈ W_set, {p | F W' p.1.1 ≤ F (p.2 : SignalSpace M_U) p.1.1} := by
            ext p; simp
          rw [h1eq]
          exact isClosed_biInter fun W' _ ↦
            isClosed_le (hF_cont.comp (continuous_const.prodMk continuous_fst.fst))
              (hF_cont.comp ((continuous_subtype_val.comp continuous_snd).prodMk
                continuous_fst.fst))
        have h2 : IsClosed {p : (SignalSpace M_U × SignalSpace M_U × ℝ) × ↥(W_set ∩ K n m) |
            ‖p.1.2.1 - (p.2 : SignalSpace M_U)‖ ≤ p.1.2.2} :=
          isClosed_le
            (continuous_fst.snd.fst.sub (continuous_subtype_val.comp continuous_snd)).norm
            continuous_fst.snd.snd
        exact h1.inter h2
      convert isClosedMap_fst_of_compactSpace _ hB_closed using 1
      ext q
      simp only [A, B, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right,
        exists_eq_right, Subtype.exists]
      tauto
    have hpre : {x | (Φ x ∩ K n m).Nonempty} =
        (fun x ↦ (H' x, Wtilde x, ε x)) ⁻¹' A := by
      ext x
      simp only [Φ, S, A, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff,
        Set.mem_preimage, isMaxOn_iff]
      tauto
    rw [hpre]
    exact hA_closed.measurableSet.preimage (hH'_meas.prodMk (hWtilde_meas.prodMk hε_meas))
  obtain ⟨Wstar, hWstar_meas, hWstar_mem⟩ :=
    TauCeti.exists_measurable_forall_mem hΦ_closed hΦ_ne hΦ_effros
  exact ⟨Wstar, hWstar_meas, fun x ↦ (hWstar_mem x).1, fun x ↦ (hWstar_mem x).2⟩

end ProblemFormulation

/-! ### 2. Regularity Assumptions -/

section Assumptions

/-- Standing regularity conditions for the two-stage stochastic optimization problem on an open
convex neighborhood `U ⊇ Θ` with global Lipschitz channel regularity on `ParamSpace S`:
- `F : SignalSpace M_U → SignalSpace M_U → ℝ` is twice continuously real-differentiable;
- `Θ` and `W_set` are nonempty and compact, and `Θ` is convex;
- `H(·, ω')` is `C^2` on `ParamSpace S`, `B_H`-bounded on `U`, and globally `L_{H,0}`-Lipschitz
  with `L_{H,1}`-Lipschitz Fréchet derivative on `ParamSpace S` almost surely;
- `secondStageVal` is `ρtilde`-weakly concave on `U` almost surely for a positive integrable
  random modulus `ρtilde`. -/
structure TwoStageAssumptions {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (Θ U : Set (ParamSpace S))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω)
    (B_H L_H0 L_H1 : ℝ) (ρtilde : Ω → ℝ) : Prop where
  /-- `F` is twice continuously real-differentiable on `SignalSpace M_U × SignalSpace M_U`. -/
  hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)
  /-- `Θ` is nonempty. -/
  hΘ_nonempty : Θ.Nonempty
  /-- `Θ` is compact. -/
  hΘ_compact : IsCompact Θ
  /-- `Θ` is convex. -/
  hΘ_convex : Convex ℝ Θ
  /-- Open convex neighborhood `U` containing `Θ` where channel boundedness and weak concavity
  hold. -/
  hΘ_subset : Θ ⊆ U
  /-- Openness of `U`. -/
  hU_open : IsOpen U
  /-- Convexity of `U`. -/
  hU_convex : Convex ℝ U
  /-- `W_set` is nonempty. -/
  hW_nonempty : W_set.Nonempty
  /-- `W_set` is compact. -/
  hW_compact : IsCompact W_set
  /-- Measurability of the state-of-nature random vector `ω`. -/
  hω_meas : Measurable ω
  /-- Measurability of the channel field `H θ` for each `θ`. -/
  hH_meas : ∀ θ, Measurable (H θ)
  /-- `H(·, ω(ξ))` is `B_H`-uniformly bounded on `U` for `P`-a.e. `ξ`. -/
  hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ U, ‖H θ (ω ξ)‖ ≤ B_H
  /-- `H(·, ω(ξ))` is twice continuously differentiable on `ParamSpace S` for `P`-a.e. `ξ`. -/
  hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ))
  /-- `H(·, ω(ξ))` is `L_{H,0}`-Lipschitz on `ParamSpace S` for `P`-a.e. `ξ`. -/
  hH_lip0 : ∀ᵐ ξ ∂P, LipschitzWith (Real.toNNReal L_H0) (fun θ ↦ H θ (ω ξ))
  /-- Nonnegativity of `L_{H,0}`. -/
  hL_H0_nonneg : 0 ≤ L_H0
  /-- `fderiv ℝ (H(·, ω(ξ)))` is `L_{H,1}`-Lipschitz on `ParamSpace S` for `P`-a.e. `ξ`. -/
  hH_lip1 : ∀ᵐ ξ ∂P, LipschitzWith (Real.toNNReal L_H1) (fderiv ℝ (fun θ ↦ H θ (ω ξ)))
  /-- Nonnegativity of `L_{H,1}`. -/
  hL_H1_nonneg : 0 ≤ L_H1
  /-- `ρtilde(ω(ξ)) > 0` for `P`-a.e. `ξ`. -/
  hρtilde_pos : ∀ᵐ ξ ∂P, 0 < ρtilde (ω ξ)
  /-- `ρtilde ∘ ω` is `P`-integrable. -/
  hρtilde_int : Integrable (fun ξ ↦ ρtilde (ω ξ)) P
  /-- `θ ↦ max_{W ∈ W_set} F(W, H(θ, ω(ξ)))` is `ρtilde(ω(ξ))`-weakly concave on `U`. -/
  h_weakConcave : ∀ᵐ ξ ∂P,
    NonsmoothOptimization.IsWeaklyConcaveOn (ρtilde (ω ξ)) U
      (fun θ ↦ secondStageVal F W_set H θ (ω ξ))

/-- Domain-restricted regularity conditions where channel boundedness, Lipschitz continuity,
Jacobian Lipschitz continuity, and second-stage weak concavity are required only on `Θ` itself. -/
structure LiteralTwoStageAssumptions {S M_U : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W_set : Set (SignalSpace M_U))
    (Θ : Set (ParamSpace S))
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω)
    (B_H L_H0 L_H1 : ℝ) (ρtilde : Ω → ℝ) : Prop where
  /-- `F` is twice continuously real-differentiable. -/
  hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)
  /-- `Θ` is nonempty. -/
  hΘ_nonempty : Θ.Nonempty
  /-- `Θ` is compact. -/
  hΘ_compact : IsCompact Θ
  /-- `Θ` is convex. -/
  hΘ_convex : Convex ℝ Θ
  /-- `W_set` is nonempty. -/
  hW_nonempty : W_set.Nonempty
  /-- `W_set` is compact. -/
  hW_compact : IsCompact W_set
  /-- Measurability of `ω`. -/
  hω_meas : Measurable ω
  /-- Measurability of `H θ`. -/
  hH_meas : ∀ θ, Measurable (H θ)
  /-- `H(·, ω(ξ))` is `B_H`-uniformly bounded on `Θ` for `P`-a.e. `ξ`. -/
  hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, ‖H θ (ω ξ)‖ ≤ B_H
  /-- `H(·, ω(ξ))` is `C^2` on `ParamSpace S` for `P`-a.e. `ξ`. -/
  hH_contDiff : ∀ᵐ ξ ∂P, ContDiff ℝ 2 (fun θ ↦ H θ (ω ξ))
  /-- `H(·, ω(ξ))` is `L_{H,0}`-Lipschitz on `Θ` for `P`-a.e. `ξ`. -/
  hH_lip0 : ∀ᵐ ξ ∂P, LipschitzOnWith (Real.toNNReal L_H0) (fun θ ↦ H θ (ω ξ)) Θ
  /-- Nonnegativity of `L_{H,0}`. -/
  hL_H0_nonneg : 0 ≤ L_H0
  /-- `fderiv ℝ (H(·, ω(ξ)))` is `L_{H,1}`-Lipschitz on `Θ` for `P`-a.e. `ξ`. -/
  hH_lip1 : ∀ᵐ ξ ∂P, LipschitzOnWith (Real.toNNReal L_H1) (fderiv ℝ (fun θ ↦ H θ (ω ξ))) Θ
  /-- Nonnegativity of `L_{H,1}`. -/
  hL_H1_nonneg : 0 ≤ L_H1
  /-- `ρtilde(ω(ξ)) > 0` for `P`-a.e. `ξ`. -/
  hρtilde_pos : ∀ᵐ ξ ∂P, 0 < ρtilde (ω ξ)
  /-- `ρtilde ∘ ω` is `P`-integrable. -/
  hρtilde_int : Integrable (fun ξ ↦ ρtilde (ω ξ)) P
  /-- `θ ↦ max_{W ∈ W_set} F(W, H(θ, ω(ξ)))` is `ρtilde(ω(ξ))`-weakly concave on `Θ`. -/
  h_weakConcave : ∀ᵐ ξ ∂P,
    NonsmoothOptimization.IsWeaklyConcaveOn (ρtilde (ω ξ)) Θ
      (fun θ ↦ secondStageVal F W_set H θ (ω ξ))

/-- Every `TwoStageAssumptions` instance restricts to `LiteralTwoStageAssumptions` on `Θ`. -/
theorem TwoStageAssumptions.toLiteral {S M_U : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω}
    {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (h : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde where
  hF_contDiff := h.hF_contDiff
  hΘ_nonempty := h.hΘ_nonempty
  hΘ_compact := h.hΘ_compact
  hΘ_convex := h.hΘ_convex
  hW_nonempty := h.hW_nonempty
  hW_compact := h.hW_compact
  hω_meas := h.hω_meas
  hH_meas := h.hH_meas
  hH_bound := h.hH_bound.mono fun _ hξ θ hθ ↦ hξ θ (h.hΘ_subset hθ)
  hH_contDiff := h.hH_contDiff
  hH_lip0 := h.hH_lip0.mono fun _ hξ ↦ hξ.lipschitzOnWith
  hL_H0_nonneg := h.hL_H0_nonneg
  hH_lip1 := h.hH_lip1.mono fun _ hξ ↦ hξ.lipschitzOnWith
  hL_H1_nonneg := h.hL_H1_nonneg
  hρtilde_pos := h.hρtilde_pos
  hρtilde_int := h.hρtilde_int
  h_weakConcave := h.h_weakConcave.mono fun _ hξ ↦ hξ.mono_set h.hΘ_subset h.hΘ_convex

end Assumptions

/-! ### 3. Wirtinger Cogradient and Compositional Gradient -/

section WirtingerCompositional

variable {S M_U : ℕ} {Ω Ξ : Type*}

/-- Real part vector `Re(v) ∈ ℝ^{M_U}` of a complex vector `v ∈ ℂ^{M_U}`. -/
noncomputable def reVec {M_U : ℕ} (v : SignalSpace M_U) : ParamSpace M_U :=
  WithLp.toLp 2 fun k : Fin M_U ↦ (v k).re

/-- Evaluation of `reVec` at coordinate `k`. -/
@[simp]
theorem reVec_apply {M_U : ℕ} (v : SignalSpace M_U) (k : Fin M_U) :
    reVec v k = (v k).re := by
  rw [reVec]

/-- Imaginary part vector `Im(v) ∈ ℝ^{M_U}` of a complex vector `v ∈ ℂ^{M_U}`. -/
noncomputable def imVec {M_U : ℕ} (v : SignalSpace M_U) : ParamSpace M_U :=
  WithLp.toLp 2 fun k : Fin M_U ↦ (v k).im

/-- Evaluation of `imVec` at coordinate `k`. -/
@[simp]
theorem imVec_apply {M_U : ℕ} (v : SignalSpace M_U) (k : Fin M_U) :
    imVec v k = (v k).im := by
  rw [imVec]

/-- Euclidean norm squared of a complex vector splits into real and imaginary parts. -/
theorem norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq {M_U : ℕ} (v : SignalSpace M_U) :
    ‖v‖ ^ 2 = ‖reVec v‖ ^ 2 + ‖imVec v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, reVec_apply, imVec_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Wirtinger cogradient `(∂^∘ / ∂z) F(W, z) ∈ ℂ^{M_U}` defined coordinatewise via
`TauCeti.wirtingerDeriv (fun w ↦ (F W w : ℂ)) z` on the standard orthonormal basis. -/
noncomputable def wirtingerCograd
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W z : SignalSpace M_U) : SignalSpace M_U :=
  WithLp.toLp 2 fun k : Fin M_U ↦
    TauCeti.wirtingerDeriv (fun w ↦ (F W w : ℂ)) z (EuclideanSpace.single k 1)

/-- Coordinate formula for `wirtingerCograd`. -/
@[simp]
theorem wirtingerCograd_apply
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (W z : SignalSpace M_U) (k : Fin M_U) :
    wirtingerCograd F W z k =
      TauCeti.wirtingerDeriv (fun w ↦ (F W w : ℂ)) z (EuclideanSpace.single k 1) := by
  rw [wirtingerCograd]

/-- Real Jacobian transpose `∇_θ Re(H(θ, ω')) ∈ ℝ^{S × M_U}` of the channel field. -/
noncomputable def channelJacRe
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : Matrix (Fin S) (Fin M_U) ℝ :=
  Matrix.of fun i k ↦ ((fderiv ℝ (fun θ' ↦ H θ' ω') θ (EuclideanSpace.single i 1)) k).re

/-- Entry formula for `channelJacRe`. -/
@[simp]
theorem channelJacRe_apply
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    channelJacRe H θ ω' i k =
      ((fderiv ℝ (fun θ' ↦ H θ' ω') θ (EuclideanSpace.single i 1)) k).re := by
  rw [channelJacRe]
  rfl

/-- Imaginary Jacobian transpose `∇_θ Im(H(θ, ω')) ∈ ℝ^{S × M_U}` of the channel field. -/
noncomputable def channelJacIm
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : Matrix (Fin S) (Fin M_U) ℝ :=
  Matrix.of fun i k ↦ ((fderiv ℝ (fun θ' ↦ H θ' ω') θ (EuclideanSpace.single i 1)) k).im

/-- Entry formula for `channelJacIm`. -/
@[simp]
theorem channelJacIm_apply
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    channelJacIm H θ ω' i k =
      ((fderiv ℝ (fun θ' ↦ H θ' ω') θ (EuclideanSpace.single i 1)) k).im := by
  rw [channelJacIm]
  rfl

/-- Compositional Wirtinger gradient
`2 ∇_θ Re(H(θ, ω')) Re(∂^∘_z F(W, z))^⊤ + 2 ∇_θ Im(H(θ, ω')) Re(j ∂^∘_z F(W, z))^⊤`. -/
noncomputable def compGrad
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (W : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) : ParamSpace S :=
  let c := wirtingerCograd F W (H θ ω')
  WithLp.toLp 2 <|
    (2 : ℝ) • ((channelJacRe H θ ω').mulVec (reVec c).ofLp +
      (channelJacIm H θ ω').mulVec (reVec (I • c)).ofLp)

/-- Coordinate formula for `compGrad`. -/
theorem compGrad_apply
    (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U)
    (W : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) (i : Fin S) :
    compGrad F H W θ ω' i =
      2 * (∑ k : Fin M_U, channelJacRe H θ ω' i k * (wirtingerCograd F W (H θ ω') k).re +
        ∑ k : Fin M_U, channelJacIm H θ ω' i k * (I * wirtingerCograd F W (H θ ω') k).re) := by
  rw [compGrad]
  simp [Matrix.mulVec, dotProduct]

private lemma fderiv_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ (g y : ℂ)) x v = (fderiv ℝ g x v : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  have h1 : (fun y ↦ (g y : ℂ)) = Complex.ofRealCLM ∘ g := rfl
  rw [h1, h]
  rfl

private lemma two_mul_re_wirtingerCograd {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W z : SignalSpace M_U} (hF : DifferentiableAt ℝ (F W) z) (k : Fin M_U) :
    2 * (wirtingerCograd F W z k).re = fderiv ℝ (F W) z (EuclideanSpace.single k 1) := by
  rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply,
    fderiv_ofReal_comp hF, fderiv_ofReal_comp hF]
  have hinv : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv]
  simp only [smul_eq_mul, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
  ring

private lemma two_mul_re_I_mul_wirtingerCograd {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W z : SignalSpace M_U} (hF : DifferentiableAt ℝ (F W) z) (k : Fin M_U) :
    2 * (I * wirtingerCograd F W z k).re = fderiv ℝ (F W) z (EuclideanSpace.single k I) := by
  rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply,
    fderiv_ofReal_comp hF, fderiv_ofReal_comp hF]
  have hsingle : (I : ℂ) • EuclideanSpace.single k (1 : ℂ) = EuclideanSpace.single k I := by
    ext j
    simp [PiLp.single_apply]
  have hinv : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hsingle, hinv]
  simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, mul_zero,
    sub_self, sub_zero, Complex.sub_im, zero_sub]
  ring

private lemma signalSpace_decomp {M_U : ℕ} (v : SignalSpace M_U) :
    v = ∑ k : Fin M_U,
      ((v k).re • EuclideanSpace.single k (1 : ℂ) +
        (v k).im • EuclideanSpace.single k (I : ℂ)) := by
  ext j
  have hsum : ∀ (s : Finset (Fin M_U)) (f : Fin M_U → SignalSpace M_U),
      (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ]
  simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp [Complex.re_add_im]
  · intro k _ hkj
    simp [hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma paramSpace_decomp {S : ℕ} (v : ParamSpace S) :
    v = ∑ i : Fin S, (v i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have hsum : ∀ (s : Finset (Fin S)) (f : Fin S → ParamSpace S),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum Finset.univ]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For any `θ`, `W`, and `ω'` where `F W` is real-differentiable at `H θ ω'` and `H · ω'` is
real-differentiable at `θ`, `θ' ↦ F W (H θ' ω')` has gradient `compGrad F H W θ ω'` at `θ`. -/
theorem hasGradientAt_compObj
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    (hF : DifferentiableAt ℝ (F W) (H θ ω'))
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' ω') θ) :
    HasGradientAt (fun θ' ↦ F W (H θ' ω')) (compGrad F H W θ ω') θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp : HasFDerivAt (fun θ' ↦ F W (H θ' ω'))
      ((fderiv ℝ (F W) (H θ ω')).comp (fderiv ℝ (fun θ' ↦ H θ' ω') θ)) θ :=
    hF.hasFDerivAt.comp θ hH.hasFDerivAt
  convert hcomp using 1
  ext v
  rw [ContinuousLinearMap.comp_apply]
  conv_lhs => rw [paramSpace_decomp v]
  conv_rhs => rw [paramSpace_decomp v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, compGrad_apply]
  set u := fderiv ℝ (fun θ' ↦ H θ' ω') θ (EuclideanSpace.single i 1)
  have hu_expand : fderiv ℝ (F W) (H θ ω') u =
      ∑ k : Fin M_U,
        ((u k).re * fderiv ℝ (F W) (H θ ω') (EuclideanSpace.single k 1) +
          (u k).im * fderiv ℝ (F W) (H θ ω') (EuclideanSpace.single k I)) := by
    conv_lhs => rw [signalSpace_decomp u]
    simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [hu_expand]
  have h1 : 2 * ∑ k : Fin M_U, channelJacRe H θ ω' i k * (wirtingerCograd F W (H θ ω') k).re =
      ∑ k : Fin M_U, (u k).re * fderiv ℝ (F W) (H θ ω') (EuclideanSpace.single k 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [channelJacRe_apply, ← two_mul_re_wirtingerCograd hF k]
    ring
  have h2 : 2 * ∑ k : Fin M_U,
        channelJacIm H θ ω' i k * (I * wirtingerCograd F W (H θ ω') k).re =
      ∑ k : Fin M_U, (u k).im * fderiv ℝ (F W) (H θ ω') (EuclideanSpace.single k I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [channelJacIm_apply, ← two_mul_re_I_mul_wirtingerCograd hF k]
    ring
  rw [mul_add, h1, h2, ← Finset.sum_add_distrib]

/-- Gradient of `θ' ↦ F W (H θ' ω')` equals `compGrad F H W θ ω'`. -/
theorem gradient_compObj
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    (hF : DifferentiableAt ℝ (F W) (H θ ω'))
    (hH : DifferentiableAt ℝ (fun θ' ↦ H θ' ω') θ) :
    gradient (fun θ' ↦ F W (H θ' ω')) θ = compGrad F H W θ ω' :=
  (hasGradientAt_compObj hF hH).gradient

/-- Norm identity relating `‖wirtingerCograd F W z‖` to the directional derivatives of `F W`. -/
theorem norm_wirtingerCograd_sq
    {F : SignalSpace M_U → SignalSpace M_U → ℝ}
    {W z : SignalSpace M_U} (hF : DifferentiableAt ℝ (F W) z) :
    ‖wirtingerCograd F W z‖ ^ 2 =
      (1 / 4 : ℝ) * ∑ k : Fin M_U,
        ((fderiv ℝ (F W) z (EuclideanSpace.single k 1)) ^ 2 +
          (fderiv ℝ (F W) z (EuclideanSpace.single k I)) ^ 2) := by
  rw [norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, reVec_apply, imVec_apply]
  have h1 : ∀ k : Fin M_U, (wirtingerCograd F W z k).re ^ 2 =
      (1 / 4 : ℝ) * (fderiv ℝ (F W) z (EuclideanSpace.single k 1)) ^ 2 := fun k ↦ by
    have h2m := two_mul_re_wirtingerCograd hF k
    have hm : (wirtingerCograd F W z k).re =
        (1 / 2 : ℝ) * fderiv ℝ (F W) z (EuclideanSpace.single k 1) := by linarith
    rw [hm]
    ring
  have h2 : ∀ k : Fin M_U, (wirtingerCograd F W z k).im ^ 2 =
      (1 / 4 : ℝ) * (fderiv ℝ (F W) z (EuclideanSpace.single k I)) ^ 2 := fun k ↦ by
    have h2m := two_mul_re_I_mul_wirtingerCograd hF k
    have him : (I * wirtingerCograd F W z k).re = -(wirtingerCograd F W z k).im := by simp
    have hm : (wirtingerCograd F W z k).im =
        -(1 / 2 : ℝ) * fderiv ℝ (F W) z (EuclideanSpace.single k I) := by linarith
    rw [hm]
    ring
  simp_rw [h1, h2]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma exists_bound_wirtingerCograd_on [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {s : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H : ℝ}
    (hF_contDiff : ContDiff ℝ 2 (Function.uncurry F)) (hW_cpct : IsCompact W_set)
    (hH_bound : ∀ᵐ ξ ∂P, ∀ θ ∈ s, ‖H θ (ω ξ)‖ ≤ B_H) :
    ∃ B_F : ℝ, 0 < B_F ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ s, ∀ W ∈ W_set,
      ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F := by
  have hcont_fderiv : Continuous (fun p : SignalSpace M_U × SignalSpace M_U ↦
      fderiv ℝ (Function.uncurry F) p) :=
    hF_contDiff.continuous_fderiv (by decide)
  have hcomp_cpct : IsCompact (W_set ×ˢ Metric.closedBall (0 : SignalSpace M_U) (max B_H 0)) :=
    hW_cpct.prod (isCompact_closedBall 0 (max B_H 0))
  obtain ⟨C, hC⟩ := hcomp_cpct.exists_bound_of_continuousOn hcont_fderiv.continuousOn
  refine ⟨max C 0 * √(M_U : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hH_bound] with ξ hξ θ hθ W hW
  have hmem : (W, H θ (ω ξ)) ∈ W_set ×ˢ Metric.closedBall (0 : SignalSpace M_U) (max B_H 0) :=
    ⟨hW, Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact (hξ θ hθ).trans (le_max_left _ _))⟩
  have hF_diff : DifferentiableAt ℝ (F W) (H θ (ω ξ)) := by
    have hdiff_un : DifferentiableAt ℝ (Function.uncurry F) (W, H θ (ω ξ)) :=
      hF_contDiff.differentiable (by decide) _
    exact hdiff_un.comp (H θ (ω ξ)) (differentiableAt_const W |>.prodMk differentiableAt_id)
  have hnorm_le : ‖fderiv ℝ (F W) (H θ (ω ξ))‖ ≤ max C 0 := by
    have h1 := hC (W, H θ (ω ξ)) hmem
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans
      (le_trans h1 (le_max_left _ _))
    have hcomp_eq : fderiv ℝ (F W) (H θ (ω ξ)) v =
        fderiv ℝ (Function.uncurry F) (W, H θ (ω ξ)) (0, v) := by
      have hdiff_un : DifferentiableAt ℝ (Function.uncurry F) (W, H θ (ω ξ)) :=
        hF_contDiff.differentiable (by decide) _
      have hpair : HasFDerivAt (fun z : SignalSpace M_U ↦ (W, z))
          (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)) (H θ (ω ξ)) :=
        (hasFDerivAt_const W (H θ (ω ξ))).prodMk (hasFDerivAt_id (H θ (ω ξ)))
      change fderiv ℝ (Function.uncurry F ∘ fun z : SignalSpace M_U ↦ (W, z)) (H θ (ω ξ)) v = _
      rw [(hdiff_un.hasFDerivAt.comp (H θ (ω ξ)) hpair).fderiv]
      rfl
    rw [hcomp_eq]
    exact (fderiv ℝ (Function.uncurry F) (W, H θ (ω ξ))).le_opNorm_of_le
      (by simp [Prod.norm_def])
  have hcoord_le : ∀ k : Fin M_U, ‖wirtingerCograd F W (H θ (ω ξ)) k‖ ≤ max C 0 := fun k ↦ by
    rw [wirtingerCograd_apply]
    have hle := TauCeti.norm_wirtingerDeriv_apply_le
      (fun w ↦ (F W w : ℂ)) (H θ (ω ξ)) (EuclideanSpace.single k 1)
    have hsingle_norm : ‖EuclideanSpace.single k (1 : ℂ)‖ = 1 := by
      simp [EuclideanSpace.orthonormal_single.norm_eq_one k]
    have hfderiv_eq : ‖fderiv ℝ (fun w ↦ (F W w : ℂ)) (H θ (ω ξ))‖ =
        ‖fderiv ℝ (F W) (H θ (ω ξ))‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        rw [fderiv_ofReal_comp hF_diff, Complex.norm_real]
        exact (fderiv ℝ (F W) (H θ (ω ξ))).le_opNorm v
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        have := (fderiv ℝ (fun w ↦ (F W w : ℂ)) (H θ (ω ξ))).le_opNorm v
        rwa [fderiv_ofReal_comp hF_diff, Complex.norm_real] at this
    rw [hsingle_norm, mul_one, hfderiv_eq] at hle
    exact hle.trans hnorm_le
  have hsq : ‖wirtingerCograd F W (H θ (ω ξ))‖ ^ 2 ≤ (max C 0) ^ 2 * (M_U : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ k : Fin M_U, ‖wirtingerCograd F W (H θ (ω ξ)) k‖ ^ 2
        ≤ ∑ _k : Fin M_U, (max C 0) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord_le k) 2
      _ = (max C 0) ^ 2 * (M_U : ℝ) := by simp [mul_comm]
  have hnorm : ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ max C 0 * √(M_U : ℝ) := by
    calc ‖wirtingerCograd F W (H θ (ω ξ))‖
        = √(‖wirtingerCograd F W (H θ (ω ξ))‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √((max C 0) ^ 2 * (M_U : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = max C 0 * √(M_U : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_max_right _ _)]
  exact hnorm.trans (le_add_of_nonneg_right zero_le_one)

/-- Under `TwoStageAssumptions`, there exists `B_F > 0` such that
`‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F` almost surely for all `θ ∈ U` and `W ∈ W_set`. -/
theorem exists_bound_wirtingerCograd [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ B_F : ℝ, 0 < B_F ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ U, ∀ W ∈ W_set,
      ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F :=
  exists_bound_wirtingerCograd_on hA.hF_contDiff hA.hW_compact hA.hH_bound

/-- Under `LiteralTwoStageAssumptions`, there exists `B_F > 0` such that
`‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F` almost surely for all `θ ∈ Θ` and `W ∈ W_set`. -/
theorem exists_bound_wirtingerCograd_literal [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}
    (hA : LiteralTwoStageAssumptions F W_set Θ H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ B_F : ℝ, 0 < B_F ∧ ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, ∀ W ∈ W_set,
      ‖wirtingerCograd F W (H θ (ω ξ))‖ ≤ B_F :=
  exists_bound_wirtingerCograd_on hA.hF_contDiff hA.hW_compact hA.hH_bound

end WirtingerCompositional

end Papers.arxiv_2410_24154
