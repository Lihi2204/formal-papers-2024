module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Continuation
public import Papers.arxiv_2406_06630.RightHandSide

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Local $H^1$ Well-Posedness, Classical $C^1$ Regularity, and Getto–Waurick Comparison

Given `IsBasicAssumptions I J x₁ x₂ b ε K q β d g` (or `IsGlobalBasicAssumptions`) with backward
horizon $h = b / K$, this module proves local existence, uniqueness, and classical $C^1$
regularity of solutions to the two-compartment stem-cell delay differential equation
$x'(t) = F(x_t)$, $x_0 = \Phi$ in $H^1(-h, 0; \mathbb{R}^2)$ for every initial history
$\Phi \in V_{\alpha_0}$, under standard Lean axioms, in both closed-horizon Sobolev
(`ODE.IntervalH1Vec (Fin 2) (-h) T`) and literal half-open trajectory (`Ico (-h) T → Fin 2 → ℝ`)
forms. It instantiates local well-posedness on the smooth Hill-type biological model (including a
non-constant affine initial history in $V_1$ violating $\Phi'(0) = F(\Phi)$), and proves that
Getto and Waurick's $C^1$ hypotheses `IsOldBasicAssumptions` restrict on relatively compact open
subintervals to `IsBasicAssumptions`, yielding local well-posedness without $\Phi'(0) = F(\Phi)$.

## Source correspondence

* Bernhard Aigner and Marcus Waurick, `arXiv:2406.06630`, `\label{OldAssumptions}` (Assumptions
  2.4, lines 261–284), `\label{localExistence}` (Theorem 3.3, lines 349–352; proof lines 613–625),
  and Section 4 discussion (line 697). Source discrepancies: None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

local instance instArxiv2406LocalExistenceIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

/-! ### 1. Classical $C^1$ Regularity and Uniqueness on Closed Horizons -/

section RegularityAndUniqueness
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

private lemma stemCellSolution_aux_field
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ G_tilde : ℝ → ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0 → Fin 2 → ℝ,
      ContinuousOn (Function.uncurry G_tilde) (Icc 0 T ×ˢ univ) ∧
      ODE.IsH1FDESolutionOn hT G_tilde Φ x ∧ ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
        G_tilde t (ODE.historyH1VecSegment x ht) =
          stemCellRHS h_basic μ (ODE.historyH1VecSegment x ht) := by
  let G_tilde : ℝ → ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0 → Fin 2 → ℝ :=
    fun t _ ↦ stemCellRHS h_basic μ (ODE.historyH1VecSegment x (projIcc 0 T hT t).2)
  have hseg_cont : Continuous (fun p : ℝ × ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0 ↦
      ODE.historyH1VecSegment x (projIcc 0 T hT p.1).2) :=
    (ODE.continuous_historyH1VecSegment x).comp (continuous_projIcc.comp continuous_fst)
  have hG_cont : ContinuousOn (Function.uncurry G_tilde) (Icc 0 T ×ˢ univ) :=
    (continuousOn_stemCellRHS h_basic μ).comp hseg_cont.continuousOn fun p _ ↦
      hx_dom _ (projIcc 0 T hT p.1).2
  refine ⟨G_tilde, hG_cont, (isStemCellSolutionOn_iff.mp hx).congr_field fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩ <;> simp only [G_tilde, projIcc_of_mem hT ht]

/-- Classical derivative within `[0, T]` on `[0, T]` for a solution in `matureCellDomain`. -/
theorem IsStemCellSolutionOn.hasDerivWithinAt_of_mature
    {h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans_le hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_basic.pos_horizon).trans_le hT).le r))
      (stemCellRHS h_basic μ (ODE.historyH1VecSegment x ht)) (Icc 0 T) t := by
  obtain ⟨G_tilde, hG_cont, hx_tilde, hG_eq⟩ := stemCellSolution_aux_field h_basic hx hx_dom
  exact hG_eq t ht ▸ hx_tilde.hasDerivWithinAt (neg_lt_zero.mpr h_basic.pos_horizon) hG_cont ht

/-- Interior two-sided `HasDerivAt` on `(0, T)` for a solution in `matureCellDomain`. -/
theorem IsStemCellSolutionOn.hasDerivAt_of_mature
    {h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g} {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt
      (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans_le hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_basic.pos_horizon).trans_le hT).le r))
      (stemCellRHS h_basic μ (ODE.historyH1VecSegment x (Ioo_subset_Icc_self ht))) t :=
  (hx.hasDerivWithinAt_of_mature hx_dom (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Classical `ContDiffOn ℝ 1` smoothness on `[0, T]` (`0 < T`) in `matureCellDomain`. -/
theorem IsStemCellSolutionOn.contDiffOn_of_mature
    {h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g} {μ T : ℝ} (hT : 0 < T)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT.le Φ x)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ContDiffOn ℝ 1
      (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT).le r)) (Icc 0 T) := by
  obtain ⟨G_tilde, hG_cont, hx_tilde, -⟩ := stemCellSolution_aux_field h_basic hx hx_dom
  exact hx_tilde.contDiffOn (neg_lt_zero.mpr h_basic.pos_horizon) hT hG_cont

/-- Global-domain classical `HasDerivWithinAt` on `[0, T]` under `IsGlobalBasicAssumptions`. -/
theorem IsStemCellSolutionOn.hasDerivWithinAt_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_global.isBasicAssumptions μ hT Φ x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt
      (fun r ↦ ODE.intervalH1VecRepL
        ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans_le hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans_le hT).le r))
      (stemCellRHS h_global.isBasicAssumptions μ (ODE.historyH1VecSegment x ht)) (Icc 0 T) t :=
  hx.hasDerivWithinAt_of_mature (fun _ _ ↦ by simp) ht

/-- Global-domain interior `HasDerivAt` on `(0, T)` under `IsGlobalBasicAssumptions`. -/
theorem IsStemCellSolutionOn.hasDerivAt_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) {μ T : ℝ} {hT : 0 ≤ T}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_global.isBasicAssumptions μ hT Φ x) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt
      (fun r ↦ ODE.intervalH1VecRepL
        ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans_le hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans_le hT).le r))
      (stemCellRHS h_global.isBasicAssumptions μ
        (ODE.historyH1VecSegment x (Ioo_subset_Icc_self ht))) t :=
  hx.hasDerivAt_of_mature (fun _ _ ↦ by simp) ht

/-- Global-domain `ContDiffOn ℝ 1` smoothness on `[0, T]` (`0 < T`). -/
theorem IsStemCellSolutionOn.contDiffOn_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) {μ T : ℝ} (hT : 0 < T)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    {x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_global.isBasicAssumptions μ hT.le Φ x) :
    ContDiffOn ℝ 1
      (fun r ↦ ODE.intervalH1VecRepL
        ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT).le r)) (Icc 0 T) :=
  hx.contDiffOn_of_mature hT fun _ _ ↦ by simp

/-- Uniqueness of weak $H^1$ solutions on `[-h, T]` when `Φ ∈ V_{α₀}` and `x` stays in
`matureCellDomain`. -/
theorem eq_of_isStemCellSolutionOn_mature
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {μ T α₀ : ℝ} (hT : 0 ≤ T)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    {x y : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hy : IsStemCellSolutionOn h_basic μ hT Φ y)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    x = y :=
  ODE.eq_of_isH1FDESolutionOn_locally (neg_lt_zero.mpr h_basic.pos_horizon) hT le_rfl
    (isLocallyAlmostUniformlyLipschitz_stemCellRHS_mature h_basic μ T) hΦ
    (isStemCellSolutionOn_iff.mp hx) (isStemCellSolutionOn_iff.mp hy) hx_dom

/-- Uniqueness of weak $H^1$ solutions on `[-h, T]` when `Φ ∈ V_{α₀}` and `x` stays in
`stemCellDomain`. -/
theorem eq_of_isStemCellSolutionOn_stem
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {μ T α₀ : ℝ} (hT : 0 ≤ T)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    {x y : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_basic μ hT Φ x) (hy : IsStemCellSolutionOn h_basic μ hT Φ y)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x ht ∈ stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    x = y :=
  eq_of_isStemCellSolutionOn_mature h_basic hT hΦ hx hy fun t ht ↦
    stemCellDomain_subset_matureCellDomain I _ (hx_dom t ht)

/-- Global-domain uniqueness of weak $H^1$ solutions on `[-h, T]` for `Φ ∈ V_{α₀}`. -/
theorem eq_of_isStemCellSolutionOn_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) {μ T α₀ : ℝ} (hT : 0 ≤ T)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    {x y : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T}
    (hx : IsStemCellSolutionOn h_global.isBasicAssumptions μ hT Φ x)
    (hy : IsStemCellSolutionOn h_global.isBasicAssumptions μ hT Φ y) : x = y :=
  eq_of_isStemCellSolutionOn_mature h_global.isBasicAssumptions hT hΦ hx hy fun _ _ ↦ by simp

end RegularityAndUniqueness

/-! ### 2. Local Existence and Uniqueness on Closed Horizons -/

section ClosedHorizonLocalExistence
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

/-- Local existence of a classical $C^1$ / weak $H^1$ stem-cell solution on `matureCellDomain`. -/
theorem exists_local_stemCellSolution_mature
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ) (hT : 0 < T) (α : ℝ) (x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T),
      0 < α ∧ ODE.HasBoundedWeakDerivVec α x ∧ IsStemCellSolutionOn h_basic μ hT.le Φ x ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T),
        ODE.historyH1VecSegment x ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) ∧
      ContDiffOn ℝ 1
        (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT) x
          (projIcc (-maturationHorizon b K) T
            ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT).le r)) (Icc 0 T) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T), HasDerivWithinAt
        (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT) x
          (projIcc (-maturationHorizon b K) T
            ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT).le r))
        (stemCellRHS h_basic μ (ODE.historyH1VecSegment x ht)) (Icc 0 T) t := by
  obtain ⟨T, hT, -, α, x, hα, hx_bd, hx_sol, hx_dom, hcd⟩ :=
    ODE.exists_isH1FDESolutionOn_of_locally (neg_lt_zero.mpr h_basic.pos_horizon) zero_lt_one
      (isLocallyAlmostUniformlyLipschitz_stemCellRHS_mature h_basic μ 1) hΦ hΦ_dom
  have hx_stem : IsStemCellSolutionOn h_basic μ hT.le Φ x := isStemCellSolutionOn_iff.mpr hx_sol
  exact ⟨T, hT, α, x, hα, hx_bd, hx_stem, hx_dom, hcd,
    fun t ht ↦ hx_stem.hasDerivWithinAt_of_mature hx_dom ht⟩

/-- Local existence and uniqueness of a weak $H^1$ stem-cell solution on `matureCellDomain`. -/
theorem existsUnique_local_stemCellSolution_mature
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ) (hT : 0 < T), ∃! x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T,
      IsStemCellSolutionOn h_basic μ hT.le Φ x ∧ ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
        ODE.historyH1VecSegment x ht ∈
          matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon) := by
  obtain ⟨T, hT, -, huniq⟩ := ODE.existsUnique_isH1FDESolutionOn_of_locally
    (neg_lt_zero.mpr h_basic.pos_horizon) zero_lt_one
    (isLocallyAlmostUniformlyLipschitz_stemCellRHS_mature h_basic μ 1) hΦ hΦ_dom
  exact ⟨T, hT, by simpa only [isStemCellSolutionOn_iff] using huniq⟩

/-- Local existence of a classical $C^1$ / weak $H^1$ stem-cell solution on `stemCellDomain`. -/
theorem exists_local_stemCellSolution_stem
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ) (hT : 0 < T) (α : ℝ) (x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T),
      0 < α ∧ ODE.HasBoundedWeakDerivVec α x ∧ IsStemCellSolutionOn h_basic μ hT.le Φ x ∧
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T),
        ODE.historyH1VecSegment x ht ∈ stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) ∧
      ContDiffOn ℝ 1
        (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT) x
          (projIcc (-maturationHorizon b K) T
            ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT).le r)) (Icc 0 T) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T), HasDerivWithinAt
        (fun r ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT) x
          (projIcc (-maturationHorizon b K) T
            ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT).le r))
        (stemCellRHS h_basic μ (ODE.historyH1VecSegment x ht)) (Icc 0 T) t := by
  obtain ⟨T, hT, -, α, x, hα, hx_bd, hx_sol, hx_dom, hcd⟩ :=
    ODE.exists_isH1FDESolutionOn_of_locally (neg_lt_zero.mpr h_basic.pos_horizon) zero_lt_one
      (isLocallyAlmostUniformlyLipschitz_stemCellRHS_stem h_basic μ 1) hΦ hΦ_dom
  have hx_stem : IsStemCellSolutionOn h_basic μ hT.le Φ x := isStemCellSolutionOn_iff.mpr hx_sol
  exact ⟨T, hT, α, x, hα, hx_bd, hx_stem, hx_dom, hcd, fun t ht ↦
    hx_stem.hasDerivWithinAt_of_mature
      (fun s hs ↦ stemCellDomain_subset_matureCellDomain I _ (hx_dom s hs)) ht⟩

/-- Local existence and uniqueness of a weak $H^1$ stem-cell solution on `stemCellDomain`. -/
theorem existsUnique_local_stemCellSolution_stem
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ) (hT : 0 < T), ∃! x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T,
      IsStemCellSolutionOn h_basic μ hT.le Φ x ∧ ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
        ODE.historyH1VecSegment x ht ∈
          stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon) := by
  obtain ⟨T, hT, -, huniq⟩ := ODE.existsUnique_isH1FDESolutionOn_of_locally
    (neg_lt_zero.mpr h_basic.pos_horizon) zero_lt_one
    (isLocallyAlmostUniformlyLipschitz_stemCellRHS_stem h_basic μ 1) hΦ hΦ_dom
  exact ⟨T, hT, by simpa only [isStemCellSolutionOn_iff] using huniq⟩

/-- Global-domain local existence of a classical $C^1$ / weak $H^1$ solution for `Φ ∈ V_{α₀}`. -/
theorem exists_local_stemCellSolution_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) :
    ∃ (T : ℝ) (hT : 0 < T) (α : ℝ) (x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T),
      0 < α ∧ ODE.HasBoundedWeakDerivVec α x ∧
      IsStemCellSolutionOn h_global.isBasicAssumptions μ hT.le Φ x ∧
      ContDiffOn ℝ 1 (fun r ↦ ODE.intervalH1VecRepL
        ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT).le r)) (Icc 0 T) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T), HasDerivWithinAt (fun r ↦ ODE.intervalH1VecRepL
        ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT) x
        (projIcc (-maturationHorizon b K) T
          ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT).le r))
        (stemCellRHS h_global.isBasicAssumptions μ (ODE.historyH1VecSegment x ht))
        (Icc 0 T) t := by
  obtain ⟨T, hT, α, x, hα, hx_bd, hx_sol, -, hcd, hderiv⟩ :=
    exists_local_stemCellSolution_mature h_global.isBasicAssumptions μ hΦ (by simp)
  exact ⟨T, hT, α, x, hα, hx_bd, hx_sol, hcd, hderiv⟩

/-- Global-domain local well-posedness: under `IsGlobalBasicAssumptions`, every initial history
`Φ ∈ V_{α₀}` admits `T > 0` and a unique weak $H^1$ stem-cell solution `x` on `[-h, T]`. -/
theorem existsUnique_local_stemCellSolution_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) :
    ∃ (T : ℝ) (hT : 0 < T), ∃! x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T,
      IsStemCellSolutionOn h_global.isBasicAssumptions μ hT.le Φ x := by
  obtain ⟨T, hT, huniq⟩ :=
    existsUnique_local_stemCellSolution_mature h_global.isBasicAssumptions μ hΦ (by simp)
  exact ⟨T, hT, by
    simpa only [matureCellDomain_univ, mem_univ, implies_true, and_true] using huniq⟩

end ClosedHorizonLocalExistence

/-! ### 3. Literal Half-Open `[-h, T)` Trajectory Formulation -/

section HalfOpenTrajectory
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

private lemma trajectory_eq_of_subinterval_solutions
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {μ T α₀ : ℝ} (hT : 0 < T)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (x_H1 : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T)
    (hx_sol : IsStemCellSolutionOn h_basic μ hT.le Φ x_H1)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
      ODE.historyH1VecSegment x_H1 ht ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    {y : Ico (-maturationHorizon b K) T → Fin 2 → ℝ}
    (hy : ∀ (T₀ : ℝ) (hT₀ : T₀ ∈ Ioo 0 T),
      ∃ u : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₀,
        IsStemCellSolutionOn h_basic μ hT₀.1.le Φ u ∧ ∀ s : Icc (-maturationHorizon b K) T₀,
          y ⟨s.1, ⟨s.2.1, s.2.2.trans_lt hT₀.2⟩⟩ =
            ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT₀.1) u s) :
    y = fun s ↦ ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT) x_H1
      ⟨s.1, ⟨s.2.1, s.2.2.le⟩⟩ := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  ext s i
  let T₀ : ℝ := max ((s.1 + T) / 2) (T / 2)
  have hT₀_pos : 0 < T₀ := (half_pos hT).trans_le (le_max_right _ _)
  have hT₀_lt : T₀ < T := max_lt (by linarith [s.2.2]) (half_lt_self hT)
  have hs_le : s.1 ≤ T₀ := (by linarith [s.2.2] : s.1 ≤ (s.1 + T) / 2).trans (le_max_left _ _)
  let s₀ : Icc (-maturationHorizon b K) T₀ := ⟨s.1, ⟨s.2.1, hs_le⟩⟩
  obtain ⟨u, hu_sol, hu_rep⟩ := hy T₀ ⟨hT₀_pos, hT₀_lt⟩
  let x_res := ODE.restrictIntervalH1Vec hT₀_lt.le x_H1
  have hx_res_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₀),
      ODE.historyH1VecSegment x_res ht ∈ matureCellDomain I hneg := fun t ht ↦ by
    rw [ODE.historyH1VecSegment_restrictIntervalH1Vec]
    exact hx_dom t ⟨ht.1, ht.2.trans hT₀_lt.le⟩
  have hu_eq : x_res = u := eq_of_isStemCellSolutionOn_mature h_basic hT₀_pos.le hΦ
    (hx_sol.restrict hT₀_pos.le hT₀_lt.le) hu_sol hx_res_dom
  have hy_s := hu_rep s₀
  have hs_sub : (⟨s₀.1, ⟨s₀.2.1, s₀.2.2.trans_lt hT₀_lt⟩⟩ : Ico (-maturationHorizon b K) T) = s :=
    Subtype.ext rfl
  rw [hs_sub, ← hu_eq,
    ODE.intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hT₀_pos) hT₀_lt.le x_H1 s₀] at hy_s
  exact congrFun hy_s i

private lemma existsUnique_trajectory_Ico_of_closed
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) {μ T α₀ : ℝ} (hT : 0 < T)
    {U : Set (ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0)}
    (hU : U ⊆ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon))
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (x_H1 : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T)
    (hx_sol : IsStemCellSolutionOn h_basic μ hT.le Φ x_H1)
    (hx_dom : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), ODE.historyH1VecSegment x_H1 ht ∈ U) :
    ∃! x : Ico (-maturationHorizon b K) T → Fin 2 → ℝ,
      ∀ (T₀ : ℝ) (hT₀ : T₀ ∈ Ioo 0 T),
        ∃ u : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₀,
          IsStemCellSolutionOn h_basic μ hT₀.1.le Φ u ∧
            (∀ (t : ℝ) (ht : t ∈ Icc 0 T₀), ODE.historyH1VecSegment u ht ∈ U) ∧
            ∀ s : Icc (-maturationHorizon b K) T₀, x ⟨s.1, ⟨s.2.1, s.2.2.trans_lt hT₀.2⟩⟩ =
              ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT₀.1) u s := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  refine ⟨fun s ↦ ODE.intervalH1VecRepL (hneg.trans hT) x_H1 ⟨s.1, ⟨s.2.1, s.2.2.le⟩⟩,
    fun T₀ hT₀ ↦ ⟨ODE.restrictIntervalH1Vec hT₀.2.le x_H1, hx_sol.restrict hT₀.1.le hT₀.2.le,
      fun t ht ↦ ?_, fun s ↦ ?_⟩,
    fun y hy ↦ trajectory_eq_of_subinterval_solutions h_basic hT hΦ x_H1 hx_sol
      (fun t ht ↦ hU (hx_dom t ht))
      fun T₀ hT₀ ↦ let ⟨u, hu_sol, _, hu_rep⟩ := hy T₀ hT₀; ⟨u, hu_sol, hu_rep⟩⟩
  · rw [ODE.historyH1VecSegment_restrictIntervalH1Vec]; exact hx_dom t ⟨ht.1, ht.2.trans hT₀.2.le⟩
  · rw [ODE.intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hT₀.1) hT₀.2.le x_H1 s]

/-- Half-open trajectory local existence and uniqueness on `[-h, T)` for any initial history
`Φ ∈ matureCellDomain ∩ V_{α₀}`. -/
theorem existsUnique_local_stemCellTrajectory_Ico
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ), 0 < T ∧ ∃! x : Ico (-maturationHorizon b K) T → Fin 2 → ℝ,
      ∀ (T₀ : ℝ) (hT₀ : T₀ ∈ Ioo 0 T),
        ∃ u : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₀,
          IsStemCellSolutionOn h_basic μ hT₀.1.le Φ u ∧ ∀ s : Icc (-maturationHorizon b K) T₀,
            x ⟨s.1, ⟨s.2.1, s.2.2.trans_lt hT₀.2⟩⟩ =
              ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT₀.1) u s := by
  let hneg := neg_lt_zero.mpr h_basic.pos_horizon
  obtain ⟨T, hT, x_H1, ⟨hx_sol, hx_dom⟩, -⟩ :=
    existsUnique_local_stemCellSolution_mature h_basic μ hΦ hΦ_dom
  refine ⟨T, hT, fun s ↦ ODE.intervalH1VecRepL (hneg.trans hT) x_H1 ⟨s.1, ⟨s.2.1, s.2.2.le⟩⟩,
    fun T₀ hT₀ ↦ ⟨ODE.restrictIntervalH1Vec hT₀.2.le x_H1, hx_sol.restrict hT₀.1.le hT₀.2.le,
      fun s ↦ ?_⟩,
    fun y hy ↦ trajectory_eq_of_subinterval_solutions h_basic hT hΦ x_H1 hx_sol hx_dom hy⟩
  rw [ODE.intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hT₀.1) hT₀.2.le x_H1 s]

/-- Half-open trajectory local existence and uniqueness on `[-h, T)` with `matureCellDomain`
invariance. -/
theorem existsUnique_local_stemCellTrajectory_Ico_mature
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ), 0 < T ∧ ∃! x : Ico (-maturationHorizon b K) T → Fin 2 → ℝ,
      ∀ (T₀ : ℝ) (hT₀ : T₀ ∈ Ioo 0 T),
        ∃ u : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₀,
          IsStemCellSolutionOn h_basic μ hT₀.1.le Φ u ∧
            (∀ (t : ℝ) (ht : t ∈ Icc 0 T₀), ODE.historyH1VecSegment u ht ∈
              matureCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) ∧
            ∀ s : Icc (-maturationHorizon b K) T₀, x ⟨s.1, ⟨s.2.1, s.2.2.trans_lt hT₀.2⟩⟩ =
              ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT₀.1) u s := by
  obtain ⟨T, hT, x_H1, ⟨hx_sol, hx_dom⟩, -⟩ :=
    existsUnique_local_stemCellSolution_mature h_basic μ hΦ hΦ_dom
  exact ⟨T, hT, existsUnique_trajectory_Ico_of_closed h_basic hT Subset.rfl hΦ x_H1 hx_sol hx_dom⟩

/-- Half-open trajectory local existence and uniqueness on `[-h, T)` with `stemCellDomain`
invariance. -/
theorem existsUnique_local_stemCellTrajectory_Ico_stem
    (h_basic : IsBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) :
    ∃ (T : ℝ), 0 < T ∧ ∃! x : Ico (-maturationHorizon b K) T → Fin 2 → ℝ,
      ∀ (T₀ : ℝ) (hT₀ : T₀ ∈ Ioo 0 T),
        ∃ u : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₀,
          IsStemCellSolutionOn h_basic μ hT₀.1.le Φ u ∧
            (∀ (t : ℝ) (ht : t ∈ Icc 0 T₀), ODE.historyH1VecSegment u ht ∈
              stemCellDomain I (neg_lt_zero.mpr h_basic.pos_horizon)) ∧
            ∀ s : Icc (-maturationHorizon b K) T₀, x ⟨s.1, ⟨s.2.1, s.2.2.trans_lt hT₀.2⟩⟩ =
              ODE.intervalH1VecRepL ((neg_lt_zero.mpr h_basic.pos_horizon).trans hT₀.1) u s := by
  obtain ⟨T, hT, x_H1, ⟨hx_sol, hx_dom⟩, -⟩ :=
    existsUnique_local_stemCellSolution_stem h_basic μ hΦ hΦ_dom
  exact ⟨T, hT, existsUnique_trajectory_Ico_of_closed h_basic hT
    (stemCellDomain_subset_matureCellDomain I _) hΦ x_H1 hx_sol hx_dom⟩

/-- Global-domain half-open trajectory local existence and uniqueness on `[-h, T)`: under
`IsGlobalBasicAssumptions`, for any `μ : ℝ` and `Φ ∈ V_{α₀}` (with zero domain-range assumption),
there exist `T > 0` and a unique `x : [-h, T) → Fin 2 → ℝ` restricting to weak $H^1$ solutions on
every `[-h, T₀]` with `0 < T₀ < T`. -/
theorem existsUnique_local_stemCellTrajectory_Ico_global
    (h_global : IsGlobalBasicAssumptions x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) :
    ∃ (T : ℝ), 0 < T ∧ ∃! x : Ico (-maturationHorizon b K) T → Fin 2 → ℝ,
      ∀ (T₀ : ℝ) (hT₀ : T₀ ∈ Ioo 0 T),
        ∃ u : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T₀,
          IsStemCellSolutionOn h_global.isBasicAssumptions μ hT₀.1.le Φ u ∧
            ∀ s : Icc (-maturationHorizon b K) T₀,
              x ⟨s.1, ⟨s.2.1, s.2.2.trans_lt hT₀.2⟩⟩ =
                ODE.intervalH1VecRepL
                  ((neg_lt_zero.mpr h_global.isBasicAssumptions.pos_horizon).trans hT₀.1) u s :=
  existsUnique_local_stemCellTrajectory_Ico h_global.isBasicAssumptions μ hΦ (by simp)

end HalfOpenTrajectory

/-! ### 4. Concrete Hill-Type Biological Model and Non-Manifold Linear History Witness -/

section BiologicalModelWitness

/-- Local existence and uniqueness for the smooth Hill-type biological model
`isGlobalBasicAssumptions_bio` at arbitrary mortality `μ : ℝ` and initial history `Φ ∈ V_{α₀}`. -/
theorem existsUnique_local_bio_stemCellSolution (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon 4 2) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ) :
    ∃ (T : ℝ) (hT : 0 < T), ∃! x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon 4 2) T,
      IsStemCellSolutionOn isGlobalBasicAssumptions_bio.isBasicAssumptions μ hT.le Φ x :=
  existsUnique_local_stemCellSolution_global isGlobalBasicAssumptions_bio μ hΦ

/-- Explicit non-constant affine initial history $\Phi(s) = (s + 2, 0)$ in $V_1$ on `[-2, 0]` for
the Hill-type biological model, violating $\Phi'(0) = F(\Phi)$ at $\mu = 0$ ($\Phi_0'(0) = 1 \neq
2 = F_1(\Phi)$). -/
theorem exists_bio_linear_initialHistory :
    ∃ Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon 4 2) 0, ODE.HasBoundedWeakDerivVec 1 Φ ∧
      (∀ s : Icc (-maturationHorizon 4 2) 0, ODE.intervalH1VecRepL
        (neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon) Φ s =
          Fin.cases (s.1 + 2) (fun _ ↦ 0)) ∧
      ODE.intervalH1VecRepL
          (neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon) Φ
          ⟨-maturationHorizon 4 2, left_mem_Icc.mpr
            (neg_nonpos.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon.le)⟩ 0 ≠
        ODE.intervalH1VecRepL
          (neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon) Φ
          ⟨0, right_mem_Icc.mpr
            (neg_nonpos.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon.le)⟩ 0 ∧
      HasDerivWithinAt (fun r ↦ ODE.intervalH1VecRepL
        (neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon) Φ
        (projIcc (-maturationHorizon 4 2) 0
          (neg_nonpos.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon.le) r) 0)
        1 (Icc (-maturationHorizon 4 2) 0) 0 ∧
      stemCellRHS isGlobalBasicAssumptions_bio.isBasicAssumptions 0 Φ 0 = 2 := by
  let hb0 := isGlobalBasicAssumptions_bio.isBasicAssumptions
  let hneg := neg_lt_zero.mpr hb0.pos_horizon
  let f : ℝ → Fin 2 → ℝ := fun s ↦ Fin.cases (s + 2) (fun _ ↦ 0)
  have hf_lip : ∀ i : Fin 2, LipschitzWith 1 (fun t ↦ f t i) := fun i ↦ by
    fin_cases i
    · exact LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by simp [f, Real.dist_eq]
    · change LipschitzWith 1 (fun _ : ℝ ↦ (0 : ℝ))
      exact (LipschitzWith.const 0).weaken zero_le_one
  obtain ⟨Φ, hΦ_rep, -⟩ := ODE.existsUnique_intervalH1VecRepL_eq hneg
    (fun i ↦ (hf_lip i).lipschitzOnWith.absolutelyContinuousOnInterval) fun i ↦
      MemLp.of_bound (measurable_deriv _).aestronglyMeasurable 1 (Filter.Eventually.of_forall
        fun r ↦ norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := r) (hf_lip i))
  have hΦ_bd : ODE.HasBoundedWeakDerivVec 1 Φ := ODE.hasBoundedWeakDerivVec_iff.mpr fun i ↦ by
    rw [ODE.hasBoundedWeakDeriv_iff_lipschitzWith hneg zero_le_one (Φ i)]
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    have h1 := congrFun (hΦ_rep s₁) i; have h2 := congrFun (hΦ_rep s₂) i
    rw [ODE.intervalH1VecRepL_apply] at h1 h2; rw [h1, h2]; exact (hf_lip i).dist_le_mul s₁.1 s₂.1
  refine ⟨Φ, hΦ_bd, hΦ_rep, ?_, ?_, ?_⟩
  · rw [congrFun (hΦ_rep _) 0, congrFun (hΦ_rep _) 0]; simp [f, maturationHorizon_bio]
  · have hlin : HasDerivWithinAt (fun r : ℝ ↦ r + 2) 1 (Icc (-maturationHorizon 4 2) 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).add_const (2 : ℝ) |>.hasDerivWithinAt
    refine hlin.congr (fun r hr ↦ ?_) ?_
    · simpa only [projIcc_of_mem hneg.le hr, f, Fin.cases_zero] using congrFun (hΦ_rep ⟨r, hr⟩) 0
    · have h0 : (0 : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := right_mem_Icc.mpr hneg.le
      simpa only [projIcc_of_mem hneg.le h0, f, Fin.cases_zero] using congrFun (hΦ_rep ⟨0, h0⟩) 0
  · have h0 : (0 : ℝ) ∈ Icc (-maturationHorizon 4 2) 0 := right_mem_Icc.mpr hneg.le
    have hrep0 : ODE.intervalH1VecRepL hneg Φ ⟨0, h0⟩ 0 = 2 := by
      simpa [f] using congrFun (hΦ_rep ⟨0, h0⟩) 0
    have hrep1 : ODE.intervalH1VecRepL hneg Φ ⟨0, h0⟩ 1 = 0 := congrFun (hΦ_rep ⟨0, h0⟩) 1
    change stemCellRHS hb0 0 Φ 0 = 2
    rw [stemCellRHS_zero, stemCellRHS₁_apply, hrep0, hrep1, bioGrowthRate_apply]; norm_num

/-- Concrete local existence, uniqueness, and classical $C^1$ regularity on the Hill-type
biological model for the non-constant affine initial history $\Phi(s) = (s + 2, 0)$ in $V_1$. -/
theorem existsUnique_local_bio_stemCellSolution_linear (μ : ℝ) :
    ∃ (Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon 4 2) 0) (T : ℝ) (hT : 0 < T),
      ODE.HasBoundedWeakDerivVec 1 Φ ∧
      (∀ s : Icc (-maturationHorizon 4 2) 0, ODE.intervalH1VecRepL
        (neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon) Φ s =
          Fin.cases (s.1 + 2) (fun _ ↦ 0)) ∧
      (∃! x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon 4 2) T,
        IsStemCellSolutionOn isGlobalBasicAssumptions_bio.isBasicAssumptions μ hT.le Φ x) ∧
      ∀ x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon 4 2) T,
        IsStemCellSolutionOn isGlobalBasicAssumptions_bio.isBasicAssumptions μ hT.le Φ x →
          ContDiffOn ℝ 1 (fun r ↦ ODE.intervalH1VecRepL
            ((neg_lt_zero.mpr isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon).trans
              hT) x (projIcc (-maturationHorizon 4 2) T ((neg_lt_zero.mpr
                isGlobalBasicAssumptions_bio.isBasicAssumptions.pos_horizon).trans hT).le r))
            (Icc 0 T) := by
  obtain ⟨Φ, hΦ_bd, hΦ_rep, -⟩ := exists_bio_linear_initialHistory
  obtain ⟨T, hT, huniq⟩ := existsUnique_local_bio_stemCellSolution μ hΦ_bd
  exact ⟨Φ, T, hT, hΦ_bd, hΦ_rep, huniq,
    fun _ hx ↦ hx.contDiffOn_global isGlobalBasicAssumptions_bio hT⟩

end BiologicalModelWitness

/-! ### 5. Comparison to Getto–Waurick 2016 (`IsOldBasicAssumptions`) -/

section OldAssumptionsComparison

/-- Classical $C^1$ local well-posedness hypotheses (excluding $\Phi'(0) = F(\Phi)$) from Getto
and Waurick (2016): `I` is an open interval containing `0`, `J` is an open interval containing
`[x₁, x₂]` and `Metric.closedBall x₂ b` (`0 < b`), `d`, `partialDerivFst g`, and `g` are `C¹` on
`J ×ˢ I`, `β` and `q` are `C¹` on `I`, `partialDerivFst g` is bounded on
`Metric.closedBall x₂ b ×ˢ I`, `0 < ε ≤ g ≤ K` there, and `x₂ - x₁ ∈ (0, (b / K) * ε)`. -/
def IsOldBasicAssumptions (I J : Set ℝ) (x₁ x₂ b ε K : ℝ)
    (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  (IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I) ∧ (IsOpen J ∧ J.OrdConnected ∧ Icc x₁ x₂ ⊆ J) ∧
  (0 < b ∧ Metric.closedBall x₂ b ⊆ J) ∧
  (ContDiffOn ℝ 1 d (J ×ˢ I) ∧ ContDiffOn ℝ 1 (partialDerivFst g) (J ×ˢ I)) ∧
  (ContDiffOn ℝ 1 β I ∧ ContDiffOn ℝ 1 q I) ∧ ContDiffOn ℝ 1 g (J ×ˢ I) ∧
  (∃ M : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, |partialDerivFst g (x, y)| ≤ M) ∧
  (0 < ε ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
  x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε)

theorem isOldBasicAssumptions_def (I J : Set ℝ) (x₁ x₂ b ε K : ℝ)
    (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g =
      ((IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I) ∧ (IsOpen J ∧ J.OrdConnected ∧ Icc x₁ x₂ ⊆ J) ∧
        (0 < b ∧ Metric.closedBall x₂ b ⊆ J) ∧
        (ContDiffOn ℝ 1 d (J ×ˢ I) ∧ ContDiffOn ℝ 1 (partialDerivFst g) (J ×ˢ I)) ∧
        (ContDiffOn ℝ 1 β I ∧ ContDiffOn ℝ 1 q I) ∧ ContDiffOn ℝ 1 g (J ×ˢ I) ∧
        (∃ M : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, |partialDerivFst g (x, y)| ≤ M) ∧
        (0 < ε ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
        x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε)) := by rfl

@[simp, grind =] theorem isOldBasicAssumptions_iff
    {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} :
    IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g ↔
      (IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I) ∧ (IsOpen J ∧ J.OrdConnected ∧ Icc x₁ x₂ ⊆ J) ∧
      (0 < b ∧ Metric.closedBall x₂ b ⊆ J) ∧
      (ContDiffOn ℝ 1 d (J ×ˢ I) ∧ ContDiffOn ℝ 1 (partialDerivFst g) (J ×ˢ I)) ∧
      (ContDiffOn ℝ 1 β I ∧ ContDiffOn ℝ 1 q I) ∧ ContDiffOn ℝ 1 g (J ×ˢ I) ∧
      (∃ M : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, |partialDerivFst g (x, y)| ≤ M) ∧
      (0 < ε ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ y ∈ I, ε ≤ g (x, y) ∧ g (x, y) ≤ K) ∧
      x₂ - x₁ ∈ Ioo 0 (maturationHorizon b K * ε) := Iff.rfl

section OldSubintervalBridge
variable {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}

/-- Under `IsOldBasicAssumptions`, the closed-ball radius `b` is strictly positive. -/
theorem IsOldBasicAssumptions.pos_b (h : IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    0 < b := h.2.2.1.1

/-- Under `IsOldBasicAssumptions`, `0 ∈ I` and `x₂ ∈ closedBall x₂ b` imply `0 < K`. -/
theorem IsOldBasicAssumptions.pos_K (h : IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    0 < K := by
  obtain ⟨⟨-, -, h0I⟩, -, ⟨hb, -⟩, -, -, -, -, ⟨hε, hg_bds⟩, -⟩ := h
  have hx₂ : x₂ ∈ Metric.closedBall x₂ b := Metric.mem_closedBall_self hb.le
  exact hε.trans_le ((hg_bds x₂ hx₂ 0 h0I).1.trans (hg_bds x₂ hx₂ 0 h0I).2)

/-- Under `IsOldBasicAssumptions`, `maturationHorizon b K` is strictly positive. -/
theorem IsOldBasicAssumptions.pos_horizon (h : IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g) :
    0 < maturationHorizon b K := maturationHorizon_pos h.pos_b h.pos_K

private lemma locallyLipschitzOn_of_contDiffOn_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    LocallyLipschitzOn U f := fun _ hx ↦
  let ⟨L, s, hs, hlip⟩ := (hf.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  ⟨L, s, nhdsWithin_le_nhds hs, hlip⟩

/-- Restricting Getto–Waurick's $C^1$ hypotheses `IsOldBasicAssumptions` to any relatively compact
open bounded subintervals `I₀ ⊆ I` and `J₀ ⊆ J` (`I₀.Nonempty`, `closure I₀ ⊆ I`,
`closure J₀ ⊆ J`, `Metric.closedBall x₂ b ⊆ J₀`) implies `IsBasicAssumptions` on `(I₀, J₀)`. -/
theorem IsOldBasicAssumptions.isBasicAssumptions_on_subinterval
    (h_old : IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g) {I₀ J₀ : Set ℝ}
    (hI₀_open : IsOpen I₀) (hI₀_ord : I₀.OrdConnected) (hI₀_ne : I₀.Nonempty)
    (hI₀_bdd : Bornology.IsBounded I₀) (hI₀_cl : closure I₀ ⊆ I)
    (hJ₀_open : IsOpen J₀) (hJ₀_ord : J₀.OrdConnected)
    (hJ₀_bdd : Bornology.IsBounded J₀) (hJ₀_cl : closure J₀ ⊆ J)
    (hball_J₀ : Metric.closedBall x₂ b ⊆ J₀) :
    IsBasicAssumptions I₀ J₀ x₁ x₂ b ε K q β d g := by
  obtain ⟨⟨hI_open, -, -⟩, ⟨hJ_open, -, -⟩, ⟨hb, -⟩, ⟨hd, hdg⟩, ⟨hβ, hq⟩, hg, -,
    ⟨hε, hg_bds⟩, hsub⟩ := h_old
  have hI₀_sub : I₀ ⊆ I := subset_closure.trans hI₀_cl
  have hJ₀_sub : J₀ ⊆ J := subset_closure.trans hJ₀_cl
  have hJI_open : IsOpen (J ×ˢ I) := hJ_open.prod hI_open
  obtain ⟨L_g, hLg⟩ := (hg.mono (prod_mono hJ₀_cl hI₀_cl)).exists_lipschitzOnWith one_ne_zero
    (hJ₀_ord.convex.closure.prod hI₀_ord.convex.closure)
    (hJ₀_bdd.isCompact_closure.prod hI₀_bdd.isCompact_closure)
  rw [isBasicAssumptions_iff]
  refine ⟨⟨hI₀_open, hI₀_ord, hI₀_ne⟩, ⟨hJ₀_open, hJ₀_ord⟩, ⟨hb, hball_J₀⟩,
    ⟨(locallyLipschitzOn_of_contDiffOn_open hI_open hq).mono hI₀_sub,
      (locallyLipschitzOn_of_contDiffOn_open hI_open hβ).mono hI₀_sub⟩,
    ⟨hd.continuousOn.mono (prod_mono hJ₀_sub hI₀_sub),
      (isLocallySecondLipschitzOn_of_locallyLipschitzOn
        (locallyLipschitzOn_of_contDiffOn_open hJI_open hd)).mono hJ₀_sub hI₀_sub⟩,
    ⟨L_g, hLg.mono (prod_mono subset_closure subset_closure)⟩, fun x hx z hz ↦ ?_,
    (isLocallySecondLipschitzOn_of_locallyLipschitzOn
      (locallyLipschitzOn_of_contDiffOn_open hJI_open hdg)).mono hJ₀_sub hI₀_sub,
    ⟨hε, fun x hx y hy ↦ hg_bds x hx y (hI₀_sub hy)⟩, hsub⟩
  exact ((hg.contDiffAt (hJI_open.mem_nhds ⟨hJ₀_sub hx, hI₀_sub hz⟩)).differentiableAt
    one_ne_zero).comp x (differentiableAt_id.prodMk (differentiableAt_const z))

private lemma exists_open_bdd_subinterval_of_Icc_subset {U : Set ℝ} {m₁ m₂ : ℝ}
    (hU_open : IsOpen U) (hU_ord : U.OrdConnected) (hm : m₁ ≤ m₂) (hsub : Icc m₁ m₂ ⊆ U) :
    ∃ U₀ : Set ℝ, IsOpen U₀ ∧ U₀.OrdConnected ∧ U₀.Nonempty ∧
      Bornology.IsBounded U₀ ∧ closure U₀ ⊆ U ∧ Icc m₁ m₂ ⊆ U₀ := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hU_open m₁ (hsub (left_mem_Icc.mpr hm))
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hU_open m₂ (hsub (right_mem_Icc.mpr hm))
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hc₁ : m₁ - δ ∈ U := hball₁ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
  have hc₂ : m₂ + δ ∈ U := hball₂ <| Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
    exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
  refine ⟨Ioo (m₁ - δ) (m₂ + δ), isOpen_Ioo, ordConnected_Ioo, ⟨m₁, by linarith, by linarith⟩,
    Metric.isBounded_Ioo _ _, ?_, fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  rw [closure_Ioo (by linarith : m₁ - δ ≠ m₂ + δ)]; exact hU_ord.out' hc₁ hc₂

/-- Every initial history `Φ ∈ matureCellDomain I` under `IsOldBasicAssumptions` admits relatively
compact open bounded subintervals `I₀ ⊆ I` (`0 ∈ I₀`) and `J₀ ⊆ J` (`closedBall x₂ b ⊆ J₀`) on
which `Φ ∈ matureCellDomain I₀` and `IsBasicAssumptions` holds. -/
theorem IsOldBasicAssumptions.exists_subintervals_of_matureCellDomain
    (h_old : IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g)
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ_dom : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_old.pos_horizon)) :
    ∃ I₀ J₀ : Set ℝ, IsOpen I₀ ∧ I₀.OrdConnected ∧ (0 : ℝ) ∈ I₀ ∧ I₀.Nonempty ∧
      Bornology.IsBounded I₀ ∧ closure I₀ ⊆ I ∧ IsOpen J₀ ∧ J₀.OrdConnected ∧
      Bornology.IsBounded J₀ ∧ closure J₀ ⊆ J ∧ Metric.closedBall x₂ b ⊆ J₀ ∧
      Φ ∈ matureCellDomain I₀ (neg_lt_zero.mpr h_old.pos_horizon) := by
  let hneg := neg_lt_zero.mpr h_old.pos_horizon
  rcases isOldBasicAssumptions_iff.mp h_old with
    ⟨⟨hI_open, hI_ord, h0I⟩, ⟨hJ_open, hJ_ord, -⟩, ⟨hb, hcbJ⟩, -⟩
  let φ₁ : C(Icc (-maturationHorizon b K) 0, ℝ) := TauCeti.W1p.intervalRepresentativeL hneg (Φ 1)
  have hne : (Set.range φ₁).Nonempty := ⟨φ₁ ⟨0, right_mem_Icc.mpr hneg.le⟩, mem_range_self _⟩
  have hcomp : IsCompact (Set.range φ₁) := isCompact_range φ₁.continuous
  have hφ₁_I : Set.range φ₁ ⊆ I := mem_matureCellDomain_iff_range_subset.mp hΦ_dom
  have hm₁_I : min 0 (sInf (Set.range φ₁)) ∈ I :=
    (min_choice 0 (sInf (Set.range φ₁))).elim (fun h ↦ h.symm ▸ h0I)
      (fun h ↦ h.symm ▸ hφ₁_I (hcomp.sInf_mem hne))
  have hm₂_I : max 0 (sSup (Set.range φ₁)) ∈ I :=
    (max_choice 0 (sSup (Set.range φ₁))).elim (fun h ↦ h.symm ▸ h0I)
      (fun h ↦ h.symm ▸ hφ₁_I (hcomp.sSup_mem hne))
  obtain ⟨I₀, hI₀_open, hI₀_ord, hI₀_ne, hI₀_bdd, hI₀_cl, hI₀_sub⟩ :=
    exists_open_bdd_subinterval_of_Icc_subset hI_open hI_ord
      ((min_le_left _ _).trans (le_max_left _ _)) (hI_ord.out' hm₁_I hm₂_I)
  have hcb_eq : Metric.closedBall x₂ b = Icc (x₂ - b) (x₂ + b) := Real.closedBall_eq_Icc
  obtain ⟨J₀, hJ₀_open, hJ₀_ord, -, hJ₀_bdd, hJ₀_cl, hJ₀_sub⟩ :=
    exists_open_bdd_subinterval_of_Icc_subset hJ_open hJ_ord
      (by linarith : x₂ - b ≤ x₂ + b) (hcb_eq ▸ hcbJ)
  refine ⟨I₀, J₀, hI₀_open, hI₀_ord, hI₀_sub ⟨min_le_left _ _, le_max_left _ _⟩, hI₀_ne,
    hI₀_bdd, hI₀_cl, hJ₀_open, hJ₀_ord, hJ₀_bdd, hJ₀_cl, hcb_eq.symm ▸ hJ₀_sub, ?_⟩
  rw [mem_matureCellDomain_iff]; intro s; rw [ODE.intervalH1VecRepL_apply]
  exact hI₀_sub ⟨(min_le_right _ _).trans (csInf_le hcomp.bddBelow (mem_range_self s)),
    (le_csSup hcomp.bddAbove (mem_range_self s)).trans (le_max_right _ _)⟩

/-- Local existence and uniqueness under Getto–Waurick's `IsOldBasicAssumptions` for any initial
history `Φ ∈ matureCellDomain I ∩ V_{α₀}` without requiring $\Phi'(0) = F(\Phi)$. -/
theorem existsUnique_local_stemCellSolution_of_oldBasicAssumptions
    (h_old : IsOldBasicAssumptions I J x₁ x₂ b ε K q β d g) (μ : ℝ) {α₀ : ℝ}
    {Φ : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) 0}
    (hΦ : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_dom : Φ ∈ matureCellDomain I (neg_lt_zero.mpr h_old.pos_horizon)) :
    ∃ (I₀ J₀ : Set ℝ) (h_basic : IsBasicAssumptions I₀ J₀ x₁ x₂ b ε K q β d g)
      (T : ℝ) (hT : 0 < T), I₀ ⊆ I ∧ J₀ ⊆ J ∧
      ∃! x : ODE.IntervalH1Vec (Fin 2) (-maturationHorizon b K) T,
        IsStemCellSolutionOn h_basic μ hT.le Φ x ∧ ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
          ODE.historyH1VecSegment x ht ∈
            matureCellDomain I₀ (neg_lt_zero.mpr h_basic.pos_horizon) := by
  obtain ⟨I₀, J₀, hI₀_open, hI₀_ord, -, hI₀_ne, hI₀_bdd, hI₀_cl,
    hJ₀_open, hJ₀_ord, hJ₀_bdd, hJ₀_cl, hball_J₀, hΦ_I₀⟩ :=
    h_old.exists_subintervals_of_matureCellDomain hΦ_dom
  let h_basic := h_old.isBasicAssumptions_on_subinterval hI₀_open hI₀_ord hI₀_ne hI₀_bdd hI₀_cl
    hJ₀_open hJ₀_ord hJ₀_bdd hJ₀_cl hball_J₀
  obtain ⟨T, hT, huniq⟩ := existsUnique_local_stemCellSolution_mature h_basic μ hΦ hΦ_I₀
  exact ⟨I₀, J₀, h_basic, T, hT, subset_closure.trans hI₀_cl, subset_closure.trans hJ₀_cl, huniq⟩

end OldSubintervalBridge

/-- The smooth Hill-type biological regulation rates satisfy Getto–Waurick's $C^1$ hypotheses
`IsOldBasicAssumptions` on `(univ, univ)`. -/
theorem isOldBasicAssumptions_bio :
    IsOldBasicAssumptions univ univ 0 1 4 1 2
      bioGrowthRate bioMaturationInflow bioProgenitorNetRate bioMaturationSpeed := by
  have hb := isGlobalBasicAssumptions_bio.isBasicAssumptions
  have h1 : ContDiff ℝ 1 (fun v : ℝ ↦ 1 / (1 + v ^ 2)) :=
    contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun v ↦ by positivity
  have hcd_q : ContDiffOn ℝ 1 bioGrowthRate univ :=
    (funext bioGrowthRate_def : bioGrowthRate = _) ▸ h1.contDiffOn
  have hcd_β : ContDiffOn ℝ 1 bioMaturationInflow univ :=
    (funext bioMaturationInflow_def : bioMaturationInflow = _) ▸ h1.contDiffOn
  have hcd_d : ContDiffOn ℝ 1 bioProgenitorNetRate (univ ×ˢ univ) :=
    (funext bioProgenitorNetRate_def : bioProgenitorNetRate = _) ▸
      (contDiff_const.div ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2))
        fun p : ℝ × ℝ ↦ by positivity).contDiffOn
  have hcd_g : ContDiffOn ℝ 1 bioMaturationSpeed (univ ×ˢ univ) :=
    (funext bioMaturationSpeed_def : bioMaturationSpeed = _) ▸
      (contDiff_const.add (contDiff_const.div (contDiff_const.add (contDiff_snd.pow 2))
        fun p : ℝ × ℝ ↦ by positivity)).contDiffOn
  have hcd_dg : ContDiffOn ℝ 1 (partialDerivFst bioMaturationSpeed) (univ ×ˢ univ) :=
    (funext partialDerivFst_bioMaturationSpeed : partialDerivFst bioMaturationSpeed = _) ▸
      contDiffOn_const
  exact isOldBasicAssumptions_iff.mpr ⟨⟨isOpen_univ, ordConnected_univ, mem_univ 0⟩,
    ⟨isOpen_univ, ordConnected_univ, subset_univ _⟩, ⟨hb.pos_b, subset_univ _⟩,
    ⟨hcd_d, hcd_dg⟩, ⟨hcd_β, hcd_q⟩, hcd_g, ⟨0, fun _ _ _ _ ↦ by simp⟩,
    ⟨hb.pos_eps, hb.g_bounds⟩, hb.sub_mem_Ioo⟩

/-- Additional global-existence hypotheses (5)–(8) of Getto and Waurick (2016)
(`\label{OldAssumptions}`, lines 275–282): `|D₁ g| ≤ M < K / b` on `closedBall x₂ b ×ˢ I`, `d` is
bounded on `closedBall x₂ b ×ˢ I`, first derivatives `fderiv ℝ g`, `fderiv ℝ d`, and
`fderiv ℝ (partialDerivFst g)` are bounded on `closedBall x₂ b ×ˢ A` for bounded `A ⊆ I`, and
`γ`, `q` are bounded and Lipschitz on bounded subsets of `I`
(with `β = regulatedInflowRate γ g x₁`). -/
def IsOldGlobalAssumptions (I J : Set ℝ) (x₁ x₂ b ε K : ℝ)
    (q γ : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  IsOldBasicAssumptions I J x₁ x₂ b ε K q (regulatedInflowRate γ g x₁) d g ∧
  (∃ M : ℝ, M < K / b ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ I, |partialDerivFst g (x, z)| ≤ M) ∧
  (∃ M_d : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ I, |d (x, z)| ≤ M_d) ∧
  (∀ A : Set ℝ, A ⊆ I → Bornology.IsBounded A →
    ∃ M : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ A,
      ‖fderiv ℝ g (x, z)‖ ≤ M ∧ ‖fderiv ℝ d (x, z)‖ ≤ M ∧
        ‖fderiv ℝ (partialDerivFst g) (x, z)‖ ≤ M) ∧
  ((∃ M_γ : ℝ, ∀ z ∈ I, |γ z| ≤ M_γ) ∧
    (∃ M_q : ℝ, ∀ z ∈ I, |q z| ≤ M_q) ∧
    (∀ A : Set ℝ, A ⊆ I → Bornology.IsBounded A →
      ∃ L : ℝ≥0, LipschitzOnWith L γ A ∧ LipschitzOnWith L q A))

theorem isOldGlobalAssumptions_def (I J : Set ℝ) (x₁ x₂ b ε K : ℝ)
    (q γ : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsOldGlobalAssumptions I J x₁ x₂ b ε K q γ d g =
      (IsOldBasicAssumptions I J x₁ x₂ b ε K q (regulatedInflowRate γ g x₁) d g ∧
        (∃ M : ℝ, M < K / b ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ I,
          |partialDerivFst g (x, z)| ≤ M) ∧
        (∃ M_d : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ I, |d (x, z)| ≤ M_d) ∧
        (∀ A : Set ℝ, A ⊆ I → Bornology.IsBounded A →
          ∃ M : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ A,
            ‖fderiv ℝ g (x, z)‖ ≤ M ∧ ‖fderiv ℝ d (x, z)‖ ≤ M ∧
              ‖fderiv ℝ (partialDerivFst g) (x, z)‖ ≤ M) ∧
        ((∃ M_γ : ℝ, ∀ z ∈ I, |γ z| ≤ M_γ) ∧
          (∃ M_q : ℝ, ∀ z ∈ I, |q z| ≤ M_q) ∧
          (∀ A : Set ℝ, A ⊆ I → Bornology.IsBounded A →
            ∃ L : ℝ≥0, LipschitzOnWith L γ A ∧ LipschitzOnWith L q A))) := by rfl

@[simp, grind =] theorem isOldGlobalAssumptions_iff
    {I J : Set ℝ} {x₁ x₂ b ε K : ℝ} {q γ : ℝ → ℝ} {d g : ℝ × ℝ → ℝ} :
    IsOldGlobalAssumptions I J x₁ x₂ b ε K q γ d g ↔
      IsOldBasicAssumptions I J x₁ x₂ b ε K q (regulatedInflowRate γ g x₁) d g ∧
      (∃ M : ℝ, M < K / b ∧ ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ I, |partialDerivFst g (x, z)| ≤ M) ∧
      (∃ M_d : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ I, |d (x, z)| ≤ M_d) ∧
      (∀ A : Set ℝ, A ⊆ I → Bornology.IsBounded A →
        ∃ M : ℝ, ∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ A,
          ‖fderiv ℝ g (x, z)‖ ≤ M ∧ ‖fderiv ℝ d (x, z)‖ ≤ M ∧
            ‖fderiv ℝ (partialDerivFst g) (x, z)‖ ≤ M) ∧
      ((∃ M_γ : ℝ, ∀ z ∈ I, |γ z| ≤ M_γ) ∧
        (∃ M_q : ℝ, ∀ z ∈ I, |q z| ≤ M_q) ∧
        (∀ A : Set ℝ, A ⊆ I → Bornology.IsBounded A →
          ∃ L : ℝ≥0, LipschitzOnWith L γ A ∧ LipschitzOnWith L q A)) := Iff.rfl

/-- Under `IsOldGlobalAssumptions` restricted to `(I, closedBall x₂ b)`, `q`, `β = γ / g(x₁, ·)`,
and `d - D₁ g` are uniformly bounded (`IsFurtherAssumptions I J'` on any open `J' ⊆ closedBall x₂ b`
containing `[x₁, x₂]`). -/
theorem IsOldGlobalAssumptions.isFurtherAssumptions_of_subset_closedBall
    {I J J' : Set ℝ} {x₁ x₂ b ε K : ℝ} {q γ : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
    (h_old : IsOldGlobalAssumptions I J x₁ x₂ b ε K q γ d g)
    (hJ' : J' ⊆ Metric.closedBall x₂ b) :
    IsFurtherAssumptions I J' q (regulatedInflowRate γ g x₁) d g := by
  obtain ⟨h_basic, ⟨M_dg, _, hdg⟩, ⟨M_d, hd⟩, -, ⟨⟨M_γ, hγ⟩, ⟨M_q, hq⟩, -⟩⟩ := h_old
  rcases isOldBasicAssumptions_iff.mp h_basic with
    ⟨⟨-, -, h0I⟩, -, ⟨hb, -⟩, -, -, -, -, ⟨hε, hg_bds⟩, hsub⟩
  have hx₁_cb : x₁ ∈ Metric.closedBall x₂ b := by
    have hpos_K := h_basic.pos_K
    have hb_sub : x₂ - x₁ < b := calc
      x₂ - x₁ < maturationHorizon b K * ε := hsub.2
      _ ≤ maturationHorizon b K * K := mul_le_mul_of_nonneg_left
          ((hg_bds x₂ (Metric.mem_closedBall_self hb.le) 0 h0I).1.trans
            (hg_bds x₂ (Metric.mem_closedBall_self hb.le) 0 h0I).2) h_basic.pos_horizon.le
      _ = b := maturationHorizon_mul hpos_K.ne'
    rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith [hsub.1])]
    linarith
  refine isFurtherAssumptions_of_bounded ⟨M_q, hq⟩ ⟨M_d + M_dg, fun x hx z hz ↦ ?_⟩
    ⟨max M_γ 0 / ε, fun z hz ↦ ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hd x (hJ' hx) z hz) (hdg x (hJ' hx) z hz))
  · have hg_pos := hε.trans_le (hg_bds x₁ hx₁_cb z hz).1
    rw [regulatedInflowRate_apply, abs_div, abs_of_pos hg_pos]
    exact div_le_div₀ (le_max_right _ _) ((hγ z hz).trans (le_max_left _ _)) hε
      (hg_bds x₁ hx₁_cb z hz).1

/-- The Hill-type biological model satisfies all global-existence hypotheses
`IsOldGlobalAssumptions` of Getto and Waurick (2016) with `γ z = bioMaturationInflow z *
bioMaturationSpeed (0, z)` (so `regulatedInflowRate γ bioMaturationSpeed 0 =
bioMaturationInflow`). -/
theorem isOldGlobalAssumptions_bio :
    IsOldGlobalAssumptions univ univ 0 1 4 1 2 bioGrowthRate
      (fun z ↦ bioMaturationInflow z * bioMaturationSpeed (0, z))
      bioProgenitorNetRate bioMaturationSpeed := by
  have hβ_eq : regulatedInflowRate (fun z ↦ bioMaturationInflow z * bioMaturationSpeed (0, z))
      bioMaturationSpeed 0 = bioMaturationInflow := by
    ext z; rw [regulatedInflowRate_apply]
    have hg_pos : bioMaturationSpeed (0, z) ≠ 0 := by rw [bioMaturationSpeed_apply]; positivity
    exact mul_div_cancel_right₀ _ hg_pos
  have hg_cd : ContDiff ℝ 1 bioMaturationSpeed :=
    (funext bioMaturationSpeed_def : bioMaturationSpeed = _) ▸
      contDiff_const.add (contDiff_const.div (contDiff_const.add (contDiff_snd.pow 2))
        fun p : ℝ × ℝ ↦ by positivity)
  have hd_cd : ContDiff ℝ 1 bioProgenitorNetRate :=
    (funext bioProgenitorNetRate_def : bioProgenitorNetRate = _) ▸
      contDiff_const.div ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2))
        fun p : ℝ × ℝ ↦ by positivity
  refine isOldGlobalAssumptions_iff.mpr ⟨?_, ⟨0, by norm_num, fun _ _ _ _ ↦ by simp⟩,
    ⟨1, fun x _ z _ ↦ by
      rw [bioProgenitorNetRate_apply, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x, sq_nonneg z]) (by positivity)⟩,
    fun A _ hA ↦ ?_,
    ⟨⟨2, fun z _ ↦ by
      have hb1 := abs_bioMaturationInflow_le_one z
      have hg2 : |bioMaturationSpeed (0, z)| ≤ 2 := by
        rw [bioMaturationSpeed_apply, abs_of_pos (by positivity)]
        linarith [div_le_one_of_le₀ (by nlinarith [sq_nonneg z] : (1 : ℝ) ≤ 1 + z ^ 2)
          (by positivity)]
      rw [abs_mul]; exact (mul_le_mul hb1 hg2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)⟩,
     ⟨1, fun z _ ↦ by simpa only [bioGrowthRate_apply, ← bioMaturationInflow_apply] using
       abs_bioMaturationInflow_le_one z⟩, fun A _ _ ↦ ⟨3, ?_, ?_⟩⟩⟩
  · rw [hβ_eq]; exact isOldBasicAssumptions_bio
  · have hcomp : IsCompact (Metric.closedBall (1 : ℝ) 4 ×ˢ closure A) :=
      (isCompact_closedBall 1 4).prod hA.isCompact_closure
    have hcont_g : Continuous (fun p : ℝ × ℝ ↦ ‖fderiv ℝ bioMaturationSpeed p‖) :=
      (hg_cd.continuous_fderiv one_ne_zero).norm
    have hcont_d : Continuous (fun p : ℝ × ℝ ↦ ‖fderiv ℝ bioProgenitorNetRate p‖) :=
      (hd_cd.continuous_fderiv one_ne_zero).norm
    obtain ⟨M₁, hM₁⟩ := hcomp.bddAbove_image hcont_g.continuousOn
    obtain ⟨M₂, hM₂⟩ := hcomp.bddAbove_image hcont_d.continuousOn
    refine ⟨max M₁ M₂, fun x hx z hz ↦ ⟨?_, ?_, ?_⟩⟩
    · exact (hM₁ (mem_image_of_mem _ ⟨hx, subset_closure hz⟩)).trans (le_max_left _ _)
    · exact (hM₂ (mem_image_of_mem _ ⟨hx, subset_closure hz⟩)).trans (le_max_right _ _)
    · have hzero : partialDerivFst bioMaturationSpeed = fun _ ↦ 0 :=
        funext partialDerivFst_bioMaturationSpeed
      rw [hzero, fderiv_const_apply, norm_zero]
      have hx_img : ‖fderiv ℝ bioMaturationSpeed (x, z)‖ ≤ M₁ :=
        hM₁ (mem_image_of_mem _ ⟨hx, subset_closure hz⟩)
      exact (norm_nonneg _).trans (hx_img.trans (le_max_left _ _))
  · have hinv : ∀ z₁ z₂ : ℝ, |1 / (1 + z₁ ^ 2) - 1 / (1 + z₂ ^ 2)| ≤ |z₁ - z₂| := fun z₁ z₂ ↦ by
      have hp₁ : (0 : ℝ) < 1 + z₁ ^ 2 := by positivity
      have hp₂ : (0 : ℝ) < 1 + z₂ ^ 2 := by positivity
      have heq : 1 / (1 + z₁ ^ 2) - 1 / (1 + z₂ ^ 2) =
          (z₂ - z₁) * (z₁ + z₂) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2)) := by
        field_simp [hp₁.ne', hp₂.ne']; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (mul_pos hp₁ hp₂), abs_sub_comm z₂ z₁]
      refine (div_le_iff₀ (mul_pos hp₁ hp₂)).mpr ?_
      have hsum : |z₁ + z₂| ≤ (1 + z₁ ^ 2) * (1 + z₂ ^ 2) := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (z₁ + 1 / 2), sq_nonneg (z₂ + 1 / 2), sq_nonneg (z₁ * z₂)],
         by nlinarith [sq_nonneg (z₁ - 1 / 2), sq_nonneg (z₂ - 1 / 2), sq_nonneg (z₁ * z₂)]⟩
      nlinarith [abs_nonneg (z₁ - z₂)]
    refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    have h2 := abs_bioMaturationInflow_le_one z₂
    rw [Real.dist_eq]
    have hdiff : bioMaturationInflow z₁ * bioMaturationSpeed (0, z₁) -
        bioMaturationInflow z₂ * bioMaturationSpeed (0, z₂) =
        (bioMaturationInflow z₁ - bioMaturationInflow z₂) * bioMaturationSpeed (0, z₁) +
          bioMaturationInflow z₂ * (bioMaturationSpeed (0, z₁) - bioMaturationSpeed (0, z₂)) := by
      ring
    rw [hdiff]
    have hbin : |bioMaturationInflow z₁ - bioMaturationInflow z₂| ≤ |z₁ - z₂| := by
      simpa only [bioMaturationInflow_apply] using hinv z₁ z₂
    have hg_diff : |bioMaturationSpeed (0, z₁) - bioMaturationSpeed (0, z₂)| ≤ |z₁ - z₂| := by
      simpa only [bioMaturationSpeed_apply, add_sub_add_left_eq_sub] using hinv z₁ z₂
    have hg1_bd : |bioMaturationSpeed (0, z₁)| ≤ 2 := by
      rw [bioMaturationSpeed_apply, abs_of_pos (by positivity)]
      linarith [div_le_one_of_le₀ (by nlinarith [sq_nonneg z₁] : (1 : ℝ) ≤ 1 + z₁ ^ 2)
        (by positivity)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |bioMaturationInflow z₁ - bioMaturationInflow z₂| * |bioMaturationSpeed (0, z₁)| +
          |bioMaturationInflow z₂| * |bioMaturationSpeed (0, z₁) - bioMaturationSpeed (0, z₂)|
        ≤ |z₁ - z₂| * 2 + 1 * |z₁ - z₂| :=
          add_le_add (mul_le_mul hbin hg1_bd (abs_nonneg _) (abs_nonneg _))
            (mul_le_mul h2 hg_diff (abs_nonneg _) zero_le_one)
      _ = (3 : ℝ≥0) * |z₁ - z₂| := by push_cast; ring
  · refine LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ ?_
    have hp₁ : (0 : ℝ) < 1 + z₁ ^ 2 := by positivity
    have hp₂ : (0 : ℝ) < 1 + z₂ ^ 2 := by positivity
    have heq : bioGrowthRate z₁ - bioGrowthRate z₂ =
        (z₂ - z₁) * (z₁ + z₂) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2)) := by
      simp only [bioGrowthRate_apply]; field_simp [hp₁.ne', hp₂.ne']; ring
    rw [Real.dist_eq, heq, abs_div, abs_mul, abs_of_pos (mul_pos hp₁ hp₂), abs_sub_comm z₂ z₁]
    have hsum : |z₁ + z₂| ≤ (1 + z₁ ^ 2) * (1 + z₂ ^ 2) := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (z₁ + 1 / 2), sq_nonneg (z₂ + 1 / 2), sq_nonneg (z₁ * z₂)],
       by nlinarith [sq_nonneg (z₁ - 1 / 2), sq_nonneg (z₂ - 1 / 2), sq_nonneg (z₁ * z₂)]⟩
    have h1 : |z₁ - z₂| * |z₁ + z₂| / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2)) ≤ |z₁ - z₂| :=
      (div_le_iff₀ (mul_pos hp₁ hp₂)).mpr (by nlinarith [abs_nonneg (z₁ - z₂)])
    exact h1.trans (by
      simpa only [NNReal.coe_ofNat, Real.dist_eq] using
        le_mul_of_one_le_left (abs_nonneg (z₁ - z₂)) (by norm_num : (1 : ℝ) ≤ 3))

end OldAssumptionsComparison

end Papers.arxiv_2406_06630
