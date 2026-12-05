module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Guigues, Jiaming Liang, Renato D.
   C. Monteiro, "Universal subgradient and proximal bundle methods for convex and strongly
   convex hybrid composite optimization", arXiv:2407.10073 (v4),
   https://arxiv.org/abs/2407.10073. Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.VariableMetricProx
public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Hybrid Composite Optimization Problem Setup, Intrinsic Convexity, and Hybrid Oracle Bounds

Foundational definitions and structural lemmas for convex and strongly convex hybrid composite
optimization (HCO) on finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`:

1. **Closed proper ($\mu$-strongly) convex extended-real functionals**:
   `IsClosedProperConvex` ($\overline{\mathrm{Conv}}(\mathbb{R}^n)$) and
   `IsClosedProperStronglyConvex` ($\overline{\mathrm{Conv}}_\mu(\mathbb{R}^n)$), equivalence at
   $\mu = 0$, monotonicity in $\mu$, additive strong convexity on overlapping effective domains, and
   preservation under `Optimization.compositeLinearModel`.
2. **Intrinsic convexity parameter $\mu_\Phi$**: `intrinsicConvexity` as the supremum of valid
   strong-convexity moduli, nonnegativity, upper boundedness on nontrivial effective domains,
   attainment `isStrongConvexEReal_intrinsicConvexity`, comparison characterization
   `le_intrinsicConvexity_iff`, composite monotonicity `intrinsicConvexity_le_add_of_dom_subset`,
   and affine-model invariance `intrinsicConvexity_compositeLinearModel`.
3. **HCO assumptions, hybrid upper-curvature bound, optimal set, and initial distance**:
   subgradient linearization `linearization`, composite subgradient oracle condition
   `IsSubgradOracleOn`, $(M_f, L_f)$-hybrid oracle condition `IsHybridOracleOn` with the
   line-integral upper bound `toReal_sub_linearization_le_of_isHybridOracleOn`, optimal value
   `optValue`, optimal solution set `optSolutionSet`, initial distance `initOptDist` with
   attainment, and bounded domain diameter `HasDomDiameter`.
4. **Hölder-to-hybrid reduction and exponential strong-convexity separation**:
   `exists_isHybridOracleOn_of_holder` reducing $\alpha$-Hölder continuity to the
   $(M_f, L_f)$-hybrid condition for any target tolerance $\bar{\varepsilon} > 0$, and
   `intrinsicConvexity_exp_add_exp_neg` proving $\mu_f = \mu_h = 0$ while $\mu_{f + h} = 2\alpha$
   for $f(x) = \alpha e^x$ and $h(x) = \alpha e^{-x}$.

## Main declarations

* `IsClosedProperConvex`, `IsClosedProperStronglyConvex`, `isClosedProperStronglyConvex_zero_iff`,
  `IsClosedProperStronglyConvex.add`, `isClosedProperStronglyConvex_compositeLinearModel`.
* `intrinsicConvexity`, `intrinsicConvexity_nonneg`, `bddAbove_strongConvexEReal_of_nontrivial_dom`,
  `isStrongConvexEReal_intrinsicConvexity`, `le_intrinsicConvexity_iff`,
  `intrinsicConvexity_le_add_of_dom_subset`, `intrinsicConvexity_compositeLinearModel`.
* `linearization`, `IsSubgradOracleOn`, `IsSubgradOracleOn.isClosedProperConvex_add`,
  `IsHybridOracleOn`, `toReal_sub_linearization_le_of_isHybridOracleOn`.
* `optValue`, `optSolutionSet`, `isClosed_optSolutionSet`, `initOptDist`,
  `exists_mem_optSolutionSet_norm_sub_eq_initOptDist`, `HasDomDiameter`.
* `exists_isHybridOracleOn_of_holder`, `intrinsicConvexity_exp_add_exp_neg`.

## Source correspondence

Read against `version4-JOTA_revision.tex` (`arXiv:2407.10073v4`):

* `\label{sec:intro}` (lines 127–155): `\label{eq:ProbIntro2}`, `intrinsicConvexity`,
  `intrinsicConvexity_exp_add_exp_neg`.
* `\label{subsec:DefNot}` (lines 517–545): `IsClosedProperConvex`,
  `IsClosedProperStronglyConvex`, `\label{linfdef}` (`linearization`).
* `\label{sec:CS pf}` (lines 582–628): `IsSubgradOracleOn` ((A1)), `IsHybridOracleOn` ((A2)),
  `\label{ineq:est}` (`toReal_sub_linearization_le_of_isHybridOracleOn`), `optValue`,
  `optSolutionSet` ((A3)), `\label{defd0}` (`initOptDist`,
  `exists_mem_optSolutionSet_norm_sub_eq_initOptDist`).
* `\label{sec:bundle}` (lines 1038–1041): `HasDomDiameter` ((A4)).
* `\label{sec:conclusion}` (lines 2594–2620): `\label{bound:UPG}`,
  `exists_isHybridOracleOn_of_holder`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_10073

open Filter PaperLib.Optimization Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Closed proper convex and $\mu$-strongly convex extended-real functions -/

section ClosedProperConvex

variable {n : ℕ}

/-- An extended-real function `Φ : EuclideanSpace ℝ (Fin n) → EReal` belongs to
$\overline{\mathrm{Conv}}(\mathbb{R}^n)$ if it is proper, lower semicontinuous, and has convex real
epigraph. -/
def IsClosedProperConvex (Φ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  TauCeti.IsProper Φ ∧ LowerSemicontinuous Φ ∧
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2}

/-- Definitional unfolding of `IsClosedProperConvex`. -/
theorem isClosedProperConvex_def (Φ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsClosedProperConvex Φ =
      (TauCeti.IsProper Φ ∧ LowerSemicontinuous Φ ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2}) := rfl

@[simp, grind =]
theorem isClosedProperConvex_iff {Φ : EuclideanSpace ℝ (Fin n) → EReal} :
    IsClosedProperConvex Φ ↔
      TauCeti.IsProper Φ ∧ LowerSemicontinuous Φ ∧
        Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2} := Iff.rfl

/-- Properness projection from `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.isProper {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) : TauCeti.IsProper Φ := hΦ.1

/-- Lower semicontinuity projection from `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.lowerSemicontinuous {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) : LowerSemicontinuous Φ := hΦ.2.1

/-- Epigraph convexity projection from `IsClosedProperConvex`. -/
theorem IsClosedProperConvex.convex_epigraph {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2} := hΦ.2.2

/-- A closed proper convex function never takes the value `⊥`. -/
theorem IsClosedProperConvex.ne_bot {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) (x : EuclideanSpace ℝ (Fin n)) : Φ x ≠ ⊥ :=
  hΦ.isProper.ne_bot x

/-- A closed proper convex function has nonempty effective domain. -/
theorem IsClosedProperConvex.exists_ne_top {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) : ∃ x₀, Φ x₀ ≠ ⊤ :=
  hΦ.isProper.exists_ne_top

/-- The effective domain `{x | Φ x ≠ ⊤}` of a closed proper convex function is convex. -/
theorem IsClosedProperConvex.convex_dom {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | Φ x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hΦ.convex_epigraph

/-- Every closed proper convex function is `0`-strongly convex in the extended-real sense. -/
theorem IsClosedProperConvex.isStrongConvexEReal_zero {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) : TauCeti.IsStrongConvexEReal 0 Φ :=
  TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hΦ.ne_bot hΦ.convex_epigraph

private lemma convex_epigraph_of_convexOn_toReal {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, Φ x ≠ ⊥)
    (hconv : ConvexOn ℝ {x : EuclideanSpace ℝ (Fin n) | Φ x ≠ ⊤} (fun x ↦ (Φ x).toReal)) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_top : Φ p.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp
  have hq_top : Φ q.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top q.2) hq
  have hp_real : (Φ p.1).toReal ≤ p.2 := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hp (hbot p.1) (EReal.coe_ne_top p.2)
  have hq_real : (Φ q.1).toReal ≤ q.2 := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hq (hbot q.1) (EReal.coe_ne_top q.2)
  have hcomb_top : Φ (a • p.1 + b • q.1) ≠ ⊤ := hconv.1 hp_top hq_top ha hb hab
  have hcomb_le : (Φ (a • p.1 + b • q.1)).toReal ≤ a * p.2 + b * q.2 := by
    have h1 := hconv.2 hp_top hq_top ha hb hab
    simp only [smul_eq_mul] at h1
    nlinarith
  rw [← EReal.coe_toReal hcomb_top (hbot (a • p.1 + b • q.1)), EReal.coe_le_coe_iff]
  exact hcomb_le

/-- An extended-real function `Φ : EuclideanSpace ℝ (Fin n) → EReal` belongs to
$\overline{\mathrm{Conv}}_\mu(\mathbb{R}^n)$ if it is proper, lower semicontinuous, and
`μ`-strongly convex on its effective domain. -/
def IsClosedProperStronglyConvex (μ : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  TauCeti.IsProper Φ ∧ LowerSemicontinuous Φ ∧ TauCeti.IsStrongConvexEReal μ Φ

/-- Definitional unfolding of `IsClosedProperStronglyConvex`. -/
theorem isClosedProperStronglyConvex_def (μ : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → EReal) :
    IsClosedProperStronglyConvex μ Φ =
      (TauCeti.IsProper Φ ∧ LowerSemicontinuous Φ ∧ TauCeti.IsStrongConvexEReal μ Φ) := rfl

@[simp, grind =]
theorem isClosedProperStronglyConvex_iff {μ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal} :
    IsClosedProperStronglyConvex μ Φ ↔
      TauCeti.IsProper Φ ∧ LowerSemicontinuous Φ ∧ TauCeti.IsStrongConvexEReal μ Φ := Iff.rfl

/-- Properness projection from `IsClosedProperStronglyConvex`. -/
theorem IsClosedProperStronglyConvex.isProper {μ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperStronglyConvex μ Φ) : TauCeti.IsProper Φ := hΦ.1

/-- Lower semicontinuity projection from `IsClosedProperStronglyConvex`. -/
theorem IsClosedProperStronglyConvex.lowerSemicontinuous {μ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal} (hΦ : IsClosedProperStronglyConvex μ Φ) :
    LowerSemicontinuous Φ := hΦ.2.1

/-- Extended-real strong-convexity projection from `IsClosedProperStronglyConvex`. -/
theorem IsClosedProperStronglyConvex.isStrongConvexEReal {μ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal} (hΦ : IsClosedProperStronglyConvex μ Φ) :
    TauCeti.IsStrongConvexEReal μ Φ := hΦ.2.2

/-- A closed proper strongly convex function never takes the value `⊥`. -/
theorem IsClosedProperStronglyConvex.ne_bot {μ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperStronglyConvex μ Φ) (x : EuclideanSpace ℝ (Fin n)) : Φ x ≠ ⊥ :=
  hΦ.isProper.ne_bot x

/-- A closed proper strongly convex function has nonempty effective domain. -/
theorem IsClosedProperStronglyConvex.exists_ne_top {μ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperStronglyConvex μ Φ) : ∃ x₀, Φ x₀ ≠ ⊤ :=
  hΦ.isProper.exists_ne_top

/-- The effective domain of a closed proper strongly convex function is convex. -/
theorem IsClosedProperStronglyConvex.convex_dom {μ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperStronglyConvex μ Φ) : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | Φ x ≠ ⊤} :=
  (TauCeti.isStrongConvexEReal_iff.mp hΦ.isStrongConvexEReal).2.1

/-- Monotonicity of `IsClosedProperStronglyConvex` in the strong-convexity parameter. -/
theorem IsClosedProperStronglyConvex.mono {μ₁ μ₂ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperStronglyConvex μ₂ Φ) (hμ : μ₁ ≤ μ₂) :
    IsClosedProperStronglyConvex μ₁ Φ :=
  ⟨hΦ.isProper, hΦ.lowerSemicontinuous, hΦ.isStrongConvexEReal.mono hμ⟩

/-- For `0 ≤ μ`, every `IsClosedProperStronglyConvex μ Φ` function belongs to
`IsClosedProperConvex Φ`. -/
theorem IsClosedProperStronglyConvex.isClosedProperConvex {μ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → EReal} (hΦ : IsClosedProperStronglyConvex μ Φ)
    (hμ : 0 ≤ μ) : IsClosedProperConvex Φ := by
  have h0 : TauCeti.IsStrongConvexEReal 0 Φ := hΦ.isStrongConvexEReal.mono hμ
  rw [TauCeti.isStrongConvexEReal_iff, strongConvexOn_zero] at h0
  exact ⟨hΦ.isProper, hΦ.lowerSemicontinuous, convex_epigraph_of_convexOn_toReal h0.1 h0.2⟩

/-- At `μ = 0`, `IsClosedProperStronglyConvex 0 Φ` coincides with `IsClosedProperConvex Φ`. -/
theorem isClosedProperStronglyConvex_zero_iff {Φ : EuclideanSpace ℝ (Fin n) → EReal} :
    IsClosedProperStronglyConvex 0 Φ ↔ IsClosedProperConvex Φ :=
  ⟨fun h ↦ h.isClosedProperConvex le_rfl,
    fun h ↦ ⟨h.isProper, h.lowerSemicontinuous, h.isStrongConvexEReal_zero⟩⟩

private lemma isStrongConvexEReal_add {μ₁ μ₂ : ℝ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (h₁ : TauCeti.IsStrongConvexEReal μ₁ Φ₁) (h₂ : TauCeti.IsStrongConvexEReal μ₂ Φ₂) :
    TauCeti.IsStrongConvexEReal (μ₁ + μ₂) (Φ₁ + Φ₂) := by
  rw [TauCeti.isStrongConvexEReal_iff] at h₁ h₂ ⊢
  have hbot : ∀ x, (Φ₁ + Φ₂) x ≠ ⊥ := fun x ↦ EReal.add_ne_bot_iff.2 ⟨h₁.1 x, h₂.1 x⟩
  have hdom_iff : ∀ x, (Φ₁ + Φ₂) x ≠ ⊤ ↔ Φ₁ x ≠ ⊤ ∧ Φ₂ x ≠ ⊤ := fun x ↦ by
    change Φ₁ x + Φ₂ x ≠ ⊤ ↔ Φ₁ x ≠ ⊤ ∧ Φ₂ x ≠ ⊤
    rw [ne_eq, EReal.add_eq_top_iff]
    simp [h₁.1 x, h₂.1 x, not_or]
  have hdom_eq : {x | (Φ₁ + Φ₂) x ≠ ⊤} = {x | Φ₁ x ≠ ⊤} ∩ {x | Φ₂ x ≠ ⊤} := by
    ext x; exact hdom_iff x
  refine ⟨hbot, hdom_eq ▸ h₁.2.1.inter h₂.2.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := (hdom_iff x).1 hx
  obtain ⟨hy₁, hy₂⟩ := (hdom_iff y).1 hy
  have hxy₁ : Φ₁ (a • x + b • y) ≠ ⊤ := h₁.2.1 hx₁ hy₁ ha hb hab
  have hxy₂ : Φ₂ (a • x + b • y) ≠ ⊤ := h₂.2.1 hx₂ hy₂ ha hb hab
  have ineq₁ := h₁.2.2 hx₁ hy₁ ha hb hab
  have ineq₂ := h₂.2.2 hx₂ hy₂ ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at ineq₁ ineq₂ ⊢
  rw [EReal.toReal_add hxy₁ (h₁.1 _) hxy₂ (h₂.1 _), EReal.toReal_add hx₁ (h₁.1 x) hx₂ (h₂.1 x),
    EReal.toReal_add hy₁ (h₁.1 y) hy₂ (h₂.1 y)]
  linarith

/-- Sum rule for closed proper strongly convex functions whose effective domains overlap. -/
theorem IsClosedProperStronglyConvex.add {μ₁ μ₂ : ℝ}
    {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (h₁ : IsClosedProperStronglyConvex μ₁ Φ₁) (h₂ : IsClosedProperStronglyConvex μ₂ Φ₂)
    (hdom : ∃ x₀, Φ₁ x₀ ≠ ⊤ ∧ Φ₂ x₀ ≠ ⊤) :
    IsClosedProperStronglyConvex (μ₁ + μ₂) (Φ₁ + Φ₂) := by
  refine ⟨?_, ?_, isStrongConvexEReal_add h₁.isStrongConvexEReal h₂.isStrongConvexEReal⟩
  · rw [TauCeti.isProper_iff]
    obtain ⟨x₀, hx₁, hx₂⟩ := hdom
    exact ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨h₁.ne_bot x, h₂.ne_bot x⟩,
      x₀, EReal.add_ne_top hx₁ hx₂⟩
  · exact h₁.lowerSemicontinuous.add' h₂.lowerSemicontinuous fun u ↦
      EReal.continuousAt_add (.inr (h₂.ne_bot u)) (.inl (h₁.ne_bot u))

/-- Sum rule for closed proper convex functions whose effective domains overlap. -/
theorem IsClosedProperConvex.add {Φ₁ Φ₂ : EuclideanSpace ℝ (Fin n) → EReal}
    (h₁ : IsClosedProperConvex Φ₁) (h₂ : IsClosedProperConvex Φ₂)
    (hdom : ∃ x₀, Φ₁ x₀ ≠ ⊤ ∧ Φ₂ x₀ ≠ ⊤) :
    IsClosedProperConvex (Φ₁ + Φ₂) := by
  rw [← isClosedProperStronglyConvex_zero_iff] at h₁ h₂ ⊢
  simpa only [add_zero] using h₁.add h₂ hdom

/-- Adding a real affine term via `compositeLinearModel` preserves `TauCeti.IsStrongConvexEReal`
with the exact same modulus `μ`. -/
theorem isStrongConvexEReal_compositeLinearModel_iff {μ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} (val : ℝ) (s x₀ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsStrongConvexEReal μ (compositeLinearModel h val s x₀) ↔
      TauCeti.IsStrongConvexEReal μ h := by
  rw [TauCeti.isStrongConvexEReal_iff, TauCeti.isStrongConvexEReal_iff]
  have hbot_iff : (∀ u, compositeLinearModel h val s x₀ u ≠ ⊥) ↔ ∀ u, h u ≠ ⊥ := by
    refine forall_congr' fun u ↦ ?_
    rw [compositeLinearModel_apply, ne_eq, EReal.add_eq_bot_iff]
    simp [EReal.coe_ne_bot]
  have hdom_eq : {u | compositeLinearModel h val s x₀ u ≠ ⊤} = {u | h u ≠ ⊤} := by
    ext u; exact compositeLinearModel_ne_top_iff h val s x₀ u
  have haff : ∀ (x y : EuclideanSpace ℝ (Fin n)) (a b : ℝ), a + b = 1 →
      val + ⟪s, (a • x + b • y) - x₀⟫_ℝ =
        a * (val + ⟪s, x - x₀⟫_ℝ) + b * (val + ⟪s, y - x₀⟫_ℝ) := fun x y a b hab ↦ by
    have hsub : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc (a • x + b • y) - x₀ = (a • x + b • y) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination val * hab.symm
  constructor
  · rintro ⟨hbot_c, hconv_dom, hsc_c⟩
    have hbot : ∀ u, h u ≠ ⊥ := hbot_iff.mp hbot_c
    rw [hdom_eq] at hconv_dom
    refine ⟨hbot, hconv_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : h (a • x + b • y) ≠ ⊤ := hconv_dom hx hy ha hb hab
    have ineq := hsc_c ((compositeLinearModel_ne_top_iff h val s x₀ x).2 hx)
      ((compositeLinearModel_ne_top_iff h val s x₀ y).2 hy) ha hb hab
    simp only [smul_eq_mul] at ineq ⊢
    rw [toReal_compositeLinearModel (hbot _) hxy val s x₀,
      toReal_compositeLinearModel (hbot x) hx val s x₀,
      toReal_compositeLinearModel (hbot y) hy val s x₀, haff x y a b hab] at ineq
    linarith
  · rintro ⟨hbot, hconv_dom, hsc⟩
    refine ⟨hbot_iff.mpr hbot, hdom_eq.symm ▸ hconv_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hx' : h x ≠ ⊤ := (compositeLinearModel_ne_top_iff h val s x₀ x).1 hx
    have hy' : h y ≠ ⊤ := (compositeLinearModel_ne_top_iff h val s x₀ y).1 hy
    have hxy' : h (a • x + b • y) ≠ ⊤ := hconv_dom hx' hy' ha hb hab
    have ineq := hsc hx' hy' ha hb hab
    simp only [smul_eq_mul] at ineq ⊢
    rw [toReal_compositeLinearModel (hbot _) hxy' val s x₀,
      toReal_compositeLinearModel (hbot x) hx' val s x₀,
      toReal_compositeLinearModel (hbot y) hy' val s x₀, haff x y a b hab]
    linarith

/-- Adding an affine linearization term via `compositeLinearModel` preserves
`IsClosedProperStronglyConvex μ`. -/
theorem isClosedProperStronglyConvex_compositeLinearModel {μ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EReal} (hh : IsClosedProperStronglyConvex μ h)
    (val : ℝ) (s x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosedProperStronglyConvex μ (compositeLinearModel h val s x₀) := by
  have hprop : VariationalAnalysis.IsProperPotential h := by
    rw [VariationalAnalysis.isProperPotential_iff]
    exact ⟨hh.ne_bot, hh.exists_ne_top⟩
  have hprop_c := isProperPotential_compositeLinearModel hprop val s x₀
  rw [VariationalAnalysis.isProperPotential_iff, ← TauCeti.isProper_iff] at hprop_c
  exact ⟨hprop_c, lowerSemicontinuous_compositeLinearModel hh.lowerSemicontinuous val s x₀,
    (isStrongConvexEReal_compositeLinearModel_iff val s x₀).2 hh.isStrongConvexEReal⟩

/-- Adding an affine linearization term via `compositeLinearModel` preserves
`IsClosedProperConvex`. -/
theorem isClosedProperConvex_compositeLinearModel {h : EuclideanSpace ℝ (Fin n) → EReal}
    (hh : IsClosedProperConvex h) (val : ℝ) (s x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosedProperConvex (compositeLinearModel h val s x₀) := by
  rw [← isClosedProperStronglyConvex_zero_iff] at hh ⊢
  exact isClosedProperStronglyConvex_compositeLinearModel hh val s x₀

end ClosedProperConvex

/-! ### Intrinsic convexity parameter $\mu_\Phi$ -/

section IntrinsicConvexity

variable {n : ℕ}

/-- The intrinsic convexity parameter $\mu_\Phi = \sup \{\mu \in \mathbb{R} :
\Phi \text{ is } \mu\text{-strongly convex}\}$ of an extended-real function `Φ`. -/
def intrinsicConvexity (Φ : EuclideanSpace ℝ (Fin n) → EReal) : ℝ :=
  sSup {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ}

/-- Definitional unfolding of `intrinsicConvexity`. -/
theorem intrinsicConvexity_def (Φ : EuclideanSpace ℝ (Fin n) → EReal) :
    intrinsicConvexity Φ = sSup {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ} := rfl

/-- For any extended-real function avoiding `⊥` with convex real epigraph, the intrinsic convexity
parameter is nonnegative. -/
theorem intrinsicConvexity_nonneg {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, Φ x ≠ ⊥)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2}) :
    0 ≤ intrinsicConvexity Φ := by
  rw [intrinsicConvexity_def]
  by_cases hBdd : BddAbove {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ}
  · exact le_csSup hBdd (TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hbot hconv)
  · rw [Real.sSup_of_not_bddAbove hBdd]

/-- When the effective domain `{x | Φ x ≠ ⊤}` contains at least two distinct points, the set of
strong-convexity moduli of `Φ` is bounded above. -/
theorem bddAbove_strongConvexEReal_of_nontrivial_dom {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hdom : {x | Φ x ≠ ⊤}.Nontrivial) :
    BddAbove {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ} := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hdom
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hnorm : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.2 hxy)
  refine ⟨8 * ((1 / 2 : ℝ) * (Φ x).toReal + (1 / 2 : ℝ) * (Φ y).toReal - (Φ m).toReal) /
    ‖x - y‖ ^ 2, fun μ hμ ↦ ?_⟩
  rw [Set.mem_ofPred_eq, TauCeti.isStrongConvexEReal_iff] at hμ
  have hsc := hμ.2.2
  have hmid := hsc hx hy (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by ring)
  simp only [smul_eq_mul] at hmid
  rw [le_div_iff₀ hnorm]
  linarith

/-- Any extended-real function avoiding `⊥` with convex real epigraph is strongly convex with
modulus `intrinsicConvexity Φ`. -/
theorem isStrongConvexEReal_intrinsicConvexity {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, Φ x ≠ ⊥)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2}) :
    TauCeti.IsStrongConvexEReal (intrinsicConvexity Φ) Φ := by
  have h0 : TauCeti.IsStrongConvexEReal 0 Φ :=
    TauCeti.isStrongConvexEReal_zero_of_convex_epigraph hbot hconv
  rw [intrinsicConvexity_def]
  by_cases hBdd : BddAbove {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ}
  · rw [TauCeti.isStrongConvexEReal_iff]
    refine ⟨hbot, TauCeti.convex_setOf_ne_top hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    let c : ℝ := a * b * ‖x - y‖ ^ 2 / 2
    let rhs : ℝ := a * (Φ x).toReal + b * (Φ y).toReal - (Φ (a • x + b • y)).toReal
    have hc_nonneg : 0 ≤ c := by dsimp only [c]; positivity
    have hrhs_nonneg : 0 ≤ rhs := by
      have hconv_ineq := (TauCeti.isStrongConvexEReal_iff.mp h0).2.2 hx hy ha hb hab
      simp only [smul_eq_mul, zero_div, zero_mul, mul_zero, sub_zero] at hconv_ineq
      dsimp only [rhs]
      linarith
    suffices c * sSup {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ} ≤ rhs by
      dsimp only [c, rhs] at this
      linarith
    rcases eq_or_lt_of_le hc_nonneg with hc_zero | hc_pos
    · rw [← hc_zero, zero_mul]
      exact hrhs_nonneg
    · have hsup : sSup {μ : ℝ | TauCeti.IsStrongConvexEReal μ Φ} ≤ rhs / c := by
        refine csSup_le ⟨0, h0⟩ fun μ hμ ↦ (le_div_iff₀ hc_pos).2 ?_
        have hμ_ineq := (TauCeti.isStrongConvexEReal_iff.mp hμ).2.2 hx hy ha hb hab
        simp only [smul_eq_mul] at hμ_ineq
        dsimp only [c, rhs]
        linarith
      rwa [← le_div_iff₀' hc_pos]
  · rw [Real.sSup_of_not_bddAbove hBdd]
    exact h0

/-- Every closed proper convex function belongs to
`IsClosedProperStronglyConvex (intrinsicConvexity Φ) Φ`. -/
theorem IsClosedProperConvex.isClosedProperStronglyConvex_intrinsicConvexity
    {Φ : EuclideanSpace ℝ (Fin n) → EReal} (hΦ : IsClosedProperConvex Φ) :
    IsClosedProperStronglyConvex (intrinsicConvexity Φ) Φ :=
  ⟨hΦ.isProper, hΦ.lowerSemicontinuous,
    isStrongConvexEReal_intrinsicConvexity hΦ.ne_bot hΦ.convex_epigraph⟩

/-- When `Φ` avoids `⊥`, has convex real epigraph, and has a nontrivial effective domain, `Φ` is
`μ`-strongly convex if and only if `μ ≤ intrinsicConvexity Φ`. -/
theorem le_intrinsicConvexity_iff {μ : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, Φ x ≠ ⊥)
    (hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | Φ p.1 ≤ p.2})
    (hdom : {x | Φ x ≠ ⊤}.Nontrivial) :
    TauCeti.IsStrongConvexEReal μ Φ ↔ μ ≤ intrinsicConvexity Φ :=
  ⟨fun hμ ↦ le_csSup (bddAbove_strongConvexEReal_of_nontrivial_dom hdom) hμ,
    fun hle ↦ (isStrongConvexEReal_intrinsicConvexity hbot hconv).mono hle⟩

/-- For closed proper convex `f` and `h` with `dom h ⊆ dom f`, the intrinsic convexity parameter
of `h` never exceeds that of `f + h`. -/
theorem intrinsicConvexity_le_add_of_dom_subset {f h : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (hh : IsClosedProperConvex h)
    (hdom : {x | h x ≠ ⊤} ⊆ {x | f x ≠ ⊤}) :
    intrinsicConvexity h ≤ intrinsicConvexity (f + h) := by
  obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
  have hfh : IsClosedProperConvex (f + h) := hf.add hh ⟨x₀, hdom hx₀, hx₀⟩
  by_cases hnt : {x | h x ≠ ⊤}.Nontrivial
  · have hnt_fh : {x | (f + h) x ≠ ⊤}.Nontrivial := by
      obtain ⟨x, hx, y, hy, hxy⟩ := hnt
      exact ⟨x, EReal.add_ne_top (hdom hx) hx, y, EReal.add_ne_top (hdom hy) hy, hxy⟩
    rw [intrinsicConvexity_def, intrinsicConvexity_def]
    refine csSup_le_csSup (bddAbove_strongConvexEReal_of_nontrivial_dom hnt_fh)
      ⟨0, hh.isStrongConvexEReal_zero⟩ fun μ hμ ↦ ?_
    simpa only [Set.mem_ofPred_eq, zero_add] using
      isStrongConvexEReal_add hf.isStrongConvexEReal_zero hμ
  · have hsub : {x | h x ≠ ⊤}.Subsingleton := Set.not_nontrivial_iff.mp hnt
    have huniv : {μ : ℝ | TauCeti.IsStrongConvexEReal μ h} = Set.univ := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, TauCeti.isStrongConvexEReal_iff]
      refine ⟨hh.ne_bot, hh.convex_dom, fun x hx y hy a b _ _ hab ↦ ?_⟩
      have hxy : x = y := hsub hx hy
      subst hxy
      have hcomb : a • x + b • x = x := by rw [← add_smul, hab, one_smul]
      rw [hcomb]
      simp only [smul_eq_mul, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero]
      linear_combination (h x).toReal * hab.symm
    have hnot_bdd : ¬ BddAbove {μ : ℝ | TauCeti.IsStrongConvexEReal μ h} := by
      rw [huniv]
      exact not_bddAbove_univ
    rw [intrinsicConvexity_def, Real.sSup_of_not_bddAbove hnot_bdd]
    exact intrinsicConvexity_nonneg hfh.ne_bot hfh.convex_epigraph

/-- Adding a real affine term via `compositeLinearModel` leaves `intrinsicConvexity` unchanged. -/
@[simp]
theorem intrinsicConvexity_compositeLinearModel (h : EuclideanSpace ℝ (Fin n) → EReal)
    (val : ℝ) (s x₀ : EuclideanSpace ℝ (Fin n)) :
    intrinsicConvexity (compositeLinearModel h val s x₀) = intrinsicConvexity h := by
  rw [intrinsicConvexity_def, intrinsicConvexity_def]
  congr 1
  ext μ
  exact isStrongConvexEReal_compositeLinearModel_iff val s x₀

end IntrinsicConvexity

/-! ### Linearization, HCO assumptions, hybrid upper bound, optimal set, and initial distance -/

section HCOAssumptions

variable {n : ℕ}

/-- The first-order linearization $\ell_\Phi(u; x) = \Phi(x) + \langle g, u - x \rangle$ of an
extended-real function `Φ` at `x` with vector `g`. -/
def linearization (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (g x u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Φ x).toReal + ⟪g, u - x⟫_ℝ

/-- Unapplied definitional unfolding of `linearization`. -/
theorem linearization_def (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (g x : EuclideanSpace ℝ (Fin n)) :
    linearization Φ g x = fun u ↦ (Φ x).toReal + ⟪g, u - x⟫_ℝ := rfl

@[simp, grind =]
theorem linearization_apply (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (g x u : EuclideanSpace ℝ (Fin n)) :
    linearization Φ g x u = (Φ x).toReal + ⟪g, u - x⟫_ℝ := rfl

/-- Evaluating the linearization of `Φ` at its base point `x` recovers `(Φ x).toReal`. -/
theorem linearization_self (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (g x : EuclideanSpace ℝ (Fin n)) :
    linearization Φ g x x = (Φ x).toReal := by
  simp

/-- Composite subgradient-oracle condition: `f` and `h` are closed proper convex functions with
`dom h ⊆ dom f`, and `f' x ∈ ∂f(x)` for every `x ∈ dom h`. -/
def IsSubgradOracleOn (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsClosedProperConvex f ∧ IsClosedProperConvex h ∧
    {x | h x ≠ ⊤} ⊆ {x | f x ≠ ⊤} ∧
    ∀ x, h x ≠ ⊤ → f' x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x

/-- Definitional unfolding of `IsSubgradOracleOn`. -/
theorem isSubgradOracleOn_def (f h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSubgradOracleOn f h f' =
      (IsClosedProperConvex f ∧ IsClosedProperConvex h ∧
        {x | h x ≠ ⊤} ⊆ {x | f x ≠ ⊤} ∧
        ∀ x, h x ≠ ⊤ →
          f' x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x) := rfl

@[simp, grind =]
theorem isSubgradOracleOn_iff {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsSubgradOracleOn f h f' ↔
      IsClosedProperConvex f ∧ IsClosedProperConvex h ∧
        {x | h x ≠ ⊤} ⊆ {x | f x ≠ ⊤} ∧
        ∀ x, h x ≠ ⊤ →
          f' x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f x := Iff.rfl

/-- Under `IsSubgradOracleOn f h f'`, the composite objective `f + h` is closed, proper, and
convex. -/
theorem IsSubgradOracleOn.isClosedProperConvex_add {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f') :
    IsClosedProperConvex (f + h) := by
  obtain ⟨x₀, hx₀⟩ := horacle.2.1.exists_ne_top
  exact horacle.1.add horacle.2.1 ⟨x₀, horacle.2.2.1 hx₀, hx₀⟩

/-- Under `IsSubgradOracleOn f h f'`, the linearization at `y ∈ dom h` minorizes `f` on `dom f`. -/
theorem IsSubgradOracleOn.linearization_le_toReal {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (horacle : IsSubgradOracleOn f h f') {x y : EuclideanSpace ℝ (Fin n)}
    (hx : f x ≠ ⊤) (hy : h y ≠ ⊤) :
    linearization f (f' y) y x ≤ (f x).toReal := by
  have hmem := horacle.2.2.2 y hy
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n))) hmem hx
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  simpa only [linearization_apply] using hsub

/-- Hybrid subgradient continuity condition on `dom h`: `0 ≤ Mf`, `0 ≤ Lf`, and
`‖f' x - f' y‖ ≤ 2 * Mf + Lf * ‖x - y‖` for all `x, y ∈ dom h`. -/
def IsHybridOracleOn (h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Mf Lf : ℝ) : Prop :=
  0 ≤ Mf ∧ 0 ≤ Lf ∧ ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖f' x - f' y‖ ≤ 2 * Mf + Lf * ‖x - y‖

/-- Definitional unfolding of `IsHybridOracleOn`. -/
theorem isHybridOracleOn_def (h : EuclideanSpace ℝ (Fin n) → EReal)
    (f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Mf Lf : ℝ) :
    IsHybridOracleOn h f' Mf Lf =
      (0 ≤ Mf ∧ 0 ≤ Lf ∧
        ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖f' x - f' y‖ ≤ 2 * Mf + Lf * ‖x - y‖) := rfl

@[simp, grind =]
theorem isHybridOracleOn_iff {h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ} :
    IsHybridOracleOn h f' Mf Lf ↔
      0 ≤ Mf ∧ 0 ≤ Lf ∧
        ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖f' x - f' y‖ ≤ 2 * Mf + Lf * ‖x - y‖ := Iff.rfl

private lemma two_mul_sum_range_succ (N : ℕ) :
    2 * ∑ k ∈ Finset.range N, (k + 1) = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Hybrid linearization upper bound.** Under `IsSubgradOracleOn f h f'` and
`IsHybridOracleOn h f' Mf Lf`, for every `x, y ∈ dom h` the linearization error is bounded by
`2 * Mf * ‖x - y‖ + (Lf / 2) * ‖x - y‖ ^ 2`. -/
theorem toReal_sub_linearization_le_of_isHybridOracleOn
    {f h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Mf Lf : ℝ}
    (hsub : IsSubgradOracleOn f h f') (hhyb : IsHybridOracleOn h f' Mf Lf)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : h x ≠ ⊤) (hy : h y ≠ ⊤) :
    (f x).toReal - linearization f (f' y) y x ≤ 2 * Mf * ‖x - y‖ + (Lf / 2) * ‖x - y‖ ^ 2 := by
  have hstep_bound : ∀ N : ℕ, 1 ≤ N →
      (f x).toReal - linearization f (f' y) y x ≤
        2 * Mf * ‖x - y‖ + (Lf / 2) * ‖x - y‖ ^ 2 + Lf * ‖x - y‖ ^ 2 / (2 * (N : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ y + ((k : ℝ) / (N : ℝ)) • (x - y)
    have hz_dom : ∀ k : ℕ, k ≤ N → h (z k) ≠ ⊤ := fun k hk ↦ by
      let t : ℝ := (k : ℝ) / (N : ℝ)
      have ht0 : 0 ≤ t := by dsimp only [t]; positivity
      have ht1 : t ≤ 1 := (div_le_one hN_pos).2 (Nat.cast_le.2 hk)
      have heq : z k = (1 - t) • y + t • x := by
        dsimp only [z, t]; module
      rw [heq]
      exact hsub.2.1.convex_dom hy hx (sub_nonneg.2 ht1) ht0 (sub_add_cancel 1 t)
    have hz0 : z 0 = y := by simp [z]
    have hzN : z N = x := by
      dsimp only [z]
      rw [div_self hN_pos.ne', one_smul, add_sub_cancel]
    have hterm : ∀ k ∈ Finset.range N,
        ((f (z (k + 1))).toReal - (f (z k)).toReal) - (1 / (N : ℝ)) * ⟪f' y, x - y⟫_ℝ ≤
          (1 / (N : ℝ)) * (2 * Mf * ‖x - y‖) +
            Lf * ‖x - y‖ ^ 2 / (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.1 hk
      have hk1_le : k + 1 ≤ N := Nat.succ_le_of_lt hk_lt
      have hk_le : k ≤ N := hk_lt.le
      have hmem := hsub.2.2.2 (z (k + 1)) (hz_dom (k + 1) hk1_le)
      have hzk_f : f (z k) ≠ ⊤ := hsub.2.2.1 (hz_dom k hk_le)
      have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ (Fin n))) hmem hzk_f
      have hdiff_z : z k - z (k + 1) = -((1 / (N : ℝ)) • (x - y)) := by
        dsimp only [z]
        have hscalar : (k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
          push_cast; ring
        calc (y + ((k : ℝ) / (N : ℝ)) • (x - y)) - (y + (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (x - y))
            = ((k : ℝ) / (N : ℝ) - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (x - y) := by module
          _ = -((1 / (N : ℝ)) • (x - y)) := by rw [hscalar, neg_smul]
      rw [innerₗ_apply_apply, hdiff_z, inner_neg_left, real_inner_smul_left,
        real_inner_comm _ (x - y)] at hineq
      have hcs : ⟪f' (z (k + 1)) - f' y, x - y⟫_ℝ ≤ ‖f' (z (k + 1)) - f' y‖ * ‖x - y‖ :=
        real_inner_le_norm _ _
      have hhyb_k := hhyb.2.2 (z (k + 1)) y (hz_dom (k + 1) hk1_le) hy
      have hnorm_z : ‖z (k + 1) - y‖ = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖x - y‖ := by
        have hsub_y : z (k + 1) - y = (((k + 1 : ℕ) : ℝ) / (N : ℝ)) • (x - y) := by
          dsimp only [z]; abel
        rw [hsub_y, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hnorm_z] at hhyb_k
      have hprod : ⟪f' (z (k + 1)), x - y⟫_ℝ - ⟪f' y, x - y⟫_ℝ ≤
          2 * Mf * ‖x - y‖ + Lf * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖x - y‖ ^ 2 := by
        rw [← inner_sub_left]
        have hmul := mul_le_mul_of_nonneg_right hhyb_k (norm_nonneg (x - y))
        nlinarith [hcs, hmul]
      have hdivN : (1 / (N : ℝ)) * (⟪f' (z (k + 1)), x - y⟫_ℝ - ⟪f' y, x - y⟫_ℝ) ≤
          (1 / (N : ℝ)) * (2 * Mf * ‖x - y‖) +
            Lf * ‖x - y‖ ^ 2 / (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
        have h2 : (1 / (N : ℝ)) *
            (2 * Mf * ‖x - y‖ + Lf * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖x - y‖ ^ 2) =
            (1 / (N : ℝ)) * (2 * Mf * ‖x - y‖) +
              Lf * ‖x - y‖ ^ 2 / (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) := by
          field_simp [hN_pos.ne']
        linarith
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ (f (z k)).toReal), hzN, hz0,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hsum_nat : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      have hcast : (2 : ℝ) * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) =
          (N : ℝ) * ((N : ℝ) + 1) := by
        exact_mod_cast two_mul_sum_range_succ N
      linarith
    rw [hsum_nat] at hsum
    have hsimp1 : (N : ℝ) * (1 / (N : ℝ) * ⟪f' y, x - y⟫_ℝ) = ⟪f' y, x - y⟫_ℝ := by
      field_simp [hN_pos.ne']
    have hsimp2 : (N : ℝ) * (1 / (N : ℝ) * (2 * Mf * ‖x - y‖)) = 2 * Mf * ‖x - y‖ := by
      field_simp [hN_pos.ne']
    have hsimp3 : Lf * ‖x - y‖ ^ 2 / (N : ℝ) ^ 2 * ((N : ℝ) * ((N : ℝ) + 1) / 2) =
        (Lf / 2) * ‖x - y‖ ^ 2 + Lf * ‖x - y‖ ^ 2 / (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne']
    rw [hsimp1, hsimp2, hsimp3] at hsum
    rw [linearization_apply]
    linarith
  by_contra hlt
  push Not at hlt
  let δ : ℝ := ((f x).toReal - linearization f (f' y) y x) -
    (2 * Mf * ‖x - y‖ + (Lf / 2) * ‖x - y‖ ^ 2)
  have hδ : 0 < δ := sub_pos.2 hlt
  obtain ⟨M, hM⟩ := exists_nat_gt (Lf * ‖x - y‖ ^ 2 / δ)
  let N : ℕ := M + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le M)
  have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hrem_lt : Lf * ‖x - y‖ ^ 2 / (2 * (N : ℝ)) < δ := by
    rw [div_lt_iff₀ hN_pos]
    have hlt_M : Lf * ‖x - y‖ ^ 2 < (M : ℝ) * δ := (div_lt_iff₀ hδ).1 hM
    have hM_le : (M : ℝ) < 2 * (N : ℝ) := by
      dsimp only [N]; push_cast; linarith
    nlinarith
  have hN_ineq := hstep_bound N hN1
  dsimp only [δ] at hrem_lt
  linarith

/-- The optimal objective value $\phi_* = \inf \{ \Phi(x) : x \in \mathrm{dom}\,\Phi \}$ as a real
infimum over the effective domain. -/
def optValue (Φ : EuclideanSpace ℝ (Fin n) → EReal) : ℝ :=
  sInf ((fun x ↦ (Φ x).toReal) '' {x | Φ x ≠ ⊤})

/-- Definitional unfolding of `optValue`. -/
theorem optValue_def (Φ : EuclideanSpace ℝ (Fin n) → EReal) :
    optValue Φ = sInf ((fun x ↦ (Φ x).toReal) '' {x | Φ x ≠ ⊤}) := rfl

/-- The set $X_*$ of finite-valued global minimizers of `Φ`. -/
def optSolutionSet (Φ : EuclideanSpace ℝ (Fin n) → EReal) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Φ x ≠ ⊤ ∧ ∀ u, Φ x ≤ Φ u}

/-- Definitional unfolding of `optSolutionSet`. -/
theorem optSolutionSet_def (Φ : EuclideanSpace ℝ (Fin n) → EReal) :
    optSolutionSet Φ = {x | Φ x ≠ ⊤ ∧ ∀ u, Φ x ≤ Φ u} := rfl

@[simp, grind =]
theorem mem_optSolutionSet_iff {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ optSolutionSet Φ ↔ Φ x ≠ ⊤ ∧ ∀ u, Φ x ≤ Φ u := Iff.rfl

/-- At any optimal solution `x ∈ optSolutionSet Φ` of a function avoiding `⊥`, `(Φ x).toReal`
equals `optValue Φ`. -/
theorem toReal_eq_optValue_of_mem_optSolutionSet {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ u, Φ u ≠ ⊥) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ optSolutionSet Φ) :
    (Φ x).toReal = optValue Φ := by
  rw [optValue_def]
  have hlb : ∀ r ∈ (fun u ↦ (Φ u).toReal) '' {u | Φ u ≠ ⊤}, (Φ x).toReal ≤ r := by
    rintro _ ⟨u, hu, rfl⟩
    exact EReal.toReal_le_toReal (hx.2 u) (hbot x) hu
  exact le_antisymm (le_csInf ⟨(Φ x).toReal, x, hx.1, rfl⟩ hlb)
    (csInf_le ⟨(Φ x).toReal, hlb⟩ ⟨x, hx.1, rfl⟩)

/-- When `Φ` avoids `⊥` and has a nonempty optimal solution set, `optValue Φ ≤ (Φ u).toReal` for
every `u ∈ dom Φ`. -/
theorem optValue_le_toReal {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ z, Φ z ≠ ⊥) (hne : (optSolutionSet Φ).Nonempty)
    {u : EuclideanSpace ℝ (Fin n)} (hu : Φ u ≠ ⊤) :
    optValue Φ ≤ (Φ u).toReal := by
  obtain ⟨x, hx⟩ := hne
  rw [← toReal_eq_optValue_of_mem_optSolutionSet hbot hx]
  exact EReal.toReal_le_toReal (hx.2 u) (hbot x) hu

/-- For any closed proper convex function `Φ`, the optimal solution set `optSolutionSet Φ` is
closed. -/
theorem isClosed_optSolutionSet {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) :
    IsClosed (optSolutionSet Φ) := by
  obtain ⟨x₀, hx₀⟩ := hΦ.exists_ne_top
  have heq : optSolutionSet Φ = ⋂ u : EuclideanSpace ℝ (Fin n), {x | Φ x ≤ Φ u} := by
    ext x
    simp only [mem_optSolutionSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_top_of_le_ne_top hx₀ (h x₀), h⟩⟩
  rw [heq]
  exact isClosed_iInter fun u ↦ hΦ.lowerSemicontinuous.isClosed_preimage (Φ u)

/-- For any closed proper convex function `Φ`, the optimal solution set `optSolutionSet Φ` is
convex. -/
theorem convex_optSolutionSet {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) :
    Convex ℝ (optSolutionSet Φ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_optSolutionSet_iff] at hx hy ⊢
  refine ⟨hΦ.convex_dom hx.1 hy.1 ha hb hab, fun u ↦ ?_⟩
  rcases eq_or_ne (Φ u) ⊤ with hu | hu
  · rw [hu]; exact le_top
  have hcomb := TauCeti.le_coe_of_convex_epigraph hΦ.convex_epigraph hx.1 hy.1 ha hb hab
  have hxu : (Φ x).toReal ≤ (Φ u).toReal := EReal.toReal_le_toReal (hx.2 u) (hΦ.ne_bot x) hu
  have hyu : (Φ y).toReal ≤ (Φ u).toReal := EReal.toReal_le_toReal (hy.2 u) (hΦ.ne_bot y) hu
  refine hcomb.trans ?_
  rw [← EReal.coe_toReal hu (hΦ.ne_bot u), EReal.coe_le_coe_iff]
  have hsum : a * (Φ u).toReal + b * (Φ u).toReal = (Φ u).toReal := by
    rw [← add_mul, hab, one_mul]
  nlinarith

/-- The distance $d_0 = \mathrm{dist}(x_0, X_*)$ from an initial point `x₀` to the optimal
solution set `optSolutionSet Φ`. -/
def initOptDist (Φ : EuclideanSpace ℝ (Fin n) → EReal) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x₀ (optSolutionSet Φ)

/-- Definitional unfolding of `initOptDist`. -/
theorem initOptDist_def (Φ : EuclideanSpace ℝ (Fin n) → EReal) (x₀ : EuclideanSpace ℝ (Fin n)) :
    initOptDist Φ x₀ = Metric.infDist x₀ (optSolutionSet Φ) := rfl

/-- The initial distance `initOptDist Φ x₀` is always nonnegative. -/
theorem initOptDist_nonneg (Φ : EuclideanSpace ℝ (Fin n) → EReal)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ initOptDist Φ x₀ :=
  Metric.infDist_nonneg

/-- For every `xStar ∈ optSolutionSet Φ`, `initOptDist Φ x₀ ≤ ‖xStar - x₀‖`. -/
theorem initOptDist_le_norm_sub {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ optSolutionSet Φ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    initOptDist Φ x₀ ≤ ‖xStar - x₀‖ := by
  rw [initOptDist_def, ← dist_eq_norm, dist_comm]
  exact Metric.infDist_le_dist_of_mem hx

/-- When `Φ` is closed, proper, and convex and `optSolutionSet Φ` is nonempty, there exists an
optimal solution `xStar ∈ optSolutionSet Φ` attaining `‖xStar - x₀‖ = initOptDist Φ x₀`. -/
theorem exists_mem_optSolutionSet_norm_sub_eq_initOptDist {Φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hΦ : IsClosedProperConvex Φ) (hne : (optSolutionSet Φ).Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ optSolutionSet Φ, ‖xStar - x₀‖ = initOptDist Φ x₀ := by
  obtain ⟨xStar, hxStar, hdist⟩ := (isClosed_optSolutionSet hΦ).exists_infDist_eq_dist hne x₀
  refine ⟨xStar, hxStar, ?_⟩
  rw [initOptDist_def, hdist, dist_comm, dist_eq_norm]

/-- Bounded effective-domain diameter condition: `0 ≤ D` and `‖x - y‖ ≤ D` for all
`x, y ∈ dom h`. -/
def HasDomDiameter (h : EuclideanSpace ℝ (Fin n) → EReal) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D

/-- Definitional unfolding of `HasDomDiameter`. -/
theorem hasDomDiameter_def (h : EuclideanSpace ℝ (Fin n) → EReal) (D : ℝ) :
    HasDomDiameter h D = (0 ≤ D ∧ ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D) := rfl

@[simp, grind =]
theorem hasDomDiameter_iff {h : EuclideanSpace ℝ (Fin n) → EReal} {D : ℝ} :
    HasDomDiameter h D ↔ 0 ≤ D ∧ ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖x - y‖ ≤ D := Iff.rfl

end HCOAssumptions

/-! ### Hölder-to-hybrid reduction and exponential intrinsic-convexity separation -/

section HolderAndExponentialBenchmark

/-- **Hölder-to-hybrid oracle reduction.** If `f'` satisfies an `α`-Hölder continuity bound
`‖f' x - f' y‖ ≤ Lα * ‖x - y‖ ^ α` on `dom h` for `α ∈ [0, 1]` and `0 ≤ Lα`, then for every
target tolerance `0 < εBar` there exist `(Mf, Lf)` satisfying `IsHybridOracleOn h f' Mf Lf` and
`Mf ^ 2 + εBar * Lf ≤ 2 * εBar ^ (2 * α / (α + 1)) * Lα ^ (2 / (α + 1))`. -/
theorem exists_isHybridOracleOn_of_holder {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EReal}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {α Lα εBar : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hLα : 0 ≤ Lα)
    (hholder : ∀ x y, h x ≠ ⊤ → h y ≠ ⊤ → ‖f' x - f' y‖ ≤ Lα * ‖x - y‖ ^ α)
    (hε : 0 < εBar) :
    ∃ Mf Lf : ℝ, IsHybridOracleOn h f' Mf Lf ∧
      Mf ^ 2 + εBar * Lf ≤ 2 * εBar ^ (2 * α / (α + 1)) * Lα ^ (2 / (α + 1)) := by
  rcases eq_or_lt_of_le hLα with rfl | hLα_pos
  · refine ⟨0, 0, ⟨le_rfl, le_rfl, fun x y hx hy ↦ ?_⟩, ?_⟩
    · simpa using hholder x y hx hy
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      positivity
  · have hden : 0 < α + 1 := by linarith
    let s : ℝ := εBar ^ (1 / (α + 1)) * Lα ^ (-(1 / (α + 1)))
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    let Mf : ℝ := (Lα * s ^ α) / 2
    let Lf : ℝ := Lα * s ^ (α - 1)
    refine ⟨Mf, Lf, ⟨by dsimp only [Mf]; positivity, by dsimp only [Lf]; positivity, ?_⟩, ?_⟩
    · intro x y hx hy
      let t : ℝ := ‖x - y‖
      have ht_nonneg : 0 ≤ t := norm_nonneg (x - y)
      have hamgm : s ^ (1 - α) * t ^ α ≤ (1 - α) * s + α * t :=
        Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hα1) hα0 hs_pos.le ht_nonneg
          (sub_add_cancel 1 α)
      have hsum_le : (1 - α) * s + α * t ≤ s + t := by nlinarith [hs_pos, ht_nonneg]
      have hmul_s : s ^ (α - 1) * (s ^ (1 - α) * t ^ α) ≤ s ^ (α - 1) * (s + t) :=
        mul_le_mul_of_nonneg_left (hamgm.trans hsum_le) (Real.rpow_nonneg hs_pos.le _)
      have hcancel1 : s ^ (α - 1) * (s ^ (1 - α) * t ^ α) = t ^ α := by
        rw [← mul_assoc, ← Real.rpow_add hs_pos, show (α - 1) + (1 - α) = 0 by ring,
          Real.rpow_zero, one_mul]
      have hcancel2 : s ^ (α - 1) * (s + t) = s ^ α + s ^ (α - 1) * t := by
        rw [mul_add]
        congr 1
        calc s ^ (α - 1) * s = s ^ (α - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = s ^ ((α - 1) + 1) := (Real.rpow_add hs_pos (α - 1) 1).symm
          _ = s ^ α := by ring_nf
      rw [hcancel1, hcancel2] at hmul_s
      have hscale := mul_le_mul_of_nonneg_left hmul_s hLα_pos.le
      have hrhs : Lα * (s ^ α + s ^ (α - 1) * t) = 2 * Mf + Lf * t := by
        dsimp only [Mf, Lf]; ring
      exact (hholder x y hx hy).trans (hrhs ▸ hscale)
    · have hs_alpha : Lα * s ^ α = εBar ^ (α / (α + 1)) * Lα ^ (1 / (α + 1)) := by
        dsimp only [s]
        rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hLα_pos.le _),
          ← Real.rpow_mul hε.le, ← Real.rpow_mul hLα_pos.le,
          show 1 / (α + 1) * α = α / (α + 1) by ring,
          show -(1 / (α + 1)) * α = -(α / (α + 1)) by ring]
        calc Lα * (εBar ^ (α / (α + 1)) * Lα ^ (-(α / (α + 1))))
            = εBar ^ (α / (α + 1)) * (Lα ^ (1 : ℝ) * Lα ^ (-(α / (α + 1)))) := by
              rw [Real.rpow_one]; ring
          _ = εBar ^ (α / (α + 1)) * Lα ^ (1 + -(α / (α + 1))) := by
              rw [← Real.rpow_add hLα_pos]
          _ = εBar ^ (α / (α + 1)) * Lα ^ (1 / (α + 1)) := by
              congr 2; field_simp [hden.ne']; ring
      have hMf_sq : Mf ^ 2 =
          (1 / 4 : ℝ) * (εBar ^ (2 * α / (α + 1)) * Lα ^ (2 / (α + 1))) := by
        dsimp only [Mf]
        rw [div_pow, hs_alpha, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hε.le, ← Real.rpow_mul hLα_pos.le]
        have e1 : α / (α + 1) * ((2 : ℕ) : ℝ) = 2 * α / (α + 1) := by push_cast; ring
        have e2 : 1 / (α + 1) * ((2 : ℕ) : ℝ) = 2 / (α + 1) := by push_cast; ring
        rw [e1, e2]
        norm_num
        ring
      have hLf_term : εBar * Lf = εBar ^ (2 * α / (α + 1)) * Lα ^ (2 / (α + 1)) := by
        dsimp only [Lf, s]
        rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hLα_pos.le _),
          ← Real.rpow_mul hε.le, ← Real.rpow_mul hLα_pos.le]
        calc εBar * (Lα * (εBar ^ (1 / (α + 1) * (α - 1)) *
              Lα ^ (-(1 / (α + 1)) * (α - 1))))
            = (εBar ^ (1 : ℝ) * εBar ^ (1 / (α + 1) * (α - 1))) *
                (Lα ^ (1 : ℝ) * Lα ^ (-(1 / (α + 1)) * (α - 1))) := by
              rw [Real.rpow_one, Real.rpow_one]; ring
          _ = εBar ^ (1 + 1 / (α + 1) * (α - 1)) *
                Lα ^ (1 + -(1 / (α + 1)) * (α - 1)) := by
              rw [← Real.rpow_add hε, ← Real.rpow_add hLα_pos]
          _ = εBar ^ (2 * α / (α + 1)) * Lα ^ (2 / (α + 1)) := by
              have e1 : 1 + 1 / (α + 1) * (α - 1) = 2 * α / (α + 1) := by
                field_simp [hden.ne']; ring
              have e2 : 1 + -(1 / (α + 1)) * (α - 1) = 2 / (α + 1) := by
                field_simp [hden.ne']; ring
              rw [e1, e2]
      rw [hMf_sq, hLf_term]
      have hpos_prod : 0 ≤ εBar ^ (2 * α / (α + 1)) * Lα ^ (2 / (α + 1)) := by positivity
      linarith

private lemma norm_sq_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs]

private lemma exp_add_exp_neg_sub_two_eq_sq (t : ℝ) :
    Real.exp t + Real.exp (-t) - 2 = (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := by
  have he1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he3 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [he1, he2, he3]

private lemma convexOn_exp_add_exp_neg_sub_sq :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp t + Real.exp (-t) - t ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - t ^ 2
  let g' : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  let g'' : ℝ → ℝ := fun t ↦ Real.exp t + Real.exp (-t) - 2
  have hg1 : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    dsimp only [g, g']
    have h1 := (hasDerivAt_id t).exp
    have h2 := (hasDerivAt_neg t).exp
    have h3 := hasDerivAt_pow 2 t
    convert (h1.add h2).sub h3 using 1
    · ext s; rfl
    · simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
  have hderiv1 : deriv g = g' := funext fun t ↦ (hg1 t).deriv
  have hg2 : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦ by
    dsimp only [g', g'']
    have h1 := (hasDerivAt_id t).exp
    have h2 := (hasDerivAt_neg t).exp
    have h3 := (hasDerivAt_id t).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    · ext s; rfl
    · simp only [id_eq]; ring
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun t _ ↦ (hg1 t).differentiableAt.differentiableWithinAt)
    (hderiv1 ▸ fun t _ ↦ (hg2 t).differentiableAt.differentiableWithinAt) ?_
  intro t _
  have hd2 : (deriv^[2] g) t = g'' t := by
    change deriv (deriv g) t = g'' t
    rw [hderiv1]
    exact (hg2 t).deriv
  rw [hd2]
  dsimp only [g'']
  rw [exp_add_exp_neg_sub_two_eq_sq]
  exact sq_nonneg _

private lemma exp_add_exp_neg_sub_two_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Real.exp t + Real.exp (-t) - 2 ≤ t ^ 2 * (1 + 2 * t) := by
  let u : ℝ := t / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_abs1 : |u| ≤ 1 := by rw [abs_of_pos hu_pos]; dsimp only [u]; linarith
  have hu_abs2 : |-u| ≤ 1 := by rw [abs_neg]; exact hu_abs1
  have hb1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu_abs1)).2
  have hb2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hu_abs2)).1
  have hdiff_nonneg : 0 ≤ Real.exp u - Real.exp (-u) :=
    sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have hdiff_le : Real.exp u - Real.exp (-u) ≤ t + t ^ 2 / 2 := by
    have hu2 : u ^ 2 = t ^ 2 / 4 := by dsimp only [u]; ring
    have hneg_sq : (-u) ^ 2 = t ^ 2 / 4 := by dsimp only [u]; ring
    rw [hu2] at hb1; rw [hneg_sq] at hb2
    dsimp only [u] at hb1 hb2
    linarith
  have hpow_le : (Real.exp u - Real.exp (-u)) ^ 2 ≤ (t + t ^ 2 / 2) ^ 2 :=
    pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
  rw [exp_add_exp_neg_sub_two_eq_sq]
  refine hpow_le.trans ?_
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have hrem : t ^ 2 * (1 + 2 * t) - (t + t ^ 2 / 2) ^ 2 = t ^ 3 * (1 - t / 4) := by ring
  nlinarith

private lemma isClosedProperConvex_and_intrinsicConvexity_eq_zero_exp_mul
    {α c : ℝ} (hα : 0 < α) (hc : c ^ 2 = 1) :
    let Φ : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((α * Real.exp (c * x 0) : ℝ) : EReal)
    IsClosedProperConvex Φ ∧ intrinsicConvexity Φ = 0 := by
  dsimp only
  let Φ : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((α * Real.exp (c * x 0) : ℝ) : EReal)
  let lin : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ c * x 0
      map_add' := fun x y ↦ by simp [mul_add]
      map_smul' := fun r x ↦ by simp; ring }
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * x 0) :=
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hcpc : IsClosedProperConvex Φ := by
    rw [← isClosedProperStronglyConvex_zero_iff, isClosedProperStronglyConvex_iff]
    have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ α * Real.exp (c * x 0)) :=
      (convexOn_exp.comp_linearMap lin).smul hα.le
    exact ⟨TauCeti.isProper_coe _,
      (continuous_coe_real_ereal.comp
        (continuous_const.mul (Real.continuous_exp.comp hcont))).lowerSemicontinuous,
      TauCeti.isStrongConvexEReal_coe (strongConvexOn_zero.mpr hconv)⟩
  refine ⟨hcpc, le_antisymm ?_ (intrinsicConvexity_nonneg hcpc.ne_bot hcpc.convex_epigraph)⟩
  by_contra hlt
  push Not at hlt
  have hsc := (TauCeti.isStrongConvexEReal_iff.mp
    (isStrongConvexEReal_intrinsicConvexity hcpc.ne_bot hcpc.convex_epigraph)).2.2
  let μ := intrinsicConvexity Φ
  change 0 < μ at hlt
  let r : ℝ := Real.log (μ / (4 * α)) - 1
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c * (r - 1)]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c * (r + 1)]
  have hmid := hsc (EReal.coe_ne_top _ : Φ x ≠ ⊤) (EReal.coe_ne_top _ : Φ y ≠ ⊤)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring)
  have hnorm_xy : ‖x - y‖ ^ 2 = 4 := by
    rw [norm_sq_fin_one]
    simp only [x, y, PiLp.sub_apply, Matrix.cons_val_zero]
    linear_combination 4 * hc
  dsimp only [Φ] at hmid
  simp only [EReal.toReal_coe, smul_eq_mul, hnorm_xy] at hmid
  have hpos_lhs : 0 < α * Real.exp (c * (((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) 0)) := by positivity
  have hx0 : c * x 0 = r - 1 := by
    change c * (c * (r - 1)) = r - 1
    linear_combination (r - 1) * hc
  have hy0 : c * y 0 = r + 1 := by
    change c * (c * (r + 1)) = r + 1
    linear_combination (r + 1) * hc
  rw [hx0, hy0] at hmid
  have hexp_le : Real.exp (r - 1) ≤ Real.exp (r + 1) := Real.exp_le_exp.2 (by linarith)
  have hexp_r1 : Real.exp (r + 1) = μ / (4 * α) := by
    dsimp only [r]
    rw [sub_add_cancel, Real.exp_log (by positivity)]
  rw [hexp_r1] at hmid hexp_le
  have hα_mul : α * (μ / (4 * α)) = μ / 4 := by field_simp [hα.ne']
  nlinarith

/-- **Exponential separation of composite intrinsic convexity.** For any `0 < α` on
`EuclideanSpace ℝ (Fin 1)`, the functions `f(x) = α * exp(x 0)` and `h(x) = α * exp(-x 0)` are
closed proper convex with `intrinsicConvexity f = 0` and `intrinsicConvexity h = 0`, whereas their
sum satisfies `intrinsicConvexity (f + h) = 2 * α`. -/
theorem intrinsicConvexity_exp_add_exp_neg {α : ℝ} (hα : 0 < α) :
    let f : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((α * Real.exp (x 0) : ℝ) : EReal)
    let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((α * Real.exp (-x 0) : ℝ) : EReal)
    IsClosedProperConvex f ∧ IsClosedProperConvex h ∧
      intrinsicConvexity f = 0 ∧ intrinsicConvexity h = 0 ∧
      intrinsicConvexity (f + h) = 2 * α := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((α * Real.exp (x 0) : ℝ) : EReal)
  let h : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((α * Real.exp (-x 0) : ℝ) : EReal)
  obtain ⟨hf_cpc, hf_ic⟩ : IsClosedProperConvex f ∧ intrinsicConvexity f = 0 := by
    simpa only [one_mul] using
      isClosedProperConvex_and_intrinsicConvexity_eq_zero_exp_mul (c := 1) hα (by norm_num)
  obtain ⟨hh_cpc, hh_ic⟩ : IsClosedProperConvex h ∧ intrinsicConvexity h = 0 := by
    simpa only [neg_one_mul] using
      isClosedProperConvex_and_intrinsicConvexity_eq_zero_exp_mul (c := -1) hα (by norm_num)
  have hfh_cpc : IsClosedProperConvex (f + h) :=
    hf_cpc.add hh_cpc ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _⟩
  have hfh_eq : f + h =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((α * Real.exp (x 0) + α * Real.exp (-x 0) : ℝ) : EReal) := by
    ext x
    exact (EReal.coe_add _ _).symm
  have hfh_nt : {x | (f + h) x ≠ ⊤}.Nontrivial := by
    refine ⟨0, ?_, WithLp.toLp 2 ![1], ?_, fun heq ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, hfh_eq]; exact EReal.coe_ne_top _
    · rw [Set.mem_ofPred_eq, hfh_eq]; exact EReal.coe_ne_top _
    · have h0 :
          (0 : EuclideanSpace ℝ (Fin 1)) 0 = (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1)) 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      norm_num at h0
  let proj : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsc_2a : TauCeti.IsStrongConvexEReal (2 * α) (f + h) := by
    rw [hfh_eq]
    refine TauCeti.isStrongConvexEReal_coe (strongConvexOn_iff_convex.2 ?_)
    have hquad_eq :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          α * Real.exp (x 0) + α * Real.exp (-x 0) - 2 * α / 2 * ‖x‖ ^ 2) =
        fun x : EuclideanSpace ℝ (Fin 1) ↦
          α * (Real.exp (proj x) + Real.exp (-proj x) - (proj x) ^ 2) := by
      ext x
      rw [norm_sq_fin_one]
      have hpx : proj x = x 0 := rfl
      rw [hpx]; ring
    rw [hquad_eq]
    exact (convexOn_exp_add_exp_neg_sub_sq.comp_linearMap proj).smul hα.le
  have hge : 2 * α ≤ intrinsicConvexity (f + h) :=
    (le_intrinsicConvexity_iff hfh_cpc.ne_bot hfh_cpc.convex_epigraph hfh_nt).1 hsc_2a
  refine ⟨hf_cpc, hh_cpc, hf_ic, hh_ic, le_antisymm ?_ hge⟩
  by_contra hgt
  push Not at hgt
  let μ := intrinsicConvexity (f + h)
  change 2 * α < μ at hgt
  have hsc_mu := (TauCeti.isStrongConvexEReal_iff.mp
    (isStrongConvexEReal_intrinsicConvexity hfh_cpc.ne_bot hfh_cpc.convex_epigraph)).2.2
  let δ : ℝ := μ / 2 - α
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let t : ℝ := min 1 (δ / (4 * α))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_le_δ : t ≤ δ / (4 * α) := min_le_right _ _
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-t]
  have hx_top : (f + h) x ≠ ⊤ := by rw [hfh_eq]; exact EReal.coe_ne_top _
  have hy_top : (f + h) y ≠ ⊤ := by rw [hfh_eq]; exact EReal.coe_ne_top _
  have hmid := hsc_mu hx_top hy_top
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring)
  have hmid_zero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
    ext i; fin_cases i; simp [x, y]
  have hnorm_xy : ‖x - y‖ ^ 2 = 4 * t ^ 2 := by
    rw [norm_sq_fin_one]
    simp only [x, y, PiLp.sub_apply, Matrix.cons_val_zero]
    ring
  dsimp only at hmid
  change ((f + h) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)).toReal ≤
    (1 / 2 : ℝ) • ((f + h) x).toReal + (1 / 2 : ℝ) • ((f + h) y).toReal -
      (1 / 2 : ℝ) * (1 / 2 : ℝ) * (μ / 2 * ‖x - y‖ ^ 2) at hmid
  rw [hmid_zero, hnorm_xy, hfh_eq] at hmid
  simp only [EReal.toReal_coe, PiLp.zero_apply, Real.exp_zero, neg_zero, mul_one,
    smul_eq_mul] at hmid
  have hx0 : x 0 = t := rfl
  have hy0 : y 0 = -t := rfl
  rw [hx0, hy0, neg_neg] at hmid
  have hcosh_le := exp_add_exp_neg_sub_two_le ht_pos ht_le_one
  have hmu_t2 : (μ / 2) * t ^ 2 ≤ (α * (1 + 2 * t)) * t ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcosh_le hα.le
    linarith
  have hmu_le : μ / 2 ≤ α * (1 + 2 * t) :=
    le_of_mul_le_mul_right hmu_t2 (sq_pos_of_pos ht_pos)
  have h2at : 2 * α * t ≤ δ / 2 := by
    have hmul := mul_le_mul_of_nonneg_left ht_le_δ (by positivity : (0 : ℝ) ≤ 2 * α)
    have hrhs : 2 * α * (δ / (4 * α)) = δ / 2 := by field_simp [hα.ne']; ring
    linarith
  dsimp only [δ] at h2at
  linarith

end HolderAndExponentialBenchmark

end Papers.arxiv_2407_10073

end

end
