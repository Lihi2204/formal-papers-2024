module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Nabou, Ion Necoara, "Moving
   higher-order Taylor approximations method for smooth constrained minimization problems",
   arXiv:2402.15022, https://arxiv.org/abs/2402.15022. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Moving Higher-Order Taylor Approximations (MTA): Problem Setup and Standing Definitions

Formalizes the problem formulation, higher-order preliminaries, Kurdyka–Łojasiewicz property on
compact sets, standing assumptions, regularized moving Taylor models, approximate and exact KKT
optimality conditions, optimality measure, and Lagrangians of Yassine Nabou and Ion Necoara,
*Moving higher-order Taylor approximations method for smooth constrained minimization problems*
(`arXiv:2402.15022`, `ex_article_rev2.tex`).

## Main declarations

- `Papers.arxiv_2402_15022.compositeObj`, `Papers.arxiv_2402_15022.feasibleSet`,
  `Papers.arxiv_2402_15022.activeSet`, `Papers.arxiv_2402_15022.sublevelSet`,
  `Papers.arxiv_2402_15022.primalLagrangian`, `Papers.arxiv_2402_15022.convexSubdiff`
- `Papers.arxiv_2402_15022.IsUniformlyConvexOfOrder`,
  `Papers.arxiv_2402_15022.IsUniformlyConvexComposite`
- `Papers.arxiv_2402_15022.SatisfiesKLOnCompact`,
  `Papers.arxiv_2402_15022.SatisfiesKLOnCompact.of_hasLocalSubdiffKLAt`,
  `Papers.arxiv_2402_15022.satisfiesKLOnCompact_infDist_bound`
- `Papers.arxiv_2402_15022.HasSmoothData`,
  `Papers.arxiv_2402_15022.HasFeasibleBoundedSublevels`,
  `Papers.arxiv_2402_15022.HasMFCQ`
- `Papers.arxiv_2402_15022.mtaObjModel`, `Papers.arxiv_2402_15022.mtaConModel`,
  `Papers.arxiv_2402_15022.mtaSubproblemFeasibleSet`, `Papers.arxiv_2402_15022.IsMTADescent`,
  `Papers.arxiv_2402_15022.subproblemLagrangian`
- `Papers.arxiv_2402_15022.IsMTAApproxKKT`, `Papers.arxiv_2402_15022.IsKKTPoint`,
  `Papers.arxiv_2402_15022.kktOptimalityMeasure`

## Source correspondence

Compiled TeX `ex_article_rev2.tex` (`arXiv:2402.15022`):
- Section 1–2 (Problem `(1.1)`, Definition 2.1, `(2.5)`): `compositeObj`,
  `feasibleSet`, `convexSubdiff`, `IsUniformlyConvexOfOrder`, `IsUniformlyConvexComposite`,
  `SatisfiesKLOnCompact`.
- Section 3 (Assumptions 1–3, Algorithm 1, `(3.4)`): `HasSmoothData`,
  `HasFeasibleBoundedSublevels`, `HasMFCQ`, `mtaObjModel`,
  `mtaConModel`, `mtaSubproblemFeasibleSet`, `IsMTADescent`.
- Section 4 and Section 4.3 (Assumption 4):
  `IsMTAApproxKKT`, `IsKKTPoint`, `kktOptimalityMeasure`, `primalLagrangian`,
  `subproblemLagrangian`.

## Formalization Notes

None for the definitions in this module; see `README.md#formalization-notes` for downstream
theorems.
-/

public section

open Filter Set Topology Finset
open scoped BigOperators RealInnerProductSpace Gradient

namespace Papers.arxiv_2402_15022

/-! ### 1. Problem Formulation, Feasible Set, and Primal Lagrangian -/

section BasicDefs

variable {E : Type*}

/-- Composite objective `F(x) = F₀(x) + h(x)` of a smooth-plus-nonsmooth minimization problem. -/
def compositeObj (F₀ h : E → ℝ) (x : E) : ℝ := F₀ x + h x

theorem compositeObj_def (F₀ h : E → ℝ) (x : E) : compositeObj F₀ h x = F₀ x + h x := by rfl

@[simp, grind =]
theorem compositeObj_apply (F₀ h : E → ℝ) (x : E) : compositeObj F₀ h x = F₀ x + h x := by rfl

/-- Feasible set `{x ∈ E | ∀ i : Fin m, F i x ≤ 0}` of a finitely constrained problem. -/
def feasibleSet {m : ℕ} (F : Fin m → E → ℝ) : Set E := {x : E | ∀ i : Fin m, F i x ≤ 0}

theorem feasibleSet_def {m : ℕ} (F : Fin m → E → ℝ) :
    feasibleSet F = {x : E | ∀ i : Fin m, F i x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {m : ℕ} {F : Fin m → E → ℝ} {x : E} :
    x ∈ feasibleSet F ↔ ∀ i : Fin m, F i x ≤ 0 := by rfl

/-- Active constraint index set `{i : Fin m | F i x = 0}` at `x : E`. -/
def activeSet {m : ℕ} (F : Fin m → E → ℝ) (x : E) : Set (Fin m) := {i : Fin m | F i x = 0}

theorem activeSet_def {m : ℕ} (F : Fin m → E → ℝ) (x : E) :
    activeSet F x = {i : Fin m | F i x = 0} := by rfl

@[simp, grind =]
theorem mem_activeSet_iff {m : ℕ} {F : Fin m → E → ℝ} {x : E} {i : Fin m} :
    i ∈ activeSet F x ↔ F i x = 0 := by rfl

/-- Feasible sublevel set `{x ∈ feasibleSet F | compositeObj F₀ h x ≤ compositeObj F₀ h x₀}`. -/
def sublevelSet {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x₀ : E) : Set E :=
  {x : E | x ∈ feasibleSet F ∧ compositeObj F₀ h x ≤ compositeObj F₀ h x₀}

theorem sublevelSet_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x₀ : E) :
    sublevelSet F₀ h F x₀ =
      {x : E | x ∈ feasibleSet F ∧ compositeObj F₀ h x ≤ compositeObj F₀ h x₀} := by rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {x₀ x : E} :
    x ∈ sublevelSet F₀ h F x₀ ↔
      x ∈ feasibleSet F ∧ compositeObj F₀ h x ≤ compositeObj F₀ h x₀ := by rfl

/-- Primal Lagrangian `F₀(x) + h(x) + ∑ i, u i * F i x` associated with multipliers `u`. -/
def primalLagrangian {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E) (u : Fin m → ℝ) : ℝ :=
  compositeObj F₀ h x + ∑ i : Fin m, u i * F i x

theorem primalLagrangian_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E)
    (u : Fin m → ℝ) :
    primalLagrangian F₀ h F x u = compositeObj F₀ h x + ∑ i : Fin m, u i * F i x := by rfl

@[simp, grind =]
theorem primalLagrangian_apply {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E)
    (u : Fin m → ℝ) :
    primalLagrangian F₀ h F x u = F₀ x + h x + ∑ i : Fin m, u i * F i x := by
  simp [primalLagrangian_def]

end BasicDefs

/-! ### 2. Convex Subdifferential, Uniform Convexity, and Kurdyka–Łojasiewicz Property -/

section SubdiffAndUniformConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex subdifferential of `h : E → ℝ` at `x : E`, represented in `E` via the inner-product
pairing `innerₗ E`: `v ∈ convexSubdiff h x ↔ ∀ y, h x + ⟪v, y - x⟫ ≤ h y`. -/
noncomputable def convexSubdiff (h : E → ℝ) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x

theorem convexSubdiff_def (h : E → ℝ) (x : E) :
    convexSubdiff h x = TauCeti.subdifferential (innerₗ E) (fun y ↦ (h y : EReal)) x := by rfl

@[simp, grind =]
theorem mem_convexSubdiff_iff {h : E → ℝ} {x v : E} :
    v ∈ convexSubdiff h x ↔ ∀ y : E, h x + ⟪v, y - x⟫ ≤ h y := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Uniform convexity of differentiable `φ : E → ℝ` of order `θ > 0` with constant `σ > 0`:
`φ x + ⟪∇ φ x, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤ φ y` for all `x, y : E`. -/
def IsUniformlyConvexOfOrder [CompleteSpace E] (φ : E → ℝ) (θ σ : ℝ) : Prop :=
  0 < θ ∧ 0 < σ ∧ (∀ x y : E, φ x + ⟪∇ φ x, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤ φ y) ∧
    Differentiable ℝ φ

theorem isUniformlyConvexOfOrder_def [CompleteSpace E] (φ : E → ℝ) (θ σ : ℝ) :
    IsUniformlyConvexOfOrder φ θ σ =
      (0 < θ ∧ 0 < σ ∧ (∀ x y : E, φ x + ⟪∇ φ x, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤ φ y) ∧
        Differentiable ℝ φ) := by rfl

@[simp, grind =]
theorem isUniformlyConvexOfOrder_iff [CompleteSpace E] {φ : E → ℝ} {θ σ : ℝ} :
    IsUniformlyConvexOfOrder φ θ σ ↔
      0 < θ ∧ 0 < σ ∧ (∀ x y : E, φ x + ⟪∇ φ x, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤ φ y) ∧
        Differentiable ℝ φ := by rfl

/-- Composite uniform convexity of `F₀ + h` (with `F₀` differentiable) of order `θ > 0` with
constant `σ > 0` along all subgradients `Λ ∈ convexSubdiff h x`. -/
def IsUniformlyConvexComposite [CompleteSpace E] (F₀ h : E → ℝ) (θ σ : ℝ) : Prop :=
  0 < θ ∧ 0 < σ ∧ (∀ x y Λ : E, Λ ∈ convexSubdiff h x →
    compositeObj F₀ h x + ⟪∇ F₀ x + Λ, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤ compositeObj F₀ h y) ∧
    Differentiable ℝ F₀

theorem isUniformlyConvexComposite_def [CompleteSpace E] (F₀ h : E → ℝ) (θ σ : ℝ) :
    IsUniformlyConvexComposite F₀ h θ σ =
      (0 < θ ∧ 0 < σ ∧ (∀ x y Λ : E, Λ ∈ convexSubdiff h x →
        compositeObj F₀ h x + ⟪∇ F₀ x + Λ, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤
          compositeObj F₀ h y) ∧ Differentiable ℝ F₀) := by rfl

@[simp, grind =]
theorem isUniformlyConvexComposite_iff [CompleteSpace E] {F₀ h : E → ℝ} {θ σ : ℝ} :
    IsUniformlyConvexComposite F₀ h θ σ ↔
      0 < θ ∧ 0 < σ ∧ (∀ x y Λ : E, Λ ∈ convexSubdiff h x →
        compositeObj F₀ h x + ⟪∇ F₀ x + Λ, y - x⟫ + (σ / θ) * ‖y - x‖ ^ θ ≤
          compositeObj F₀ h y) ∧ Differentiable ℝ F₀ := by rfl

/-- If `F₀` is uniformly convex of order `(θ, σ)`, then `F₀ + h` is composite uniformly convex of
order `(θ, σ)` at every convex subgradient of `h`. -/
theorem IsUniformlyConvexOfOrder.toComposite [CompleteSpace E] {F₀ h : E → ℝ} {θ σ : ℝ}
    (hF₀ : IsUniformlyConvexOfOrder F₀ θ σ) :
    IsUniformlyConvexComposite F₀ h θ σ := by
  refine ⟨hF₀.1, hF₀.2.1, fun x y Λ hΛ ↦ ?_, hF₀.2.2.2⟩
  have h1 := hF₀.2.2.1 x y
  have h2 := (mem_convexSubdiff_iff.mp hΛ) y
  simp only [compositeObj_apply, inner_add_left]
  linarith

end SubdiffAndUniformConvex

section KLProperty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformized Kurdyka–Łojasiewicz property of a proper lower semicontinuous extended-real
function `f : E → EReal` on a nonempty compact set `Ω` on which `f` takes the constant finite value
`f_star`: there exist `δ > 0`, `ε > 0`, and a concave differentiable desingularizing function `κ`
(`TauCeti.IsDesingularizingOn ε κ`) such that `VariationalAnalysis.SatisfiesSubdiffKLOn` holds on
`{x | Metric.infDist x Ω ≤ δ}`. -/
def SatisfiesKLOnCompact (f : E → EReal) (Ω : Set E) (f_star : ℝ) : Prop :=
  IsCompact Ω ∧ Ω.Nonempty ∧ LowerSemicontinuous f ∧ (∀ x, f x ≠ ⊥) ∧
    (∀ x ∈ Ω, f x = (f_star : EReal)) ∧
    ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ κ : ℝ → ℝ,
      VariationalAnalysis.SatisfiesSubdiffKLOn f {x : E | Metric.infDist x Ω ≤ δ} f_star ε κ

theorem satisfiesKLOnCompact_def (f : E → EReal) (Ω : Set E) (f_star : ℝ) :
    SatisfiesKLOnCompact f Ω f_star =
      (IsCompact Ω ∧ Ω.Nonempty ∧ LowerSemicontinuous f ∧ (∀ x, f x ≠ ⊥) ∧
        (∀ x ∈ Ω, f x = (f_star : EReal)) ∧
        ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ κ : ℝ → ℝ,
          VariationalAnalysis.SatisfiesSubdiffKLOn f {x : E | Metric.infDist x Ω ≤ δ}
            f_star ε κ) := by rfl

@[simp, grind =]
theorem satisfiesKLOnCompact_iff {f : E → EReal} {Ω : Set E} {f_star : ℝ} :
    SatisfiesKLOnCompact f Ω f_star ↔
      IsCompact Ω ∧ Ω.Nonempty ∧ LowerSemicontinuous f ∧ (∀ x, f x ≠ ⊥) ∧
        (∀ x ∈ Ω, f x = (f_star : EReal)) ∧
        ∃ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ κ : ℝ → ℝ,
          VariationalAnalysis.SatisfiesSubdiffKLOn f {x : E | Metric.infDist x Ω ≤ δ}
            f_star ε κ := by rfl

/-- Pointwise local Kurdyka–Łojasiewicz hypotheses across a nonempty compact level set `Ω` of a
proper lower semicontinuous function imply `SatisfiesKLOnCompact`. -/
theorem SatisfiesKLOnCompact.of_hasLocalSubdiffKLAt {f : E → EReal} {Ω : Set E} {f_star : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) (hconst : ∀ x ∈ Ω, f x = (f_star : EReal))
    (hkl : ∀ x ∈ Ω, VariationalAnalysis.HasLocalSubdiffKLAt f x) :
    SatisfiesKLOnCompact f Ω f_star := by
  obtain ⟨ε₀, hε₀_pos, η, κ, hsat⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hconst hkl
  refine ⟨hΩ_comp, hΩ_ne, hlsc, hbot, hconst, ε₀ / 2, half_pos hε₀_pos, η, hsat.1.eta_pos, κ, ?_⟩
  exact hsat.mono_set fun x hx ↦ by
    change Metric.infDist x Ω < ε₀
    change Metric.infDist x Ω ≤ ε₀ / 2 at hx
    linarith

/-- Under `VariationalAnalysis.SatisfiesSubdiffKLOn`, at every `x ∈ U` with nonempty limiting
subdifferential and `(f x).toReal ∈ Set.Ioo f_star (f_star + ε)`, the distance-to-zero slope
`Metric.infDist 0 (VariationalAnalysis.limitingSubdiff f x)` satisfies
`1 ≤ deriv κ ((f x).toReal - f_star) * Metric.infDist 0 (VariationalAnalysis.limitingSubdiff f x)`.
-/
theorem satisfiesKLOnCompact_infDist_bound {f : E → EReal} {U : Set E} {f_star ε : ℝ}
    {κ : ℝ → ℝ} (hsat : VariationalAnalysis.SatisfiesSubdiffKLOn f U f_star ε κ)
    {x : E} (hx : x ∈ U) (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (hval : (f x).toReal ∈ Set.Ioo f_star (f_star + ε))
    (hne : (VariationalAnalysis.limitingSubdiff f x).Nonempty) :
    1 ≤ deriv κ ((f x).toReal - f_star) *
      Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x) := by
  have hr : (f x).toReal - f_star ∈ Set.Ioo 0 ε :=
    ⟨by linarith [hval.1], by linarith [hval.2]⟩
  have hpos : 0 ≤ deriv κ ((f x).toReal - f_star) := (hsat.1.deriv_pos hr).le
  exact (VariationalAnalysis.infDist_zero_limitingSubdiff_iff_forall_le hne hpos).mp
    (hsat.2 x hx hbot htop hval)

end KLProperty

/-! ### 3. Standing Assumptions -/

section BoundedSublevelsAssumption

variable {E : Type*} [PseudoMetricSpace E]

/-- Feasibility and sublevel-boundedness assumption: `feasibleSet F` is nonempty and every feasible
sublevel set `sublevelSet F₀ h F x₀` (`x₀ ∈ feasibleSet F`) is bounded. -/
def HasFeasibleBoundedSublevels {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) : Prop :=
  (feasibleSet F).Nonempty ∧ ∀ x₀ ∈ feasibleSet F, Bornology.IsBounded (sublevelSet F₀ h F x₀)

theorem hasFeasibleBoundedSublevels_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) :
    HasFeasibleBoundedSublevels F₀ h F =
      ((feasibleSet F).Nonempty ∧
        ∀ x₀ ∈ feasibleSet F, Bornology.IsBounded (sublevelSet F₀ h F x₀)) := by rfl

@[simp, grind =]
theorem hasFeasibleBoundedSublevels_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} :
    HasFeasibleBoundedSublevels F₀ h F ↔
      (feasibleSet F).Nonempty ∧
        ∀ x₀ ∈ feasibleSet F, Bornology.IsBounded (sublevelSet F₀ h F x₀) := by rfl

end BoundedSublevelsAssumption

section SmoothAssumption

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothness and convexity data assumption: `F₀` is `C^p` (`p ≥ 1`) with `L_p`-Lipschitz `p`-th
iterated Fréchet derivative (`L_p > 0`), each constraint `F i` is `C^q` (`q ≥ 1`) with
`L_q i`-Lipschitz `q`-th iterated Fréchet derivative (`L_q i > 0`), and `h` is convex and
continuous on `E` (noting that any finite-valued convex continuous function on a finite-dimensional
normed space is locally Lipschitz). -/
def HasSmoothData {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (L_p : ℝ) (L_q : Fin m → ℝ) : Prop :=
  1 ≤ p ∧ 1 ≤ q ∧ 0 < L_p ∧ (∀ i, 0 < L_q i) ∧
    ContDiff ℝ p F₀ ∧ Optimization.HasLipschitzIteratedFDeriv F₀ p L_p ∧
    (∀ i, ContDiff ℝ q (F i)) ∧ (∀ i, Optimization.HasLipschitzIteratedFDeriv (F i) q (L_q i)) ∧
    ConvexOn ℝ Set.univ h ∧ Continuous h

theorem hasSmoothData_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (L_p : ℝ) (L_q : Fin m → ℝ) :
    HasSmoothData F₀ h F p q L_p L_q =
      (1 ≤ p ∧ 1 ≤ q ∧ 0 < L_p ∧ (∀ i, 0 < L_q i) ∧
        ContDiff ℝ p F₀ ∧ Optimization.HasLipschitzIteratedFDeriv F₀ p L_p ∧
        (∀ i, ContDiff ℝ q (F i)) ∧
        (∀ i, Optimization.HasLipschitzIteratedFDeriv (F i) q (L_q i)) ∧
        ConvexOn ℝ Set.univ h ∧ Continuous h) := by rfl

@[simp, grind =]
theorem hasSmoothData_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {p q : ℕ}
    {L_p : ℝ} {L_q : Fin m → ℝ} :
    HasSmoothData F₀ h F p q L_p L_q ↔
      1 ≤ p ∧ 1 ≤ q ∧ 0 < L_p ∧ (∀ i, 0 < L_q i) ∧
        ContDiff ℝ p F₀ ∧ Optimization.HasLipschitzIteratedFDeriv F₀ p L_p ∧
        (∀ i, ContDiff ℝ q (F i)) ∧
        (∀ i, Optimization.HasLipschitzIteratedFDeriv (F i) q (L_q i)) ∧
        ConvexOn ℝ Set.univ h ∧ Continuous h := by rfl

end SmoothAssumption

section MFCQAssumption

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Mangasarian–Fromovitz constraint qualification (MFCQ) on `feasibleSet F`: at every feasible
point `x`, there exists a direction `d : E` satisfying `⟪∇ (F i) x, d⟫ < 0` for all active
constraints `i ∈ activeSet F x`. -/
def HasMFCQ {m : ℕ} (F : Fin m → E → ℝ) : Prop :=
  ∀ x ∈ feasibleSet F, ∃ d : E, ∀ i ∈ activeSet F x, ⟪∇ (F i) x, d⟫ < 0

theorem hasMFCQ_def {m : ℕ} (F : Fin m → E → ℝ) :
    HasMFCQ F =
      (∀ x ∈ feasibleSet F, ∃ d : E, ∀ i ∈ activeSet F x, ⟪∇ (F i) x, d⟫ < 0) := by rfl

@[simp, grind =]
theorem hasMFCQ_iff {m : ℕ} {F : Fin m → E → ℝ} :
    HasMFCQ F ↔
      ∀ x ∈ feasibleSet F, ∃ d : E, ∀ i ∈ activeSet F x, ⟪∇ (F i) x, d⟫ < 0 := by rfl

end MFCQAssumption

/-! ### 4. Regularized Moving Taylor Models, Subproblem, and KKT Conditions -/

section Models

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Doubly regularized Taylor objective model
`T_p^{F₀}(y; x) + (M_p / (p + 1)!) * ‖y - x‖^(p + 1) + (M / (q + 1)!) * ‖y - x‖^(q + 1)`. -/
noncomputable def mtaObjModel (F₀ : E → ℝ) (p q : ℕ) (M_p M : ℝ) (y x : E) : ℝ :=
  Optimization.highOrderTaylorPoly F₀ p x y +
    (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) +
    (M / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1)

theorem mtaObjModel_def (F₀ : E → ℝ) (p q : ℕ) (M_p M : ℝ) (y x : E) :
    mtaObjModel F₀ p q M_p M y x =
      Optimization.highOrderTaylorPoly F₀ p x y +
        (M_p / ((p + 1).factorial : ℝ)) * ‖y - x‖ ^ (p + 1) +
        (M / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) := by rfl

@[simp, grind =]
theorem mtaObjModel_self (F₀ : E → ℝ) (p q : ℕ) (M_p M : ℝ) (x : E) :
    mtaObjModel F₀ p q M_p M x x = F₀ x := by
  simp [mtaObjModel_def]

/-- Regularized Taylor constraint model
`T_q^{Fi}(y; x) + (M_q / (q + 1)!) * ‖y - x‖^(q + 1)`. -/
noncomputable def mtaConModel (Fi : E → ℝ) (q : ℕ) (M_q : ℝ) (y x : E) : ℝ :=
  Optimization.highOrderTaylorPoly Fi q x y +
    (M_q / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1)

theorem mtaConModel_def (Fi : E → ℝ) (q : ℕ) (M_q : ℝ) (y x : E) :
    mtaConModel Fi q M_q y x =
      Optimization.highOrderTaylorPoly Fi q x y +
        (M_q / ((q + 1).factorial : ℝ)) * ‖y - x‖ ^ (q + 1) := by rfl

@[simp, grind =]
theorem mtaConModel_self (Fi : E → ℝ) (q : ℕ) (M_q : ℝ) (x : E) :
    mtaConModel Fi q M_q x x = Fi x := by
  simp [mtaConModel_def]

/-- Subproblem feasible set `{y ∈ E | ∀ i, mtaConModel (F i) q (M_q i) y x ≤ 0}` centered at `x`. -/
def mtaSubproblemFeasibleSet {m : ℕ} (F : Fin m → E → ℝ) (q : ℕ) (M_q : Fin m → ℝ) (x : E) :
    Set E :=
  {y : E | ∀ i : Fin m, mtaConModel (F i) q (M_q i) y x ≤ 0}

theorem mtaSubproblemFeasibleSet_def {m : ℕ} (F : Fin m → E → ℝ) (q : ℕ) (M_q : Fin m → ℝ)
    (x : E) :
    mtaSubproblemFeasibleSet F q M_q x =
      {y : E | ∀ i : Fin m, mtaConModel (F i) q (M_q i) y x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_mtaSubproblemFeasibleSet_iff {m : ℕ} {F : Fin m → E → ℝ} {q : ℕ}
    {M_q : Fin m → ℝ} {x y : E} :
    y ∈ mtaSubproblemFeasibleSet F q M_q x ↔
      ∀ i : Fin m, mtaConModel (F i) q (M_q i) y x ≤ 0 := by rfl

/-- Model descent condition
`mtaObjModel F₀ p q M_p M x_next x_curr + h x_next ≤ compositeObj F₀ h x_curr` for a moving Taylor
step from `x_curr` to `x_next`. -/
def IsMTADescent (F₀ h : E → ℝ) (p q : ℕ) (M_p M : ℝ) (x_curr x_next : E) : Prop :=
  mtaObjModel F₀ p q M_p M x_next x_curr + h x_next ≤ compositeObj F₀ h x_curr

theorem isMTADescent_def (F₀ h : E → ℝ) (p q : ℕ) (M_p M : ℝ) (x_curr x_next : E) :
    IsMTADescent F₀ h p q M_p M x_curr x_next =
      (mtaObjModel F₀ p q M_p M x_next x_curr + h x_next ≤ compositeObj F₀ h x_curr) := by rfl

@[simp, grind =]
theorem isMTADescent_iff {F₀ h : E → ℝ} {p q : ℕ} {M_p M : ℝ} {x_curr x_next : E} :
    IsMTADescent F₀ h p q M_p M x_curr x_next ↔
      mtaObjModel F₀ p q M_p M x_next x_curr + h x_next ≤ compositeObj F₀ h x_curr := by rfl

/-- Subproblem Lagrangian
`mtaObjModel F₀ p q M_p M y x + h y + ∑ i, u i * mtaConModel (F i) q (M_q i) y x`. -/
noncomputable def subproblemLagrangian {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (M_p M : ℝ) (M_q : Fin m → ℝ) (y x : E) (u : Fin m → ℝ) : ℝ :=
  mtaObjModel F₀ p q M_p M y x + h y + ∑ i : Fin m, u i * mtaConModel (F i) q (M_q i) y x

theorem subproblemLagrangian_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (M_p M : ℝ) (M_q : Fin m → ℝ) (y x : E) (u : Fin m → ℝ) :
    subproblemLagrangian F₀ h F p q M_p M M_q y x u =
      mtaObjModel F₀ p q M_p M y x + h y + ∑ i : Fin m, u i * mtaConModel (F i) q (M_q i) y x := by
  rfl

@[simp, grind =]
theorem subproblemLagrangian_apply {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (M_p M : ℝ) (M_q : Fin m → ℝ) (y x : E) (u : Fin m → ℝ) :
    subproblemLagrangian F₀ h F p q M_p M M_q y x u =
      mtaObjModel F₀ p q M_p M y x + h y + ∑ i : Fin m, u i * mtaConModel (F i) q (M_q i) y x := by
  rfl

end Models

section KKTAndMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Dynamic approximate Karush–Kuhn–Tucker (A-KKT) conditions for the moving Taylor subproblem at
`(x_curr, x_next)` with multipliers `u : Fin m → ℝ`, subgradient `Λ ∈ convexSubdiff h x_next`, and
tolerances `(η₁, η₂, η₃)`. -/
def IsMTAApproxKKT {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (p q : ℕ)
    (M_p M : ℝ) (M_q : Fin m → ℝ) (η₁ η₂ η₃ : ℝ)
    (x_curr x_next : E) (u : Fin m → ℝ) (Λ : E) : Prop :=
  (∀ i, 0 ≤ u i) ∧
  Λ ∈ convexSubdiff h x_next ∧
  ‖∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ +
      ∑ i : Fin m, u i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next‖ ≤
    η₁ * ‖x_next - x_curr‖ ^ min p q ∧
  (∀ i : Fin m, |u i * mtaConModel (F i) q (M_q i) x_next x_curr| ≤
    (η₂ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) ∧
  (∀ i : Fin m, max 0 (mtaConModel (F i) q (M_q i) x_next x_curr) ≤
    (η₃ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1))

theorem isMTAApproxKKT_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ)
    (p q : ℕ) (M_p M : ℝ) (M_q : Fin m → ℝ) (η₁ η₂ η₃ : ℝ)
    (x_curr x_next : E) (u : Fin m → ℝ) (Λ : E) :
    IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u Λ =
      ((∀ i, 0 ≤ u i) ∧
      Λ ∈ convexSubdiff h x_next ∧
      ‖∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ +
          ∑ i : Fin m, u i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next‖ ≤
        η₁ * ‖x_next - x_curr‖ ^ min p q ∧
      (∀ i : Fin m, |u i * mtaConModel (F i) q (M_q i) x_next x_curr| ≤
        (η₂ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) ∧
      (∀ i : Fin m, max 0 (mtaConModel (F i) q (M_q i) x_next x_curr) ≤
        (η₃ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1))) := by rfl

@[simp, grind =]
theorem isMTAApproxKKT_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ}
    {p q : ℕ} {M_p M : ℝ} {M_q : Fin m → ℝ} {η₁ η₂ η₃ : ℝ}
    {x_curr x_next : E} {u : Fin m → ℝ} {Λ : E} :
    IsMTAApproxKKT F₀ h F p q M_p M M_q η₁ η₂ η₃ x_curr x_next u Λ ↔
      (∀ i, 0 ≤ u i) ∧
      Λ ∈ convexSubdiff h x_next ∧
      ‖∇ (fun y ↦ mtaObjModel F₀ p q M_p M y x_curr) x_next + Λ +
          ∑ i : Fin m, u i • ∇ (fun y ↦ mtaConModel (F i) q (M_q i) y x_curr) x_next‖ ≤
        η₁ * ‖x_next - x_curr‖ ^ min p q ∧
      (∀ i : Fin m, |u i * mtaConModel (F i) q (M_q i) x_next x_curr| ≤
        (η₂ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) ∧
      (∀ i : Fin m, max 0 (mtaConModel (F i) q (M_q i) x_next x_curr) ≤
        (η₃ / ((q + 1).factorial : ℝ)) * ‖x_next - x_curr‖ ^ (q + 1)) := by rfl

/-- First-order Karush–Kuhn–Tucker (KKT) stationarity for the composite constrained minimization
problem: feasibility `x ∈ feasibleSet F` together with nonnegative multipliers `u` and subgradient
`Λ ∈ convexSubdiff h x` satisfying stationarity and complementary slackness. -/
def IsKKTPoint {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E) : Prop :=
  x ∈ feasibleSet F ∧
    ∃ (u : Fin m → ℝ) (Λ : E), (∀ i, 0 ≤ u i) ∧ Λ ∈ convexSubdiff h x ∧
      ∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x = 0 ∧
      ∀ i : Fin m, u i * F i x = 0

theorem isKKTPoint_def {m : ℕ} (F₀ h : E → ℝ) (F : Fin m → E → ℝ) (x : E) :
    IsKKTPoint F₀ h F x =
      (x ∈ feasibleSet F ∧
        ∃ (u : Fin m → ℝ) (Λ : E), (∀ i, 0 ≤ u i) ∧ Λ ∈ convexSubdiff h x ∧
          ∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x = 0 ∧
          ∀ i : Fin m, u i * F i x = 0) := by rfl

@[simp, grind =]
theorem isKKTPoint_iff {m : ℕ} {F₀ h : E → ℝ} {F : Fin m → E → ℝ} {x : E} :
    IsKKTPoint F₀ h F x ↔
      x ∈ feasibleSet F ∧
        ∃ (u : Fin m → ℝ) (Λ : E), (∀ i, 0 ≤ u i) ∧ Λ ∈ convexSubdiff h x ∧
          ∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x = 0 ∧
          ∀ i : Fin m, u i * F i x = 0 := by rfl

/-- KKT stationarity and complementarity violation measure
`max(‖∇F₀(x) + Λ + ∑_i u_i ∇(F i)(x)‖, max_i (-u_i F_i(x))^(q / (q + 1)))`. -/
noncomputable def kktOptimalityMeasure {m : ℕ} (F₀ : E → ℝ)
    (F : Fin m → E → ℝ) (q : ℕ) (x : E) (u : Fin m → ℝ) (Λ : E) : ℝ :=
  max ‖∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x‖
    (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
      (fun (j : Option (Fin m)) ↦
        match j with
        | none => (0 : ℝ)
        | some i => (-u i * F i x) ^ ((q : ℝ) / ((q : ℝ) + 1))))

theorem kktOptimalityMeasure_def {m : ℕ} (F₀ : E → ℝ) (F : Fin m → E → ℝ)
    (q : ℕ) (x : E) (u : Fin m → ℝ) (Λ : E) :
    kktOptimalityMeasure F₀ F q x u Λ =
      max ‖∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x‖
        (Finset.univ.sup' ⟨none, Finset.mem_univ none⟩
          (fun (j : Option (Fin m)) ↦
            match j with
            | none => (0 : ℝ)
            | some i => (-u i * F i x) ^ ((q : ℝ) / ((q : ℝ) + 1)))) := by rfl

/-- Nonnegativity of `kktOptimalityMeasure`. -/
theorem kktOptimalityMeasure_nonneg {m : ℕ} (F₀ : E → ℝ)
    (F : Fin m → E → ℝ) (q : ℕ) (x : E) (u : Fin m → ℝ) (Λ : E) :
    0 ≤ kktOptimalityMeasure F₀ F q x u Λ :=
  (norm_nonneg _).trans (le_max_left _ _)

/-- The Lagrangian stationarity residual is bounded above by `kktOptimalityMeasure`. -/
theorem norm_lagrangian_grad_le_kktOptimalityMeasure {m : ℕ} (F₀ : E → ℝ)
    (F : Fin m → E → ℝ) (q : ℕ) (x : E) (u : Fin m → ℝ) (Λ : E) :
    ‖∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x‖ ≤ kktOptimalityMeasure F₀ F q x u Λ :=
  le_max_left _ _

/-- Every complementarity violation power `(-u i * F i x) ^ (q / (q + 1))` is bounded above by
`kktOptimalityMeasure`. -/
theorem complementarity_rpow_le_kktOptimalityMeasure {m : ℕ} (F₀ : E → ℝ)
    (F : Fin m → E → ℝ) (q : ℕ) (x : E) (u : Fin m → ℝ) (Λ : E) (i : Fin m) :
    (-u i * F i x) ^ ((q : ℝ) / ((q : ℝ) + 1)) ≤ kktOptimalityMeasure F₀ F q x u Λ := by
  refine le_trans ?_ (le_max_right _ _)
  exact Finset.le_sup'
    (f := fun (j : Option (Fin m)) ↦ match j with
      | none => (0 : ℝ)
      | some k => (-u k * F k x) ^ ((q : ℝ) / ((q : ℝ) + 1)))
    (Finset.mem_univ (some i))

/-- Upper-bound characterization of `kktOptimalityMeasure` for nonnegative bounds `B ≥ 0`. -/
theorem kktOptimalityMeasure_le_iff {m : ℕ} {F₀ : E → ℝ}
    {F : Fin m → E → ℝ} {q : ℕ} {x : E} {u : Fin m → ℝ} {Λ : E} {B : ℝ} (hB : 0 ≤ B) :
    kktOptimalityMeasure F₀ F q x u Λ ≤ B ↔
      ‖∇ F₀ x + Λ + ∑ i : Fin m, u i • ∇ (F i) x‖ ≤ B ∧
      ∀ i : Fin m, (-u i * F i x) ^ ((q : ℝ) / ((q : ℝ) + 1)) ≤ B := by
  rw [kktOptimalityMeasure_def, max_le_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h i
    exact (Finset.le_sup' (s := Finset.univ)
      (f := fun (j : Option (Fin m)) ↦ match j with
        | none => (0 : ℝ)
        | some k => (-u k * F k x) ^ ((q : ℝ) / ((q : ℝ) + 1)))
      (Finset.mem_univ (some i))).trans h
  · intro h
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    cases j with
    | none => exact hB
    | some i => exact h i

/-- Any feasible point `x` with `u ≥ 0`, `Λ ∈ convexSubdiff h x`, `q ≥ 1`, and vanishing
`kktOptimalityMeasure` satisfies `IsKKTPoint`. -/
theorem isKKTPoint_of_kktOptimalityMeasure_eq_zero {m : ℕ} {F₀ h : E → ℝ}
    {F : Fin m → E → ℝ} {q : ℕ} (hq : 1 ≤ q) {x : E} {u : Fin m → ℝ} {Λ : E}
    (hx : x ∈ feasibleSet F) (hu : ∀ i, 0 ≤ u i) (hΛ : Λ ∈ convexSubdiff h x)
    (hM0 : kktOptimalityMeasure F₀ F q x u Λ = 0) :
    IsKKTPoint F₀ h F x := by
  refine ⟨hx, u, Λ, hu, hΛ, ?_, fun i ↦ ?_⟩
  · have hle := norm_lagrangian_grad_le_kktOptimalityMeasure F₀ F q x u Λ
    rw [hM0] at hle
    exact norm_le_zero_iff.mp hle
  · have hle := complementarity_rpow_le_kktOptimalityMeasure F₀ F q x u Λ i
    rw [hM0] at hle
    have hnn : 0 ≤ -u i * F i x := by nlinarith [hu i, hx i]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hzero : -u i * F i x = 0 := by
      by_contra hne
      have hpos : 0 < -u i * F i x := lt_of_le_of_ne hnn (Ne.symm hne)
      linarith [Real.rpow_pos_of_pos hpos ((q : ℝ) / ((q : ℝ) + 1))]
    linarith

end KKTAndMeasure

end Papers.arxiv_2402_15022
