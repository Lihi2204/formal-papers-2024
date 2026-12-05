module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "ADMM for Structured
   Fractional Minimization", arXiv:2411.07496, https://arxiv.org/abs/2411.07496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.NesterovSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Problem Formulation, Assumptions, and FADMM Definitions for `arXiv:2411.07496`

Core carriers, problem objective, standing assumptions, stationarity concepts, modified augmented
Lagrangians, majorization-minimization subproblems, and algorithmic trajectories for Ganzhao Yuan,
*ADMM for Structured Fractional Minimization* (`arXiv:2411.07496`).

## Main declarations

* `Papers.arxiv_2411_07496.effDom`, `extQuotient`, `numerator`, `fractionalObj`:
  effective domain, extended-real quotient, structured numerator, and fractional objective.
* `Papers.arxiv_2411_07496.IsBoundedEffectiveDomain`, `IsLSmooth`,
  `HasExactProximalOperators`, `IsDenomRegularD`, `IsDenomRegularQ`, `IsDenomRegular`:
  standing assumptions on the structured fractional program.
* `Papers.arxiv_2411_07496.realSubdiff`, `IsCriticalPoint`:
  primal limiting subdifferential of real-valued functions and lifted critical points.
* `Papers.arxiv_2411_07496.lagSmooth`, `modAugNumReal`, `modAugLagD`, `modAugLagQ`,
  `penaltySeq`, `smoothSeq`, `IsAdmissibleSchedule`, `majObjD`, `majObjQ`,
  `IsFADMMDTrajectory`, `IsFADMMQTrajectory`:
  modified augmented Lagrangians, schedules, majorization models, and FADMM-D / FADMM-Q iterates.
* `Papers.arxiv_2411_07496.IsBoundedTrajectoryObjective`, `IsLargeInitialPenalty`,
  `stepSqResidual`, `stepNormResidual`, `liftedQuotient`, `critStationaritySet`, `critResidual`,
  `IsEpsCriticalPoint`:
  trajectory bounds, residuals, and approximate critical points.

## Source correspondence

Read against `main.tex` (`arXiv:2411.07496`):
* `\label{eq:main}` and `main.tex:861, 895-898`: `effDom`, `extQuotient`, `numerator`,
  `fractionalObj`.
* `\label{ass:x}`, `\label{ass:d}`:
  `IsBoundedEffectiveDomain`, `IsLSmooth`, `abs_sub_inner_grad_le_of_isLSmooth`,
  `HasExactProximalOperators`, `IsDenomRegularD`, `IsDenomRegularQ`, `IsDenomRegular`.
* `\label{def:c:point}`: `IsCriticalPoint`.
* `\label{eq:L}`, `\label{alg:main}`:
  `lagSmooth`, `modAugNumReal`, `modAugLagD`, `modAugLagQ`, `penaltySeq`, `smoothSeq`,
  `IsAdmissibleSchedule`, `majSmooth`, `majConcave`, `majDenomD`, `majDenomQ`, `curvModulusD`,
  `curvModulusQ`, `majObjD`, `majObjQ`, `yCenter`, `yProxCheck`, `IsFADMMDTrajectory`,
  `IsFADMMQTrajectory`.
* `\label{ass:ud}`, `\label{ass:beta0}`: `IsBoundedTrajectoryObjective`, `IsLargeInitialPenalty`.
* `\label{def:c:point:eps}`: `liftedQuotient`, `critStationaritySet`, `critResidual`,
  `IsEpsCriticalPoint`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07496

open Filter Set Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace Gradient

/-! ### Effective Domain, Extended Quotient, and Fractional Objective -/

section ExtQuotient

variable {X : Type*}

/-- Effective domain `{x | φ x < ⊤}` of an extended-real function `φ : X → EReal`. -/
def effDom (φ : X → EReal) : Set X :=
  {x | φ x < ⊤}

theorem effDom_def (φ : X → EReal) : effDom φ = {x | φ x < ⊤} := by
  rfl

@[grind =]
theorem mem_effDom_iff {φ : X → EReal} {x : X} : x ∈ effDom φ ↔ φ x < ⊤ := by
  rfl

theorem ne_top_of_mem_effDom {φ : X → EReal} {x : X} (hx : x ∈ effDom φ) : φ x ≠ ⊤ :=
  hx.ne

theorem mem_effDom_iff_ne_top {φ : X → EReal} {x : X} : x ∈ effDom φ ↔ φ x ≠ ⊤ := by
  rw [mem_effDom_iff, lt_top_iff_ne_top]

/-- Extended-real quotient `φ₁(x) / φ₂(x)`, equal to `+∞` (`⊤`) whenever `x ∉ effDom φ₁` or
`φ₂ x = 0`. -/
def extQuotient (φ₁ : X → EReal) (φ₂ : X → ℝ) (x : X) : EReal :=
  by classical exact if x ∈ effDom φ₁ ∧ φ₂ x ≠ 0 then (((φ₁ x).toReal / φ₂ x : ℝ) : EReal) else ⊤

theorem extQuotient_def (φ₁ : X → EReal) (φ₂ : X → ℝ) (x : X) :
    extQuotient φ₁ φ₂ x =
      (by classical exact
        if x ∈ effDom φ₁ ∧ φ₂ x ≠ 0 then (((φ₁ x).toReal / φ₂ x : ℝ) : EReal) else ⊤) := by
  rfl

theorem extQuotient_of_mem_of_ne_zero {φ₁ : X → EReal} {φ₂ : X → ℝ} {x : X}
    (hx : x ∈ effDom φ₁) (h₂ : φ₂ x ≠ 0) :
    extQuotient φ₁ φ₂ x = (((φ₁ x).toReal / φ₂ x : ℝ) : EReal) := by
  classical
  dsimp [extQuotient]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hx, h₂⟩)

theorem extQuotient_of_notMem {φ₁ : X → EReal} {φ₂ : X → ℝ} {x : X} (hx : x ∉ effDom φ₁) :
    extQuotient φ₁ φ₂ x = ⊤ := by
  classical
  dsimp [extQuotient]
  split_ifs with h
  · exact False.elim (hx h.1)
  · rfl

theorem extQuotient_of_eq_zero {φ₁ : X → EReal} {φ₂ : X → ℝ} {x : X} (h₂ : φ₂ x = 0) :
    extQuotient φ₁ φ₂ x = ⊤ := by
  classical
  dsimp [extQuotient]
  split_ifs with h
  · exact False.elim (h.2 h₂)
  · rfl

@[simp]
theorem extQuotient_ne_bot (φ₁ : X → EReal) (φ₂ : X → ℝ) (x : X) :
    extQuotient φ₁ φ₂ x ≠ ⊥ := by
  classical
  dsimp [extQuotient]
  split_ifs
  · exact EReal.coe_ne_bot _
  · simp

@[simp]
theorem mem_effDom_extQuotient_iff {φ₁ : X → EReal} {φ₂ : X → ℝ} {x : X} :
    x ∈ effDom (extQuotient φ₁ φ₂) ↔ x ∈ effDom φ₁ ∧ φ₂ x ≠ 0 := by
  classical
  rw [mem_effDom_iff_ne_top, extQuotient]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_ne_top _⟩
  · exact ⟨fun htop ↦ False.elim (htop rfl), fun h' ↦ False.elim (h h')⟩

@[simp]
theorem toReal_extQuotient_of_mem {φ₁ : X → EReal} {φ₂ : X → ℝ} {x : X}
    (hx : x ∈ effDom φ₁) (h₂ : φ₂ x ≠ 0) :
    (extQuotient φ₁ φ₂ x).toReal = (φ₁ x).toReal / φ₂ x := by
  rw [extQuotient_of_mem_of_ne_zero hx h₂, EReal.toReal_coe]

end ExtQuotient

section FractionalObj

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Structured composite numerator `u(x) = δ(x) + (f(x) - g(x) + h(A x))`. -/
def numerator (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (x : X) :
    EReal :=
  δ x + ((f x - g x + h (A x) : ℝ) : EReal)

theorem numerator_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (x : X) :
    numerator f δ g A h x = δ x + ((f x - g x + h (A x) : ℝ) : EReal) := by
  rfl

theorem numerator_ne_bot {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y} {h : Y → ℝ}
    {x : X} (hδ : δ x ≠ ⊥) :
    numerator f δ g A h x ≠ ⊥ := by
  rw [numerator]
  set c : ℝ := f x - g x + h (A x)
  cases hx : δ x using EReal.rec with
  | bot => exact False.elim (hδ hx)
  | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
  | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]; simp

@[simp]
theorem mem_effDom_numerator_iff {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {x : X} :
    x ∈ effDom (numerator f δ g A h) ↔ x ∈ effDom δ := by
  rw [mem_effDom_iff_ne_top, mem_effDom_iff_ne_top, numerator]
  set c : ℝ := f x - g x + h (A x)
  cases δ x using EReal.rec with
  | bot => simp
  | coe r => rw [← EReal.coe_add]; exact ⟨fun _ ↦ EReal.coe_ne_top r, fun _ ↦ EReal.coe_ne_top _⟩
  | top => rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]

theorem toReal_numerator {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y} {h : Y → ℝ}
    {x : X} (hbot : δ x ≠ ⊥) (htop : δ x ≠ ⊤) :
    (numerator f δ g A h x).toReal = f x + (δ x).toReal - g x + h (A x) := by
  have hx : δ x = ((δ x).toReal : EReal) := (EReal.coe_toReal htop hbot).symm
  conv_lhs => rw [numerator, hx, ← EReal.coe_add, EReal.toReal_coe]
  ring

/-- Structured fractional objective `F(x) = u(x) / d(x)` extended by `+∞` outside `dom(u)` or
where `d(x) = 0`. -/
def fractionalObj (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) : X → EReal :=
  extQuotient (numerator f δ g A h) d

theorem fractionalObj_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) :
    fractionalObj f δ g A h d = extQuotient (numerator f δ g A h) d := by
  rfl

@[simp]
theorem mem_effDom_fractionalObj_iff {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {x : X} :
    x ∈ effDom (fractionalObj f δ g A h d) ↔ x ∈ effDom δ ∧ d x ≠ 0 := by
  rw [fractionalObj, mem_effDom_extQuotient_iff, mem_effDom_numerator_iff]

theorem toReal_fractionalObj {f : X → ℝ} {δ : X → EReal} {g : X → ℝ} {A : X →L[ℝ] Y}
    {h : Y → ℝ} {d : X → ℝ} {x : X} (hbot : δ x ≠ ⊥) (hx : x ∈ effDom δ) (hd : d x ≠ 0) :
    (fractionalObj f δ g A h d x).toReal =
      (f x + (δ x).toReal - g x + h (A x)) / d x := by
  rw [fractionalObj, toReal_extQuotient_of_mem (mem_effDom_numerator_iff.2 hx) hd,
    toReal_numerator hbot hx.ne]

/-- Lifted fractional quotient `φ(x, y) = (f(x) + δ(x) - g(x) + h(y)) / d(x)`. -/
def liftedQuotient {E₁ E₂ : Type*} (f : E₁ → ℝ) (δ : E₁ → EReal) (g : E₁ → ℝ) (h : E₂ → ℝ)
    (d : E₁ → ℝ) (x : E₁) (y : E₂) : ℝ :=
  (f x + (δ x).toReal - g x + h y) / d x

theorem liftedQuotient_def {E₁ E₂ : Type*} (f : E₁ → ℝ) (δ : E₁ → EReal) (g : E₁ → ℝ)
    (h : E₂ → ℝ) (d : E₁ → ℝ) (x : E₁) (y : E₂) :
    liftedQuotient f δ g h d x y = (f x + (δ x).toReal - g x + h y) / d x := by
  rfl

end FractionalObj

/-! ### Standing Assumptions and Lifted Critical Points -/

section NormAssumptions

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Boundedness of the effective domain: there exists `x_up > 0` with
`‖x‖ ≤ x_up` for all `x ∈ dom(F)`. -/
def IsBoundedEffectiveDomain (F : X → EReal) (x_up : ℝ) : Prop :=
  0 < x_up ∧ ∀ x ∈ effDom F, ‖x‖ ≤ x_up

theorem isBoundedEffectiveDomain_def (F : X → EReal) (x_up : ℝ) :
    IsBoundedEffectiveDomain F x_up = (0 < x_up ∧ ∀ x ∈ effDom F, ‖x‖ ≤ x_up) := by
  rfl

@[simp]
theorem isBoundedEffectiveDomain_iff {F : X → EReal} {x_up : ℝ} :
    IsBoundedEffectiveDomain F x_up ↔ 0 < x_up ∧ ∀ x ∈ effDom F, ‖x‖ ≤ x_up := by
  rfl

/-- Existence of exact proximal minimizers for `h` and `δ`. -/
def HasExactProximalOperators (δ : X → EReal) (h : Y → ℝ) : Prop :=
  (∀ μ > (0 : ℝ), ∀ y' : Y,
    ∃ y_bar : Y, IsMinOn (fun y ↦ (1 / (2 * μ)) * ‖y - y'‖ ^ 2 + h y) Set.univ y_bar) ∧
  (∀ μ > (0 : ℝ), ∀ x' : X,
    ∃ x_bar : X, IsMinOn (fun x ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) + δ x)
      Set.univ x_bar)

theorem hasExactProximalOperators_def (δ : X → EReal) (h : Y → ℝ) :
    HasExactProximalOperators δ h =
      ((∀ μ > (0 : ℝ), ∀ y' : Y,
        ∃ y_bar : Y, IsMinOn (fun y ↦ (1 / (2 * μ)) * ‖y - y'‖ ^ 2 + h y) Set.univ y_bar) ∧
      (∀ μ > (0 : ℝ), ∀ x' : X,
        ∃ x_bar : X, IsMinOn (fun x ↦ (((1 / (2 * μ)) * ‖x - x'‖ ^ 2 : ℝ) : EReal) + δ x)
          Set.univ x_bar)) := by
  rfl

/-- Universal dual norm bound `z̄ = max(‖z^0‖, C_h)` (`main.tex:1410`). -/
def dualBound (z₀ : Y) (C_h : ℝ) : ℝ :=
  max ‖z₀‖ C_h

theorem dualBound_def (z₀ : Y) (C_h : ℝ) : dualBound z₀ C_h = max ‖z₀‖ C_h := by
  rfl

end NormAssumptions

section InnerAssumptions

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Primal limiting subdifferential `∂φ(x)` of a finite real-valued function `φ : E → ℝ`, defined
via `VariationalAnalysis.innerLimitingSubdiff` of its `EReal` coercion. -/
def realSubdiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) : Set E :=
  VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (φ z : EReal)) x

theorem realSubdiff_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (x : E) :
    realSubdiff φ x = VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (φ z : EReal)) x := by
  rfl

@[simp, grind =]
theorem mem_realSubdiff_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : E → ℝ} {x v : E} :
    v ∈ realSubdiff φ x ↔
      v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (φ z : EReal)) x := by
  rfl

/-- `L_f`-smoothness: `f` is Fréchet differentiable on `X` and its gradient is
`L_f`-Lipschitz continuous (`‖∇ f x - ∇ f x'‖ ≤ L_f * ‖x - x'‖`). -/
def IsLSmooth [CompleteSpace X] (f : X → ℝ) (L_f : ℝ) : Prop :=
  0 ≤ L_f ∧ Differentiable ℝ f ∧ ∀ x x' : X, ‖∇ f x - ∇ f x'‖ ≤ L_f * ‖x - x'‖

theorem isLSmooth_def [CompleteSpace X] (f : X → ℝ) (L_f : ℝ) :
    IsLSmooth f L_f =
      (0 ≤ L_f ∧ Differentiable ℝ f ∧ ∀ x x' : X, ‖∇ f x - ∇ f x'‖ ≤ L_f * ‖x - x'‖) := by
  rfl

@[simp]
theorem isLSmooth_iff [CompleteSpace X] {f : X → ℝ} {L_f : ℝ} :
    IsLSmooth f L_f ↔
      0 ≤ L_f ∧ Differentiable ℝ f ∧ ∀ x x' : X, ‖∇ f x - ∇ f x'‖ ≤ L_f * ‖x - x'‖ := by
  rfl

private lemma convexOn_le_of_hasDerivAt {ψ : X → ℝ} (hconv : ConvexOn ℝ Set.univ ψ)
    {x x' : X} {c : ℝ} (hd : HasDerivAt (fun t : ℝ ↦ ψ (x' + t • (x - x'))) c 0) :
    ψ x' + c ≤ ψ x := by
  have hslope : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (ψ (x' + t • (x - x')) - ψ x') / t ≤ ψ x - ψ x' := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    have hcomb : x' + t • (x - x') = (1 - t) • x' + t • x := by module
    have hle := hconv.2 (Set.mem_univ x') (Set.mem_univ x) (sub_nonneg.2 ht1.le) ht0.le
      (sub_add_cancel 1 t)
    rw [← hcomb] at hle
    rw [div_le_iff₀ ht0]
    dsimp only [smul_eq_mul] at hle
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ (ψ (x' + t • (x - x')) - ψ x') / t) (𝓝[>] 0) (𝓝 c) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  linarith [le_of_tendsto hlim hslope]

/-- Two-sided quadratic Taylor bound (`\label{ass:f}`, Nesterov Lemma 1.2.3): for any `L_f`-smooth
function `f`, `|f x - f x' - ⟪∇ f x', x - x'⟫_ℝ| ≤ (L_f / 2) * ‖x - x'‖ ^ 2`. -/
theorem abs_sub_inner_grad_le_of_isLSmooth [CompleteSpace X] {f : X → ℝ} {L_f : ℝ}
    (hf : IsLSmooth f L_f) (x x' : X) :
    |f x - f x' - ⟪∇ f x', x - x'⟫_ℝ| ≤ (L_f / 2) * ‖x - x'‖ ^ 2 := by
  rcases hf with ⟨_, hdiff, hlip⟩
  have hwc := NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad
    (fun z ↦ hdiff.differentiableAt.hasGradientAt) hlip
  have hwcc := NonsmoothOptimization.isWeaklyConcave_of_lipschitz_grad
    (fun z ↦ hdiff.differentiableAt.hasGradientAt) hlip
  have hline : HasDerivAt (fun t : ℝ ↦ x' + t • (x - x')) (x - x') 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - x')).const_add x'
  have hpt : x' + (0 : ℝ) • (x - x') = x' := by simp
  have hf_d : HasDerivAt (fun t : ℝ ↦ f (x' + t • (x - x'))) ⟪∇ f x', x - x'⟫_ℝ 0 := by
    have h1 : HasFDerivAt f (InnerProductSpace.toDual ℝ X (∇ f x'))
        (x' + (0 : ℝ) • (x - x')) :=
      hpt.symm ▸ hasGradientAt_iff_hasFDerivAt.1 (hdiff.differentiableAt (x := x')).hasGradientAt
    have h2 : HasDerivAt (fun t : ℝ ↦ f (x' + t • (x - x')))
        ((InnerProductSpace.toDual ℝ X (∇ f x')) (x - x')) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) hline
    simpa only [InnerProductSpace.toDual_apply_apply] using h2
  have hq_d : HasDerivAt (fun t : ℝ ↦ (L_f / 2) * ‖x' + t • (x - x')‖ ^ 2)
      (L_f * ⟪x', x - x'⟫_ℝ) 0 := by
    have hns : HasFDerivAt (fun y ↦ (L_f / 2) * ‖y‖ ^ 2) ((L_f / 2) • (2 • innerSL ℝ x'))
        (x' + (0 : ℝ) • (x - x')) :=
      hpt.symm ▸ (hasStrictFDerivAt_norm_sq x').hasFDerivAt.const_mul (L_f / 2)
    have h2 := hns.comp_hasDerivAt (0 : ℝ) hline
    dsimp only [Function.comp_def] at h2
    convert h2 using 1
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    ring
  have hlow := convexOn_le_of_hasDerivAt (NonsmoothOptimization.isWeaklyConvex_iff.1 hwc)
    (hf_d.add hq_d)
  have hupp := convexOn_le_of_hasDerivAt (NonsmoothOptimization.isWeaklyConcave_iff.1 hwcc |>
    NonsmoothOptimization.isWeaklyConvex_iff.1) (hf_d.neg.add hq_d)
  have hnorm : ‖x‖ ^ 2 - ‖x'‖ ^ 2 - 2 * ⟪x', x - x'⟫_ℝ = ‖x - x'‖ ^ 2 := by
    have h1 := norm_add_sq_real x' (x - x')
    rw [add_sub_cancel] at h1
    linarith
  have hnorm' :
      (L_f / 2) * ‖x‖ ^ 2 - (L_f / 2) * ‖x'‖ ^ 2 - L_f * ⟪x', x - x'⟫_ℝ =
        (L_f / 2) * ‖x - x'‖ ^ 2 := by
    calc (L_f / 2) * ‖x‖ ^ 2 - (L_f / 2) * ‖x'‖ ^ 2 - L_f * ⟪x', x - x'⟫_ℝ
        = (L_f / 2) * (‖x‖ ^ 2 - ‖x'‖ ^ 2 - 2 * ⟪x', x - x'⟫_ℝ) := by ring
      _ = (L_f / 2) * ‖x - x'‖ ^ 2 := by rw [hnorm]
  rw [abs_le]
  constructor <;> dsimp only [Pi.neg_apply] at hlow hupp <;> linarith

/-- Denominator regularity for `FADMM-D` (`\label{ass:d}(a)`): `d` is `C_d`-Lipschitz continuous
and `W_d`-weakly convex with `C_d ≥ 0` and `W_d ≥ 0`. -/
def IsDenomRegularD (d : X → ℝ) (C_d W_d : ℝ) : Prop :=
  0 ≤ C_d ∧ 0 ≤ W_d ∧ (∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) ∧
    NonsmoothOptimization.IsWeaklyConvex W_d d

theorem isDenomRegularD_def (d : X → ℝ) (C_d W_d : ℝ) :
    IsDenomRegularD d C_d W_d =
      (0 ≤ C_d ∧ 0 ≤ W_d ∧ (∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) ∧
        NonsmoothOptimization.IsWeaklyConvex W_d d) := by
  rfl

/-- Denominator regularity for `FADMM-Q` (`\label{ass:d}(b)`): `d` is `C_d`-Lipschitz continuous
and `x ↦ √(d x)` is `W_d`-weakly convex with `C_d ≥ 0` and `W_d ≥ 0`. -/
def IsDenomRegularQ (d : X → ℝ) (C_d W_d : ℝ) : Prop :=
  0 ≤ C_d ∧ 0 ≤ W_d ∧ (∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) ∧
    NonsmoothOptimization.IsWeaklyConvex W_d (fun x ↦ Real.sqrt (d x))

theorem isDenomRegularQ_def (d : X → ℝ) (C_d W_d : ℝ) :
    IsDenomRegularQ d C_d W_d =
      (0 ≤ C_d ∧ 0 ≤ W_d ∧ (∀ x x' : X, |d x - d x'| ≤ C_d * ‖x - x'‖) ∧
        NonsmoothOptimization.IsWeaklyConvex W_d (fun x ↦ Real.sqrt (d x))) := by
  rfl

/-- Combined denominator regularity assumption. -/
def IsDenomRegular (d : X → ℝ) (C_d W_d : ℝ) : Prop :=
  IsDenomRegularD d C_d W_d ∨ IsDenomRegularQ d C_d W_d

theorem isDenomRegular_def (d : X → ℝ) (C_d W_d : ℝ) :
    IsDenomRegular d C_d W_d = (IsDenomRegularD d C_d W_d ∨ IsDenomRegularQ d C_d W_d) := by
  rfl

end InnerAssumptions

section CriticalPointDef

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Critical point (limiting lifted stationary point): `x_dot ∈ dom(F)` and
`0 ∈ ∂δ(x_dot) + ∇f(x_dot) - ∂g(x_dot) + A^* ∂h(A x_dot) - F(x_dot) ∂d(x_dot)`. -/
def IsCriticalPoint (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (x_dot : X) : Prop :=
  x_dot ∈ effDom (fractionalObj f δ g A h d) ∧
    (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff δ x_dot + {∇ f x_dot} -
      realSubdiff g x_dot + A.adjoint '' realSubdiff h (A x_dot) -
      (fractionalObj f δ g A h d x_dot).toReal • realSubdiff d x_dot

theorem isCriticalPoint_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (x_dot : X) :
    IsCriticalPoint f δ g A h d x_dot =
      (x_dot ∈ effDom (fractionalObj f δ g A h d) ∧
        (0 : X) ∈ VariationalAnalysis.innerLimitingSubdiff δ x_dot + {∇ f x_dot} -
          realSubdiff g x_dot + A.adjoint '' realSubdiff h (A x_dot) -
          (fractionalObj f δ g A h d x_dot).toReal • realSubdiff d x_dot) := by
  rfl

end CriticalPointDef

/-! ### Subdifferential Equivalence Bridges for Convex and Weakly Convex Functions -/

section SubdiffBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma evalPairing_innerSL_eq_innerₗ (x v : H) :
    VariationalAnalysis.evalPairing H x (innerSL ℝ v) = innerₗ H x v := by
  simp [VariationalAnalysis.evalPairing_apply, innerSL_apply_apply, real_inner_comm]

/-- For a convex real-valued function `φ : H → ℝ` on `H`, `realSubdiff φ x` coincides with
`TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x`. -/
theorem realSubdiff_eq_subdifferential_of_convexOn {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (x : H) :
    realSubdiff φ x = TauCeti.subdifferential (innerₗ H) (fun z ↦ (φ z : EReal)) x := by
  have hepi : Convex ℝ {p : H × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at hx₁ hx₂ ⊢
    exact (hconv.2 trivial trivial ha hb hab).trans (by dsimp only [smul_eq_mul]; nlinarith)
  ext v
  rw [mem_realSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hepi,
    TauCeti.mem_subdifferential_coe_iff, TauCeti.mem_subdifferential_coe_iff]
  simp_rw [evalPairing_innerSL_eq_innerₗ]

/-- Membership in `realSubdiff φ x` for convex `φ : H → ℝ` is the global subgradient inequality. -/
theorem mem_realSubdiff_iff_forall_le_of_convexOn {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {x v : H} :
    v ∈ realSubdiff φ x ↔ ∀ y : H, φ x + ⟪v, y - x⟫_ℝ ≤ φ y := by
  rw [realSubdiff_eq_subdifferential_of_convexOn hconv, TauCeti.mem_subdifferential_coe_iff]
  simp_rw [innerₗ_apply_apply, real_inner_comm]

/-- For a `W`-weakly convex function `φ : H → ℝ`, `realSubdiff φ x` coincides with the global
quadratic lower-support subdifferential `{v | ∀ y, φ x + ⟪v, y - x⟫_ℝ - (W / 2) * ‖y - x‖^2 ≤ φ y}`.
-/
theorem mem_realSubdiff_iff_of_isWeaklyConvex {φ : H → ℝ} {W : ℝ}
    (hφ : NonsmoothOptimization.IsWeaklyConvex W φ) {x v : H} :
    v ∈ realSubdiff φ x ↔ ∀ y : H, φ x + ⟪v, y - x⟫_ℝ - (W / 2) * ‖y - x‖ ^ 2 ≤ φ y := by
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ φ z + (W / 2) * ‖z‖ ^ 2) :=
    NonsmoothOptimization.isWeaklyConvex_iff.1 hφ
  have hq_c1 : ContDiff ℝ 1 (fun z : H ↦ -((W / 2) * ‖z‖ ^ 2)) :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg).of_le le_top
  have hq_fderiv : fderiv ℝ (fun z : H ↦ -((W / 2) * ‖z‖ ^ 2)) x = -(W • innerSL ℝ x) := by
    have hf := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (W / 2)).neg)
    refine hf.fderiv.trans ?_
    ext u
    simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hsum : (fun z : H ↦ (φ z : EReal)) =
      fun z : H ↦ ((φ z + (W / 2) * ‖z‖ ^ 2 : ℝ) : EReal) +
        ((-((W / 2) * ‖z‖ ^ 2) : ℝ) : EReal) := by
    ext z; rw [← EReal.coe_add]; congr 1; ring
  rw [mem_realSubdiff_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff, hsum,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_c1.contDiffAt,
    hq_fderiv, sub_neg_eq_add, ← map_smul, ← map_add,
    ← VariationalAnalysis.mem_innerLimitingSubdiff_iff, ← mem_realSubdiff_iff,
    realSubdiff_eq_subdifferential_of_convexOn hconv, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [innerₗ_apply_apply]
  have hnorm : ‖y‖ ^ 2 - ‖x‖ ^ 2 = 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have h1 := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at h1
    linarith
  have hnorm' :
      (W / 2) * ‖y‖ ^ 2 - (W / 2) * ‖x‖ ^ 2 = W * ⟪x, y - x⟫_ℝ + (W / 2) * ‖y - x‖ ^ 2 := by
    calc (W / 2) * ‖y‖ ^ 2 - (W / 2) * ‖x‖ ^ 2
        = (W / 2) * (‖y‖ ^ 2 - ‖x‖ ^ 2) := by ring
      _ = (W / 2) * (2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2) := by rw [hnorm]
      _ = W * ⟪x, y - x⟫_ℝ + (W / 2) * ‖y - x‖ ^ 2 := by ring
  rw [inner_add_right, inner_smul_right, real_inner_comm v (y - x), real_inner_comm x (y - x)]
  constructor <;> intro h <;> linarith

/-- Every continuous `W`-weakly convex function on a complete inner product space has a nonempty
limiting subdifferential at every point. -/
theorem nonempty_realSubdiff_of_isWeaklyConvex [CompleteSpace H] {φ : H → ℝ} {W : ℝ}
    (hφ : NonsmoothOptimization.IsWeaklyConvex W φ) (hcont : Continuous φ) (x : H) :
    (realSubdiff φ x).Nonempty := by
  obtain ⟨v, hv⟩ := NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt
    (hφ.isLocallyLipschitzAt hcont x)
  exact ⟨v, (mem_realSubdiff_iff_of_isWeaklyConvex hφ).2 (hφ.subgradient_le hcont hv)⟩

/-- Every continuous convex function on a complete inner product space has a nonempty limiting
subdifferential at every point. -/
theorem nonempty_realSubdiff_of_convexOn [CompleteSpace H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) (x : H) :
    (realSubdiff φ x).Nonempty :=
  nonempty_realSubdiff_of_isWeaklyConvex (hconv.isWeaklyConvexOn le_rfl) hcont x

/-- Any Fréchet subgradient of a `C`-Lipschitz function `φ : H → ℝ` has norm at most `C`. -/
theorem norm_le_of_mem_innerFrechetSubdiff_of_lipschitz {φ : H → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x y : H, |φ x - φ y| ≤ C * ‖x - y‖) {x v : H}
    (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (φ z : EReal)) x) :
    ‖v‖ ≤ C := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa using hC
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    by_contra hgt
    push Not at hgt
    let ε : ℝ := (‖v‖ - C) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨_, _, hball⟩ := VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.1 hv
    obtain ⟨δ, hδ, hδ_le⟩ := hball ε hε
    let t : ℝ := δ / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ (by positivity)
    let y : H := x + t • v
    have hyx : y - x = t • v := by simp [y]
    have hnorm_yx : ‖y - x‖ = t * ‖v‖ := by
      rw [hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hlt_δ : ‖y - x‖ < δ := by
      rw [hnorm_yx]
      dsimp [t]
      field_simp [hv_pos.ne']
      linarith
    have hlow := EReal.coe_le_coe_iff.1 (hδ_le y hlt_δ)
    rw [EReal.toReal_coe, hyx, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hlow
    have hupp := (abs_le.1 (hlip y x)).2
    rw [hnorm_yx] at hupp
    have hmul_pos : 0 < t * ‖v‖ := mul_pos ht_pos hv_pos
    have h1 : t * ‖v‖ ^ 2 ≤ C * (t * ‖v‖) + ε * (t * ‖v‖) := by linarith
    have hcomb : (t * ‖v‖) * ‖v‖ ≤ (t * ‖v‖) * (C + ε) := by
      calc (t * ‖v‖) * ‖v‖ = t * ‖v‖ ^ 2 := by ring
        _ ≤ C * (t * ‖v‖) + ε * (t * ‖v‖) := h1
        _ = (t * ‖v‖) * (C + ε) := by ring
    have hv_le : ‖v‖ ≤ C + ε := le_of_mul_le_mul_left hcomb hmul_pos
    dsimp [ε] at hv_le
    linarith

/-- Any limiting subgradient of a `C`-Lipschitz function `φ : H → ℝ` on a complete inner product
space has norm at most `C`. -/
theorem norm_le_of_mem_realSubdiff_of_lipschitz [CompleteSpace H] {φ : H → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x y : H, |φ x - φ y| ≤ C * ‖x - y‖) {x v : H} (hv : v ∈ realSubdiff φ x) :
    ‖v‖ ≤ C := by
  obtain ⟨_, _, u, d, hd_mem, _, _, hd_lim⟩ :=
    VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq.1 hv
  exact le_of_tendsto (continuous_norm.tendsto v |>.comp hd_lim)
    (Eventually.of_forall fun n ↦
      norm_le_of_mem_innerFrechetSubdiff_of_lipschitz hC hlip (hd_mem n))

end SubdiffBridges

/-! ### Scalar Schedules and Constants -/

section ScalarSchedules

/-- Penalty schedule `β^t = β^0 (1 + ξ t^p)` (`\label{alg:main}`, Step S3). -/
def penaltySeq (β₀ ξ p : ℝ) (t : ℕ) : ℝ :=
  β₀ * (1 + ξ * (t : ℝ) ^ p)

theorem penaltySeq_def (β₀ ξ p : ℝ) (t : ℕ) :
    penaltySeq β₀ ξ p t = β₀ * (1 + ξ * (t : ℝ) ^ p) := by
  rfl

@[simp]
theorem penaltySeq_zero {β₀ ξ p : ℝ} (hp : 0 < p) :
    penaltySeq β₀ ξ p 0 = β₀ := by
  simp [penaltySeq, Real.zero_rpow hp.ne']

@[simp]
theorem penaltySeq_one (β₀ ξ p : ℝ) :
    penaltySeq β₀ ξ p 1 = β₀ * (1 + ξ) := by
  simp [penaltySeq]

/-- Smoothing schedule `μ^t = χ / β^t` (`\label{alg:main}`, Step S3). -/
def smoothSeq (β₀ ξ p χ : ℝ) (t : ℕ) : ℝ :=
  χ / penaltySeq β₀ ξ p t

theorem smoothSeq_def (β₀ ξ p χ : ℝ) (t : ℕ) :
    smoothSeq β₀ ξ p χ t = χ / penaltySeq β₀ ξ p t := by
  rfl

/-- Admissibility of the algorithmic hyperparameters `(ξ, θ, p, χ)` in `\label{alg:main}` Step S1:
`ξ > 0`, `θ > 1`, `0 < p < 1`, and `χ > 2 √(1 + ξ)`. -/
def IsAdmissibleSchedule (ξ θ p χ : ℝ) : Prop :=
  0 < ξ ∧ 1 < θ ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * Real.sqrt (1 + ξ) < χ

theorem isAdmissibleSchedule_def (ξ θ p χ : ℝ) :
    IsAdmissibleSchedule ξ θ p χ =
      (0 < ξ ∧ 1 < θ ∧ p ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * Real.sqrt (1 + ξ) < χ) := by
  rfl

/-- Lower-bound constant `v_ = 8 z̄² + (1/2) χ z̄²` in `\label{lemma:positive}`. -/
def vDown (χ z_up : ℝ) : ℝ :=
  8 * z_up ^ 2 + (1 / 2) * χ * z_up ^ 2

theorem vDown_def (χ z_up : ℝ) : vDown χ z_up = 8 * z_up ^ 2 + (1 / 2) * χ * z_up ^ 2 := by
  rfl

/-- Stated upper-bound constant `v̄ = 24 z̄²` in `\label{lemma:positive}` (valid when `ξ ≤ 1`). -/
def vUpPaper (z_up : ℝ) : ℝ :=
  24 * z_up ^ 2

theorem vUpPaper_def (z_up : ℝ) : vUpPaper z_up = 24 * z_up ^ 2 := by
  rfl

/-- General-`ξ` upper-bound constant `v̄_ξ = (4(1 + ξ) + 2(1 + ξ)²) z̄²` for
`\label{lemma:positive}`, valid for every `ξ > 0`. -/
def vUpGen (ξ z_up : ℝ) : ℝ :=
  (4 * (1 + ξ) + 2 * (1 + ξ) ^ 2) * z_up ^ 2

theorem vUpGen_def (ξ z_up : ℝ) :
    vUpGen ξ z_up = (4 * (1 + ξ) + 2 * (1 + ξ) ^ 2) * z_up ^ 2 := by
  rfl

/-- Initial penalty threshold assumption `Δ = β^0 - v_ / (F_ d_) > 0`. -/
def IsLargeInitialPenalty (β₀ v_down F_low d_low : ℝ) : Prop :=
  0 < β₀ - v_down / (F_low * d_low)

theorem isLargeInitialPenalty_def (β₀ v_down F_low d_low : ℝ) :
    IsLargeInitialPenalty β₀ v_down F_low d_low = (0 < β₀ - v_down / (F_low * d_low)) := by
  rfl

end ScalarSchedules

/-! ### Modified Augmented Lagrangians, Majorization Models, and FADMM Trajectories -/

section PreHilbertLagrangians

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Smooth augmented-Lagrangian coupling `S(x, y; z; β) = f(x) + ⟪Ax - y, z⟫ + (β/2) ‖Ax - y‖²`. -/
def lagSmooth (f : X → ℝ) (A : X →L[ℝ] Y) (x : X) (y z : Y) (β : ℝ) : ℝ :=
  f x + ⟪A x - y, z⟫_ℝ + (β / 2) * ‖A x - y‖ ^ 2

theorem lagSmooth_def (f : X → ℝ) (A : X →L[ℝ] Y) (x : X) (y z : Y) (β : ℝ) :
    lagSmooth f A x y z β = f x + ⟪A x - y, z⟫_ℝ + (β / 2) * ‖A x - y‖ ^ 2 := by
  rfl

/-- Gradient of `S(x, y; z; β)` with respect to `y`: `β (y - Ax) - z`. -/
def lagSmoothGradY (A : X →L[ℝ] Y) (x : X) (y z : Y) (β : ℝ) : Y :=
  β • (y - A x) - z

theorem lagSmoothGradY_def (A : X →L[ℝ] Y) (x : X) (y z : Y) (β : ℝ) :
    lagSmoothGradY A x y z β = β • (y - A x) - z := by
  rfl

/-- Real-valued modified augmented numerator `U(x, y; z; β, μ)` evaluated at finite `δ(x)`:
`S(x, y; z; β) + (δ x).toReal - g(x) + h_μ(y)` (`main.tex:331`). -/
def modAugNumReal (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (x : X) (y z : Y) (β μ : ℝ) : ℝ :=
  lagSmooth f A x y z β + (δ x).toReal - g x + Optimization.nesterovSmooth h μ y

theorem modAugNumReal_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (x : X) (y z : Y) (β μ : ℝ) :
    modAugNumReal f δ g A h x y z β μ =
      lagSmooth f A x y z β + (δ x).toReal - g x + Optimization.nesterovSmooth h μ y := by
  rfl

/-- Dinkelbach modified augmented Lagrangian `L(x, y; z; β, μ) = U(x, y; z; β, μ) / d(x)`. -/
def modAugLagD (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (x : X) (y z : Y) (β μ : ℝ) : ℝ :=
  modAugNumReal f δ g A h x y z β μ / d x

theorem modAugLagD_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (x : X) (y z : Y) (β μ : ℝ) :
    modAugLagD f δ g A h d x y z β μ = modAugNumReal f δ g A h x y z β μ / d x := by
  rfl

/-- Quadratic-transform modified augmented Lagrangian
`K(α, x, y; z; β, μ) = -2 α √(d(x)) + α² U(x, y; z; β, μ)`. -/
def modAugLagQ (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ)
    (α : ℝ) (x : X) (y z : Y) (β μ : ℝ) : ℝ :=
  -2 * α * Real.sqrt (d x) + α ^ 2 * modAugNumReal f δ g A h x y z β μ

theorem modAugLagQ_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (α : ℝ) (x : X) (y z : Y) (β μ : ℝ) :
    modAugLagQ f δ g A h d α x y z β μ =
      -2 * α * Real.sqrt (d x) + α ^ 2 * modAugNumReal f δ g A h x y z β μ := by
  rfl

/-- Proximal center `b^t = y^t - ∇_y S(x^{t+1}, y^t; z^t; β^t) / β^t` in `\label{alg:main}` Step S5.
-/
def yCenter (A : X →L[ℝ] Y) (x_next : X) (y_t z_t : Y) (β_t : ℝ) : Y :=
  y_t - β_t⁻¹ • lagSmoothGradY A x_next y_t z_t β_t

theorem yCenter_def (A : X →L[ℝ] Y) (x_next : X) (y_t z_t : Y) (β_t : ℝ) :
    yCenter A x_next y_t z_t β_t = y_t - β_t⁻¹ • lagSmoothGradY A x_next y_t z_t β_t := by
  rfl

theorem yCenter_eq_add {A : X →L[ℝ] Y} {x_next : X} {y_t z_t : Y} {β_t : ℝ} (hβ : β_t ≠ 0) :
    yCenter A x_next y_t z_t β_t = A x_next + β_t⁻¹ • z_t := by
  rw [yCenter, lagSmoothGradY, smul_sub, inv_smul_smul₀ hβ]
  abel

/-- Linear majorizer `R(x; x^t)` for `-g(x)` at subgradient `ξ_g ∈ ∂g(x^t)` (`main.tex:341`). -/
def majConcave (g : X → ℝ) (x x_t ξ_g : X) : ℝ :=
  -g x_t - ⟪x - x_t, ξ_g⟫_ℝ

theorem majConcave_def (g : X → ℝ) (x x_t ξ_g : X) :
    majConcave g x x_t ξ_g = -g x_t - ⟪x - x_t, ξ_g⟫_ℝ := by
  rfl

/-- Weakly convex quadratic majorizer `V̇(x; x^t)` for `-d(x)` at `ξ_d ∈ ∂d(x^t)` (`main.tex:343`).
-/
def majDenomD (d : X → ℝ) (W_d : ℝ) (x x_t ξ_d : X) : ℝ :=
  -d x_t - ⟪x - x_t, ξ_d⟫_ℝ + (W_d / 2) * ‖x - x_t‖ ^ 2

theorem majDenomD_def (d : X → ℝ) (W_d : ℝ) (x x_t ξ_d : X) :
    majDenomD d W_d x x_t ξ_d = -d x_t - ⟪x - x_t, ξ_d⟫_ℝ + (W_d / 2) * ‖x - x_t‖ ^ 2 := by
  rfl

/-- Weakly convex quadratic majorizer `V̈(x; x^t)` for `-√(d(x))` at `ξ_sd ∈ ∂(√d)(x^t)`
(`main.tex:346`). -/
def majDenomQ (d : X → ℝ) (W_d : ℝ) (x x_t ξ_sd : X) : ℝ :=
  -Real.sqrt (d x_t) - ⟪x - x_t, ξ_sd⟫_ℝ + (W_d / 2) * ‖x - x_t‖ ^ 2

theorem majDenomQ_def (d : X → ℝ) (W_d : ℝ) (x x_t ξ_sd : X) :
    majDenomQ d W_d x x_t ξ_sd =
      -Real.sqrt (d x_t) - ⟪x - x_t, ξ_sd⟫_ℝ + (W_d / 2) * ‖x - x_t‖ ^ 2 := by
  rfl

/-- Uniform two-sided bounds on `d(x^t)` and `F(x^t)` along an iterate sequence.
-/
def IsBoundedTrajectoryObjective (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (x : ℕ → X) (d_low d_up F_low F_up : ℝ) : Prop :=
  0 < d_low ∧ 0 < F_low ∧
    ∀ t : ℕ, x t ∈ effDom (fractionalObj f δ g A h d) ∧
      d_low ≤ d (x t) ∧ d (x t) ≤ d_up ∧
      F_low ≤ (fractionalObj f δ g A h d (x t)).toReal ∧
      (fractionalObj f δ g A h d (x t)).toReal ≤ F_up

theorem isBoundedTrajectoryObjective_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ)
    (A : X →L[ℝ] Y) (h : Y → ℝ) (d : X → ℝ) (x : ℕ → X) (d_low d_up F_low F_up : ℝ) :
    IsBoundedTrajectoryObjective f δ g A h d x d_low d_up F_low F_up =
      (0 < d_low ∧ 0 < F_low ∧
        ∀ t : ℕ, x t ∈ effDom (fractionalObj f δ g A h d) ∧
          d_low ≤ d (x t) ∧ d (x t) ≤ d_up ∧
          F_low ≤ (fractionalObj f δ g A h d (x t)).toReal ∧
          (fractionalObj f δ g A h d (x t)).toReal ≤ F_up) := by
  rfl

end PreHilbertLagrangians

section NormedOperatorDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Curvature modulus `ℓ(β^t) = L_f + β^t ‖A‖² + λ^t W_d` in `FADMM-D` (`main.tex:356`). -/
def curvModulusD (A : X →L[ℝ] Y) (L_f W_d β lam : ℝ) : ℝ :=
  L_f + β * ‖A‖ ^ 2 + lam * W_d

theorem curvModulusD_def (A : X →L[ℝ] Y) (L_f W_d β lam : ℝ) :
    curvModulusD A L_f W_d β lam = L_f + β * ‖A‖ ^ 2 + lam * W_d := by
  rfl

/-- Curvature modulus `ℓ(β^t) = L_f + β^t ‖A‖² + (2 / α^{t+1}) W_d` in `FADMM-Q` (`main.tex:363`).
-/
def curvModulusQ (A : X →L[ℝ] Y) (L_f W_d β α_next : ℝ) : ℝ :=
  L_f + β * ‖A‖ ^ 2 + (2 / α_next) * W_d

theorem curvModulusQ_def (A : X →L[ℝ] Y) (L_f W_d β α_next : ℝ) :
    curvModulusQ A L_f W_d β α_next = L_f + β * ‖A‖ ^ 2 + (2 / α_next) * W_d := by
  rfl

/-- Universal primal `y`-iterate norm bound `ȳ = max(‖y^0‖, (2 / β^0) z̄ + ‖A‖ x̄)`
(`main.tex:1410`). -/
def primalYBound (A : X →L[ℝ] Y) (y₀ : Y) (β₀ z_up x_up : ℝ) : ℝ :=
  max ‖y₀‖ ((2 / β₀) * z_up + ‖A‖ * x_up)

theorem primalYBound_def (A : X →L[ℝ] Y) (y₀ : Y) (β₀ z_up x_up : ℝ) :
    primalYBound A y₀ β₀ z_up x_up = max ‖y₀‖ ((2 / β₀) * z_up + ‖A‖ * x_up) := by
  rfl

/-- Squared step residual `E^t = β^t (‖x^{t+1} - x^t‖² + ‖y^{t+1} - y^t‖² + ‖Ax^{t+1} -
y^{t+1}‖²)`. -/
def stepSqResidual (A : X →L[ℝ] Y) (x : ℕ → X) (y : ℕ → Y) (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  β t * (‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 + ‖A (x (t + 1)) - y (t + 1)‖ ^ 2)

theorem stepSqResidual_def (A : X →L[ℝ] Y) (x : ℕ → X) (y : ℕ → Y) (β : ℕ → ℝ) (t : ℕ) :
    stepSqResidual A x y β t =
      β t * (‖x (t + 1) - x t‖ ^ 2 + ‖y (t + 1) - y t‖ ^ 2 + ‖A (x (t + 1)) - y (t + 1)‖ ^ 2) := by
  rfl

/-- Norm step residual `E_+^t = β^t (‖x^{t+1} - x^t‖ + ‖y^{t+1} - y^t‖ + ‖Ax^{t+1} - y^{t+1}‖)`. -/
def stepNormResidual (A : X →L[ℝ] Y) (x : ℕ → X) (y : ℕ → Y) (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  β t * (‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖)

theorem stepNormResidual_def (A : X →L[ℝ] Y) (x : ℕ → X) (y : ℕ → Y) (β : ℕ → ℝ) (t : ℕ) :
    stepNormResidual A x y β t =
      β t * (‖x (t + 1) - x t‖ + ‖y (t + 1) - y t‖ + ‖A (x (t + 1)) - y (t + 1)‖) := by
  rfl

end NormedOperatorDefs

section ProxCheckDef

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Companion nonsmooth proximal point `y̌^{t+1} = Prox(b^t; h, μ^t + 1/β^t)` in `\label{alg:main}`
Step S5. -/
def yProxCheck (h : Y → ℝ) (b_t : Y) (β_t μ_t : ℝ) : Y :=
  TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ_t + β_t⁻¹).toNNReal b_t

theorem yProxCheck_def (h : Y → ℝ) (b_t : Y) (β_t μ_t : ℝ) :
    yProxCheck h b_t β_t μ_t =
      TauCeti.proximalMap (fun y ↦ (h y : EReal)) (μ_t + β_t⁻¹).toNNReal b_t := by
  rfl

end ProxCheckDef

section HilbertAlgorithm

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Gradient of `S(x, y; z; β)` with respect to `x`: `∇f(x) + A^* z + β A^* (Ax - y)`. -/
def lagSmoothGradX (f : X → ℝ) (A : X →L[ℝ] Y) (x : X) (y z : Y) (β : ℝ) : X :=
  ∇ f x + A.adjoint z + β • A.adjoint (A x - y)

theorem lagSmoothGradX_def (f : X → ℝ) (A : X →L[ℝ] Y) (x : X) (y z : Y) (β : ℝ) :
    lagSmoothGradX f A x y z β = ∇ f x + A.adjoint z + β • A.adjoint (A x - y) := by
  rfl

/-- Quadratic majorizer `U^t(x; x^t)` for the smooth term `S(·, y^t; z^t; β^t)` (`main.tex:339`). -/
def majSmooth (f : X → ℝ) (A : X →L[ℝ] Y) (L_f : ℝ) (y z : Y) (β : ℝ) (x x_t : X) : ℝ :=
  lagSmooth f A x_t y z β + ⟪x - x_t, lagSmoothGradX f A x_t y z β⟫_ℝ +
    ((L_f + β * ‖A‖ ^ 2) / 2) * ‖x - x_t‖ ^ 2

theorem majSmooth_def (f : X → ℝ) (A : X →L[ℝ] Y) (L_f : ℝ) (y z : Y) (β : ℝ) (x x_t : X) :
    majSmooth f A L_f y z β x x_t =
      lagSmooth f A x_t y z β + ⟪x - x_t, lagSmoothGradX f A x_t y z β⟫_ℝ +
        ((L_f + β * ‖A‖ ^ 2) / 2) * ‖x - x_t‖ ^ 2 := by
  rfl

/-- Proximal majorization subproblem objective `Ṁ^t(x; x^t, λ^t)` in `FADMM-D`. -/
def majObjD (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β lam : ℝ) (x_t ξ_g ξ_d x : X) : EReal :=
  δ x + ((majSmooth f A L_f y z β x x_t + majConcave g x x_t ξ_g +
    lam * majDenomD d W_d x x_t ξ_d +
    ((θ - 1) / 2) * curvModulusD A L_f W_d β lam * ‖x - x_t‖ ^ 2 : ℝ) : EReal)

theorem majObjD_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β lam : ℝ) (x_t ξ_g ξ_d x : X) :
    majObjD f δ g A d L_f W_d θ y z β lam x_t ξ_g ξ_d x =
      δ x + ((majSmooth f A L_f y z β x x_t + majConcave g x x_t ξ_g +
        lam * majDenomD d W_d x x_t ξ_d +
        ((θ - 1) / 2) * curvModulusD A L_f W_d β lam * ‖x - x_t‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Proximal majorization subproblem objective `M̈^t(x; x^t, α^{t+1})` in `FADMM-Q`. -/
def majObjQ (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β α_next : ℝ) (x_t ξ_g ξ_sd x : X) : EReal :=
  δ x + ((majSmooth f A L_f y z β x x_t + majConcave g x x_t ξ_g +
    (2 / α_next) * majDenomQ d W_d x x_t ξ_sd +
    ((θ - 1) / 2) * curvModulusQ A L_f W_d β α_next * ‖x - x_t‖ ^ 2 : ℝ) : EReal)

theorem majObjQ_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (d : X → ℝ)
    (L_f W_d θ : ℝ) (y z : Y) (β α_next : ℝ) (x_t ξ_g ξ_sd x : X) :
    majObjQ f δ g A d L_f W_d θ y z β α_next x_t ξ_g ξ_sd x =
      δ x + ((majSmooth f A L_f y z β x x_t + majConcave g x x_t ξ_g +
        (2 / α_next) * majDenomQ d W_d x x_t ξ_sd +
        ((θ - 1) / 2) * curvModulusQ A L_f W_d β α_next * ‖x - x_t‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Algorithmic trajectory predicate for `FADMM-D` (`\label{alg:main}`, Dinkelbach branch). -/
def IsFADMMDTrajectory (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (L_f W_d β₀ ξ θ p χ : ℝ)
    (x : ℕ → X) (y z : ℕ → Y) (lam : ℕ → ℝ) : Prop :=
  ∀ t : ℕ,
    let β_t := penaltySeq β₀ ξ p t
    let μ_t := smoothSeq β₀ ξ p χ t
    lam t = modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t ∧
    (∃ ξ_g ∈ realSubdiff g (x t), ∃ ξ_d ∈ realSubdiff d (x t),
      IsMinOn (majObjD f δ g A d L_f W_d θ (y t) (z t) β_t (lam t) (x t) ξ_g ξ_d)
        Set.univ (x (t + 1))) ∧
    IsMinOn (fun y' ↦ Optimization.nesterovSmooth h μ_t y' +
        (β_t / 2) * ‖y' - yCenter A (x (t + 1)) (y t) (z t) β_t‖ ^ 2)
      Set.univ (y (t + 1)) ∧
    z (t + 1) = z t + β_t • (A (x (t + 1)) - y (t + 1))

theorem isFADMMDTrajectory_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (L_f W_d β₀ ξ θ p χ : ℝ)
    (x : ℕ → X) (y z : ℕ → Y) (lam : ℕ → ℝ) :
    IsFADMMDTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ x y z lam =
      (∀ t : ℕ,
        let β_t := penaltySeq β₀ ξ p t
        let μ_t := smoothSeq β₀ ξ p χ t
        lam t = modAugLagD f δ g A h d (x t) (y t) (z t) β_t μ_t ∧
        (∃ ξ_g ∈ realSubdiff g (x t), ∃ ξ_d ∈ realSubdiff d (x t),
          IsMinOn (majObjD f δ g A d L_f W_d θ (y t) (z t) β_t (lam t) (x t) ξ_g ξ_d)
            Set.univ (x (t + 1))) ∧
        IsMinOn (fun y' ↦ Optimization.nesterovSmooth h μ_t y' +
            (β_t / 2) * ‖y' - yCenter A (x (t + 1)) (y t) (z t) β_t‖ ^ 2)
          Set.univ (y (t + 1)) ∧
        z (t + 1) = z t + β_t • (A (x (t + 1)) - y (t + 1))) := by
  rfl

/-- Algorithmic trajectory predicate for `FADMM-Q` (`\label{alg:main}`, quadratic-transform branch).
-/
def IsFADMMQTrajectory (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (L_f W_d β₀ ξ θ p χ : ℝ)
    (α : ℕ → ℝ) (x : ℕ → X) (y z : ℕ → Y) : Prop :=
  ∀ t : ℕ,
    let β_t := penaltySeq β₀ ξ p t
    let μ_t := smoothSeq β₀ ξ p χ t
    α (t + 1) = Real.sqrt (d (x t)) / modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t ∧
    (∃ ξ_g ∈ realSubdiff g (x t), ∃ ξ_sd ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) (x t),
      IsMinOn (majObjQ f δ g A d L_f W_d θ (y t) (z t) β_t (α (t + 1)) (x t) ξ_g ξ_sd)
        Set.univ (x (t + 1))) ∧
    IsMinOn (fun y' ↦ Optimization.nesterovSmooth h μ_t y' +
        (β_t / 2) * ‖y' - yCenter A (x (t + 1)) (y t) (z t) β_t‖ ^ 2)
      Set.univ (y (t + 1)) ∧
    z (t + 1) = z t + β_t • (A (x (t + 1)) - y (t + 1))

theorem isFADMMQTrajectory_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (L_f W_d β₀ ξ θ p χ : ℝ)
    (α : ℕ → ℝ) (x : ℕ → X) (y z : ℕ → Y) :
    IsFADMMQTrajectory f δ g A h d L_f W_d β₀ ξ θ p χ α x y z =
      (∀ t : ℕ,
        let β_t := penaltySeq β₀ ξ p t
        let μ_t := smoothSeq β₀ ξ p χ t
        α (t + 1) = Real.sqrt (d (x t)) / modAugNumReal f δ g A h (x t) (y t) (z t) β_t μ_t ∧
        (∃ ξ_g ∈ realSubdiff g (x t), ∃ ξ_sd ∈ realSubdiff (fun u ↦ Real.sqrt (d u)) (x t),
          IsMinOn (majObjQ f δ g A d L_f W_d θ (y t) (z t) β_t (α (t + 1)) (x t) ξ_g ξ_sd)
            Set.univ (x (t + 1))) ∧
        IsMinOn (fun y' ↦ Optimization.nesterovSmooth h μ_t y' +
            (β_t / 2) * ‖y' - yCenter A (x (t + 1)) (y t) (z t) β_t‖ ^ 2)
          Set.univ (y (t + 1)) ∧
        z (t + 1) = z t + β_t • (A (x (t + 1)) - y (t + 1))) := by
  rfl

/-- Primal stationarity set `∂δ(x^+) + ∇f(x^+) - ∂g(x) + A^* z^+ - φ(x, y) ∂d(x)` in
`\label{def:c:point:eps}`. -/
def critStationaritySet (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (x_plus x : X) (y z_plus : Y) : Set X :=
  VariationalAnalysis.innerLimitingSubdiff δ x_plus + {∇ f x_plus} - realSubdiff g x +
    {A.adjoint z_plus} - liftedQuotient f δ g h d x y • realSubdiff d x

theorem critStationaritySet_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (x_plus x : X) (y z_plus : Y) :
    critStationaritySet f δ g A h d x_plus x y z_plus =
      VariationalAnalysis.innerLimitingSubdiff δ x_plus + {∇ f x_plus} - realSubdiff g x +
        {A.adjoint z_plus} - liftedQuotient f δ g h d x y • realSubdiff d x := by
  rfl

/-- Approximate criticality residual `Crit(x^+, x, y^+, y, z^+, z)`. -/
def critResidual (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (x_plus x : X) (y_plus y z_plus z : Y) : ℝ :=
  ‖x_plus - x‖ + ‖y_plus - y‖ + ‖z_plus - z‖ + ‖A x_plus - y_plus‖ +
    Metric.infDist (0 : Y) (realSubdiff h y_plus - {z_plus}) +
    Metric.infDist (0 : X) (critStationaritySet f δ g A h d x_plus x y z_plus)

theorem critResidual_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (x_plus x : X) (y_plus y z_plus z : Y) :
    critResidual f δ g A h d x_plus x y_plus y z_plus z =
      ‖x_plus - x‖ + ‖y_plus - y‖ + ‖z_plus - z‖ + ‖A x_plus - y_plus‖ +
        Metric.infDist (0 : Y) (realSubdiff h y_plus - {z_plus}) +
        Metric.infDist (0 : X) (critStationaritySet f δ g A h d x_plus x y z_plus) := by
  rfl

/-- `ε`-critical point predicate, guarding domain membership and
subdifferential-set nonemptiness so `Metric.infDist 0 ∅ = 0` cannot vacuously witness criticality.
-/
def IsEpsCriticalPoint (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y) (h : Y → ℝ)
    (d : X → ℝ) (ε : ℝ) (x_plus x : X) (y_plus y z_plus z : Y) : Prop :=
  x_plus ∈ effDom δ ∧ x ∈ effDom (fractionalObj f δ g A h d) ∧
    (realSubdiff h y_plus).Nonempty ∧
    (critStationaritySet f δ g A h d x_plus x y z_plus).Nonempty ∧
    critResidual f δ g A h d x_plus x y_plus y z_plus z ≤ ε

theorem isEpsCriticalPoint_def (f : X → ℝ) (δ : X → EReal) (g : X → ℝ) (A : X →L[ℝ] Y)
    (h : Y → ℝ) (d : X → ℝ) (ε : ℝ) (x_plus x : X) (y_plus y z_plus z : Y) :
    IsEpsCriticalPoint f δ g A h d ε x_plus x y_plus y z_plus z =
      (x_plus ∈ effDom δ ∧ x ∈ effDom (fractionalObj f δ g A h d) ∧
        (realSubdiff h y_plus).Nonempty ∧
        (critStationaritySet f δ g A h d x_plus x y z_plus).Nonempty ∧
        critResidual f δ g A h d x_plus x y_plus y z_plus z ≤ ε) := by
  rfl

end HilbertAlgorithm

end Papers.arxiv_2411_07496
