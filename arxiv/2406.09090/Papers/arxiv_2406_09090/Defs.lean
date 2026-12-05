module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Singular $\phi$-Laplacian Potential Systems: Spaces, Hypotheses, and Conjugate Calculus

Foundational spaces, endpoint strip/cone geometry, standing hypotheses $(H_\Phi)$, $(H_F)$, $(H_j)$,
and Legendre–Fenchel conjugate calculus $\Phi^*$ for Petru Jebelean, *Potential systems with
singular $\phi$-Laplacian*, `arXiv:2406.09090v1` (`main.tex`,
Section 1, with geometric sets from Section 4). All declarations are proved under standard Lean
axioms.

## Main declarations

- **Carriers and path calculus**: `VecN`, `EndpointSpace`, `endpointPair`, `PathSpace`,
  `constPath`, `extIcc`, `endLeft`, `endRight`, `endpointTrace`, `pathDeriv`, `IsC1Path`,
  `l2NormSq`, `meanVal`, `oscPart`.
- **Endpoint geometry**: `openStrip`, `closedStrip`, `diagSubspace`, `antidiagSubspace`,
  `stripSet`, `proj1`, `proj2`, `conicalHull`, `closure_openStrip`.
- **Standing hypotheses and conjugate**: `IsSingularPhiPotential`, `phiHomeomorph`, `phiInv`,
  `strictMono_phi`, `phi_sub_ge_inner`, `phiConj`, `le_phiConj`, `hasGradientAt_phiConj`,
  `coercive_phiConj`, `IsPotentialNonlinearity`, `IsBoundaryPotential`,
  `IsBoundaryPotential.isMaximalMonotone_subdifferential`.

## Source correspondence

- `\label{sysp}`, `\label{bcsysp}` (`main.tex` lines 68–93, 115–128): `IsSingularPhiPotential`,
  `IsPotentialNonlinearity`, `IsBoundaryPotential`, `openStrip`, `closedStrip`.
- Classical subspaces `\label{peri}`, `\label{aperi}` (`main.tex` lines 133–158):
  `diagSubspace`, `antidiagSubspace`.
- Conjugate calculus (`main.tex` lines 250–290): `phiConj`, `le_phiConj`, `hasGradientAt_phiConj`,
  `mul_norm_le_phiConj`, `coercive_phiConj`.
- Section 4 geometric sets (`main.tex` lines 645, 678, 716, 770–775): `conicalHull`, `meanVal`,
  `oscPart`, `proj1`, `proj2`, `stripSet`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Canonical Shared Carriers and Calculus on `[0, T]` -/

/-- Euclidean state space $\mathbb{R}^N$. -/
abbrev VecN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Euclidean product space $\mathbb{R}^N \times \mathbb{R}^N$ endowed with the $L^2$ product
inner product $\langle\!\langle (x_1, y_1) \mid (x_2, y_2) \rangle\!\rangle$. -/
abbrev EndpointSpace (N : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))

/-- Constructor pairing $(x, y) \in \mathbb{R}^N \times \mathbb{R}^N$ in `EndpointSpace N`. -/
def endpointPair {N : ℕ} (x y : VecN N) : EndpointSpace N := WithLp.toLp 2 (x, y)

theorem endpointPair_def {N : ℕ} (x y : VecN N) :
    endpointPair x y = WithLp.toLp 2 (x, y) := rfl

@[simp, grind =] theorem fst_ofLp_endpointPair {N : ℕ} (x y : VecN N) :
    (endpointPair x y).ofLp.1 = x := rfl

@[simp, grind =] theorem snd_ofLp_endpointPair {N : ℕ} (x y : VecN N) :
    (endpointPair x y).ofLp.2 = y := rfl

@[simp, grind =] theorem fst_endpointPair {N : ℕ} (x y : VecN N) :
    (endpointPair x y).fst = x := rfl

@[simp, grind =] theorem snd_endpointPair {N : ℕ} (x y : VecN N) :
    (endpointPair x y).snd = y := rfl

theorem endpointPair_eta {N : ℕ} (z : EndpointSpace N) :
    endpointPair z.ofLp.1 z.ofLp.2 = z := rfl

@[simp] theorem endpointPair_inj {N : ℕ} {x₁ y₁ x₂ y₂ : VecN N} :
    endpointPair x₁ y₁ = endpointPair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h; exact ⟨congrArg (fun z ↦ z.ofLp.1) h, congrArg (fun z ↦ z.ofLp.2) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem inner_endpointPair {N : ℕ} (x₁ y₁ x₂ y₂ : VecN N) :
    ⟪endpointPair x₁ y₁, endpointPair x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  rw [endpointPair_def, WithLp.prod_inner_apply]; rfl

@[simp] theorem norm_endpointPair_sq {N : ℕ} (x y : VecN N) :
    ‖endpointPair x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_endpointPair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

@[simp] theorem endpointPair_zero {N : ℕ} : endpointPair (0 : VecN N) 0 = 0 := rfl

@[simp] theorem endpointPair_add {N : ℕ} (x₁ y₁ x₂ y₂ : VecN N) :
    endpointPair (x₁ + x₂) (y₁ + y₂) = endpointPair x₁ y₁ + endpointPair x₂ y₂ := rfl

@[simp] theorem endpointPair_neg {N : ℕ} (x y : VecN N) :
    endpointPair (-x) (-y) = -endpointPair x y := rfl

@[simp] theorem endpointPair_sub {N : ℕ} (x₁ y₁ x₂ y₂ : VecN N) :
    endpointPair (x₁ - x₂) (y₁ - y₂) = endpointPair x₁ y₁ - endpointPair x₂ y₂ := rfl

@[simp] theorem endpointPair_smul {N : ℕ} (c : ℝ) (x y : VecN N) :
    endpointPair (c • x) (c • y) = c • endpointPair x y := rfl

/-- Banach space $C([0, T]; \mathbb{R}^N)$ with the uniform norm $\|\cdot\|_\infty$. -/
abbrev PathSpace (T : ℝ) (N : ℕ) := C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin N))

/-- Constant path in $C([0, T]; \mathbb{R}^N)$ with value $x \in \mathbb{R}^N$. -/
def constPath {N : ℕ} (T : ℝ) (x : VecN N) : PathSpace T N := ContinuousMap.const _ x

theorem constPath_def {N : ℕ} (T : ℝ) (x : VecN N) :
    constPath T x = ContinuousMap.const _ x := rfl

@[simp, grind =] theorem constPath_apply {N : ℕ} (T : ℝ) (x : VecN N) (t : Set.Icc (0 : ℝ) T) :
    constPath T x t = x := rfl

@[simp] theorem constPath_zero {N : ℕ} (T : ℝ) : constPath T (0 : VecN N) = 0 := by ext; rfl

@[simp] theorem constPath_add {N : ℕ} (T : ℝ) (x y : VecN N) :
    constPath T (x + y) = constPath T x + constPath T y := by ext; rfl

@[simp] theorem constPath_sub {N : ℕ} (T : ℝ) (x y : VecN N) :
    constPath T (x - y) = constPath T x - constPath T y := by ext; rfl

@[simp] theorem constPath_smul {N : ℕ} (T : ℝ) (c : ℝ) (x : VecN N) :
    constPath T (c • x) = c • constPath T x := by ext; rfl

/-- Clamped extension of $u \in C([0, T]; \mathbb{R}^N)$ to $\mathbb{R}$ via `Set.projIcc`. -/
noncomputable def extIcc {N : ℕ} (T : ℝ) (u : PathSpace T N) (t : ℝ) : VecN N :=
  if h : 0 ≤ T then u (Set.projIcc 0 T h t) else 0

theorem extIcc_def {N : ℕ} (T : ℝ) (u : PathSpace T N) (t : ℝ) :
    extIcc T u t = if h : 0 ≤ T then u (Set.projIcc 0 T h t) else 0 := rfl

@[simp] theorem extIcc_of_mem {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : extIcc T u t = u ⟨t, ht⟩ := by
  simp [extIcc_def, hT, Set.projIcc_of_mem hT ht]

theorem extIcc_coe {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N)
    (t : Set.Icc (0 : ℝ) T) : extIcc T u (t : ℝ) = u t :=
  extIcc_of_mem hT u t.2

/-- For $T \ge 0$, `extIcc T u` is continuous on $\mathbb{R}$. -/
theorem continuous_extIcc {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    Continuous (extIcc T u) := by
  have heq : extIcc T u = fun t ↦ u (Set.projIcc 0 T hT t) := by
    funext t; simp [extIcc_def, hT]
  rw [heq]; exact u.continuous.comp continuous_projIcc

@[simp] theorem extIcc_zero {N : ℕ} (T : ℝ) (t : ℝ) : extIcc T (0 : PathSpace T N) t = 0 := by
  rw [extIcc_def]; split_ifs <;> rfl

@[simp] theorem extIcc_add {N : ℕ} (T : ℝ) (u v : PathSpace T N) (t : ℝ) :
    extIcc T (u + v) t = extIcc T u t + extIcc T v t := by
  rw [extIcc_def, extIcc_def, extIcc_def]; split_ifs <;> simp

@[simp] theorem extIcc_neg {N : ℕ} (T : ℝ) (u : PathSpace T N) (t : ℝ) :
    extIcc T (-u) t = -extIcc T u t := by
  rw [extIcc_def, extIcc_def]; split_ifs <;> simp

@[simp] theorem extIcc_sub {N : ℕ} (T : ℝ) (u v : PathSpace T N) (t : ℝ) :
    extIcc T (u - v) t = extIcc T u t - extIcc T v t := by
  rw [extIcc_def, extIcc_def, extIcc_def]; split_ifs <;> simp

@[simp] theorem extIcc_smul {N : ℕ} (T : ℝ) (c : ℝ) (u : PathSpace T N) (t : ℝ) :
    extIcc T (c • u) t = c • extIcc T u t := by
  rw [extIcc_def, extIcc_def]; split_ifs <;> simp

@[simp] theorem extIcc_const {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : VecN N) (t : ℝ) :
    extIcc T (constPath T x) t = x := by
  simp [extIcc_def, hT]

/-- Uniform norm bound $\|(\mathrm{extIcc}\, u)(t)\| \le \|u\|_\infty$ for $T \ge 0$. -/
theorem norm_extIcc_le_norm {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) (t : ℝ) :
    ‖extIcc T u t‖ ≤ ‖u‖ := by
  have heq : extIcc T u t = u (Set.projIcc 0 T hT t) := by simp [extIcc_def, hT]
  rw [heq]
  exact ContinuousMap.norm_coe_le_norm u _

/-- Left endpoint evaluation $u(0)$ for $T \ge 0$. -/
def endLeft {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) : VecN N :=
  u ⟨0, Set.left_mem_Icc.mpr hT⟩

theorem endLeft_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    endLeft hT u = u ⟨0, Set.left_mem_Icc.mpr hT⟩ := rfl

@[simp, grind =] theorem endLeft_apply {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    endLeft hT u = u ⟨0, Set.left_mem_Icc.mpr hT⟩ := rfl

@[simp] theorem endLeft_zero {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    endLeft hT (0 : PathSpace T N) = 0 := rfl

@[simp] theorem endLeft_add {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : PathSpace T N) :
    endLeft hT (u + v) = endLeft hT u + endLeft hT v := rfl

@[simp] theorem endLeft_sub {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : PathSpace T N) :
    endLeft hT (u - v) = endLeft hT u - endLeft hT v := rfl

@[simp] theorem endLeft_smul {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (u : PathSpace T N) :
    endLeft hT (c • u) = c • endLeft hT u := rfl

@[simp] theorem endLeft_const {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : VecN N) :
    endLeft hT (constPath T x) = x := rfl

/-- Right endpoint evaluation $u(T)$ for $T \ge 0$. -/
def endRight {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) : VecN N :=
  u ⟨T, Set.right_mem_Icc.mpr hT⟩

theorem endRight_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    endRight hT u = u ⟨T, Set.right_mem_Icc.mpr hT⟩ := rfl

@[simp, grind =] theorem endRight_apply {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    endRight hT u = u ⟨T, Set.right_mem_Icc.mpr hT⟩ := rfl

@[simp] theorem endRight_zero {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    endRight hT (0 : PathSpace T N) = 0 := rfl

@[simp] theorem endRight_add {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : PathSpace T N) :
    endRight hT (u + v) = endRight hT u + endRight hT v := rfl

@[simp] theorem endRight_sub {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : PathSpace T N) :
    endRight hT (u - v) = endRight hT u - endRight hT v := rfl

@[simp] theorem endRight_smul {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (u : PathSpace T N) :
    endRight hT (c • u) = c • endRight hT u := rfl

@[simp] theorem endRight_const {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : VecN N) :
    endRight hT (constPath T x) = x := rfl

/-- Endpoint trace $(u(0), u(T)) \in \mathbb{R}^N \times \mathbb{R}^N$ for $T \ge 0$. -/
def endpointTrace {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) : EndpointSpace N :=
  endpointPair (endLeft hT u) (endRight hT u)

theorem endpointTrace_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    endpointTrace hT u = endpointPair (endLeft hT u) (endRight hT u) := rfl

theorem fst_ofLp_endpointTrace {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    (endpointTrace hT u).ofLp.1 = endLeft hT u := rfl

theorem snd_ofLp_endpointTrace {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    (endpointTrace hT u).ofLp.2 = endRight hT u := rfl

@[simp] theorem endpointTrace_zero {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    endpointTrace hT (0 : PathSpace T N) = 0 := rfl

@[simp] theorem endpointTrace_add {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : PathSpace T N) :
    endpointTrace hT (u + v) = endpointTrace hT u + endpointTrace hT v := rfl

@[simp] theorem endpointTrace_sub {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u v : PathSpace T N) :
    endpointTrace hT (u - v) = endpointTrace hT u - endpointTrace hT v := rfl

@[simp] theorem endpointTrace_smul {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (u : PathSpace T N) :
    endpointTrace hT (c • u) = c • endpointTrace hT u := rfl

/-- Continuity of the endpoint trace operator $u \mapsto (u(0), u(T))$. -/
theorem continuous_endpointTrace {N : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    Continuous (endpointTrace hT : PathSpace T N → EndpointSpace N) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (VecN N) (VecN N)).symm.continuous.comp
    ((continuous_eval_const (⟨0, Set.left_mem_Icc.mpr hT⟩ : Set.Icc (0 : ℝ) T)).prodMk
      (continuous_eval_const (⟨T, Set.right_mem_Icc.mpr hT⟩ : Set.Icc (0 : ℝ) T)))

/-- Derivative $u'(t)$ on $[0, T]$ defined via `derivWithin (extIcc T u) (Set.Icc 0 T)`. -/
noncomputable def pathDeriv {N : ℕ} (T : ℝ) (u : PathSpace T N) (t : ℝ) : VecN N :=
  derivWithin (extIcc T u) (Set.Icc 0 T) t

theorem pathDeriv_def {N : ℕ} (T : ℝ) (u : PathSpace T N) (t : ℝ) :
    pathDeriv T u t = derivWithin (extIcc T u) (Set.Icc 0 T) t := rfl

@[simp] theorem pathDeriv_zero {N : ℕ} (T : ℝ) (t : ℝ) :
    pathDeriv T (0 : PathSpace T N) t = 0 := by
  have heq : extIcc T (0 : PathSpace T N) = fun _ ↦ 0 := funext (extIcc_zero T)
  rw [pathDeriv_def, heq, derivWithin_fun_const]
  simp

@[simp] theorem pathDeriv_const {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : VecN N) (t : ℝ) :
    pathDeriv T (constPath T x) t = 0 := by
  have heq : extIcc T (constPath T x) = fun _ ↦ x := funext (extIcc_const hT x)
  rw [pathDeriv_def, heq, derivWithin_fun_const]
  simp

/-- Predicate expressing that $u \in C([0, T]; \mathbb{R}^N)$ belongs to
$C^1([0, T]; \mathbb{R}^N)$. -/
def IsC1Path {N : ℕ} (T : ℝ) (u : PathSpace T N) : Prop :=
  DifferentiableOn ℝ (extIcc T u) (Set.Icc 0 T) ∧ ContinuousOn (pathDeriv T u) (Set.Icc 0 T)

theorem isC1Path_def {N : ℕ} (T : ℝ) (u : PathSpace T N) :
    IsC1Path T u = (DifferentiableOn ℝ (extIcc T u) (Set.Icc 0 T) ∧
      ContinuousOn (pathDeriv T u) (Set.Icc 0 T)) := rfl

@[simp, grind =] theorem isC1Path_iff {N : ℕ} {T : ℝ} {u : PathSpace T N} :
    IsC1Path T u ↔ DifferentiableOn ℝ (extIcc T u) (Set.Icc 0 T) ∧
      ContinuousOn (pathDeriv T u) (Set.Icc 0 T) := Iff.rfl

/-- Every $C^1$ path on $[0, T]$ ($T > 0$) has derivative `pathDeriv T u t` within $[0, T]$. -/
theorem IsC1Path.hasDerivWithinAt {N : ℕ} {T : ℝ} {u : PathSpace T N} (hu : IsC1Path T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (extIcc T u) (pathDeriv T u t) (Set.Icc 0 T) t :=
  (hu.1 t ht).hasDerivWithinAt

/-- Interior differentiability of `extIcc T u` on $(0, T)$ for $u \in C^1([0, T]; \mathbb{R}^N)$. -/
theorem IsC1Path.hasDerivAt_of_mem_Ioo {N : ℕ} {T : ℝ} {u : PathSpace T N} (hu : IsC1Path T u)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (extIcc T u) (pathDeriv T u t) t :=
  (hu.hasDerivWithinAt ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem isC1Path_zero {N : ℕ} (T : ℝ) : IsC1Path T (0 : PathSpace T N) := by
  have heq : extIcc T (0 : PathSpace T N) = fun _ ↦ 0 := funext (extIcc_zero T)
  refine ⟨by rw [heq]; exact differentiableOn_const 0, ?_⟩
  have hp : pathDeriv T (0 : PathSpace T N) = fun _ ↦ 0 := funext (pathDeriv_zero T)
  rw [hp]; exact continuousOn_const

theorem isC1Path_const {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (x : VecN N) :
    IsC1Path T (constPath T x) := by
  have heq : extIcc T (constPath T x) = fun _ ↦ x := funext (extIcc_const hT x)
  refine ⟨by rw [heq]; exact differentiableOn_const x, ?_⟩
  have hp : pathDeriv T (constPath T x) = fun _ ↦ 0 := funext (pathDeriv_const hT x)
  rw [hp]; exact continuousOn_const

theorem IsC1Path.pathDeriv_add {N : ℕ} {T : ℝ} (hT : 0 < T) {u v : PathSpace T N}
    (hu : IsC1Path T u) (hv : IsC1Path T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pathDeriv T (u + v) t = pathDeriv T u t + pathDeriv T v t := by
  have hsum : extIcc T (u + v) = fun s ↦ extIcc T u s + extIcc T v s := funext (extIcc_add T u v)
  rw [pathDeriv_def, hsum]
  exact ((hu.hasDerivWithinAt ht).add (hv.hasDerivWithinAt ht)).derivWithin
    (uniqueDiffOn_Icc hT t ht)

theorem IsC1Path.add {N : ℕ} {T : ℝ} (hT : 0 < T) {u v : PathSpace T N}
    (hu : IsC1Path T u) (hv : IsC1Path T v) : IsC1Path T (u + v) := by
  have hsum : extIcc T (u + v) = fun s ↦ extIcc T u s + extIcc T v s := funext (extIcc_add T u v)
  refine ⟨by rw [hsum]; exact hu.1.add hv.1, (hu.2.add hv.2).congr fun t ht ↦ ?_⟩
  exact hu.pathDeriv_add hT hv ht

theorem IsC1Path.pathDeriv_smul {N : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) {u : PathSpace T N}
    (hu : IsC1Path T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pathDeriv T (c • u) t = c • pathDeriv T u t := by
  have hsmul : extIcc T (c • u) = fun s ↦ c • extIcc T u s := funext (extIcc_smul T c u)
  rw [pathDeriv_def, hsmul]
  exact ((hu.hasDerivWithinAt ht).const_smul c).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem IsC1Path.smul {N : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) {u : PathSpace T N}
    (hu : IsC1Path T u) : IsC1Path T (c • u) := by
  have hsmul : extIcc T (c • u) = fun s ↦ c • extIcc T u s := funext (extIcc_smul T c u)
  refine ⟨by rw [hsmul]; exact hu.1.const_smul c, (hu.2.const_smul c).congr fun t ht ↦ ?_⟩
  exact hu.pathDeriv_smul hT c ht

theorem IsC1Path.pathDeriv_sub {N : ℕ} {T : ℝ} (hT : 0 < T) {u v : PathSpace T N}
    (hu : IsC1Path T u) (hv : IsC1Path T v) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    pathDeriv T (u - v) t = pathDeriv T u t - pathDeriv T v t := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp, hu.pathDeriv_add hT (hv.smul hT (-1)) ht,
    hv.pathDeriv_smul hT (-1) ht, neg_one_smul, sub_eq_add_neg]

theorem IsC1Path.sub {N : ℕ} {T : ℝ} (hT : 0 < T) {u v : PathSpace T N}
    (hu : IsC1Path T u) (hv : IsC1Path T v) : IsC1Path T (u - v) := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp]
  exact hu.add hT (hv.smul hT (-1))

/-- Fundamental theorem of calculus on $[0, T]$ for $u \in C^1([0, T]; \mathbb{R}^N)$:
$\int_0^T u'(t)\,dt = u(T) - u(0)$. -/
theorem IsC1Path.integral_pathDeriv_eq {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {u : PathSpace T N}
    (hu : IsC1Path T u) :
    (∫ t in (0 : ℝ)..T, pathDeriv T u t) = endRight hT u - endLeft hT u := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (continuous_extIcc hT u).continuousOn (fun t ht ↦ hu.hasDerivAt_of_mem_Ioo ht)
    (hu.2.intervalIntegrable_of_Icc hT)
  rwa [extIcc_of_mem hT u (Set.right_mem_Icc.mpr hT),
    extIcc_of_mem hT u (Set.left_mem_Icc.mpr hT)] at h

/-- Endpoint displacement bound $\|u(T) - u(0)\| \le \int_0^T \|u'(t)\|\,dt$ for $C^1$ paths. -/
theorem norm_endRight_sub_endLeft_le_integral {N : ℕ} {T : ℝ} (hT : 0 ≤ T) {u : PathSpace T N}
    (hu : IsC1Path T u) :
    ‖endRight hT u - endLeft hT u‖ ≤ ∫ t in (0 : ℝ)..T, ‖pathDeriv T u t‖ := by
  rw [← hu.integral_pathDeriv_eq hT]
  exact intervalIntegral.norm_integral_le_integral_norm hT

/-- Squared $L^2$ norm $\int_0^T \|u(t)\|^2\,dt$ of a continuous path
$u \in C([0, T]; \mathbb{R}^N)$. -/
noncomputable def l2NormSq {N : ℕ} (T : ℝ) (u : PathSpace T N) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖extIcc T u t‖ ^ 2

theorem l2NormSq_def {N : ℕ} (T : ℝ) (u : PathSpace T N) :
    l2NormSq T u = ∫ t in (0 : ℝ)..T, ‖extIcc T u t‖ ^ 2 := rfl

@[simp] theorem l2NormSq_zero {N : ℕ} (T : ℝ) : l2NormSq T (0 : PathSpace T N) = 0 := by
  simp [l2NormSq_def]

/-- Nonnegativity of `l2NormSq T u` for $T \ge 0$. -/
theorem l2NormSq_nonneg {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : PathSpace T N) :
    0 ≤ l2NormSq T u :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- Positive-definiteness of `l2NormSq T` on $C([0, T]; \mathbb{R}^N)$ for $T > 0$. -/
theorem l2NormSq_eq_zero_iff {N : ℕ} {T : ℝ} (hT : 0 < T) {u : PathSpace T N} :
    l2NormSq T u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, l2NormSq_zero]⟩
  by_contra hne
  obtain ⟨s, hs_ne⟩ : ∃ s : Set.Icc (0 : ℝ) T, u s ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by ext t i; exact congrArg (fun v : VecN N ↦ v.ofLp i) (hall t))
  set g : ℝ → ℝ := fun t ↦ ‖extIcc T u t‖ ^ 2
  have hg_cont : Continuous g := ((continuous_extIcc hT.le u).norm).pow 2
  have hgs_pos : 0 < g (s : ℝ) := by
    dsimp only [g]; rw [extIcc_coe hT.le]; exact sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g (s : ℝ) / 2)
    (half_pos hgs_pos)
  let a₁ : ℝ := max 0 ((s : ℝ) - δ / 2)
  let b₁ : ℝ := min T ((s : ℝ) + δ / 2)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
  have hsT : (s : ℝ) ≤ T := s.2.2
  have ha₁_nonneg : 0 ≤ a₁ := le_max_left _ _
  have hb₁_le : b₁ ≤ T := min_le_left _ _
  have hab₁ : a₁ < b₁ := lt_min (max_lt hT (by linarith)) (max_lt (by linarith) (by linarith))
  have hmid_le : ∀ t ∈ Set.Icc a₁ b₁, g (s : ℝ) / 2 ≤ g t := fun t ht ↦ by
    have hdist : dist t (s : ℝ) < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right (0 : ℝ) ((s : ℝ) - δ / 2)],
        by linarith [ht.2, min_le_right T ((s : ℝ) + δ / 2)]⟩
    have hlt := hδ hdist; rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hint : ∀ p q : ℝ, IntervalIntegrable g volume p q := hg_cont.intervalIntegrable
  have hsplit : l2NormSq T u =
      (∫ t in (0 : ℝ)..a₁, g t) + (∫ t in a₁..b₁, g t) + (∫ t in b₁..T, g t) := by
    rw [l2NormSq_def, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 b₁) (hint b₁ T),
      ← intervalIntegral.integral_add_adjacent_intervals (hint 0 a₁) (hint a₁ b₁)]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a₁, g t :=
    intervalIntegral.integral_nonneg ha₁_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ t in b₁..T, g t :=
    intervalIntegral.integral_nonneg hb₁_le fun _ _ ↦ sq_nonneg _
  have h2 : (b₁ - a₁) * (g (s : ℝ) / 2) ≤ ∫ t in a₁..b₁, g t := by
    simpa [smul_eq_mul, mul_div_assoc] using
      intervalIntegral.integral_mono_on hab₁.le intervalIntegrable_const (hint a₁ b₁) hmid_le
  have hpos : 0 < (b₁ - a₁) * (g (s : ℝ) / 2) := mul_pos (sub_pos.mpr hab₁) (half_pos hgs_pos)
  linarith

/-- Mean value $\overline{u} = \frac{1}{T} \int_0^T u(t)\,dt$ of $u \in C([0, T]; \mathbb{R}^N)$. -/
noncomputable def meanVal {N : ℕ} (T : ℝ) (u : PathSpace T N) : VecN N :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, extIcc T u t

theorem meanVal_def {N : ℕ} (T : ℝ) (u : PathSpace T N) :
    meanVal T u = T⁻¹ • ∫ t in (0 : ℝ)..T, extIcc T u t := rfl

@[simp] theorem meanVal_zero {N : ℕ} (T : ℝ) : meanVal T (0 : PathSpace T N) = 0 := by
  simp [meanVal_def]

@[simp] theorem meanVal_const {N : ℕ} {T : ℝ} (hT : 0 < T) (x : VecN N) :
    meanVal T (constPath T x) = x := by
  rw [meanVal_def]; simp [hT.le, smul_smul, inv_mul_cancel₀ hT.ne']

/-- Oscillatory zero-mean component $\tilde{u} = u - \overline{u}$ in $C([0, T]; \mathbb{R}^N)$. -/
noncomputable def oscPart {N : ℕ} (T : ℝ) (u : PathSpace T N) : PathSpace T N :=
  u - constPath T (meanVal T u)

theorem oscPart_def {N : ℕ} (T : ℝ) (u : PathSpace T N) :
    oscPart T u = u - constPath T (meanVal T u) := rfl

@[simp] theorem oscPart_zero {N : ℕ} (T : ℝ) : oscPart T (0 : PathSpace T N) = 0 := by
  simp [oscPart_def]

@[simp] theorem add_oscPart {N : ℕ} (T : ℝ) (u : PathSpace T N) :
    constPath T (meanVal T u) + oscPart T u = u := add_sub_cancel _ _

theorem meanVal_oscPart {N : ℕ} {T : ℝ} (hT : 0 < T) (u : PathSpace T N) :
    meanVal T (oscPart T u) = 0 := by
  rw [oscPart_def, meanVal_def]
  have hsub : (fun t ↦ extIcc T (u - constPath T (meanVal T u)) t) =
      fun t ↦ extIcc T u t - extIcc T (constPath T (meanVal T u)) t := funext (extIcc_sub T _ _)
  rw [hsub]
  have hu_int : IntervalIntegrable (extIcc T u) volume 0 T :=
    (continuous_extIcc hT.le u).intervalIntegrable 0 T
  have hc_int : IntervalIntegrable (extIcc T (constPath T (meanVal T u))) volume 0 T :=
    (continuous_extIcc hT.le _).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub hu_int hc_int, smul_sub, ← meanVal_def, ← meanVal_def,
    meanVal_const hT, sub_self]

/-! ### 2. Geometric Sets in $\mathbb{R}^N \times \mathbb{R}^N$ -/

/-- Open diagonal strip $D_\sigma = \{(x, y) \in \mathbb{R}^N \times \mathbb{R}^N :
\|x - y\| < \sigma\}$. -/
def openStrip (N : ℕ) (σ : ℝ) : Set (EndpointSpace N) := {z | ‖z.ofLp.1 - z.ofLp.2‖ < σ}

theorem openStrip_def (N : ℕ) (σ : ℝ) :
    openStrip N σ = {z | ‖z.ofLp.1 - z.ofLp.2‖ < σ} := rfl

@[simp, grind =] theorem mem_openStrip_iff {N : ℕ} {σ : ℝ} {z : EndpointSpace N} :
    z ∈ openStrip N σ ↔ ‖z.ofLp.1 - z.ofLp.2‖ < σ := Iff.rfl

/-- Closed diagonal strip $\overline{D}_\sigma = \{(x, y) : \|x - y\| \le \sigma\}$. -/
def closedStrip (N : ℕ) (σ : ℝ) : Set (EndpointSpace N) := {z | ‖z.ofLp.1 - z.ofLp.2‖ ≤ σ}

theorem closedStrip_def (N : ℕ) (σ : ℝ) :
    closedStrip N σ = {z | ‖z.ofLp.1 - z.ofLp.2‖ ≤ σ} := rfl

@[simp, grind =] theorem mem_closedStrip_iff {N : ℕ} {σ : ℝ} {z : EndpointSpace N} :
    z ∈ closedStrip N σ ↔ ‖z.ofLp.1 - z.ofLp.2‖ ≤ σ := Iff.rfl

private lemma continuous_stripDiff (N : ℕ) :
    Continuous (fun z : EndpointSpace N ↦ ‖z.ofLp.1 - z.ofLp.2‖) :=
  ((WithLp.continuous_fst 2 (VecN N) (VecN N)).sub
    (WithLp.continuous_snd 2 (VecN N) (VecN N))).norm

theorem isOpen_openStrip (N : ℕ) (σ : ℝ) : IsOpen (openStrip N σ) :=
  isOpen_lt (continuous_stripDiff N) continuous_const

theorem isClosed_closedStrip (N : ℕ) (σ : ℝ) : IsClosed (closedStrip N σ) :=
  isClosed_le (continuous_stripDiff N) continuous_const

theorem openStrip_subset_closedStrip (N : ℕ) (σ : ℝ) : openStrip N σ ⊆ closedStrip N σ :=
  fun _ hz ↦ (mem_openStrip_iff.mp hz).le

theorem zero_mem_openStrip {N : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (0 : EndpointSpace N) ∈ openStrip N σ := by
  simpa using hσ

theorem convex_openStrip (N : ℕ) (σ : ℝ) : Convex ℝ (openStrip N σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_openStrip_iff] at hx hy ⊢
  have hcomb : (a • x + b • y).ofLp.1 - (a • x + b • y).ofLp.2 =
      a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2) := by
    change a • x.ofLp.1 + b • y.ofLp.1 - (a • x.ofLp.2 + b • y.ofLp.2) = _
    rw [smul_sub, smul_sub]; abel
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa [hcomb] using hy
  · calc ‖(a • x + b • y).ofLp.1 - (a • x + b • y).ofLp.2‖
        ≤ a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖ := by
          rw [hcomb]; exact (norm_add_le _ _).trans_eq (by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb])
      _ < a * σ + b * σ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
          (mul_le_mul_of_nonneg_left hy.le hb)
      _ = σ := by rw [← add_mul, hab, one_mul]

theorem convex_closedStrip (N : ℕ) (σ : ℝ) : Convex ℝ (closedStrip N σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closedStrip_iff] at hx hy ⊢
  have hcomb : (a • x + b • y).ofLp.1 - (a • x + b • y).ofLp.2 =
      a • (x.ofLp.1 - x.ofLp.2) + b • (y.ofLp.1 - y.ofLp.2) := by
    change a • x.ofLp.1 + b • y.ofLp.1 - (a • x.ofLp.2 + b • y.ofLp.2) = _
    rw [smul_sub, smul_sub]; abel
  calc ‖(a • x + b • y).ofLp.1 - (a • x + b • y).ofLp.2‖
      ≤ a * ‖x.ofLp.1 - x.ofLp.2‖ + b * ‖y.ofLp.1 - y.ofLp.2‖ := by
        rw [hcomb]; exact (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    _ ≤ a * σ + b * σ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = σ := by rw [← add_mul, hab, one_mul]

/-- For every $N \in \mathbb{N}$ and $\sigma > 0$, the closure of $D_\sigma$ is
$\overline{D}_\sigma$. -/
theorem closure_openStrip (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    closure (openStrip N σ) = closedStrip N σ := by
  refine Subset.antisymm (closure_minimal (openStrip_subset_closedStrip N σ)
    (isClosed_closedStrip N σ)) fun z hz ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • z) atTop (𝓝 z) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ ?_
      dsimp [Function.comp]; push_cast; ring
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    rw [sub_zero] at hsub
    simpa using hsub.smul (tendsto_const_nhds (x := z))
  refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [mem_openStrip_iff]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hc_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
    rw [sub_nonneg, div_le_one hn_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (one_div_pos.mpr hn_pos)
  change ‖(1 - 1 / ((n : ℝ) + 2)) • z.ofLp.1 - (1 - 1 / ((n : ℝ) + 2)) • z.ofLp.2‖ < σ
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc_nonneg]
  calc (1 - 1 / ((n : ℝ) + 2)) * ‖z.ofLp.1 - z.ofLp.2‖
      ≤ (1 - 1 / ((n : ℝ) + 2)) * σ := mul_le_mul_of_nonneg_left hz hc_nonneg
    _ < 1 * σ := mul_lt_mul_of_pos_right hc_lt hσ
    _ = σ := one_mul σ

/-- Diagonal subspace $d_N^1 = \{(x, x) : x \in \mathbb{R}^N\}$. -/
def diagSubspace (N : ℕ) : Set (EndpointSpace N) := {z | z.ofLp.1 = z.ofLp.2}

theorem diagSubspace_def (N : ℕ) : diagSubspace N = {z | z.ofLp.1 = z.ofLp.2} := rfl

@[simp, grind =] theorem mem_diagSubspace_iff {N : ℕ} {z : EndpointSpace N} :
    z ∈ diagSubspace N ↔ z.ofLp.1 = z.ofLp.2 := Iff.rfl

theorem isClosed_diagSubspace (N : ℕ) : IsClosed (diagSubspace N) :=
  isClosed_eq (WithLp.continuous_fst 2 (VecN N) (VecN N))
    (WithLp.continuous_snd 2 (VecN N) (VecN N))

theorem convex_diagSubspace (N : ℕ) : Convex ℝ (diagSubspace N) := by
  intro x hx y hy a b _ _ _
  change a • x.ofLp.1 + b • y.ofLp.1 = a • x.ofLp.2 + b • y.ofLp.2
  rw [hx, hy]

theorem zero_mem_diagSubspace (N : ℕ) : (0 : EndpointSpace N) ∈ diagSubspace N := rfl

/-- Antidiagonal subspace $d_N^2 = \{(x, -x) : x \in \mathbb{R}^N\}$. -/
def antidiagSubspace (N : ℕ) : Set (EndpointSpace N) := {z | z.ofLp.2 = -z.ofLp.1}

theorem antidiagSubspace_def (N : ℕ) : antidiagSubspace N = {z | z.ofLp.2 = -z.ofLp.1} := rfl

@[simp, grind =] theorem mem_antidiagSubspace_iff {N : ℕ} {z : EndpointSpace N} :
    z ∈ antidiagSubspace N ↔ z.ofLp.2 = -z.ofLp.1 := Iff.rfl

theorem isClosed_antidiagSubspace (N : ℕ) : IsClosed (antidiagSubspace N) :=
  isClosed_eq (WithLp.continuous_snd 2 (VecN N) (VecN N))
    (WithLp.continuous_fst 2 (VecN N) (VecN N)).neg

theorem convex_antidiagSubspace (N : ℕ) : Convex ℝ (antidiagSubspace N) := by
  intro x hx y hy a b _ _ _
  change a • x.ofLp.2 + b • y.ofLp.2 = -(a • x.ofLp.1 + b • y.ofLp.1)
  rw [hx, hy, smul_neg, smul_neg, neg_add]

theorem zero_mem_antidiagSubspace (N : ℕ) : (0 : EndpointSpace N) ∈ antidiagSubspace N := by simp

/-- Extended-width strip $S_\sigma = \{(x, y) : \|x - y\| \le \sigma\}$ for
$\sigma \in [0, \infty]$. -/
def stripSet (N : ℕ) (σ : ℝ≥0∞) : Set (EndpointSpace N) :=
  {z | ENNReal.ofReal ‖z.ofLp.1 - z.ofLp.2‖ ≤ σ}

theorem stripSet_def (N : ℕ) (σ : ℝ≥0∞) :
    stripSet N σ = {z | ENNReal.ofReal ‖z.ofLp.1 - z.ofLp.2‖ ≤ σ} := rfl

@[simp, grind =] theorem mem_stripSet_iff {N : ℕ} {σ : ℝ≥0∞} {z : EndpointSpace N} :
    z ∈ stripSet N σ ↔ ENNReal.ofReal ‖z.ofLp.1 - z.ofLp.2‖ ≤ σ := Iff.rfl

@[simp] theorem stripSet_zero (N : ℕ) : stripSet N 0 = diagSubspace N := by
  ext z; simp [sub_eq_zero]

theorem stripSet_ofReal (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    stripSet N (ENNReal.ofReal σ) = closedStrip N σ := by
  ext z
  simp only [mem_stripSet_iff, mem_closedStrip_iff, ENNReal.ofReal_le_ofReal_iff hσ.le]

@[simp] theorem stripSet_top (N : ℕ) : stripSet N ⊤ = Set.univ := by
  ext z; simp

theorem isClosed_stripSet (N : ℕ) (σ : ℝ≥0∞) : IsClosed (stripSet N σ) := by
  rcases eq_or_ne σ ⊤ with rfl | htop
  · simp
  · rcases eq_or_ne σ 0 with rfl | h0
    · simp [isClosed_diagSubspace]
    · have hpos : 0 < σ.toReal := ENNReal.toReal_pos h0 htop
      rw [← ENNReal.ofReal_toReal htop, stripSet_ofReal N hpos]
      exact isClosed_closedStrip N σ.toReal

theorem convex_stripSet (N : ℕ) (σ : ℝ≥0∞) : Convex ℝ (stripSet N σ) := by
  rcases eq_or_ne σ ⊤ with rfl | htop
  · simp [convex_univ]
  · rcases eq_or_ne σ 0 with rfl | h0
    · simp [convex_diagSubspace]
    · have hpos : 0 < σ.toReal := ENNReal.toReal_pos h0 htop
      rw [← ENNReal.ofReal_toReal htop, stripSet_ofReal N hpos]
      exact convex_closedStrip N σ.toReal

theorem zero_mem_stripSet (N : ℕ) (σ : ℝ≥0∞) : (0 : EndpointSpace N) ∈ stripSet N σ := by simp

/-- First coordinate projection $\Pi_1 A \subseteq \mathbb{R}^N$ of
$A \subseteq \mathbb{R}^N \times \mathbb{R}^N$. -/
def proj1 {N : ℕ} (A : Set (EndpointSpace N)) : Set (VecN N) := (fun z ↦ z.ofLp.1) '' A

theorem proj1_def {N : ℕ} (A : Set (EndpointSpace N)) : proj1 A = (fun z ↦ z.ofLp.1) '' A := rfl

@[simp, grind =] theorem mem_proj1_iff {N : ℕ} {A : Set (EndpointSpace N)} {x : VecN N} :
    x ∈ proj1 A ↔ ∃ z ∈ A, z.ofLp.1 = x := Iff.rfl

/-- Second coordinate projection $\Pi_2 A \subseteq \mathbb{R}^N$ of
$A \subseteq \mathbb{R}^N \times \mathbb{R}^N$. -/
def proj2 {N : ℕ} (A : Set (EndpointSpace N)) : Set (VecN N) := (fun z ↦ z.ofLp.2) '' A

theorem proj2_def {N : ℕ} (A : Set (EndpointSpace N)) : proj2 A = (fun z ↦ z.ofLp.2) '' A := rfl

@[simp, grind =] theorem mem_proj2_iff {N : ℕ} {A : Set (EndpointSpace N)} {y : VecN N} :
    y ∈ proj2 A ↔ ∃ z ∈ A, z.ofLp.2 = y := Iff.rfl

/-- Conical hull $\mathrm{cone}\, A = \{\alpha z : \alpha \ge 0, z \in A\}$. -/
def conicalHull {E : Type*} [SMul ℝ E] (A : Set E) : Set E :=
  {w | ∃ α : ℝ, 0 ≤ α ∧ ∃ z ∈ A, w = α • z}

theorem conicalHull_def {E : Type*} [SMul ℝ E] (A : Set E) :
    conicalHull A = {w | ∃ α : ℝ, 0 ≤ α ∧ ∃ z ∈ A, w = α • z} := rfl

@[simp, grind =] theorem mem_conicalHull_iff {E : Type*} [SMul ℝ E] {A : Set E} {w : E} :
    w ∈ conicalHull A ↔ ∃ α : ℝ, 0 ≤ α ∧ ∃ z ∈ A, w = α • z := Iff.rfl

theorem subset_conicalHull {E : Type*} [MulAction ℝ E] (A : Set E) : A ⊆ conicalHull A :=
  fun z hz ↦ ⟨1, zero_le_one, z, hz, (one_smul ℝ z).symm⟩

/-! ### 3. Standing Hypotheses $(H_\Phi)$, $(H_F)$, $(H_j)$ and Conjugate Calculus -/

/-- Hypothesis $(H_\Phi)$: $\phi$ restricts to a homeomorphism $B_a \simeq \mathbb{R}^N$ with
$\phi(0) = 0$ and $\phi = \nabla \Phi$ on $B_a$, where $\Phi : \overline{B}_a \to (-\infty, 0]$ is
continuous and strictly convex on $\overline{B}_a$ and of class $C^1$ on $B_a$. -/
def IsSingularPhiPotential {N : ℕ} (a : ℝ) (Φ : VecN N → ℝ) (ϕ : VecN N → VecN N) : Prop :=
  0 < a ∧
    (∃ e : Metric.ball (0 : VecN N) a ≃ₜ VecN N, ∀ y : Metric.ball (0 : VecN N) a, e y = ϕ y) ∧
    ϕ 0 = 0 ∧
    Set.MapsTo Φ (Metric.closedBall 0 a) (Set.Iic 0) ∧
    ContinuousOn Φ (Metric.closedBall 0 a) ∧
    StrictConvexOn ℝ (Metric.closedBall 0 a) Φ ∧
    ContDiffOn ℝ 1 Φ (Metric.ball 0 a) ∧
    ∀ y ∈ Metric.ball 0 a, HasGradientAt Φ (ϕ y) y

theorem isSingularPhiPotential_def {N : ℕ} (a : ℝ) (Φ : VecN N → ℝ) (ϕ : VecN N → VecN N) :
    IsSingularPhiPotential a Φ ϕ =
      (0 < a ∧
        (∃ e : Metric.ball (0 : VecN N) a ≃ₜ VecN N,
          ∀ y : Metric.ball (0 : VecN N) a, e y = ϕ y) ∧
        ϕ 0 = 0 ∧
        Set.MapsTo Φ (Metric.closedBall 0 a) (Set.Iic 0) ∧
        ContinuousOn Φ (Metric.closedBall 0 a) ∧
        StrictConvexOn ℝ (Metric.closedBall 0 a) Φ ∧
        ContDiffOn ℝ 1 Φ (Metric.ball 0 a) ∧
        ∀ y ∈ Metric.ball 0 a, HasGradientAt Φ (ϕ y) y) := rfl

@[simp, grind =] theorem isSingularPhiPotential_iff {N : ℕ} {a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} :
    IsSingularPhiPotential a Φ ϕ ↔
      0 < a ∧
        (∃ e : Metric.ball (0 : VecN N) a ≃ₜ VecN N,
          ∀ y : Metric.ball (0 : VecN N) a, e y = ϕ y) ∧
        ϕ 0 = 0 ∧
        Set.MapsTo Φ (Metric.closedBall 0 a) (Set.Iic 0) ∧
        ContinuousOn Φ (Metric.closedBall 0 a) ∧
        StrictConvexOn ℝ (Metric.closedBall 0 a) Φ ∧
        ContDiffOn ℝ 1 Φ (Metric.ball 0 a) ∧
        ∀ y ∈ Metric.ball 0 a, HasGradientAt Φ (ϕ y) y := Iff.rfl

section SingularPhiCalculus

variable {N : ℕ} {a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}

/-- Homeomorphism $B_a \simeq \mathbb{R}^N$ induced by `hΦ : IsSingularPhiPotential a Φ ϕ`. -/
noncomputable def phiHomeomorph (hΦ : IsSingularPhiPotential a Φ ϕ) :
    Metric.ball (0 : VecN N) a ≃ₜ VecN N := hΦ.2.1.choose

theorem phiHomeomorph_apply (hΦ : IsSingularPhiPotential a Φ ϕ)
    (y : Metric.ball (0 : VecN N) a) : phiHomeomorph hΦ y = ϕ y :=
  hΦ.2.1.choose_spec y

/-- Inverse map $\phi^{-1} : \mathbb{R}^N \to \mathbb{R}^N$ taking values in the open ball $B_a$. -/
noncomputable def phiInv (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) : VecN N :=
  ((phiHomeomorph hΦ).symm z : VecN N)

theorem phiInv_def (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    phiInv hΦ z = ((phiHomeomorph hΦ).symm z : VecN N) := rfl

theorem phiInv_mem_ball (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    phiInv hΦ z ∈ Metric.ball (0 : VecN N) a :=
  ((phiHomeomorph hΦ).symm z).2

theorem phiInv_mem_closedBall (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    phiInv hΦ z ∈ Metric.closedBall (0 : VecN N) a :=
  Metric.ball_subset_closedBall (phiInv_mem_ball hΦ z)

@[simp] theorem norm_phiInv_lt (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    ‖phiInv hΦ z‖ < a := by
  simpa using phiInv_mem_ball hΦ z

theorem continuous_phiInv (hΦ : IsSingularPhiPotential a Φ ϕ) : Continuous (phiInv hΦ) :=
  continuous_subtype_val.comp (phiHomeomorph hΦ).symm.continuous

theorem apply_phiInv (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    ϕ (phiInv hΦ z) = z := by
  rw [phiInv_def, ← phiHomeomorph_apply hΦ, Homeomorph.apply_symm_apply]

@[simp] theorem phiInv_apply (hΦ : IsSingularPhiPotential a Φ ϕ) {y : VecN N}
    (hy : y ∈ Metric.ball (0 : VecN N) a) : phiInv hΦ (ϕ y) = y := by
  have h := (phiHomeomorph hΦ).symm_apply_apply ⟨y, hy⟩
  rw [phiHomeomorph_apply hΦ] at h
  exact congrArg Subtype.val h

@[simp] theorem phiInv_zero (hΦ : IsSingularPhiPotential a Φ ϕ) : phiInv hΦ 0 = 0 := by
  have h0 : (0 : VecN N) ∈ Metric.ball 0 a := Metric.mem_ball_self hΦ.1
  simpa [hΦ.2.2.1] using phiInv_apply hΦ h0

/-- Subgradient inequality $\langle \phi(y), w - y \rangle \le \Phi(w) - \Phi(y)$ for
$y \in B_a$ and $w \in \overline{B}_a$. -/
theorem phi_sub_ge_inner (hΦ : IsSingularPhiPotential a Φ ϕ) {y w : VecN N}
    (hy : y ∈ Metric.ball 0 a) (hw : w ∈ Metric.closedBall 0 a) :
    ⟪ϕ y, w - y⟫_ℝ ≤ Φ w - Φ y := by
  have hy_cl : y ∈ Metric.closedBall 0 a := Metric.ball_subset_closedBall hy
  have hconv : ConvexOn ℝ (Metric.closedBall 0 a) Φ := hΦ.2.2.2.2.2.1.convexOn
  have hdir : HasDerivAt (fun t : ℝ ↦ Φ (y + t • (w - y))) ⟪ϕ y, w - y⟫_ℝ 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • (w - y)) (w - y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - y)).const_add y
    have hy0 : y + (0 : ℝ) • (w - y) = y := by simp
    have hf : HasFDerivAt Φ (InnerProductSpace.toDual ℝ (VecN N) (ϕ y)) (y + (0 : ℝ) • (w - y)) :=
      hy0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp (hΦ.2.2.2.2.2.2.2 y hy)
    have hcomp : HasDerivAt (Φ ∘ fun t : ℝ ↦ y + t • (w - y)) ⟪ϕ y, w - y⟫_ℝ 0 := by
      simpa [InnerProductSpace.toDual_apply_apply] using hf.comp_hasDerivAt (0 : ℝ) hline
    exact hcomp
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_lim : Tendsto seq atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ ?_
    dsimp [seq, Function.comp]; push_cast; ring
  have hseq_tend : Tendsto seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
      Filter.Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
  have hslope_tend := (hasDerivAt_iff_tendsto_slope.mp hdir).comp hseq_tend
  refine le_of_tendsto hslope_tend (Filter.Eventually.of_forall fun n ↦ ?_)
  have ht_pos : 0 < seq n := one_div_pos.mpr (by positivity)
  have ht1 : 0 ≤ 1 - seq n := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hcomb : y + seq n • (w - y) = (1 - seq n) • y + seq n • w := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hineq := hconv.2 hy_cl hw ht1 ht_pos.le (sub_add_cancel 1 (seq n))
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
  dsimp [Function.comp]
  rw [slope_def_module, zero_smul, add_zero, sub_zero, smul_eq_mul]
  exact (inv_mul_le_iff₀ ht_pos).mpr (by linarith)

/-- Strict subgradient inequality $\langle \phi(y), w - y \rangle < \Phi(w) - \Phi(y)$ for
$y \in B_a$, $w \in \overline{B}_a$, and $w \ne y$. -/
theorem phi_sub_gt_inner (hΦ : IsSingularPhiPotential a Φ ϕ) {y w : VecN N}
    (hy : y ∈ Metric.ball 0 a) (hw : w ∈ Metric.closedBall 0 a) (hwy : w ≠ y) :
    ⟪ϕ y, w - y⟫_ℝ < Φ w - Φ y := by
  let m : VecN N := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • w
  have hm_mem : m ∈ Metric.closedBall 0 a :=
    (convex_closedBall (0 : VecN N) a) (Metric.ball_subset_closedBall hy) hw
      (by norm_num) (by norm_num) (by norm_num)
  have hm_sub : m - y = (1 / 2 : ℝ) • (w - y) := by
    dsimp only [m]; rw [smul_sub]; match_scalars <;> norm_num
  have h1 := phi_sub_ge_inner hΦ hy hm_mem
  rw [hm_sub, real_inner_smul_right] at h1
  have h2 : Φ m < (1 / 2 : ℝ) * Φ y + (1 / 2 : ℝ) * Φ w := by
    have hsc := hΦ.2.2.2.2.2.1.2 (Metric.ball_subset_closedBall hy) hw hwy.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa [m, smul_eq_mul] using hsc
  linarith

/-- Strict monotonicity of $\phi$ on $B_a$ under $(H_\Phi)$. -/
theorem strictMono_phi (hΦ : IsSingularPhiPotential a Φ ϕ) {x y : VecN N}
    (hx : x ∈ Metric.ball 0 a) (hy : y ∈ Metric.ball 0 a) (hxy : x ≠ y) :
    0 < ⟪ϕ x - ϕ y, x - y⟫_ℝ := by
  have h1 := phi_sub_gt_inner hΦ hx (Metric.ball_subset_closedBall hy) hxy.symm
  have h2 := phi_sub_gt_inner hΦ hy (Metric.ball_subset_closedBall hx) hxy
  have hrew : ⟪ϕ x - ϕ y, x - y⟫_ℝ = -⟪ϕ x, y - x⟫_ℝ - ⟪ϕ y, x - y⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right, sub_eq_add_neg]
  linarith

/-- Global minimality of $0$ for $\Phi$ on $\overline{B}_a$: $\Phi(0) \le \Phi(w)$. -/
theorem phi_zero_le (hΦ : IsSingularPhiPotential a Φ ϕ) {w : VecN N}
    (hw : w ∈ Metric.closedBall 0 a) : Φ 0 ≤ Φ w := by
  have h := phi_sub_ge_inner hΦ (Metric.mem_ball_self hΦ.1) hw
  rw [hΦ.2.2.1, inner_zero_left] at h
  linarith

/-- Legendre–Fenchel conjugate $\Phi^*(z) = \langle z, \phi^{-1}(z) \rangle - \Phi(\phi^{-1}(z))$
on $\mathbb{R}^N$. -/
noncomputable def phiConj (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) : ℝ :=
  ⟪z, phiInv hΦ z⟫_ℝ - Φ (phiInv hΦ z)

theorem phiConj_def (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    phiConj hΦ z = ⟪z, phiInv hΦ z⟫_ℝ - Φ (phiInv hΦ z) := rfl

@[simp, grind =] theorem phiConj_apply (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    phiConj hΦ z = ⟪z, phiInv hΦ z⟫_ℝ - Φ (phiInv hΦ z) := rfl

theorem phiConj_zero (hΦ : IsSingularPhiPotential a Φ ϕ) : phiConj hΦ 0 = -Φ 0 := by
  simp

/-- Fenchel–Young inequality $\langle z, w \rangle - \Phi(w) \le \Phi^*(z)$ for all
$z \in \mathbb{R}^N$ and $w \in \overline{B}_a$. -/
theorem le_phiConj (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) {w : VecN N}
    (hw : w ∈ Metric.closedBall 0 a) : ⟪z, w⟫_ℝ - Φ w ≤ phiConj hΦ z := by
  have h := phi_sub_ge_inner hΦ (phiInv_mem_ball hΦ z) hw
  rw [apply_phiInv hΦ, inner_sub_right] at h
  rw [phiConj_def]; linarith

/-- Fréchet gradient identity $\nabla \Phi^*(z) = \phi^{-1}(z)$ for every $z \in \mathbb{R}^N$. -/
theorem hasGradientAt_phiConj (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    HasGradientAt (phiConj hΦ) (phiInv hΦ z) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (continuous_phiInv hΦ).continuousAt c hc
  filter_upwards [Metric.ball_mem_nhds (0 : VecN N) hδ_pos] with h hh
  have hlow := le_phiConj hΦ (z + h) (phiInv_mem_closedBall hΦ z)
  have hhigh := le_phiConj hΦ z (phiInv_mem_closedBall hΦ (z + h))
  rw [phiConj_def hΦ z] at hhigh
  rw [inner_add_left, real_inner_comm (phiInv hΦ z) h] at hlow
  have hge : 0 ≤ phiConj hΦ (z + h) - phiConj hΦ z - ⟪phiInv hΦ z, h⟫_ℝ := by
    rw [phiConj_def hΦ z]
    linarith
  have hle : phiConj hΦ (z + h) - phiConj hΦ z - ⟪phiInv hΦ z, h⟫_ℝ ≤
      ⟪phiInv hΦ (z + h) - phiInv hΦ z, h⟫_ℝ := by
    rw [phiConj_def hΦ (z + h), phiConj_def hΦ z, inner_add_left,
      real_inner_comm (phiInv hΦ (z + h)) h, inner_sub_left]
    linarith
  have hdist : ‖phiInv hΦ (z + h) - phiInv hΦ z‖ < c := by
    simpa [dist_eq_norm] using hδ (by simpa [dist_eq_norm] using hh)
  rw [Real.norm_of_nonneg hge]
  exact hle.trans
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg h)))

/-- Linear coercivity bound $a \|z\| \le \Phi^*(z)$ on $\mathbb{R}^N$. -/
theorem mul_norm_le_phiConj (hΦ : IsSingularPhiPotential a Φ ϕ) (z : VecN N) :
    a * ‖z‖ ≤ phiConj hΦ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : Φ 0 ≤ 0 := hΦ.2.2.2.1 (Metric.mem_closedBall_self hΦ.1.le)
    simp; linarith
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : VecN N := (a / ‖z‖) • z
    have hw_norm : ‖w‖ = a := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hΦ.1.le hnz.le),
        div_mul_cancel₀ _ hnz.ne']
    have hw_mem : w ∈ Metric.closedBall 0 a := by simp [hw_norm]
    have hw_nonpos : Φ w ≤ 0 := hΦ.2.2.2.1 hw_mem
    have hzw : ⟪z, w⟫_ℝ = a * ‖z‖ := by
      dsimp only [w]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hnz.ne']
    linarith [le_phiConj hΦ z hw_mem]

/-- Coercivity estimate for $\Phi^*$: for every $\theta \in (0, 1)$, there exists $C \in \mathbb{R}$
such that $\theta a \|z\| - C \le \Phi^*(z)$ for all $z \in \mathbb{R}^N$. -/
theorem coercive_phiConj (hΦ : IsSingularPhiPotential a Φ ϕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ∃ C : ℝ, ∀ z : VecN N, θ * a * ‖z‖ - C ≤ phiConj hΦ z := by
  refine ⟨0, fun z ↦ ?_⟩
  have hle : θ * a * ‖z‖ ≤ a * ‖z‖ := by
    have h1 : θ * a ≤ 1 * a := mul_le_mul_of_nonneg_right hθ.2.le hΦ.1.le
    rw [one_mul] at h1
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg z)
  linarith [mul_norm_le_phiConj hΦ z]

end SingularPhiCalculus

/-- Hypothesis $(H_F)$: $F : [0, T] \times \mathbb{R}^N \to \mathbb{R}$ is continuous,
differentiable in the second variable with jointly continuous gradient $\nabla_u F$, and satisfies
$F(t, 0) = 0$ for all $t \in [0, T]$. -/
def IsPotentialNonlinearity {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ) : Prop :=
  ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc 0 T, Differentiable ℝ (F t)) ∧
    ContinuousOn (fun p : ℝ × VecN N ↦ gradient (F p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
    ∀ t ∈ Set.Icc 0 T, F t 0 = 0

theorem isPotentialNonlinearity_def {N : ℕ} (T : ℝ) (F : ℝ → VecN N → ℝ) :
    IsPotentialNonlinearity T F =
      (ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Differentiable ℝ (F t)) ∧
        ContinuousOn (fun p : ℝ × VecN N ↦ gradient (F p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Icc 0 T, F t 0 = 0) := rfl

@[simp, grind =] theorem isPotentialNonlinearity_iff {N : ℕ} {T : ℝ} {F : ℝ → VecN N → ℝ} :
    IsPotentialNonlinearity T F ↔
      ContinuousOn (Function.uncurry F) (Set.Icc 0 T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc 0 T, Differentiable ℝ (F t)) ∧
        ContinuousOn (fun p : ℝ × VecN N ↦ gradient (F p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
        ∀ t ∈ Set.Icc 0 T, F t 0 = 0 := Iff.rfl

/-- Hypothesis $(H_j)$: $j : \mathbb{R}^N \times \mathbb{R}^N \to (-\infty, +\infty]$ is proper,
epigraph-convex, lower semicontinuous, with $j(0) = 0$ and $0 \in \partial j(0)$. -/
def IsBoundaryPotential {N : ℕ} (j : EndpointSpace N → EReal) : Prop :=
  TauCeti.IsProper j ∧
    Convex ℝ {p : EndpointSpace N × ℝ | j p.1 ≤ p.2} ∧
    LowerSemicontinuous j ∧
    j 0 = 0 ∧
    (0 : EndpointSpace N) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N)) j 0

theorem isBoundaryPotential_def {N : ℕ} (j : EndpointSpace N → EReal) :
    IsBoundaryPotential j =
      (TauCeti.IsProper j ∧
        Convex ℝ {p : EndpointSpace N × ℝ | j p.1 ≤ p.2} ∧
        LowerSemicontinuous j ∧
        j 0 = 0 ∧
        (0 : EndpointSpace N) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N)) j 0) := rfl

@[simp, grind =] theorem isBoundaryPotential_iff {N : ℕ} {j : EndpointSpace N → EReal} :
    IsBoundaryPotential j ↔
      TauCeti.IsProper j ∧
        Convex ℝ {p : EndpointSpace N × ℝ | j p.1 ≤ p.2} ∧
        LowerSemicontinuous j ∧
        j 0 = 0 ∧
        (0 : EndpointSpace N) ∈ TauCeti.subdifferential (innerₗ (EndpointSpace N)) j 0 := Iff.rfl

/-- Under $(H_j)$, $j(z) \ge 0$ for every $z \in \mathbb{R}^N \times \mathbb{R}^N$. -/
theorem IsBoundaryPotential.nonneg {N : ℕ} {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (z : EndpointSpace N) : 0 ≤ j z := by
  have h := TauCeti.add_le_of_mem_subdifferential (innerₗ (EndpointSpace N)) hj.2.2.2.2 z
  simpa [hj.2.2.2.1] using h

/-- Under $(H_j)$, $\partial j$ is a maximal monotone operator on `EndpointSpace N`. -/
theorem IsBoundaryPotential.isMaximalMonotone_subdifferential {N : ℕ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) :
    MonotoneOperator.IsMaximalMonotone (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    (VariationalAnalysis.isProperPotential_iff.mpr (TauCeti.isProper_iff.mp hj.1))
    hj.2.1 hj.2.2.1

end Papers.arxiv_2406_09090
