module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.GroupSparse

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Variational Imaging Inverse Problems, Proximal Operators, and First-Order Methods

Formalization of the variational inverse problem model, proximal operators, and deterministic
first-order splitting algorithms from Section 1 (and Section 2.2 AProjGD) of Papoutsellis, Kereta,
and Papafitsoros, *Why do we regularise in every iteration for imaging inverse problems?*
(`arXiv:2411.00688`).

## Main declarations

- **Variational Inverse Problem and Proximal Operators**:
  `ImagingInverse.inverseProblemObj`, `ImagingInverse.IsInverseProblemMinimizer`,
  `ImagingInverse.IsCompositeMinimizer`, `ImagingInverse.IsProxMinimizer`,
  `ImagingInverse.isProxMinimizer_iff_mem_moreauYosidaResolvent`,
  `ImagingInverse.isProxMinimizer_iff_eq_proximalMap`,
  `ImagingInverse.existsUnique_isProxMinimizer`,
  `ImagingInverse.proximalMap_weightedL1_eq_softThreshold`,
  `ImagingInverse.proximalMap_erealIndicator_iff`,
  `ImagingInverse.proximalMap_erealIndicator_closedBall_eq_projClosedBall`,
  `ImagingInverse.proximalMap_half_norm_sq_sub_eq`.
- **Gradient Descent and Proximal Gradient Descent**:
  `ImagingInverse.gdStep`, `ImagingInverse.gdIter`, `ImagingInverse.gdIter_eq_proxGradIter`,
  `ImagingInverse.pgdStep`, `ImagingInverse.pgdIter`, `ImagingInverse.pgdIter_eq_proxGradIter`,
  `ImagingInverse.compositeObj_pgdIter_sub_le`, `ImagingInverse.norm_pgdStep_sub_le`,
  `ImagingInverse.norm_pgdIter_sub_le`, `ImagingInverse.norm_pgdIter_sub_sq_le`.
- **Accelerated Proximal Gradient (FISTA) and Strongly Convex AProjGD**:
  `ImagingInverse.repairedFistaMomentum`, `ImagingInverse.literalFistaMomentum`,
  `ImagingInverse.fistaIterState`, `ImagingInverse.fistaIterX`, `ImagingInverse.fistaIterY`,
  `ImagingInverse.fistaIterY_succ_eq`, `ImagingInverse.fistaIter_sub_le_div_sq`,
  `ImagingInverse.apgLinearIter`, `ImagingInverse.scApgIter_rate`,
  `ImagingInverse.norm_apgLinearIter_sub_sq_le`.
- **Non-Vacuity Witnesses**:
  `ImagingInverse.exists_nontrivial_isProxMinimizer_weightedL1_fin2`,
  `ImagingInverse.exists_nontrivial_isProxMinimizer_closedBall_fin2`,
  `ImagingInverse.exists_nontrivial_pgd_fista_apg_quadratic_fin2`.

## Source correspondence

Corresponds to `arxiv_version.tex`:

- `\label{eq:general_optimisation_problem}`: `ImagingInverse.inverseProblemObj`,
  `ImagingInverse.IsInverseProblemMinimizer`.
- `\label{eq:fbs_objective}`: `ImagingInverse.IsCompositeMinimizer`,
  `ImagingInverse.inverseProblemObj_eq_erealCompositeObj`.
- `\label{eq:proximal_definition}`: `ImagingInverse.IsProxMinimizer`,
  `ImagingInverse.isProxMinimizer_iff_mem_moreauYosidaResolvent`,
  `ImagingInverse.isProxMinimizer_iff_eq_proximalMap`,
  `ImagingInverse.existsUnique_isProxMinimizer`.
- `\label{alg:GD}`: `ImagingInverse.gdStep`, `ImagingInverse.gdIter`,
  `ImagingInverse.gdIter_eq_proxGradIter`.
- `\label{alg:PGD}`: `ImagingInverse.pgdStep`, `ImagingInverse.pgdIter`,
  `ImagingInverse.pgdIter_eq_proxGradIter`, `ImagingInverse.compositeObj_pgdIter_sub_le`,
  `ImagingInverse.norm_pgdStep_sub_le`, `ImagingInverse.norm_pgdIter_sub_sq_le`.
- `\label{alg:FISTA}`: `ImagingInverse.fistaIterState`, `ImagingInverse.fistaIterX`,
  `ImagingInverse.fistaIterY`, `ImagingInverse.repairedFistaMomentum`,
  `ImagingInverse.literalFistaMomentum`, `ImagingInverse.fistaIterY_succ_eq`,
  `ImagingInverse.fistaIter_sub_le_div_sq`.
- Section 2.2 (AProjGD, line 399): `ImagingInverse.apgLinearIter`, `ImagingInverse.scApgIter_rate`.

## Formalization Notes

In `\label{alg:FISTA}`, line 210 writes $a_k = \frac{t_{k-1}}{t_{k+1}}$
(`ImagingInverse.literalFistaMomentum`) rather than the standard Beck–Teboulle momentum
$\frac{t_k - 1}{t_{k+1}}$ (`ImagingInverse.repairedFistaMomentum`), and line 211 writes
$\bar{\mathbf{x}}_{k+1} = \mathbf{x}_k + a_k(\mathbf{x}_k - \mathbf{x}_{k+1})$ before
computing $\mathbf{x}_{k+1}$. We formalize FISTA using the repaired Beck–Teboulle momentum
and causal coupling `ImagingInverse.fistaIterState`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### 1. Variational inverse problem, composite objectives, and proximal operators -/

section InverseProblemObj

variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- Extended-real variational inverse problem objective `D (A u) b + α * R u` for a continuous
linear forward operator `A : X →L[ℝ] Y`, measurement `b : Y`, data fidelity `D : Y → Y → ℝ`,
regularization parameter `α : ℝ`, and regularizer `R : X → EReal`. -/
def inverseProblemObj (A : X →L[ℝ] Y) (b : Y) (D : Y → Y → ℝ) (α : ℝ) (R : X → EReal)
    (u : X) : EReal :=
  ((D (A u) b : ℝ) : EReal) + (α : EReal) * R u
/-- Defining formula for `ImagingInverse.inverseProblemObj`. -/
theorem inverseProblemObj_def (A : X →L[ℝ] Y) (b : Y) (D : Y → Y → ℝ) (α : ℝ)
    (R : X → EReal) (u : X) :
    inverseProblemObj A b D α R u = ((D (A u) b : ℝ) : EReal) + (α : EReal) * R u := rfl
/-- Identification of `inverseProblemObj` with `TauCeti.erealCompositeObj`. -/
theorem inverseProblemObj_eq_erealCompositeObj (A : X →L[ℝ] Y) (b : Y) (D : Y → Y → ℝ)
    (α : ℝ) (R : X → EReal) (u : X) :
    inverseProblemObj A b D α R u =
      TauCeti.erealCompositeObj (fun v ↦ D (A v) b) (fun v ↦ (α : EReal) * R v) u := by
  rw [inverseProblemObj_def, TauCeti.erealCompositeObj_def]

/-- Predicate stating that `u : X` is a global minimizer of `inverseProblemObj A b D α R`. -/
def IsInverseProblemMinimizer (A : X →L[ℝ] Y) (b : Y) (D : Y → Y → ℝ) (α : ℝ)
    (R : X → EReal) (u : X) : Prop :=
  IsMinOn (inverseProblemObj A b D α R) Set.univ u
/-- Defining condition for `ImagingInverse.IsInverseProblemMinimizer`. -/
theorem isInverseProblemMinimizer_def (A : X →L[ℝ] Y) (b : Y) (D : Y → Y → ℝ) (α : ℝ)
    (R : X → EReal) (u : X) :
    IsInverseProblemMinimizer A b D α R u =
      IsMinOn (inverseProblemObj A b D α R) Set.univ u := rfl
/-- Pointwise optimality characterization of `ImagingInverse.IsInverseProblemMinimizer`. -/
@[simp, grind =]
theorem isInverseProblemMinimizer_iff {A : X →L[ℝ] Y} {b : Y} {D : Y → Y → ℝ} {α : ℝ}
    {R : X → EReal} {u : X} :
    IsInverseProblemMinimizer A b D α R u ↔
      ∀ v : X, inverseProblemObj A b D α R u ≤ inverseProblemObj A b D α R v :=
  isMinOn_univ_iff

end InverseProblemObj

section CompositeMinimizer

variable {X : Type*}

/-- Predicate stating that `x : X` is a global minimizer of the composite objective
`TauCeti.erealCompositeObj f ψ`. -/
def IsCompositeMinimizer (f : X → ℝ) (ψ : X → EReal) (x : X) : Prop :=
  IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ x
/-- Defining condition for `ImagingInverse.IsCompositeMinimizer`. -/
theorem isCompositeMinimizer_def (f : X → ℝ) (ψ : X → EReal) (x : X) :
    IsCompositeMinimizer f ψ x = IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ x := rfl
/-- Pointwise optimality characterization of `ImagingInverse.IsCompositeMinimizer`. -/
@[simp, grind =]
theorem isCompositeMinimizer_iff {f : X → ℝ} {ψ : X → EReal} {x : X} :
    IsCompositeMinimizer f ψ x ↔
      ∀ z : X, TauCeti.erealCompositeObj f ψ x ≤ TauCeti.erealCompositeObj f ψ z :=
  isMinOn_univ_iff

/-- Any global minimizer of `TauCeti.erealCompositeObj f ψ` with proper `ψ` lies in the effective
domain `{y | ψ y ≠ ⊤}`. -/
theorem IsCompositeMinimizer.ne_top {f : X → ℝ} {ψ : X → EReal} {x : X}
    (hψ : TauCeti.IsProper ψ) (hx : IsCompositeMinimizer f ψ x) : ψ x ≠ ⊤ := by
  obtain ⟨w₀, hw₀⟩ := hψ.exists_ne_top
  intro htop
  have hle := isCompositeMinimizer_iff.1 hx w₀
  rw [TauCeti.erealCompositeObj_eq_top_iff.2 htop, top_le_iff,
    TauCeti.erealCompositeObj_eq_top_iff] at hle
  exact hw₀ hle

/-- A global minimizer of `TauCeti.erealCompositeObj f ψ` minimizes the real-valued objective
`TauCeti.compositeObj f ψ` on the effective domain `{y | ψ y ≠ ⊤}`. -/
theorem IsCompositeMinimizer.isMinOn_compositeObj {f : X → ℝ} {ψ : X → EReal} {x : X}
    (hψ : TauCeti.IsProper ψ) (hx : IsCompositeMinimizer f ψ x) :
    IsMinOn (TauCeti.compositeObj f ψ) {y | ψ y ≠ ⊤} x := by
  have hx_top : ψ x ≠ ⊤ := hx.ne_top hψ
  refine isMinOn_iff.2 fun y hy ↦ ?_
  have hle := isCompositeMinimizer_iff.1 hx y
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot x) hx_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot y) hy, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Equivalence between `IsInverseProblemMinimizer` and `IsCompositeMinimizer`. -/
theorem isInverseProblemMinimizer_iff_isCompositeMinimizer {X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {A : X →L[ℝ] Y} {b : Y} {D : Y → Y → ℝ} {α : ℝ} {R : X → EReal} {u : X} :
    IsInverseProblemMinimizer A b D α R u ↔
      IsCompositeMinimizer (fun v ↦ D (A v) b) (fun v ↦ (α : EReal) * R v) u := by
  simp only [isInverseProblemMinimizer_iff, isCompositeMinimizer_iff,
    inverseProblemObj_eq_erealCompositeObj]

end CompositeMinimizer

section ProxMinimizer

variable {X : Type*} [NormedAddCommGroup X]

/-- Variational proximal subproblem optimality: `z : X` globally minimizes
`w ↦ (1 / 2) * ‖w - x‖ ^ 2 + τ * R w` over `X`. -/
def IsProxMinimizer (R : X → EReal) (τ : ℝ) (x z : X) : Prop :=
  IsMinOn (fun w ↦ (((1 / 2 : ℝ) * ‖w - x‖ ^ 2 : ℝ) : EReal) + (τ : EReal) * R w) Set.univ z
/-- Defining condition for `ImagingInverse.IsProxMinimizer`. -/
theorem isProxMinimizer_def (R : X → EReal) (τ : ℝ) (x z : X) :
    IsProxMinimizer R τ x z =
      IsMinOn (fun w ↦ (((1 / 2 : ℝ) * ‖w - x‖ ^ 2 : ℝ) : EReal) + (τ : EReal) * R w)
        Set.univ z := rfl
/-- Pointwise optimality characterization of `ImagingInverse.IsProxMinimizer`. -/
@[simp, grind =]
theorem isProxMinimizer_iff {R : X → EReal} {τ : ℝ} {x z : X} :
    IsProxMinimizer R τ x z ↔
      ∀ w : X, (((1 / 2 : ℝ) * ‖z - x‖ ^ 2 : ℝ) : EReal) + (τ : EReal) * R z ≤
        (((1 / 2 : ℝ) * ‖w - x‖ ^ 2 : ℝ) : EReal) + (τ : EReal) * R w :=
  isMinOn_univ_iff

/-- For `τ > 0`, `IsProxMinimizer R τ x z` is equivalent to membership of `z` in the
Moreau–Yosida resolvent `TauCeti.moreauYosidaResolvent R (Real.toNNReal τ) x`. -/
theorem isProxMinimizer_iff_mem_moreauYosidaResolvent {R : X → EReal} {τ : ℝ} (hτ : 0 < τ)
    (x z : X) :
    IsProxMinimizer R τ x z ↔ z ∈ TauCeti.moreauYosidaResolvent R (Real.toNNReal τ) x := by
  have hτ' : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  have hcoe : (Real.toNNReal τ : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  rw [isProxMinimizer_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun w ↦ ?_
  have heq (u : X) :
      (((1 / 2 : ℝ) * ‖u - x‖ ^ 2 : ℝ) : EReal) + (τ : EReal) * R u =
        (τ : EReal) * (R u + (edist x u ^ 2 / (2 * (Real.toNNReal τ : ℝ≥0)) : ℝ≥0∞)) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ', dist_eq_norm, norm_sub_rev x u, hcoe,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hτ.le) (EReal.coe_ne_top _),
      ← EReal.coe_mul, add_comm]
    congr 2
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp
  rw [heq z, heq w, EReal.coe_mul_le_coe_mul_iff hτ]

end ProxMinimizer

section HilbertProximal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- On a Hilbert space `X`, for proper lower semicontinuous `R : X → EReal` with convex real
epigraph and `0 < τ`, `IsProxMinimizer R τ x z` holds if and only if
`z = TauCeti.proximalMap R (Real.toNNReal τ) x`. -/
theorem isProxMinimizer_iff_eq_proximalMap {R : X → EReal} (hR : TauCeti.IsProper R)
    (hconv : Convex ℝ {p : X × ℝ | R p.1 ≤ p.2}) (hlsc : LowerSemicontinuous R)
    {τ : ℝ} (hτ : 0 < τ) (x z : X) :
    IsProxMinimizer R τ x z ↔ z = TauCeti.proximalMap R (Real.toNNReal τ) x :=
  (isProxMinimizer_iff_mem_moreauYosidaResolvent hτ x z).trans
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hR hconv hlsc
      (Real.toNNReal_pos.2 hτ)).symm

/-- Existence and uniqueness of the proximal minimizer on a Hilbert space `X` for `τ > 0` and
proper lower semicontinuous `R` with convex real epigraph. -/
theorem existsUnique_isProxMinimizer {R : X → EReal} (hR : TauCeti.IsProper R)
    (hconv : Convex ℝ {p : X × ℝ | R p.1 ≤ p.2}) (hlsc : LowerSemicontinuous R)
    {τ : ℝ} (hτ : 0 < τ) (x : X) :
    ∃! z : X, IsProxMinimizer R τ x z := by
  refine ⟨TauCeti.proximalMap R (Real.toNNReal τ) x,
    (isProxMinimizer_iff_eq_proximalMap hR hconv hlsc hτ x _).2 rfl, fun z hz ↦ ?_⟩
  exact (isProxMinimizer_iff_eq_proximalMap hR hconv hlsc hτ x z).1 hz

/-- Closed-form proximal operator of the weighted coordinate `ℓ₁` norm on `EuclideanSpace ℝ ι`:
for `0 ≤ ω` and `0 < τ`, `TauCeti.proximalMap` evaluates to coordinatewise soft thresholding. -/
theorem proximalMap_weightedL1_eq_softThreshold {ι : Type*} [Fintype ι]
    {ω : ℝ} (hω : 0 ≤ ω) {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    TauCeti.proximalMap (fun z : EuclideanSpace ℝ ι ↦ (Optimization.weightedL1 ω z : EReal)) τ x =
      EuclideanSpace.softThreshold ((τ : ℝ) * ω) x :=
  Optimization.proximalMap_weightedL1 hω hτ x

/-- Exact proximal minimizer characterization for the weighted coordinate `ℓ₁` norm on
`EuclideanSpace ℝ ι`: for `0 ≤ ω` and `0 < τ`, `IsProxMinimizer` uniquely selects
`EuclideanSpace.softThreshold (τ * ω) x`. -/
theorem isProxMinimizer_weightedL1_iff {ι : Type*} [Fintype ι]
    {ω τ : ℝ} (hω : 0 ≤ ω) (hτ : 0 < τ) (x z : EuclideanSpace ℝ ι) :
    IsProxMinimizer (fun w ↦ (Optimization.weightedL1 ω w : EReal)) τ x z ↔
      z = EuclideanSpace.softThreshold (τ * ω) x := by
  have hiff := @isProxMinimizer_iff_eq_proximalMap (EuclideanSpace ℝ ι) _ _ _
    (fun w ↦ (Optimization.weightedL1 ω w : EReal))
    (Optimization.isProper_weightedL1_ereal ω)
    (Optimization.convex_epigraph_weightedL1_ereal hω)
    (Optimization.lowerSemicontinuous_weightedL1_ereal ω) τ hτ x z
  rw [hiff, proximalMap_weightedL1_eq_softThreshold hω (Real.toNNReal_pos.2 hτ),
    Real.coe_toNNReal τ hτ.le]

/-- Metric-projection characterization of `TauCeti.proximalMap (TauCeti.erealIndicator C) τ x` for
a nonempty closed convex set `C ⊆ X` and `0 < τ`. -/
theorem proximalMap_erealIndicator_iff {C : Set X} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {τ : ℝ≥0} (hτ : 0 < τ) (x z : X) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) τ x = z ↔
      z ∈ C ∧ ∀ w ∈ C, ‖z - x‖ ≤ ‖w - x‖ := by
  have hprop : TauCeti.IsProper (TauCeti.erealIndicator C) :=
    TauCeti.isProper_erealIndicator_iff.2 hC_ne
  have hconv : Convex ℝ {p : X × ℝ | TauCeti.erealIndicator C p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 hC_conv
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator C) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hC_closed
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hpen (u : X) :
      ((edist x u ^ 2 / (2 * (τ : ℝ≥0)) : ℝ≥0∞) : EReal) =
        ((‖u - x‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev]
  constructor
  · intro hmin
    obtain ⟨w₀, hw₀⟩ := hC_ne
    have hz : z ∈ C := by
      by_contra hz_not
      have h0 := hmin w₀
      rw [TauCeti.erealIndicator_of_notMem hz_not, TauCeti.erealIndicator_of_mem hw₀,
        EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _), zero_add, hpen w₀,
        top_le_iff] at h0
      exact EReal.coe_ne_top _ h0
    refine ⟨hz, fun w hw ↦ ?_⟩
    have hzw := hmin w
    rw [TauCeti.erealIndicator_of_mem hz, TauCeti.erealIndicator_of_mem hw, zero_add, zero_add,
      hpen z, hpen w, EReal.coe_le_coe_iff] at hzw
    have hsq : ‖z - x‖ ^ 2 ≤ ‖w - x‖ ^ 2 :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * τ)).1 hzw
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  · rintro ⟨hz, hmin⟩ w
    by_cases hw : w ∈ C
    · rw [TauCeti.erealIndicator_of_mem hz, TauCeti.erealIndicator_of_mem hw, zero_add, zero_add,
        hpen z, hpen w, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hmin w hw) 2) (by positivity)
    · rw [TauCeti.erealIndicator_of_notMem hw, EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
      exact le_top

/-- Variational-inequality characterization of `TauCeti.proximalMap (TauCeti.erealIndicator C) τ x`
for a nonempty closed convex set `C ⊆ X` and `0 < τ`. -/
theorem proximalMap_erealIndicator_iff_inner_nonpos {C : Set X} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {τ : ℝ≥0} (hτ : 0 < τ) (x z : X) :
    TauCeti.proximalMap (TauCeti.erealIndicator C) τ x = z ↔
      z ∈ C ∧ ∀ w ∈ C, ⟪x - z, w - z⟫ ≤ 0 := by
  have hprop : TauCeti.IsProper (TauCeti.erealIndicator C) :=
    TauCeti.isProper_erealIndicator_iff.2 hC_ne
  have hconv : Convex ℝ {p : X × ℝ | TauCeti.erealIndicator C p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 hC_conv
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator C) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hC_closed
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hprop hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hprop hconv hτ,
    TauCeti.mem_subdifferential_iff]
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hinv_pos : (0 : ℝ) < (τ : ℝ)⁻¹ := inv_pos.2 hτ_pos
  have hinner (w : X) :
      ((innerₗ X) (w - z) ((τ : ℝ)⁻¹ • (x - z)) : ℝ) = (τ : ℝ)⁻¹ * ⟪x - z, w - z⟫ := by
    rw [innerₗ_apply_apply, real_inner_comm, real_inner_smul_left]
  constructor
  · rintro ⟨_, hz_top, hsub⟩
    have hz : z ∈ C := by
      by_contra hnot
      exact hz_top (TauCeti.erealIndicator_of_notMem hnot)
    refine ⟨hz, fun w hw ↦ ?_⟩
    have hle := hsub w
    rw [TauCeti.erealIndicator_of_mem hz, TauCeti.erealIndicator_of_mem hw, zero_add, hinner w,
      ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle
    exact nonpos_of_mul_nonpos_right hle hinv_pos
  · rintro ⟨hz, hvi⟩
    refine ⟨TauCeti.erealIndicator_ne_bot C z, ?_, fun w ↦ ?_⟩
    · rw [TauCeti.erealIndicator_of_mem hz]; exact EReal.zero_ne_top
    · by_cases hw : w ∈ C
      · rw [TauCeti.erealIndicator_of_mem hz, TauCeti.erealIndicator_of_mem hw, zero_add, hinner w,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact mul_nonpos_of_nonneg_of_nonpos hinv_pos.le (hvi w hw)
      · rw [TauCeti.erealIndicator_of_notMem hw]; exact le_top

/-- Exact proximal operator of the indicator of the closed ball `Metric.closedBall (0 : X) α`:
for `0 ≤ α` and `0 < τ`, `TauCeti.proximalMap (TauCeti.erealIndicator (Metric.closedBall 0 α)) τ`
coincides with `TauCeti.projClosedBall 0 α`. -/
theorem proximalMap_erealIndicator_closedBall_eq_projClosedBall {α : ℝ} (hα : 0 ≤ α)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : X) :
    TauCeti.proximalMap (TauCeti.erealIndicator (Metric.closedBall (0 : X) α)) τ x =
      TauCeti.projClosedBall 0 α x :=
  (proximalMap_erealIndicator_iff_inner_nonpos ⟨0, Metric.mem_closedBall_self hα⟩
    Metric.isClosed_closedBall (convex_closedBall (0 : X) α) hτ x
    (TauCeti.projClosedBall 0 α x)).2
    ⟨TauCeti.mem_closedBall_projClosedBall hα x,
      fun _ hw ↦ TauCeti.inner_sub_projClosedBall_nonpos 0 α x hw⟩

end HilbertProximal

section QuadraticProximal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Exact closed-form proximal operator of the shifted quadratic energy
`y ↦ (1 / 2) * ‖y - b‖ ^ 2`: for every `τ : ℝ≥0`, `b y₀ : X`,
`prox_{τ φ}(y₀) = (1 + τ)⁻¹ • (y₀ + τ • b)`. -/
theorem proximalMap_half_norm_sq_sub_eq (τ : ℝ≥0) (b y₀ : X) :
    TauCeti.proximalMap (fun y ↦ ((1 / 2 * ‖y - b‖ ^ 2 : ℝ) : EReal)) τ y₀ =
      (1 + (τ : ℝ))⁻¹ • (y₀ + (τ : ℝ) • b) := by
  let φ : X → EReal := fun y ↦ ((1 / 2 * ‖y - b‖ ^ 2 : ℝ) : EReal)
  let φ₀ : X → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hφ_eq (y : X) : φ y = φ₀ (y - b) := by
    simp only [φ, φ₀, EReal.coe_eq_coe_iff]; ring
  have hed (u v : X) : edist u v = edist (u - b) (v - b) := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
      show u - b - (v - b) = u - v by abel]
  have hmem_iff (z : X) :
      z ∈ TauCeti.moreauYosidaResolvent φ τ y₀ ↔
        z - b ∈ TauCeti.moreauYosidaResolvent φ₀ τ (y₀ - b) := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    constructor
    · intro h w
      have hwb := h (w + b)
      rw [hφ_eq z, hφ_eq (w + b), add_sub_cancel_right, hed y₀ z, hed y₀ (w + b),
        add_sub_cancel_right] at hwb
      exact hwb
    · intro h w
      have hwb := h (w - b)
      rw [hφ_eq z, hφ_eq w, hed y₀ z, hed y₀ w]
      exact hwb
  let p : X := (1 + (τ : ℝ))⁻¹ • (y₀ + (τ : ℝ) • b)
  have hp_sub : p - b = (1 + (τ : ℝ))⁻¹ • (y₀ - b) := by
    have hne : (1 + (τ : ℝ)) ≠ 0 := by positivity
    have hb : b = (1 + (τ : ℝ))⁻¹ • ((1 + (τ : ℝ)) • b) := (inv_smul_smul₀ hne b).symm
    conv_lhs => rw [hb]
    simp only [p, ← smul_sub]
    congr 1
    rw [add_smul, one_smul]
    abel
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent φ τ y₀ := by
    rw [hmem_iff, hp_sub, TauCeti.moreauYosidaResolvent_half_norm_sq, mem_singleton_iff]
  have hp_pick := TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_mem⟩
  rw [hmem_iff, TauCeti.moreauYosidaResolvent_half_norm_sq, mem_singleton_iff] at hp_pick
  rw [← hp_sub] at hp_pick
  exact sub_left_inj.1 hp_pick

end QuadraticProximal

/-! ### 2. Gradient Descent (`alg:GD`) and Proximal Gradient Descent (`alg:PGD`) -/

section GDAndPGDDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Single step of explicit Gradient Descent: `gdStep gradF γ x = x - γ • gradF x`. -/
def gdStep (gradF : X → X) (γ : ℝ) (x : X) : X := x - γ • gradF x
/-- Defining formula for `ImagingInverse.gdStep`. -/
theorem gdStep_def (gradF : X → X) (γ : ℝ) (x : X) : gdStep gradF γ x = x - γ • gradF x := rfl

/-- Gradient Descent iterate sequence `x_{k + 1} = x_k - γ • gradF x_k` starting from `x₀`. -/
def gdIter (gradF : X → X) (γ : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => gdStep gradF γ (gdIter gradF γ x₀ k)
/-- Initial iterate `gdIter gradF γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem gdIter_zero (gradF : X → X) (γ : ℝ) (x₀ : X) : gdIter gradF γ x₀ 0 = x₀ := rfl
/-- Successor step `gdIter gradF γ x₀ (k + 1) = gdStep gradF γ (gdIter gradF γ x₀ k)`. -/
@[simp, grind =]
theorem gdIter_succ (gradF : X → X) (γ : ℝ) (x₀ : X) (k : ℕ) :
    gdIter gradF γ x₀ (k + 1) = gdStep gradF γ (gdIter gradF γ x₀ k) := rfl
/-- Recursive characterization of `ImagingInverse.gdIter`. -/
theorem gdIter_def (gradF : X → X) (γ : ℝ) (x₀ : X) (k : ℕ) :
    gdIter gradF γ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ gdStep gradF γ (gdIter gradF γ x₀ m)) := by cases k <;> rfl
/-- Identification of `gdIter` with `Function.iterate` of `gdStep`. -/
theorem gdIter_eq_iterate (gradF : X → X) (γ : ℝ) (x₀ : X) (k : ℕ) :
    gdIter gradF γ x₀ k = (gdStep gradF γ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gdIter_succ, Function.iterate_succ_apply', ih]

/-- For `0 ≤ γ`, explicit Gradient Descent `gdIter` coincides with `TauCeti.proxGradIter` for
zero regularizer `ψ = 0`. -/
theorem gdIter_eq_proxGradIter (gradF : X → X) {γ : ℝ} (hγ : 0 ≤ γ) (x₀ : X) (k : ℕ) :
    gdIter gradF γ x₀ k = TauCeti.proxGradIter gradF 0 (Real.toNNReal γ) x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gdIter_succ, gdStep_def, ih, TauCeti.proxGradIter_zero_regularizer_succ,
      Real.coe_toNNReal γ hγ]

/-- Single step of Proximal Gradient Descent (PGD / ISTA / FBS):
`pgdStep gradF ψ γ x = TauCeti.proximalMap ψ (Real.toNNReal γ) (x - γ • gradF x)`. -/
def pgdStep (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x : X) : X :=
  TauCeti.proximalMap ψ (Real.toNNReal γ) (x - γ • gradF x)
/-- Defining formula for `ImagingInverse.pgdStep`. -/
theorem pgdStep_def (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x : X) :
    pgdStep gradF ψ γ x = TauCeti.proximalMap ψ (Real.toNNReal γ) (x - γ • gradF x) := rfl
/-- For `0 ≤ γ`, `pgdStep` coincides with `TauCeti.proxGradStep`. -/
theorem pgdStep_eq_proxGradStep (gradF : X → X) (ψ : X → EReal) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) :
    pgdStep gradF ψ γ x = TauCeti.proxGradStep gradF ψ (Real.toNNReal γ) x := by
  rw [pgdStep_def, TauCeti.proxGradStep_def, Real.coe_toNNReal γ hγ]
/-- With zero regularizer `ψ = 0` and `0 ≤ γ`, `pgdStep` reduces to `gdStep`. -/
@[simp, grind =]
theorem pgdStep_zero_regularizer (gradF : X → X) {γ : ℝ} (hγ : 0 ≤ γ) (x : X) :
    pgdStep gradF 0 γ x = gdStep gradF γ x := by
  rw [pgdStep_eq_proxGradStep gradF 0 hγ x, TauCeti.proxGradStep_zero_regularizer,
    Real.coe_toNNReal γ hγ, gdStep_def]

/-- Proximal Gradient Descent iterate sequence `x_{k + 1} = pgdStep gradF ψ γ x_k` from `x₀`. -/
def pgdIter (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => pgdStep gradF ψ γ (pgdIter gradF ψ γ x₀ k)
/-- Initial iterate `pgdIter gradF ψ γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem pgdIter_zero (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) :
    pgdIter gradF ψ γ x₀ 0 = x₀ := rfl
/-- Successor step `pgdIter gradF ψ γ x₀ (k + 1) = pgdStep gradF ψ γ (pgdIter gradF ψ γ x₀ k)`. -/
@[simp, grind =]
theorem pgdIter_succ (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    pgdIter gradF ψ γ x₀ (k + 1) = pgdStep gradF ψ γ (pgdIter gradF ψ γ x₀ k) := rfl
/-- Recursive characterization of `ImagingInverse.pgdIter`. -/
theorem pgdIter_def (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    pgdIter gradF ψ γ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ pgdStep gradF ψ γ (pgdIter gradF ψ γ x₀ m)) := by
  cases k <;> rfl
/-- Identification of `pgdIter` with `Function.iterate` of `pgdStep`. -/
theorem pgdIter_eq_iterate (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    pgdIter gradF ψ γ x₀ k = (pgdStep gradF ψ γ)^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pgdIter_succ, Function.iterate_succ_apply', ih]
/-- For `0 ≤ γ`, `pgdIter` coincides with `TauCeti.proxGradIter`. -/
theorem pgdIter_eq_proxGradIter (gradF : X → X) (ψ : X → EReal) {γ : ℝ} (hγ : 0 ≤ γ)
    (x₀ : X) (k : ℕ) :
    pgdIter gradF ψ γ x₀ k = TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) x₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pgdIter_succ, pgdStep_eq_proxGradStep gradF ψ hγ, ih, TauCeti.proxGradIter_succ]
/-- With zero regularizer `ψ = 0` and `0 ≤ γ`, `pgdIter` reduces to `gdIter`. -/
theorem pgdIter_zero_regularizer (gradF : X → X) {γ : ℝ} (hγ : 0 ≤ γ) (x₀ : X) (k : ℕ) :
    pgdIter gradF 0 γ x₀ k = gdIter gradF γ x₀ k := by
  rw [pgdIter_eq_proxGradIter gradF 0 hγ, gdIter_eq_proxGradIter gradF hγ]

end GDAndPGDDefs

section PGDRates

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Fixed-point optimality equivalence for `pgdStep`: under convex `L`-smooth `f` and proper
lower semicontinuous convex `ψ`, `pgdStep gradF ψ γ xStar = xStar` iff
`IsCompositeMinimizer f ψ xStar`. -/
theorem pgdStep_eq_self_iff_isCompositeMinimizer {f : X → ℝ} {gradF : X → X} {ψ : X → EReal}
    {L γ : ℝ} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f gradF) (hγ : 0 < γ) (xStar : X) :
    pgdStep gradF ψ γ xStar = xStar ↔ IsCompositeMinimizer f ψ xStar := by
  rw [pgdStep_eq_proxGradStep gradF ψ hγ.le, isCompositeMinimizer_iff]
  exact TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hψ hlsc hconv
    (Real.toNNReal_pos.2 hγ) hf_conv hf_sm.hasFDerivAt xStar

/-- Specialization of `pgdStep` to the closed-ball indicator recovers Projected Gradient Descent
with radial Euclidean projection `TauCeti.projClosedBall`. -/
theorem pgdStep_erealIndicator_closedBall_eq (gradF : X → X) {α γ : ℝ} (hα : 0 ≤ α)
    (hγ : 0 < γ) (x : X) :
    pgdStep gradF (TauCeti.erealIndicator (Metric.closedBall (0 : X) α)) γ x =
      TauCeti.projClosedBall 0 α (x - γ • gradF x) := by
  rw [pgdStep_def, proximalMap_erealIndicator_closedBall_eq_projClosedBall hα
    (Real.toNNReal_pos.2 hγ)]

/-- **Sublinear `O(1 / k)` convex PGD convergence rate:** when `f` is convex and `L`-smooth, `ψ` is
proper, lower semicontinuous, and convex, and `0 < γ` satisfies `γ * L ≤ 1`,
`compositeObj f ψ (pgdIter gradF ψ γ x₀ k) - compositeObj f ψ z ≤ ‖x₀ - z‖ ^ 2 / (2 * γ * k)`
for every `z` with `ψ z ≠ ⊤` and `1 ≤ k`. -/
theorem compositeObj_pgdIter_sub_le {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {L γ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f gradF) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    (x₀ : X) {z : X} (hz : ψ z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f ψ (pgdIter gradF ψ γ x₀ k) - TauCeti.compositeObj f ψ z ≤
      ‖x₀ - z‖ ^ 2 / (2 * γ * k) := by
  have hrate := TauCeti.compositeObj_proxGradIter_sub_le hψ hlsc hconv (Real.toNNReal_pos.2 hγ)
    (fun x y ↦ hf_sm.apply_le_add_inner_add_div_norm_sq x y)
    (fun x y ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_sm.hasFDerivAt x) y)
    (by rwa [Real.coe_toNNReal γ hγ.le]) x₀ hz hk
  rwa [← pgdIter_eq_proxGradIter gradF ψ hγ.le x₀ k, Real.coe_toNNReal γ hγ.le] at hrate

/-- **One-step PGD contraction under `μ`-strong convexity and `L`-smoothness:** for `0 < μ`,
`0 < L`, `0 < γ ≤ 2 / (μ + L)`, and proper lower semicontinuous convex `ψ`,
`‖pgdStep gradF ψ γ x - pgdStep gradF ψ γ y‖ ≤ (1 - γ * μ) * ‖x - y‖`. -/
theorem norm_pgdStep_sub_le {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {μ L γ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hμ : 0 < μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f gradF)
    (hγ : 0 < γ) (hγ_le : γ ≤ 2 / (μ + L)) (x y : X) :
    ‖pgdStep gradF ψ γ x - pgdStep gradF ψ γ y‖ ≤ (1 - γ * μ) * ‖x - y‖ := by
  by_cases hsub : Subsingleton X
  · rw [Subsingleton.elim x y]; simp
  · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    have hlip := TauCeti.lipschitzWith_proximalMap hψ hconv hlsc (Real.toNNReal_pos.2 hγ)
    have hprox : ‖pgdStep gradF ψ γ x - pgdStep gradF ψ γ y‖ ≤
        ‖(x - γ • gradF x) - (y - γ • gradF y)‖ := by
      have hd := hlip.dist_le_mul (x - γ • gradF x) (y - γ • gradF y)
      simpa only [pgdStep_def, NNReal.coe_one, one_mul, dist_eq_norm] using hd
    have hgrad := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
      hμ hL hf_sc hf_sm hγ.le hγ_le x y
    rw [mul_comm μ γ] at hgrad
    exact hprox.trans hgrad

end PGDRates

section PGDHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma strongConvexOn_convexOn_univ {f : X → ℝ} {gradF : X → X} {μ : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ f)
    (hf_deriv : ∀ x : X, HasFDerivAt f (innerSL ℝ (gradF x)) x) :
    ConvexOn ℝ Set.univ f :=
  TauCeti.convexOn_univ_of_forall_add_inner_le fun x y ↦ by
    have h1 := hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_deriv x) y
    have h2 : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 := by positivity
    linarith

private lemma one_sub_mul_nonneg_of_le_two_div {f : X → ℝ} {gradF : X → X} {μ L γ : ℝ}
    [Nontrivial X] (hμ : 0 < μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f gradF)
    (hγ_le : γ ≤ 2 / (μ + L)) : 0 ≤ 1 - γ * μ := by
  have hμL : μ ≤ L := hf_sc.le_of_hasLipschitzGrad hf_sm
  have hsum_pos : 0 < μ + L := add_pos hμ hL
  have hγ_mul : γ * (μ + L) ≤ 2 := (le_div_iff₀ hsum_pos).1 hγ_le
  nlinarith

end PGDHelpers

section PGDRatesIter

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Linear iterate norm contraction for PGD:** when `f` is `μ`-strongly convex and `L`-smooth,
`0 < γ ≤ 2 / (μ + L)`, and `xStar` is a composite minimizer of `f + ψ`,
`‖pgdIter gradF ψ γ x₀ k - xStar‖ ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖`. -/
theorem norm_pgdIter_sub_le {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {μ L γ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hμ : 0 < μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f gradF)
    (hγ : 0 < γ) (hγ_le : γ ≤ 2 / (μ + L)) {xStar : X}
    (hxStar : IsCompositeMinimizer f ψ xStar) (x₀ : X) (k : ℕ) :
    ‖pgdIter gradF ψ γ x₀ k - xStar‖ ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖ := by
  by_cases hsub : Subsingleton X
  · rw [Subsingleton.elim (pgdIter gradF ψ γ x₀ k) xStar, Subsingleton.elim x₀ xStar]
    simp
  · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    have hnonneg : 0 ≤ 1 - γ * μ := one_sub_mul_nonneg_of_le_two_div hμ hL hf_sc hf_sm hγ_le
    have hf_conv : ConvexOn ℝ Set.univ f :=
      strongConvexOn_convexOn_univ hμ hf_sc hf_sm.hasFDerivAt
    have hfix : pgdStep gradF ψ γ xStar = xStar :=
      (pgdStep_eq_self_iff_isCompositeMinimizer hψ hlsc hconv hf_conv hf_sm hγ xStar).2 hxStar
    induction k with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [pgdIter_succ, ← hfix]
      calc ‖pgdStep gradF ψ γ (pgdIter gradF ψ γ x₀ k) - pgdStep gradF ψ γ xStar‖
          ≤ (1 - γ * μ) * ‖pgdIter gradF ψ γ x₀ k - xStar‖ :=
            norm_pgdStep_sub_le hψ hlsc hconv hμ hL hf_sc hf_sm hγ hγ_le _ _
        _ ≤ (1 - γ * μ) * ((1 - γ * μ) ^ k * ‖x₀ - xStar‖) :=
            mul_le_mul_of_nonneg_left ih hnonneg
        _ = (1 - γ * μ) ^ (k + 1) * ‖x₀ - xStar‖ := by rw [pow_succ']; ring

/-- **Linear squared-norm convergence for PGD:** when `f` is `μ`-strongly convex and `L`-smooth,
`0 < γ ≤ 2 / (μ + L)`, and `xStar` is a composite minimizer of `f + ψ`,
`‖pgdIter gradF ψ γ x₀ k - xStar‖ ^ 2 ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2`. -/
theorem norm_pgdIter_sub_sq_le {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {μ L γ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hμ : 0 < μ) (hL : 0 < L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f gradF)
    (hγ : 0 < γ) (hγ_le : γ ≤ 2 / (μ + L)) {xStar : X}
    (hxStar : IsCompositeMinimizer f ψ xStar) (x₀ : X) (k : ℕ) :
    ‖pgdIter gradF ψ γ x₀ k - xStar‖ ^ 2 ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  by_cases hsub : Subsingleton X
  · rw [Subsingleton.elim (pgdIter gradF ψ γ x₀ k) xStar, Subsingleton.elim x₀ xStar]
    simp
  · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    have hnonneg : 0 ≤ 1 - γ * μ := one_sub_mul_nonneg_of_le_two_div hμ hL hf_sc hf_sm hγ_le
    have hle1 : 1 - γ * μ ≤ 1 := by linarith [mul_pos hγ hμ]
    have hpow_le1 : (1 - γ * μ) ^ k ≤ 1 := pow_le_one₀ hnonneg hle1
    have hnorm := norm_pgdIter_sub_le hψ hlsc hconv hμ hL hf_sc hf_sm hγ hγ_le hxStar x₀ k
    have hsq : ‖pgdIter gradF ψ γ x₀ k - xStar‖ ^ 2 ≤ ((1 - γ * μ) ^ k * ‖x₀ - xStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hpow_sq : ((1 - γ * μ) ^ k) ^ 2 ≤ (1 - γ * μ) ^ k := by
      have hr := pow_nonneg hnonneg k
      nlinarith
    calc ‖pgdIter gradF ψ γ x₀ k - xStar‖ ^ 2
        ≤ ((1 - γ * μ) ^ k * ‖x₀ - xStar‖) ^ 2 := hsq
      _ = ((1 - γ * μ) ^ k) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
      _ ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_sq (sq_nonneg _)

end PGDRatesIter

/-! ### 3. Accelerated Proximal Gradient (`alg:FISTA`) and Strongly Convex AProjGD -/

section FISTAMomentum

/-- Repaired Beck–Teboulle FISTA extrapolation momentum `(t_k - 1) / t_{k+1}` using
`TauCeti.nesterovWeight`. -/
def repairedFistaMomentum (k : ℕ) : ℝ :=
  (TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)
/-- Defining formula for `ImagingInverse.repairedFistaMomentum`. -/
theorem repairedFistaMomentum_def (k : ℕ) :
    repairedFistaMomentum k = (TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1) :=
  rfl
/-- Initial repaired FISTA momentum vanishes: `repairedFistaMomentum 0 = 0`. -/
@[simp, grind =]
theorem repairedFistaMomentum_zero : repairedFistaMomentum 0 = 0 := by
  rw [repairedFistaMomentum_def, TauCeti.nesterovWeight_zero, sub_self, zero_div]
/-- Repaired FISTA momentum is everywhere nonnegative. -/
theorem repairedFistaMomentum_nonneg (k : ℕ) : 0 ≤ repairedFistaMomentum k :=
  div_nonneg (sub_nonneg.2 (TauCeti.one_le_nesterovWeight k))
    (TauCeti.nesterovWeight_pos (k + 1)).le
/-- Repaired FISTA momentum is strictly less than `1`. -/
theorem repairedFistaMomentum_lt_one (k : ℕ) : repairedFistaMomentum k < 1 := by
  rw [repairedFistaMomentum_def, div_lt_one (TauCeti.nesterovWeight_pos (k + 1))]
  linarith [TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self k)]

/-- Literal momentum `t_{k-1} / t_{k+1}` from the raw typographic formula `a_k = t_{k-1} / t_{k+1}`
(with `0 - 1 = 0` in `ℕ`), recorded separately for errata analysis. -/
def literalFistaMomentum (k : ℕ) : ℝ :=
  TauCeti.nesterovWeight (k - 1) / TauCeti.nesterovWeight (k + 1)
/-- Defining formula for `ImagingInverse.literalFistaMomentum`. -/
theorem literalFistaMomentum_def (k : ℕ) :
    literalFistaMomentum k = TauCeti.nesterovWeight (k - 1) / TauCeti.nesterovWeight (k + 1) :=
  rfl
/-- At `k = 0`, `literalFistaMomentum 0` equals `1 / TauCeti.nesterovWeight 1`, which is strictly
positive and differs from `repairedFistaMomentum 0 = 0`. -/
theorem literalFistaMomentum_zero :
    literalFistaMomentum 0 = 1 / TauCeti.nesterovWeight 1 := by
  rw [literalFistaMomentum_def, Nat.zero_sub, TauCeti.nesterovWeight_zero]
/-- At `k = 0`, `literalFistaMomentum 0` is nonzero. -/
theorem literalFistaMomentum_zero_ne_zero : literalFistaMomentum 0 ≠ 0 := by
  rw [literalFistaMomentum_zero]
  exact div_ne_zero one_ne_zero (TauCeti.nesterovWeight_pos 1).ne'

end FISTAMomentum

section FISTAAndAPGDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Coupled FISTA state `(x_k, y_k)` wrapping `TauCeti.fistaState` with `TauCeti.nesterovWeight`. -/
def fistaIterState (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) : X × X :=
  TauCeti.fistaState gradF ψ (Real.toNNReal γ) TauCeti.nesterovWeight x₀ k
/-- Defining formula for `ImagingInverse.fistaIterState`. -/
theorem fistaIterState_def (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterState gradF ψ γ x₀ k =
      TauCeti.fistaState gradF ψ (Real.toNNReal γ) TauCeti.nesterovWeight x₀ k := rfl
/-- Initial coupled FISTA state `fistaIterState gradF ψ γ x₀ 0 = (x₀, x₀)`. -/
@[simp, grind =]
theorem fistaIterState_zero (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) :
    fistaIterState gradF ψ γ x₀ 0 = (x₀, x₀) := rfl
/-- Successor step of `ImagingInverse.fistaIterState`. -/
@[simp, grind =]
theorem fistaIterState_succ (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterState gradF ψ γ x₀ (k + 1) =
      (TauCeti.proxGradStep gradF ψ (Real.toNNReal γ) (fistaIterState gradF ψ γ x₀ k).2,
        TauCeti.proxGradStep gradF ψ (Real.toNNReal γ) (fistaIterState gradF ψ γ x₀ k).2 +
          repairedFistaMomentum k •
            (TauCeti.proxGradStep gradF ψ (Real.toNNReal γ) (fistaIterState gradF ψ γ x₀ k).2 -
              (fistaIterState gradF ψ γ x₀ k).1)) := rfl

/-- Primal FISTA iterate `x_k`. -/
def fistaIterX (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) : X :=
  (fistaIterState gradF ψ γ x₀ k).1
/-- Defining formula for `ImagingInverse.fistaIterX`. -/
theorem fistaIterX_def (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterX gradF ψ γ x₀ k = (fistaIterState gradF ψ γ x₀ k).1 := rfl
/-- Extrapolated FISTA iterate `y_k`. -/
def fistaIterY (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) : X :=
  (fistaIterState gradF ψ γ x₀ k).2
/-- Defining formula for `ImagingInverse.fistaIterY`. -/
theorem fistaIterY_def (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterY gradF ψ γ x₀ k = (fistaIterState gradF ψ γ x₀ k).2 := rfl
/-- Identification of `fistaIterX` with `TauCeti.fistaX`. -/
theorem fistaIterX_eq_fistaX (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterX gradF ψ γ x₀ k =
      TauCeti.fistaX gradF ψ (Real.toNNReal γ) TauCeti.nesterovWeight x₀ k := rfl
/-- Identification of `fistaIterY` with `TauCeti.fistaY`. -/
theorem fistaIterY_eq_fistaY (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterY gradF ψ γ x₀ k =
      TauCeti.fistaY gradF ψ (Real.toNNReal γ) TauCeti.nesterovWeight x₀ k := rfl
/-- Initial primal FISTA iterate `fistaIterX gradF ψ γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem fistaIterX_zero (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) :
    fistaIterX gradF ψ γ x₀ 0 = x₀ := rfl
/-- Initial extrapolated FISTA iterate `fistaIterY gradF ψ γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem fistaIterY_zero (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) :
    fistaIterY gradF ψ γ x₀ 0 = x₀ := rfl
/-- Primal FISTA update `fistaIterX gradF ψ γ x₀ (k + 1) = pgdStep gradF ψ γ (fistaIterY ... k)`
for `0 ≤ γ`. -/
theorem fistaIterX_succ (gradF : X → X) (ψ : X → EReal) {γ : ℝ} (hγ : 0 ≤ γ) (x₀ : X)
    (k : ℕ) :
    fistaIterX gradF ψ γ x₀ (k + 1) = pgdStep gradF ψ γ (fistaIterY gradF ψ γ x₀ k) := by
  rw [fistaIterX_def, fistaIterState_succ, ← fistaIterY_def, pgdStep_eq_proxGradStep gradF ψ hγ]
/-- **Beck–Teboulle FISTA extrapolation identity:**
`fistaIterY (k + 1) = fistaIterX (k + 1) + r • (fistaIterX (k + 1) - fistaIterX k)` where
`r = repairedFistaMomentum k`. -/
theorem fistaIterY_succ_eq (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) (k : ℕ) :
    fistaIterY gradF ψ γ x₀ (k + 1) =
      fistaIterX gradF ψ γ x₀ (k + 1) +
        repairedFistaMomentum k •
          (fistaIterX gradF ψ γ x₀ (k + 1) - fistaIterX gradF ψ γ x₀ k) := by
  rw [fistaIterY_def, fistaIterState_succ, fistaIterX_def, fistaIterX_def, fistaIterState_succ]
/-- At `k = 1`, the extrapolated FISTA iterate agrees with the first primal iterate
(`y_1 = x_1`). -/
theorem fistaIterY_one (gradF : X → X) (ψ : X → EReal) (γ : ℝ) (x₀ : X) :
    fistaIterY gradF ψ γ x₀ 1 = fistaIterX gradF ψ γ x₀ 1 := by
  rw [fistaIterY_succ_eq, repairedFistaMomentum_zero, zero_smul, add_zero]

/-- Primal iterate sequence of strongly convex accelerated proximal / projected gradient descent
(AProjGD) wrapping `TauCeti.scApgState`. -/
def apgLinearIter (gradF : X → X) (ψ : X → EReal) (L μ : ℝ) (x₀ : X) (k : ℕ) : X :=
  (TauCeti.scApgState gradF ψ L μ x₀ k).1
/-- Defining formula for `ImagingInverse.apgLinearIter`. -/
theorem apgLinearIter_def (gradF : X → X) (ψ : X → EReal) (L μ : ℝ) (x₀ : X) (k : ℕ) :
    apgLinearIter gradF ψ L μ x₀ k = (TauCeti.scApgState gradF ψ L μ x₀ k).1 := rfl
/-- Identification of `apgLinearIter` with `TauCeti.scApgX`. -/
theorem apgLinearIter_eq_scApgX (gradF : X → X) (ψ : X → EReal) (L μ : ℝ) (x₀ : X) (k : ℕ) :
    apgLinearIter gradF ψ L μ x₀ k = TauCeti.scApgX gradF ψ L μ x₀ k := rfl
/-- Initial iterate
`apgLinearIter gradF ψ L μ x₀ 0 = TauCeti.proxGradStep gradF ψ (Real.toNNReal L⁻¹) x₀`. -/
@[simp, grind =]
theorem apgLinearIter_zero (gradF : X → X) (ψ : X → EReal) (L μ : ℝ) (x₀ : X) :
    apgLinearIter gradF ψ L μ x₀ 0 =
      TauCeti.proxGradStep gradF ψ (Real.toNNReal L⁻¹) x₀ := rfl
/-- Successor update for `ImagingInverse.apgLinearIter`. -/
theorem apgLinearIter_succ (gradF : X → X) (ψ : X → EReal) (L μ : ℝ) (x₀ : X) (k : ℕ) :
    apgLinearIter gradF ψ L μ x₀ (k + 1) =
      TauCeti.proxGradStep gradF ψ (Real.toNNReal L⁻¹) (TauCeti.scApgY gradF ψ L μ x₀ k) := rfl

end FISTAAndAPGDefs

section FISTAAndAPGRates

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Sublinear `O(1 / k^2)` FISTA convergence rate:** for convex `L`-smooth `f`, proper lower
semicontinuous convex `ψ`, `0 < γ` with `γ * L ≤ 1`, and composite minimizer `xStar`,
`compositeObj f ψ (fistaIterX gradF ψ γ x₀ k) - compositeObj f ψ xStar ≤
  2 * ‖x₀ - xStar‖ ^ 2 / (γ * (k + 1) ^ 2)` for every `1 ≤ k`. -/
theorem fistaIter_sub_le_div_sq {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {L γ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_sm : TauCeti.HasLipschitzGrad L f gradF) (hγ : 0 < γ) (hγL : γ * L ≤ 1)
    {xStar : X} (hxStar : IsCompositeMinimizer f ψ xStar) (x₀ : X) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f ψ (fistaIterX gradF ψ γ x₀ k) - TauCeti.compositeObj f ψ xStar ≤
      2 * ‖x₀ - xStar‖ ^ 2 / (γ * ((k : ℝ) + 1) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista gradF ψ (Real.toNNReal γ)
    TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hxStar_dom : ψ xStar ≠ ⊤ := hxStar.ne_top hψ
  have hxStar_min :
      ∀ w : X, ψ w ≠ ⊤ → TauCeti.compositeObj f ψ xStar ≤ TauCeti.compositeObj f ψ w :=
    fun w hw ↦ isMinOn_iff.1 (hxStar.isMinOn_compositeObj hψ) w hw
  have hrate := TauCeti.compositeObj_sub_le_div_two_mul_sq_of_isMin hψ hlsc hconv
    (Real.toNNReal_pos.2 hγ) (fun w y ↦ hf_sm.apply_le_add_inner_add_div_norm_sq y w)
    (fun y z ↦ hf_conv.add_inner_le_of_hasFDerivAt (hf_sm.hasFDerivAt y) z)
    (by rwa [Real.coe_toNNReal γ hγ.le]) htraj hxStar_dom hxStar_min m
  rw [← fistaIterX_eq_fistaX, TauCeti.fistaX_zero, Real.coe_toNNReal γ hγ.le] at hrate
  have hwt : ((m : ℝ) + 2) / 2 ≤ TauCeti.nesterovWeight m :=
    TauCeti.half_add_two_le_nesterovWeight m
  have hwt_sq : (((m : ℝ) + 2) / 2) ^ 2 ≤ TauCeti.nesterovWeight m ^ 2 :=
    pow_le_pow_left₀ (by positivity) hwt 2
  have hden : γ * ((m : ℝ) + 2) ^ 2 / 2 ≤ 2 * γ * TauCeti.nesterovWeight m ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hwt_sq (by positivity : 0 ≤ 2 * γ)
    linarith
  have hden_pos : 0 < γ * ((m : ℝ) + 2) ^ 2 / 2 := by positivity
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hm_ne : (m : ℝ) + 2 ≠ 0 := by positivity
  refine hrate.trans ?_
  calc ‖x₀ - xStar‖ ^ 2 / (2 * γ * TauCeti.nesterovWeight m ^ 2)
      ≤ ‖x₀ - xStar‖ ^ 2 / (γ * ((m : ℝ) + 2) ^ 2 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
    _ = 2 * ‖x₀ - xStar‖ ^ 2 / (γ * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        ring

/-- **Linear convergence rate for strongly convex AProjGD / APG:** when `0 < μ ≤ L`, `f` is
`μ`-strongly convex and `L`-smooth, `ψ` is proper, lower semicontinuous, and convex, and `xStar`
is a composite minimizer, the objective gap decays geometrically at rate `(1 - √(μ / L)) ^ k`. -/
theorem scApgIter_rate {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {L μ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f gradF)
    {xStar : X} (hxStar : IsCompositeMinimizer f ψ xStar) (x₀ : X) (k : ℕ) :
    TauCeti.compositeObj f ψ (apgLinearIter gradF ψ L μ x₀ k) - TauCeti.compositeObj f ψ xStar ≤
      (1 - Real.sqrt (μ / L)) ^ k * ((L - μ) / 2 * ‖x₀ - xStar‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsurr : TauCeti.IsScApgSurrogate f f gradF ψ L μ :=
    ⟨fun y u _ ↦ hf_sc.add_inner_add_half_le_of_hasFDerivAt (hf_sm.hasFDerivAt y) u,
      fun y u _ ↦ hf_sm.apply_le_add_inner_add_div_norm_sq y u⟩
  have hxStar_dom : ψ xStar ≠ ⊤ := hxStar.ne_top hψ
  have hlyap := TauCeti.scApgLyapunov_le_pow_mul hψ hlsc hconv hsurr hμ hμL x₀ hxStar_dom k
  have h0 := TauCeti.scApgLyapunov_zero_le hψ hlsc hconv hsurr hL hμL x₀ hxStar_dom
  have h1q : 0 ≤ 1 - Real.sqrt (μ / L) :=
    sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  rw [TauCeti.scApgLyapunov_def] at hlyap
  have hdrop :
      TauCeti.compositeObj f ψ (TauCeti.scApgX gradF ψ L μ x₀ k) -
          TauCeti.compositeObj f ψ xStar ≤
        TauCeti.scApgLyapunov f ψ L μ xStar (TauCeti.scApgPrevX gradF ψ L μ x₀ k)
          (TauCeti.scApgX gradF ψ L μ x₀ k) := by
    rw [TauCeti.scApgLyapunov_def]
    exact le_add_of_nonneg_right (by positivity)
  rw [TauCeti.scApgLyapunov_def] at hdrop
  rw [apgLinearIter_eq_scApgX]
  exact hdrop.trans (hlyap.trans (mul_le_mul_of_nonneg_left h0 (pow_nonneg h1q k)))

/-- Geometric squared-distance decay for strongly convex AProjGD / APG iterates. -/
theorem norm_apgLinearIter_sub_sq_le {f : X → ℝ} {gradF : X → X} {ψ : X → EReal} {L μ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : X × ℝ | ψ p.1 ≤ p.2}) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_sm : TauCeti.HasLipschitzGrad L f gradF)
    {xStar : X} (hxStar : IsCompositeMinimizer f ψ xStar) (x₀ : X) (k : ℕ) :
    ‖apgLinearIter gradF ψ L μ x₀ k - xStar‖ ^ 2 ≤
      (1 - Real.sqrt (μ / L)) ^ k * ((L - μ) / μ * ‖x₀ - xStar‖ ^ 2) := by
  have hL : 0 < L := hμ.trans_le hμL
  have hF_sc : StrongConvexOn {x | ψ x ≠ ⊤} μ (TauCeti.compositeObj f ψ) := by
    refine ⟨TauCeti.convex_setOf_ne_top hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hf_ineq := hf_sc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hψ_ineq := (TauCeti.convexOn_toReal hconv hψ.ne_bot).2 hx hy ha hb hab
    dsimp only at hf_ineq
    simp only [TauCeti.compositeObj_def, smul_eq_mul] at hf_ineq hψ_ineq ⊢
    linarith
  have hx_dom : ψ (apgLinearIter gradF ψ L μ x₀ k) ≠ ⊤ := by
    rw [apgLinearIter_eq_scApgX]
    exact TauCeti.scApgX_mem_dom gradF μ hψ hlsc hconv hL x₀ k
  have hqg := hF_sc.half_mul_norm_sub_sq_le_of_isMinOn (hxStar.ne_top hψ)
    (hxStar.isMinOn_compositeObj hψ) hx_dom
  have hrate := scApgIter_rate hψ hlsc hconv hμ hμL hf_sc hf_sm hxStar x₀ k
  have hmul : μ / 2 * ‖apgLinearIter gradF ψ L μ x₀ k - xStar‖ ^ 2 ≤
      (1 - Real.sqrt (μ / L)) ^ k * ((L - μ) / 2 * ‖x₀ - xStar‖ ^ 2) :=
    hqg.trans hrate
  have h2μ : 0 < 2 / μ := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hmul h2μ.le
  refine hscaled.trans_eq' ?_ |>.trans_eq ?_
  · field_simp [hμ.ne']
  · field_simp [hμ.ne']

end FISTAAndAPGRates

/-! ### 4. Concrete `[Nontrivial]` Hilbert witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma fin2_ne_of_apply_zero_ne {u v : EuclideanSpace ℝ (Fin 2)} (h : u 0 ≠ v 0) :
    u ≠ v :=
  fun heq ↦ h (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq)

/-- Concrete `[Nontrivial]` Hilbert witness for `IsProxMinimizer` with weighted `ℓ₁`
regularization (`Optimization.weightedL1`) on `EuclideanSpace ℝ (Fin 2)`, demonstrating both an
active thresholded coordinate and a deadzone coordinate. -/
theorem exists_nontrivial_isProxMinimizer_weightedL1_fin2 :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ x z : EuclideanSpace ℝ (Fin 2),
        z ≠ x ∧ z ≠ 0 ∧
        IsProxMinimizer (fun w ↦ (Optimization.weightedL1 1 w : EReal)) 1 x z ∧
        TauCeti.proximalMap (fun w ↦ (Optimization.weightedL1 1 w : EReal)) 1 x = z := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, (1 / 2 : ℝ)]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hsoft : EuclideanSpace.softThreshold (1 * 1 : ℝ) x = z := by
    ext i
    fin_cases i
    · rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_of_ge (by norm_num)] <;>
        norm_num [x, z]
    · rw [EuclideanSpace.softThreshold_apply, Real.softThreshold_of_abs_le] <;> norm_num [x, z]
  have hprox :
      TauCeti.proximalMap (fun w ↦ (Optimization.weightedL1 1 w : EReal)) 1 x = z := by
    rw [proximalMap_weightedL1_eq_softThreshold zero_le_one zero_lt_one x, NNReal.coe_one, hsoft]
  have hmin : IsProxMinimizer (fun w ↦ (Optimization.weightedL1 1 w : EReal)) 1 x z := by
    rw [isProxMinimizer_weightedL1_iff zero_le_one zero_lt_one x z, hsoft]
  exact ⟨inferInstance, x, z, fin2_ne_of_apply_zero_ne (by norm_num [x, z]),
    fin2_ne_of_apply_zero_ne (by norm_num [z]), hmin, hprox⟩

/-- Concrete `[Nontrivial]` Hilbert witness for `IsProxMinimizer` with the unit closed-ball
indicator on `EuclideanSpace ℝ (Fin 2)`, projecting `(3, 4)` onto `(3 / 5, 4 / 5)`. -/
theorem exists_nontrivial_isProxMinimizer_closedBall_fin2 :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ x z : EuclideanSpace ℝ (Fin 2),
        z ≠ x ∧ z ≠ 0 ∧ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        IsProxMinimizer (TauCeti.erealIndicator (Metric.closedBall 0 1)) 1 x z ∧
        TauCeti.proximalMap (TauCeti.erealIndicator (Metric.closedBall 0 1)) 1 x = z := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)]
  have hnorm_x : ‖x - 0‖ = 5 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsum : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 25 := by norm_num [x]
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hproj : TauCeti.projClosedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 x = z := by
    rw [TauCeti.projClosedBall_of_lt_norm_sub (by linarith [hnorm_x]), hnorm_x, sub_zero, zero_add]
    ext i
    fin_cases i <;> simp [x, z] <;> norm_num
  have hprox :
      TauCeti.proximalMap
          (TauCeti.erealIndicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) 1 x =
        z := by
    rw [proximalMap_erealIndicator_closedBall_eq_projClosedBall zero_le_one zero_lt_one x, hproj]
  have hmin :
      IsProxMinimizer (TauCeti.erealIndicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
        1 x z := by
    rw [isProxMinimizer_iff_eq_proximalMap
      (TauCeti.isProper_erealIndicator_iff.2 ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
      (TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_closedBall 0 1))
      (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 Metric.isClosed_closedBall)
      zero_lt_one x z]
    simpa only [Real.toNNReal_one] using hprox.symm
  exact ⟨inferInstance, x, z, fin2_ne_of_apply_zero_ne (by norm_num [x, z]),
    fin2_ne_of_apply_zero_ne (by norm_num [z]),
    hproj ▸ TauCeti.mem_closedBall_projClosedBall zero_le_one x, hmin, hprox⟩

/-- Concrete `[Nontrivial]` Hilbert witness on `EuclideanSpace ℝ (Fin 2)` for `pgdIter`,
`fistaIterX`, and `apgLinearIter` convergence on an anisotropic `1`-strongly convex, `2`-smooth
quadratic `f u = (1 / 2) * (u 0 ^ 2 + 2 * u 1 ^ 2)` with `weightedL1 1` regularization. -/
theorem exists_nontrivial_pgd_fista_apg_quadratic_fin2 :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
        (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (ψ : EuclideanSpace ℝ (Fin 2) → EReal)
        (x₀ : EuclideanSpace ℝ (Fin 2)),
        StrongConvexOn Set.univ 1 f ∧
        TauCeti.HasLipschitzGrad 2 f gradF ∧
        IsCompositeMinimizer f ψ 0 ∧
        pgdIter gradF ψ (1 / 2) x₀ 1 ≠ x₀ ∧
        fistaIterX gradF ψ (1 / 2) x₀ 1 ≠ x₀ ∧
        (∀ k : ℕ, 1 ≤ k →
          TauCeti.compositeObj f ψ (pgdIter gradF ψ (1 / 2) x₀ k) -
              TauCeti.compositeObj f ψ 0 ≤
            ‖x₀ - 0‖ ^ 2 / (2 * (1 / 2 : ℝ) * k)) ∧
        (∀ k : ℕ,
          ‖pgdIter gradF ψ (1 / 2) x₀ k - 0‖ ^ 2 ≤ (1 - (1 / 2 : ℝ) * 1) ^ k * ‖x₀ - 0‖ ^ 2) ∧
        (∀ k : ℕ, 1 ≤ k →
          TauCeti.compositeObj f ψ (fistaIterX gradF ψ (1 / 2) x₀ k) -
              TauCeti.compositeObj f ψ 0 ≤
            2 * ‖x₀ - 0‖ ^ 2 / ((1 / 2 : ℝ) * ((k : ℝ) + 1) ^ 2)) ∧
        (∀ k : ℕ,
          TauCeti.compositeObj f ψ (apgLinearIter gradF ψ 2 1 x₀ k) -
              TauCeti.compositeObj f ψ 0 ≤
            (1 - Real.sqrt (1 / 2 : ℝ)) ^ k * ((2 - 1 : ℝ) / 2 * ‖x₀ - 0‖ ^ 2)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * (u 0 ^ 2 + 2 * u 1 ^ 2)
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ WithLp.toLp 2 ![u 0, 2 * u 1]
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun z ↦ (Optimization.weightedL1 1 z : EReal)
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hf_eq (u : EuclideanSpace ℝ (Fin 2)) :
      f u = (1 : ℝ) / 2 * ‖u‖ ^ 2 + (1 / 2 : ℝ) * (u 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp only [f]; ring
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 1).2
      (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have hsq1 : (a * u 1 + b * v 1) ^ 2 ≤ a * u 1 ^ 2 + b * v 1 ^ 2 := by
      have hdiff : a * u 1 ^ 2 + b * v 1 ^ 2 - (a * u 1 + b * v 1) ^ 2 =
          a * b * (u 1 - v 1) ^ 2 := by
        conv_lhs => rw [← mul_one (a * u 1 ^ 2), ← mul_one (b * v 1 ^ 2), ← hab]
        ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (u 1 - v 1)]
    have hsmul1 : ((a • u + b • v : EuclideanSpace ℝ (Fin 2)) 1) = a * u 1 + b * v 1 := by
      simp [smul_eq_mul]
    simp only [smul_eq_mul] at hbase ⊢
    rw [hf_eq (a • u + b • v), hf_eq u, hf_eq v, hsmul1]
    linarith
  have hf_sm : TauCeti.HasLipschitzGrad 2 f gradF := by
    refine ⟨by norm_num, fun u ↦ ?_, fun u v ↦ ?_⟩
    · have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h0sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0) ^ 2)
          (((1 / 2 : ℝ) * (2 * u 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
        simpa only [pow_one] using ((hp0.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
          (by ext w; simp [smul_eq_mul]; ring)
      have h1sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2)
          ((2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        simpa only [pow_one] using (hp1.pow 2).congr_fderiv (by ext w; simp [smul_eq_mul])
      have hsum := h0sq.add h1sq
      have hfeq : ((fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0) ^ 2) +
          fun w ↦ (w 1) ^ 2) = f := by
        ext w; simp only [Pi.add_apply]; dsimp only [f]; ring
      rw [hfeq] at hsum
      refine hsum.congr_fderiv ?_
      ext w
      simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, gradF, smul_eq_mul]
      change 1 / 2 * (2 * u 0) * w 0 + 2 * u 1 * w 1 = w 0 * u 0 + w 1 * (2 * u 1)
      ring
    · have hsq : ‖gradF u - gradF v‖ ^ 2 ≤ (2 * ‖u - v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [gradF, WithLp.ofLp_sub, Pi.sub_apply]
        norm_num
        nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hf_conv : ConvexOn ℝ Set.univ f :=
    strongConvexOn_convexOn_univ zero_lt_one hf_sc hf_sm.hasFDerivAt
  have hψ_prop := Optimization.isProper_weightedL1_ereal (ι := Fin 2) 1
  have hψ_lsc := Optimization.lowerSemicontinuous_weightedL1_ereal (ι := Fin 2) 1
  have hψ_conv := Optimization.convex_epigraph_weightedL1_ereal (ι := Fin 2) zero_le_one
  have hmin : IsCompositeMinimizer f ψ 0 := by
    rw [isCompositeMinimizer_iff]
    intro w
    rw [TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff]
    have hf0 : f 0 = 0 := by simp [f]
    have hψ0 : Optimization.weightedL1 1 (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      Optimization.weightedL1_zero 1
    have hfw : 0 ≤ f w := by dsimp only [f]; positivity
    have hψw : 0 ≤ Optimization.weightedL1 1 w := Optimization.weightedL1_nonneg zero_le_one w
    linarith
  have hstep1 : pgdStep gradF ψ (1 / 2) x₀ = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
    rw [pgdStep_def, proximalMap_weightedL1_eq_softThreshold zero_le_one
      (Real.toNNReal_pos.2 (by norm_num : (0 : ℝ) < 1 / 2))]
    have hcoe : ((Real.toNNReal (1 / 2 : ℝ) : ℝ≥0) : ℝ) * 1 = 1 / 2 := by norm_num
    rw [hcoe]
    ext i
    fin_cases i <;> dsimp
    · have h0 : x₀ 0 - (1 / 2 : ℝ) * gradF x₀ 0 = 1 := by norm_num [x₀, gradF]
      rw [h0, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · have h1 : x₀ 1 - (1 / 2 : ℝ) * gradF x₀ 1 = 0 := by norm_num [x₀, gradF]
      rw [h1, Real.softThreshold_of_abs_le (by norm_num)]
  have hne1 : pgdIter gradF ψ (1 / 2) x₀ 1 ≠ x₀ := by
    rw [pgdIter_succ, pgdIter_zero, hstep1]
    exact fin2_ne_of_apply_zero_ne (by norm_num [x₀])
  have hfista1 : fistaIterX gradF ψ (1 / 2) x₀ 1 ≠ x₀ := by
    rw [fistaIterX_succ gradF ψ (by norm_num) x₀ 0, fistaIterY_zero, hstep1]
    exact fin2_ne_of_apply_zero_ne (by norm_num [x₀])
  refine ⟨inferInstance, f, gradF, ψ, x₀, hf_sc, hf_sm, hmin, hne1, hfista1,
    fun k hk ↦ compositeObj_pgdIter_sub_le hψ_prop hψ_lsc hψ_conv hf_conv hf_sm
      (by norm_num) (by norm_num) x₀ (EReal.coe_ne_top _) hk,
    fun k ↦ norm_pgdIter_sub_sq_le hψ_prop hψ_lsc hψ_conv zero_lt_one (by norm_num)
      hf_sc hf_sm (by norm_num) (by norm_num) hmin x₀ k,
    fun k hk ↦ fistaIter_sub_le_div_sq hψ_prop hψ_lsc hψ_conv hf_conv hf_sm
      (by norm_num) (by norm_num) hmin x₀ hk,
    fun k ↦ scApgIter_rate hψ_prop hψ_lsc hψ_conv zero_lt_one (by norm_num)
      hf_sc hf_sm hmin x₀ k⟩

end Witnesses

end ImagingInverse

end

end
