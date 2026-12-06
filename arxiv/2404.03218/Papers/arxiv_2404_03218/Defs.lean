/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Qin Huang, "An adaptive heavy
   ball method for ill-posed inverse problems", arXiv:2404.03218,
   https://arxiv.org/abs/2404.03218. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Convex.Subdifferential

import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regularization Potential, Bregman Distance, and Forward Operator Assumptions

Core convex-analytic definitions and forward-operator assumptions for the adaptive heavy ball
method on ill-posed inverse problems $F(x) = y$ between real Hilbert spaces $X$ and $Y$.

## Main declarations

- Regularization potential & Bregman distance: `IsRegPotential`, `isRegPotential_iff_comb`,
  `subdiff`, `bregmanDist`, `bregmanDistReal`, `bregmanDist_ge_of_mem_subdiff`,
  `bregmanDistReal_ge_of_mem_subdiff`, `bregmanDistReal_three_point`.
- Conjugate gradient $\nabla \mathcal{R}^*$: `conjGrad`, `fenchelConjugate_ne_top`,
  `eq_conjGrad_iff_mem_subdiff`, `bregmanDistReal_conjGrad_eq`, `isMinOn_sub_inner_conjGrad`,
  `norm_conjGrad_sub_le`, `continuous_conjGrad`, `fenchelConjugate_sub_le_quad`.
- Forward operator assumptions: `WeaklyClosedOn`, `TangentialConeOn`,
  `InverseProblemAssumptions`, `InverseProblemAssumptions.mem_closedBall_rho_of_bregmanDist_le`,
  `InverseProblemAssumptions.convex_sol_inter_closedBall`,
  `IsRegPotential.lowerSemicontinuous_weak`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - Operator equation: $F(x) = y$.
  - Regularization assumption: `IsRegPotential`, `isRegPotential_iff_comb`.
  - Subgradient Bregman distance and strong convexity bound: `bregmanDist`,
    `bregmanDistReal`, `bregmanDistReal_ge_of_mem_subdiff`.
  - Conjugate gradient Lipschitz property: `conjGrad`, `norm_conjGrad_sub_le`.
  - Forward operator assumptions: `WeaklyClosedOn`, `TangentialConeOn`,
    `InverseProblemAssumptions`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2404_03218

/-! ### Strongly convex regularization functional and Bregman distance -/

section Regularizer

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A regularization functional $\mathcal{R} : X \to (-\infty, \infty]$ is proper, lower
semicontinuous, and strongly convex with modulus $\sigma > 0$, meaning
$\mathcal{R}(t\bar{x} + (1 - t)x) + \sigma t(1 - t)\|\bar{x} - x\|^2 \le
t\mathcal{R}(\bar{x}) + (1 - t)\mathcal{R}(x)$ for all $\bar{x}, x \in \mathrm{dom}(\mathcal{R})$
and $t \in [0, 1]$ (equivalently `IsStronglyConvexWith (2 * σ) R`). -/
@[expose] def IsRegPotential (R : X → EReal) (σ : ℝ) : Prop :=
  0 < σ ∧ VariationalAnalysis.IsProperPotential R ∧ LowerSemicontinuous R ∧
    VariationalAnalysis.IsStronglyConvexWith (2 * σ) R

/-- Definitional unfolding of `IsRegPotential`. -/
theorem isRegPotential_def (R : X → EReal) (σ : ℝ) :
    IsRegPotential R σ =
      (0 < σ ∧ VariationalAnalysis.IsProperPotential R ∧ LowerSemicontinuous R ∧
        VariationalAnalysis.IsStronglyConvexWith (2 * σ) R) := rfl

/-- Characterization of `IsRegPotential`. -/
@[simp, grind =] theorem isRegPotential_iff {R : X → EReal} {σ : ℝ} :
    IsRegPotential R σ ↔
      0 < σ ∧ VariationalAnalysis.IsProperPotential R ∧ LowerSemicontinuous R ∧
        VariationalAnalysis.IsStronglyConvexWith (2 * σ) R := Iff.rfl

/-- Positive strong convexity constant from `IsRegPotential`. -/
theorem IsRegPotential.sigma_pos {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) : 0 < σ :=
  hR.1

/-- Properness from `IsRegPotential`. -/
theorem IsRegPotential.isProperPotential {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) :
    VariationalAnalysis.IsProperPotential R := hR.2.1

/-- Lower semicontinuity from `IsRegPotential`. -/
theorem IsRegPotential.lowerSemicontinuous {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) :
    LowerSemicontinuous R := hR.2.2.1

/-- Extended-real strong convexity with parameter `2 * σ` from `IsRegPotential`. -/
theorem IsRegPotential.isStronglyConvexWith {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) :
    VariationalAnalysis.IsStronglyConvexWith (2 * σ) R := hR.2.2.2

/-- Convexity of the real epigraph of `R` from `IsRegPotential`. -/
theorem IsRegPotential.convex_epigraph {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) :
    Convex ℝ {p : X × ℝ | R p.1 ≤ p.2} :=
  hR.isStronglyConvexWith.convex_epigraph (by linarith [hR.sigma_pos])

/-- Weak lower semicontinuity of `R : X → EReal` under `IsRegPotential R σ`. -/
theorem IsRegPotential.lowerSemicontinuous_weak {R : X → EReal} {σ : ℝ}
    (hR : IsRegPotential R σ) :
    LowerSemicontinuous (fun u : WeakSpace ℝ X ↦ R ((toWeakSpace ℝ X).symm u)) := by
  have hquasi : QuasiconvexOn ℝ Set.univ R := by
    intro c
    rcases eq_bot_or_bot_lt c with rfl | hbot_lt
    · have hemp : {x ∈ (Set.univ : Set X) | R x ≤ ⊥} = ∅ := by
        ext x; simp [le_bot_iff, hR.isProperPotential.ne_bot x]
      rw [hemp]; exact convex_empty
    · rcases eq_top_or_lt_top c with rfl | hlt_top
      · have huniv : {x ∈ (Set.univ : Set X) | R x ≤ ⊤} = Set.univ := by ext x; simp
        rw [huniv]; exact convex_univ
      · lift c to ℝ using ⟨hlt_top.ne, hbot_lt.ne'⟩
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and] at hx hy ⊢
        have hmem := hR.convex_epigraph (x := (x, c)) (y := (y, c)) hx hy ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hmem
        have hcc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        rwa [hcc] at hmem
  exact hquasi.lowerSemicontinuous_comp_toWeakSpace_symm hR.lowerSemicontinuous

/-- Direct convex-combination characterization of `IsRegPotential`: proper, lower semicontinuous,
and satisfying $\mathcal{R}(t\bar{x} + (1 - t)x) + \sigma t(1 - t)\|\bar{x} - x\|^2 \le
t\mathcal{R}(\bar{x}) + (1 - t)\mathcal{R}(x)$ on $\mathrm{dom}(\mathcal{R})$ for $t \in [0, 1]$. -/
theorem isRegPotential_iff_comb {R : X → EReal} {σ : ℝ} :
    IsRegPotential R σ ↔
      0 < σ ∧ VariationalAnalysis.IsProperPotential R ∧ LowerSemicontinuous R ∧
        ∀ ⦃xbar x : X⦄, R xbar ≠ ⊤ → R x ≠ ⊤ → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
          R (t • xbar + (1 - t) • x) + ((σ * t * (1 - t) * ‖xbar - x‖ ^ 2 : ℝ) : EReal) ≤
            ((t * (R xbar).toReal + (1 - t) * (R x).toReal : ℝ) : EReal) := by
  refine ⟨fun hR ↦ ⟨hR.1, hR.2.1, hR.2.2.1, fun xbar x hxbar hx t ht0 ht1 ↦ ?_⟩,
    fun ⟨hσ, hprop, hlsc, hcomb⟩ ↦ ⟨hσ, hprop, hlsc, ?_⟩⟩
  · have hbot := hR.isProperPotential.ne_bot
    have hc := (VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hbot).mp
      hR.isStronglyConvexWith hxbar hx ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
    have hcoeff : t * (1 - t) * (2 * σ / 2) * ‖xbar - x‖ ^ 2 =
        σ * t * (1 - t) * ‖xbar - x‖ ^ 2 := by
      ring
    rwa [hcoeff] at hc
  · rw [VariationalAnalysis.isStronglyConvexWith_iff_forall_comb hprop.ne_bot]
    intro xbar x hxbar hx a b ha hb hab
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    have hc := hcomb hxbar hx ha (sub_nonneg.mp hb)
    have hcoeff : a * (1 - a) * (2 * σ / 2) * ‖xbar - x‖ ^ 2 =
        σ * a * (1 - a) * ‖xbar - x‖ ^ 2 := by
      ring
    rwa [hcoeff]

/-- The Hilbert-space subdifferential $\partial \mathcal{R}(x)$ with respect to the inner
product. -/
@[expose] noncomputable def subdiff (R : X → EReal) (x : X) : Set X :=
  TauCeti.subdifferential (innerₗ X) R x

/-- Definitional unfolding of `subdiff`. -/
theorem subdiff_def (R : X → EReal) (x : X) :
    subdiff R x = TauCeti.subdifferential (innerₗ X) R x := rfl

/-- Characterization of membership in `subdiff R x`. -/
@[simp, grind =] theorem mem_subdiff_iff {R : X → EReal} {x ξ : X} :
    ξ ∈ subdiff R x ↔ ξ ∈ TauCeti.subdifferential (innerₗ X) R x := Iff.rfl

/-- Real-valued subgradient inequality for `ξ ∈ subdiff R x` when `R z ≠ ⊤`. -/
theorem toReal_add_inner_le_of_mem_subdiff {R : X → EReal} {x ξ z : X}
    (hξ : ξ ∈ subdiff R x) (hz : R z ≠ ⊤) :
    (R x).toReal + ⟪ξ, z - x⟫_ℝ ≤ (R z).toReal := by
  have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hξ hz
  rwa [innerₗ_apply_apply, real_inner_comm] at h

/-- Any point with nonempty `subdiff R x` lies in the effective domain of `R`. -/
theorem ne_top_of_mem_subdiff {R : X → EReal} {x ξ : X} (hξ : ξ ∈ subdiff R x) : R x ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hξ

/-- Any point with nonempty `subdiff R x` has `R x ≠ ⊥`. -/
theorem ne_bot_of_mem_subdiff {R : X → EReal} {x ξ : X} (hξ : ξ ∈ subdiff R x) : R x ≠ ⊥ :=
  TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hξ x

/-- The extended-real Bregman distance $D_{\mathcal{R}}^\xi(z, x) := \mathcal{R}(z) -
\mathcal{R}(x) - \langle \xi, z - x \rangle$ induced by $\mathcal{R}$ at $x$ in the direction
$\xi \in \partial \mathcal{R}(x)$. -/
@[expose] noncomputable def bregmanDist (R : X → EReal) (ξ z x : X) : EReal :=
  R z - R x - ((⟪ξ, z - x⟫_ℝ : ℝ) : EReal)

/-- Definitional unfolding of `bregmanDist`. -/
theorem bregmanDist_def (R : X → EReal) (ξ z x : X) :
    bregmanDist R ξ z x = R z - R x - ((⟪ξ, z - x⟫_ℝ : ℝ) : EReal) := rfl

/-- Evaluation formula for `bregmanDist`. -/
@[simp, grind =] theorem bregmanDist_apply (R : X → EReal) (ξ z x : X) :
    bregmanDist R ξ z x = R z - R x - ((⟪ξ, z - x⟫_ℝ : ℝ) : EReal) := rfl

/-- The real-valued Bregman distance $(D_{\mathcal{R}}^\xi(z, x)).\mathrm{toReal}$ for points in
the effective domain of $\mathcal{R}$. -/
@[expose] noncomputable def bregmanDistReal (R : X → EReal) (ξ z x : X) : ℝ :=
  (bregmanDist R ξ z x).toReal

/-- Definitional unfolding of `bregmanDistReal`. -/
theorem bregmanDistReal_def (R : X → EReal) (ξ z x : X) :
    bregmanDistReal R ξ z x = (bregmanDist R ξ z x).toReal := rfl

/-- When `z, x ∈ dom(R)` (`R z ≠ ⊤`, `R z ≠ ⊥`, `R x ≠ ⊤`, `R x ≠ ⊥`), `bregmanDistReal` equals
`(R z).toReal - (R x).toReal - ⟪ξ, z - x⟫_ℝ`. -/
theorem bregmanDistReal_eq_sub {R : X → EReal} {z x : X}
    (hz_top : R z ≠ ⊤) (hz_bot : R z ≠ ⊥) (hx_top : R x ≠ ⊤) (hx_bot : R x ≠ ⊥) (ξ : X) :
    bregmanDistReal R ξ z x = (R z).toReal - (R x).toReal - ⟪ξ, z - x⟫_ℝ := by
  simp only [bregmanDistReal_def, bregmanDist_apply]
  have h1 : R z - R x = (((R z).toReal - (R x).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_toReal hx_top hx_bot]
    rw [← EReal.coe_sub]
  rw [h1, ← EReal.coe_sub, EReal.toReal_coe]

/-- When `ξ ∈ subdiff R x` and `R z ≠ ⊤`, `bregmanDistReal` simplifies to
`(R z).toReal - (R x).toReal - ⟪ξ, z - x⟫_ℝ`. -/
theorem bregmanDistReal_eq_of_mem_subdiff {R : X → EReal} {x ξ z : X}
    (hξ : ξ ∈ subdiff R x) (hz : R z ≠ ⊤) :
    bregmanDistReal R ξ z x = (R z).toReal - (R x).toReal - ⟪ξ, z - x⟫_ℝ :=
  bregmanDistReal_eq_sub hz (TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ X) hξ z)
    (ne_top_of_mem_subdiff hξ) (ne_bot_of_mem_subdiff hξ) ξ

/-- Diagonal vanishing of `bregmanDistReal` when `R x ≠ ⊤` and `R x ≠ ⊥`. -/
@[simp] theorem bregmanDistReal_self {R : X → EReal} {x : X}
    (hx_top : R x ≠ ⊤) (hx_bot : R x ≠ ⊥) (ξ : X) :
    bregmanDistReal R ξ x x = 0 := by
  rw [bregmanDistReal_eq_sub hx_top hx_bot hx_top hx_bot]; simp

/-- Strong convexity quadratic lower bound in `EReal`:
$D_{\mathcal{R}}^\xi(z, x) \ge \sigma \|z - x\|^2$ for all $z \in X$ and
$\xi \in \partial \mathcal{R}(x)$. -/
theorem bregmanDist_ge_of_mem_subdiff {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    {x ξ : X} (hξ : ξ ∈ subdiff R x) (z : X) :
    ((σ * ‖z - x‖ ^ 2 : ℝ) : EReal) ≤ bregmanDist R ξ z x := by
  by_cases hz : R z = ⊤
  · simp [bregmanDist_apply, hz, EReal.top_sub (ne_top_of_mem_subdiff hξ)]
  · have hquad := hR.isStronglyConvexWith.toReal_add_inner_add_sq_le hξ hz
    have hcoeff : 2 * σ / 2 * ‖z - x‖ ^ 2 = σ * ‖z - x‖ ^ 2 := by ring
    rw [real_inner_comm] at hquad
    have hreal : σ * ‖z - x‖ ^ 2 ≤ bregmanDistReal R ξ z x := by
      rw [bregmanDistReal_eq_of_mem_subdiff hξ hz]; linarith
    have hsub : R z - R x = (((R z).toReal - (R x).toReal : ℝ) : EReal) := by
      conv_lhs =>
        rw [← EReal.coe_toReal hz (hR.isProperPotential.ne_bot z),
          ← EReal.coe_toReal (ne_top_of_mem_subdiff hξ) (ne_bot_of_mem_subdiff hξ)]
      rw [← EReal.coe_sub]
    have hfin : bregmanDist R ξ z x = ((bregmanDistReal R ξ z x : ℝ) : EReal) := by
      rw [bregmanDistReal_def, EReal.coe_toReal]
      · rw [bregmanDist_apply, hsub, ← EReal.coe_sub]; exact EReal.coe_ne_top _
      · rw [bregmanDist_apply, hsub, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
    rw [hfin, EReal.coe_le_coe_iff]; exact hreal

/-- Strong convexity quadratic lower bound in `ℝ`:
$D_{\mathcal{R}}^\xi(z, x) \ge \sigma \|z - x\|^2$ when $z \in \mathrm{dom}(\mathcal{R})$. -/
theorem bregmanDistReal_ge_of_mem_subdiff {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    {x ξ z : X} (hξ : ξ ∈ subdiff R x) (hz : R z ≠ ⊤) :
    σ * ‖z - x‖ ^ 2 ≤ bregmanDistReal R ξ z x := by
  have hquad := hR.isStronglyConvexWith.toReal_add_inner_add_sq_le hξ hz
  have hcoeff : 2 * σ / 2 * ‖z - x‖ ^ 2 = σ * ‖z - x‖ ^ 2 := by ring
  rw [real_inner_comm] at hquad
  rw [bregmanDistReal_eq_of_mem_subdiff hξ hz]; linarith

/-- Nonnegativity of `bregmanDistReal` when `ξ ∈ subdiff R x` and `R z ≠ ⊤`. -/
theorem bregmanDistReal_nonneg_of_mem_subdiff {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    {x ξ z : X} (hξ : ξ ∈ subdiff R x) (hz : R z ≠ ⊤) :
    0 ≤ bregmanDistReal R ξ z x :=
  (mul_nonneg hR.sigma_pos.le (sq_nonneg _)).trans (bregmanDistReal_ge_of_mem_subdiff hR hξ hz)

/-- If `bregmanDist R ξ₀ x x₀ ≤ (C : EReal)` with `ξ₀ ∈ subdiff R x₀` and `C : ℝ`, then
`R x ≠ ⊤`. -/
theorem ne_top_of_bregmanDist_le_coe {R : X → EReal} {x₀ ξ₀ x : X}
    (hξ₀ : ξ₀ ∈ subdiff R x₀) {C : ℝ} (hle : bregmanDist R ξ₀ x x₀ ≤ (C : EReal)) :
    R x ≠ ⊤ := by
  intro htop
  rw [bregmanDist_apply, htop, EReal.top_sub (ne_top_of_mem_subdiff hξ₀),
    EReal.top_sub_coe] at hle
  exact EReal.coe_ne_top C (top_le_iff.mp hle)

/-- Three-point identity for `bregmanDistReal` on `dom(R)`. -/
theorem bregmanDistReal_three_point {R : X → EReal} {u v w : X}
    (hu_top : R u ≠ ⊤) (hu_bot : R u ≠ ⊥) (hv_top : R v ≠ ⊤) (hv_bot : R v ≠ ⊥)
    (hw_top : R w ≠ ⊤) (hw_bot : R w ≠ ⊥) (p q : X) :
    bregmanDistReal R p u v + bregmanDistReal R q v w - bregmanDistReal R q u w =
      ⟪q - p, u - v⟫_ℝ := by
  rw [bregmanDistReal_eq_sub hu_top hu_bot hv_top hv_bot,
    bregmanDistReal_eq_sub hv_top hv_bot hw_top hw_bot,
    bregmanDistReal_eq_sub hu_top hu_bot hw_top hw_bot]
  exact Optimization.subgradBregmanDiv_three_point (fun z ↦ (R z).toReal) p q u v w

private lemma isProperPotential_sub_inner {R : X → EReal} {σ : ℝ}
    (hR : IsRegPotential R σ) (ξ : X) :
    VariationalAnalysis.IsProperPotential (fun z : X ↦ R z - ((⟪ξ, z⟫_ℝ : ℝ) : EReal)) := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp [sub_eq_add_neg, hR.isProperPotential.ne_bot z, ← EReal.coe_neg, EReal.coe_ne_bot]
  · obtain ⟨z₀, hz₀⟩ := hR.isProperPotential.exists_ne_top
    refine ⟨z₀, ?_⟩
    dsimp only
    rw [sub_eq_add_neg, ← EReal.coe_neg]
    exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)

/-! ### Conjugate gradient $\nabla \mathcal{R}^*$ in a Hilbert space -/

section Conjugate

variable [CompleteSpace X]

/-- The gradient $\nabla \mathcal{R}^*(\xi)$ of the real-valued Fenchel conjugate
$\xi \mapsto (\mathcal{R}^*(\xi)).\mathrm{toReal}$ in a real Hilbert space. -/
@[expose] noncomputable def conjGrad (R : X → EReal) (ξ : X) : X :=
  gradient (fun η : X ↦ (TauCeti.fenchelConjugate (innerₗ X) R η).toReal) ξ

/-- Definitional unfolding of `conjGrad`. -/
theorem conjGrad_def (R : X → EReal) (ξ : X) :
    conjGrad R ξ = gradient (fun η : X ↦ (TauCeti.fenchelConjugate (innerₗ X) R η).toReal) ξ :=
  rfl

/-- Evaluation formula for `conjGrad`. -/
@[simp, grind =] theorem conjGrad_apply (R : X → EReal) (ξ : X) :
    conjGrad R ξ = gradient (fun η : X ↦ (TauCeti.fenchelConjugate (innerₗ X) R η).toReal) ξ :=
  rfl

/-- Finiteness of $\mathcal{R}^*(\xi)$ for all $\xi \in X$ under `IsRegPotential R σ`. -/
theorem fenchelConjugate_ne_top {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) (ξ : X) :
    TauCeti.fenchelConjugate (innerₗ X) R ξ ≠ ⊤ :=
  (VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
    (by linarith [hR.sigma_pos]) hR.isStronglyConvexWith).1 ξ

/-- `conjGrad R ξ` is the unique subgradient of $\mathcal{R}^*$ at $\xi$. -/
theorem subdiff_fenchelConjugate_eq_singleton {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (ξ : X) :
    subdiff (TauCeti.fenchelConjugate (innerₗ X) R) ξ = {conjGrad R ξ} :=
  (VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
    (by linarith [hR.sigma_pos]) hR.isStronglyConvexWith).2.2.2.1 ξ

/-- Conjugate inversion equivalence: $x = \nabla \mathcal{R}^*(\xi) \iff
\xi \in \partial \mathcal{R}(x)$. -/
theorem eq_conjGrad_iff_mem_subdiff {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    {x ξ : X} : x = conjGrad R ξ ↔ ξ ∈ subdiff R x := by
  have hop := VariationalAnalysis.opInv_subdifferential_fenchelConjugate
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
  have hrec : x ∈ subdiff (TauCeti.fenchelConjugate (innerₗ X) R) ξ ↔ ξ ∈ subdiff R x := by
    rw [subdiff_def, subdiff_def, ← MonotoneOperator.mem_opInv_iff]
    exact Set.ext_iff.mp (congrFun hop x) ξ
  rw [← hrec, subdiff_fenchelConjugate_eq_singleton hR ξ, Set.mem_singleton_iff]

/-- Fundamental subgradient inclusion $\xi \in \partial \mathcal{R}(\nabla \mathcal{R}^*(\xi))$. -/
theorem mem_subdiff_conjGrad {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) (ξ : X) :
    ξ ∈ subdiff R (conjGrad R ξ) :=
  (eq_conjGrad_iff_mem_subdiff hR).mp rfl

/-- Effective-domain membership $R(\nabla \mathcal{R}^*(\xi)) \ne \top$. -/
theorem apply_conjGrad_ne_top {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) (ξ : X) :
    R (conjGrad R ξ) ≠ ⊤ :=
  ne_top_of_mem_subdiff (mem_subdiff_conjGrad hR ξ)

/-- Effective-domain non-bottomness $R(\nabla \mathcal{R}^*(\xi)) \ne \bot$. -/
theorem apply_conjGrad_ne_bot {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) (ξ : X) :
    R (conjGrad R ξ) ≠ ⊥ :=
  ne_bot_of_mem_subdiff (mem_subdiff_conjGrad hR ξ)

/-- Fenchel–Young equality $\mathcal{R}(\nabla \mathcal{R}^*(\xi)) + \mathcal{R}^*(\xi) =
\langle \xi, \nabla \mathcal{R}^*(\xi) \rangle$. -/
theorem apply_conjGrad_add_fenchelConjugate {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (ξ : X) :
    R (conjGrad R ξ) + TauCeti.fenchelConjugate (innerₗ X) R ξ =
      ((⟪ξ, conjGrad R ξ⟫_ℝ : ℝ) : EReal) := by
  have h := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ X)).mp
    (mem_subdiff_conjGrad hR ξ)
  rwa [innerₗ_apply_apply, real_inner_comm] at h

/-- Real-valued Fenchel–Young equality at $x = \nabla \mathcal{R}^*(\xi)$. -/
theorem toReal_apply_conjGrad_add_toReal_fenchelConjugate {R : X → EReal} {σ : ℝ}
    (hR : IsRegPotential R σ) (ξ : X) :
    (R (conjGrad R ξ)).toReal + (TauCeti.fenchelConjugate (innerₗ X) R ξ).toReal =
      ⟪ξ, conjGrad R ξ⟫_ℝ := by
  have h := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ X)
    (mem_subdiff_conjGrad hR ξ)
  rwa [innerₗ_apply_apply, real_inner_comm] at h

/-- Bregman distance from $x = \nabla \mathcal{R}^*(\xi)$ expressed via $\mathcal{R}^*(\xi)$:
$D_{\mathcal{R}}^\xi(z, \nabla \mathcal{R}^*(\xi)) = \mathcal{R}(z) + \mathcal{R}^*(\xi) -
\langle \xi, z \rangle$ for $z \in \mathrm{dom}(\mathcal{R})$. -/
theorem bregmanDistReal_conjGrad_eq {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (ξ z : X) (hz : R z ≠ ⊤) :
    bregmanDistReal R ξ z (conjGrad R ξ) =
      (R z).toReal + (TauCeti.fenchelConjugate (innerₗ X) R ξ).toReal - ⟪ξ, z⟫_ℝ := by
  rw [bregmanDistReal_eq_of_mem_subdiff (mem_subdiff_conjGrad hR ξ) hz]
  have hfy := toReal_apply_conjGrad_add_toReal_fenchelConjugate hR ξ
  have hlin : ⟪ξ, z - conjGrad R ξ⟫_ℝ = ⟪ξ, z⟫_ℝ - ⟪ξ, conjGrad R ξ⟫_ℝ := inner_sub_right _ _ _
  linarith

/-- Variational characterization: $x = \nabla \mathcal{R}^*(\xi)$ is the unique global minimizer
of $z \mapsto \mathcal{R}(z) - \langle \xi, z \rangle$. -/
theorem isMinOn_sub_inner_conjGrad {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) (ξ : X) :
    IsMinOn (fun z : X ↦ R z - ((⟪ξ, z⟫_ℝ : ℝ) : EReal)) Set.univ (conjGrad R ξ) := by
  rw [← VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ X)
    (isProperPotential_sub_inner hR ξ)]
  have hshift := TauCeti.mem_subdifferential_add_affine_iff
    (innerₗ X) (f := R) (-ξ) 0 (x := conjGrad R ξ) (y := 0)
  have hfun : (fun z : X ↦ R z + ((innerₗ X z (-ξ) + 0 : ℝ) : EReal)) =
      fun z : X ↦ R z - ((⟪ξ, z⟫_ℝ : ℝ) : EReal) := by
    ext z; simp [innerₗ_apply_apply, real_inner_comm, sub_eq_add_neg]
  rw [← hfun]; apply hshift.mpr
  simpa using mem_subdiff_conjGrad hR ξ

/-- Uniqueness of the minimizer of $z \mapsto \mathcal{R}(z) - \langle \xi, z \rangle$. -/
theorem eq_conjGrad_of_isMinOn_sub_inner {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    {ξ x : X} (hmin : IsMinOn (fun z : X ↦ R z - ((⟪ξ, z⟫_ℝ : ℝ) : EReal)) Set.univ x) :
    x = conjGrad R ξ := by
  rw [← VariationalAnalysis.zero_mem_subdifferential_iff_isMinOn (innerₗ X)
    (isProperPotential_sub_inner hR ξ)] at hmin
  have hshift := TauCeti.mem_subdifferential_add_affine_iff
    (innerₗ X) (f := R) (-ξ) 0 (x := x) (y := 0)
  have hfun : (fun z : X ↦ R z + ((innerₗ X z (-ξ) + 0 : ℝ) : EReal)) =
      fun z : X ↦ R z - ((⟪ξ, z⟫_ℝ : ℝ) : EReal) := by
    ext z; simp [innerₗ_apply_apply, real_inner_comm, sub_eq_add_neg]
  rw [← hfun] at hmin
  have hmem : ξ ∈ subdiff R x := by simpa using hshift.mp hmin
  exact (eq_conjGrad_iff_mem_subdiff hR).mpr hmem

/-- Global Lipschitz continuity of $\nabla \mathcal{R}^*$ with constant $(2\sigma)^{-1}$:
$\|\nabla \mathcal{R}^*(\bar{\xi}) - \nabla \mathcal{R}^*(\xi)\| \le
\frac{\|\bar{\xi} - \xi\|}{2\sigma}$. -/
theorem norm_conjGrad_sub_le {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (xibar xi : X) :
    ‖conjGrad R xibar - conjGrad R xi‖ ≤ ‖xibar - xi‖ / (2 * σ) := by
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
    (by linarith [hR.sigma_pos]) hR.isStronglyConvexWith
  have hlip := hspec.2.2.1.2.2 xibar xi
  rw [inv_mul_eq_div] at hlip
  exact hlip

/-- Continuity of $\nabla \mathcal{R}^* : X \to X$. -/
theorem continuous_conjGrad {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ) :
    Continuous (conjGrad R) := by
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
    (by linarith [hR.sigma_pos]) hR.isStronglyConvexWith
  exact hspec.2.2.2.2.2.continuous

/-- Descent lemma (quadratic upper bound) for $\mathcal{R}^*$:
$\mathcal{R}^*(\bar{\xi}) - \mathcal{R}^*(\xi) -
\langle \bar{\xi} - \xi, \nabla \mathcal{R}^*(\xi) \rangle \le
\frac{1}{4\sigma} \|\bar{\xi} - \xi\|^2$. -/
theorem fenchelConjugate_sub_le_quad {R : X → EReal} {σ : ℝ} (hR : IsRegPotential R σ)
    (xibar xi : X) :
    (TauCeti.fenchelConjugate (innerₗ X) R xibar).toReal -
        (TauCeti.fenchelConjugate (innerₗ X) R xi).toReal -
        ⟪xibar - xi, conjGrad R xi⟫_ℝ ≤
      (1 / (4 * σ)) * ‖xibar - xi‖ ^ 2 := by
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hR.isProperPotential hR.convex_epigraph hR.lowerSemicontinuous
    (by linarith [hR.sigma_pos]) hR.isStronglyConvexWith
  have hdesc := hspec.2.2.1.apply_le_add_inner_add_div_norm_sq xi xibar
  have hcoeff : (2 * σ)⁻¹ / 2 = 1 / (4 * σ) := by field_simp [hR.sigma_pos.ne']; ring
  rw [hcoeff, ← conjGrad_def] at hdesc
  rw [real_inner_comm]
  linarith

end Conjugate

end Regularizer

/-! ### Forward operator assumptions -/

section ForwardOperatorDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace Y]

/-- Sequential weak closedness of $F : \mathrm{dom}(F) \subset X \to Y$ on $D$: whenever
$\{u_n\} \subset D$ converges weakly to $x \in X$ and $F(u_n) \to v$ strongly in $Y$, we have
$x \in D$ and $F(x) = v$. -/
@[expose] def WeaklyClosedOn (F : X → Y) (D : Set X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃v : Y⦄,
    (∀ n, u n ∈ D) →
    Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
    Tendsto (fun n ↦ F (u n)) atTop (𝓝 v) →
    x ∈ D ∧ F x = v

/-- Definitional unfolding of `WeaklyClosedOn`. -/
theorem weaklyClosedOn_def (F : X → Y) (D : Set X) :
    WeaklyClosedOn F D =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄ ⦃v : Y⦄,
        (∀ n, u n ∈ D) →
        Tendsto (fun n ↦ toWeakSpace ℝ X (u n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto (fun n ↦ F (u n)) atTop (𝓝 v) →
        x ∈ D ∧ F x = v) := rfl

end ForwardOperatorDefs

section ForwardOperatorWeak

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Any bounded linear operator `A : X →L[ℝ] Y` is weakly closed on `Set.univ`. -/
theorem ContinuousLinearMap.weaklyClosedOn_univ (A : X →L[ℝ] Y) :
    WeaklyClosedOn A Set.univ := by
  intro u x v _ hu hv
  refine ⟨Set.mem_univ x, ?_⟩
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (A (u n))) atTop (𝓝 (toWeakSpace ℝ Y (A x))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
    intro g
    exact hu (g.comp A)
  have hweak_v : Tendsto (fun n ↦ toWeakSpace ℝ Y (A (u n))) atTop (𝓝 (toWeakSpace ℝ Y v)) :=
    (toWeakSpaceCLM ℝ Y).continuous.tendsto v |>.comp hv
  exact (toWeakSpace ℝ Y).injective (tendsto_nhds_unique hweak hweak_v)

/-- The tangential cone condition and uniform operator bound on $B \subset X$: $x \mapsto L(x)$
is continuous on $B$ with $\|L(x)\| \le L_{\max}$, and
$\|F(x) - F(\bar{x}) - L(\bar{x})(x - \bar{x})\| \le \eta \|F(x) - F(\bar{x})\|$ for all
$x, \bar{x} \in B$ with $0 \le \eta < 1$. -/
@[expose] def TangentialConeOn (F : X → Y) (L : X → (X →L[ℝ] Y)) (B : Set X)
    (η Lmax : ℝ) : Prop :=
  0 ≤ η ∧ η < 1 ∧ 0 < Lmax ∧ ContinuousOn L B ∧ (∀ x ∈ B, ‖L x‖ ≤ Lmax) ∧
    ∀ x ∈ B, ∀ xbar ∈ B, ‖F x - F xbar - L xbar (x - xbar)‖ ≤ η * ‖F x - F xbar‖

/-- Definitional unfolding of `TangentialConeOn`. -/
theorem tangentialConeOn_def (F : X → Y) (L : X → (X →L[ℝ] Y)) (B : Set X) (η Lmax : ℝ) :
    TangentialConeOn F L B η Lmax =
      (0 ≤ η ∧ η < 1 ∧ 0 < Lmax ∧ ContinuousOn L B ∧ (∀ x ∈ B, ‖L x‖ ≤ Lmax) ∧
        ∀ x ∈ B, ∀ xbar ∈ B, ‖F x - F xbar - L xbar (x - xbar)‖ ≤ η * ‖F x - F xbar‖) := rfl

/-- Any bounded linear operator `A : X →L[ℝ] Y` satisfies `TangentialConeOn` on any set `B` with
constant family `fun _ ↦ A`, $\eta = 0$, and $L_{\max} = \max(\|A\|, 1)$. -/
theorem ContinuousLinearMap.tangentialConeOn (A : X →L[ℝ] Y) (B : Set X) :
    TangentialConeOn A (fun _ ↦ A) B 0 (max ‖A‖ 1) := by
  refine ⟨le_rfl, zero_lt_one, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    continuousOn_const, fun _ _ ↦ le_max_left _ _, fun x _ xbar _ ↦ ?_⟩
  simp [map_sub]

/-- Local Lipschitz bound implied by the tangential cone condition:
$\|F(x) - F(\bar{x})\| \le \frac{1}{1 - \eta} \|L(\bar{x})(x - \bar{x})\|$. -/
theorem norm_sub_le_of_tangentialConeOn {F : X → Y} {L : X → (X →L[ℝ] Y)} {B : Set X}
    {η Lmax : ℝ} (hTC : TangentialConeOn F L B η Lmax) {x xbar : X}
    (hx : x ∈ B) (hxbar : xbar ∈ B) :
    ‖F x - F xbar‖ ≤ (1 / (1 - η)) * ‖L xbar (x - xbar)‖ := by
  have h1η : 0 < 1 - η := sub_pos.mpr hTC.2.1
  have htri : ‖F x - F xbar‖ ≤ ‖F x - F xbar - L xbar (x - xbar)‖ + ‖L xbar (x - xbar)‖ := by
    simpa [sub_add_cancel] using norm_add_le (F x - F xbar - L xbar (x - xbar)) (L xbar (x - xbar))
  have hcone := hTC.2.2.2.2.2 x hx xbar hxbar
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1η]
  linarith

/-- Symmetric upper bound $\|L(\bar{x})(x - \bar{x})\| \le (1 + \eta) \|F(x) - F(\bar{x})\|$. -/
theorem norm_linearization_le_of_tangentialConeOn {F : X → Y} {L : X → (X →L[ℝ] Y)} {B : Set X}
    {η Lmax : ℝ} (hTC : TangentialConeOn F L B η Lmax) {x xbar : X}
    (hx : x ∈ B) (hxbar : xbar ∈ B) :
    ‖L xbar (x - xbar)‖ ≤ (1 + η) * ‖F x - F xbar‖ := by
  have htri : ‖L xbar (x - xbar)‖ ≤ ‖F x - F xbar - L xbar (x - xbar)‖ + ‖F x - F xbar‖ := by
    have heq : L xbar (x - xbar) = (F x - F xbar) - (F x - F xbar - L xbar (x - xbar)) := by abel
    calc ‖L xbar (x - xbar)‖ = ‖(F x - F xbar) - (F x - F xbar - L xbar (x - xbar))‖ :=
          congrArg norm heq
      _ ≤ ‖F x - F xbar‖ + ‖F x - F xbar - L xbar (x - xbar)‖ := norm_sub_le _ _
      _ = ‖F x - F xbar - L xbar (x - xbar)‖ + ‖F x - F xbar‖ := add_comm _ _
  have hcone := hTC.2.2.2.2.2 x hx xbar hxbar
  linarith

/-- Continuity of $F$ on $B$ implied by `TangentialConeOn`. -/
theorem continuousOn_of_tangentialConeOn {F : X → Y} {L : X → (X →L[ℝ] Y)} {B : Set X}
    {η Lmax : ℝ} (hTC : TangentialConeOn F L B η Lmax) :
    ContinuousOn F B := by
  rw [Metric.continuousOn_iff]
  intro xbar hxbar ε hε
  have h1η : 0 < 1 - η := sub_pos.mpr hTC.2.1
  have hLmax : 0 < Lmax := hTC.2.2.1
  refine ⟨ε * (1 - η) / Lmax, by positivity, fun x hx hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  calc ‖F x - F xbar‖ ≤ (1 / (1 - η)) * ‖L xbar (x - xbar)‖ :=
        norm_sub_le_of_tangentialConeOn hTC hx hxbar
    _ ≤ (1 / (1 - η)) * (‖L xbar‖ * ‖x - xbar‖) := by
        gcongr; exact (L xbar).le_opNorm (x - xbar)
    _ ≤ (1 / (1 - η)) * (Lmax * ‖x - xbar‖) := by
        gcongr; exact hTC.2.2.2.2.1 xbar hxbar
    _ < (1 / (1 - η)) * (Lmax * (ε * (1 - η) / Lmax)) := by
        gcongr
    _ = ε := by field_simp [h1η.ne', hLmax.ne']

/-- If $x, \bar{x} \in B$ and $x - \bar{x} \in \ker(L(\bar{x}))$, then $F(x) = F(\bar{x})$. -/
theorem apply_eq_of_sub_mem_ker_of_tangentialConeOn {F : X → Y} {L : X → (X →L[ℝ] Y)} {B : Set X}
    {η Lmax : ℝ} (hTC : TangentialConeOn F L B η Lmax) {x xbar : X}
    (hx : x ∈ B) (hxbar : xbar ∈ B) (hker : L xbar (x - xbar) = 0) :
    F x = F xbar := by
  have hle := norm_sub_le_of_tangentialConeOn hTC hx hxbar
  rw [hker, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end ForwardOperatorWeak

section ForwardOperator

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Joint standing assumptions on the regularization functional $\mathcal{R}$ and forward operator
$F : \mathrm{dom}(F) \subset X \to Y$ with exact right-hand side $y$. -/
@[expose] def InverseProblemAssumptions (R : X → EReal) (σ : ℝ) (F : X → Y) (D : Set X) (y : Y)
    (x₀ ξ₀ : X) (ρ : ℝ) (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) : Prop :=
  IsRegPotential R σ ∧ 0 < ρ ∧ ξ₀ ∈ subdiff R x₀ ∧ Metric.closedBall x₀ (2 * ρ) ⊆ D ∧
    (∃ xbar ∈ D, F xbar = y ∧ bregmanDist R ξ₀ xbar x₀ ≤ ((σ * ρ ^ 2 : ℝ) : EReal)) ∧
    WeaklyClosedOn F D ∧ TangentialConeOn F L (Metric.closedBall x₀ (2 * ρ)) η Lmax

/-- Definitional unfolding of `InverseProblemAssumptions`. -/
theorem inverseProblemAssumptions_def (R : X → EReal) (σ : ℝ) (F : X → Y) (D : Set X) (y : Y)
    (x₀ ξ₀ : X) (ρ : ℝ) (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) :
    InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax =
      (IsRegPotential R σ ∧ 0 < ρ ∧ ξ₀ ∈ subdiff R x₀ ∧ Metric.closedBall x₀ (2 * ρ) ⊆ D ∧
        (∃ xbar ∈ D, F xbar = y ∧ bregmanDist R ξ₀ xbar x₀ ≤ ((σ * ρ ^ 2 : ℝ) : EReal)) ∧
        WeaklyClosedOn F D ∧ TangentialConeOn F L (Metric.closedBall x₀ (2 * ρ)) η Lmax) := rfl

section AssumptionsAPI

variable {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Extract `IsRegPotential` from `InverseProblemAssumptions`. -/
theorem InverseProblemAssumptions.isRegPotential
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) : IsRegPotential R σ := hA.1

/-- Extract positivity of `ρ` from `InverseProblemAssumptions`. -/
theorem InverseProblemAssumptions.rho_pos
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) : 0 < ρ := hA.2.1

/-- Extract `ξ₀ ∈ subdiff R x₀` from `InverseProblemAssumptions`. -/
theorem InverseProblemAssumptions.mem_subdiff_x₀
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) : ξ₀ ∈ subdiff R x₀ := hA.2.2.1

/-- Consequently $x_0 = \nabla \mathcal{R}^*(\xi_0)$. -/
theorem InverseProblemAssumptions.x₀_eq_conjGrad [CompleteSpace X]
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) : x₀ = conjGrad R ξ₀ :=
  (eq_conjGrad_iff_mem_subdiff hA.isRegPotential).mpr hA.mem_subdiff_x₀

/-- Extract $B_{2\rho}(x_0) \subseteq D$ from `InverseProblemAssumptions`. -/
theorem InverseProblemAssumptions.closedBall_two_rho_subset
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    Metric.closedBall x₀ (2 * ρ) ⊆ D := hA.2.2.2.1

/-- Extract existence of an admissible solution $\bar{x}$ with
$D_{\mathcal{R}}^{\xi_0}(\bar{x}, x_0) \le \sigma \rho^2$. -/
theorem InverseProblemAssumptions.exists_admissible_sol
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    ∃ xbar ∈ D, F xbar = y ∧ bregmanDist R ξ₀ xbar x₀ ≤ ((σ * ρ ^ 2 : ℝ) : EReal) := hA.2.2.2.2.1

/-- Extract weak closedness of $F$ on $D$. -/
theorem InverseProblemAssumptions.weaklyClosedOn
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) : WeaklyClosedOn F D :=
  hA.2.2.2.2.2.1

/-- Extract the tangential cone condition on $B_{2\rho}(x_0)$. -/
theorem InverseProblemAssumptions.tangentialConeOn
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    TangentialConeOn F L (Metric.closedBall x₀ (2 * ρ)) η Lmax := hA.2.2.2.2.2.2

/-- Any point $x$ with $D_{\mathcal{R}}^{\xi_0}(x, x_0) \le \sigma \rho^2$ satisfies
$R(x) \ne \top$ and $x \in B_\rho(x_0) \subseteq B_{2\rho}(x_0)$. -/
theorem InverseProblemAssumptions.mem_closedBall_rho_of_bregmanDist_le
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) {x : X}
    (hle : bregmanDist R ξ₀ x x₀ ≤ ((σ * ρ ^ 2 : ℝ) : EReal)) :
    R x ≠ ⊤ ∧ x ∈ Metric.closedBall x₀ ρ := by
  have hx_top := ne_top_of_bregmanDist_le_coe hA.mem_subdiff_x₀ hle
  refine ⟨hx_top, ?_⟩
  have hquad := bregmanDistReal_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ hx_top
  have hreal : bregmanDistReal R ξ₀ x x₀ ≤ σ * ρ ^ 2 := by
    rw [bregmanDistReal_def]
    have hbot : bregmanDist R ξ₀ x x₀ ≠ ⊥ := by
      intro hb
      have h1 := bregmanDist_ge_of_mem_subdiff hA.isRegPotential hA.mem_subdiff_x₀ x
      rw [hb] at h1
      exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
    exact (EReal.toReal_le_toReal hle hbot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
  have hsq : ‖x - x₀‖ ^ 2 ≤ ρ ^ 2 :=
    le_of_mul_le_mul_left (hquad.trans hreal) hA.isRegPotential.sigma_pos
  have hnorm : ‖x - x₀‖ ≤ ρ := by
    nlinarith [norm_nonneg (x - x₀), hA.rho_pos]
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- Convexity of the local solution set $\{x \in B_{2\rho}(x_0) \mid F(x) = y\}$. -/
theorem InverseProblemAssumptions.convex_sol_inter_closedBall
    (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax) :
    Convex ℝ {x ∈ Metric.closedBall x₀ (2 * ρ) | F x = y} := by
  rintro x₁ ⟨hx₁B, hx₁F⟩ x₂ ⟨hx₂B, hx₂F⟩ a b ha hb hab
  refine ⟨convex_closedBall x₀ (2 * ρ) hx₁B hx₂B ha hb hab, ?_⟩
  have hlin12 : ‖L x₁ (x₂ - x₁)‖ ≤ (1 + η) * ‖F x₂ - F x₁‖ :=
    norm_linearization_le_of_tangentialConeOn hA.tangentialConeOn hx₂B hx₁B
  rw [hx₁F, hx₂F, sub_self, norm_zero, mul_zero] at hlin12
  have hker12 : L x₁ (x₂ - x₁) = 0 := norm_le_zero_iff.mp hlin12
  have hcomb_eq : (a • x₁ + b • x₂) - x₁ = b • (x₂ - x₁) := by
    calc (a • x₁ + b • x₂) - x₁ = (a • x₁ + b • x₂) - (a + b) • x₁ := by rw [hab, one_smul]
      _ = b • (x₂ - x₁) := by module
  have hker : L x₁ ((a • x₁ + b • x₂) - x₁) = 0 := by
    rw [hcomb_eq, map_smul, hker12, smul_zero]
  exact (apply_eq_of_sub_mem_ker_of_tangentialConeOn hA.tangentialConeOn
    (convex_closedBall x₀ (2 * ρ) hx₁B hx₂B ha hb hab) hx₁B hker).trans hx₁F

end AssumptionsAPI

end ForwardOperator

attribute [nolint defsWithUnderscore]
  IsRegPotential subdiff bregmanDist bregmanDistReal conjGrad
  WeaklyClosedOn TangentialConeOn InverseProblemAssumptions

end Papers.arxiv_2404_03218
