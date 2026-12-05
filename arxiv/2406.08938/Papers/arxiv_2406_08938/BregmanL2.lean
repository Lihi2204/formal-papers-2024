module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bregman Divergences and Relative Smoothness on Hilbert Spaces and $L^2(\mu)$

Gâteaux gradients, Gâteaux Bregman divergences, the three-point identity and three-point
inequality, relative smoothness and relative convexity characterizations, and $\Gamma_0(H)$
properties on real Hilbert spaces and $L^2(\mu)$.

## Main declarations

* `Papers.«arxiv-2406.08938».gateauxGrad`: Riesz gradient representation of the Gâteaux
  derivative on a real Hilbert space.
* `Papers.«arxiv-2406.08938».gateauxBregmanDiv`: Gâteaux Bregman divergence on a real Hilbert
  space.
* `Papers.«arxiv-2406.08938».gateauxBregmanDiv_three_point`: the three-point identity.
* `Papers.«arxiv-2406.08938».IsRelSmoothOn`, `Papers.«arxiv-2406.08938».IsRelConvexOn`:
  relative $\beta$-smoothness and $\alpha$-convexity.
* `Papers.«arxiv-2406.08938».relSmooth_iff_convexOn`,
  `Papers.«arxiv-2406.08938».relSmooth_iff_grad_le`,
  `Papers.«arxiv-2406.08938».relSmooth_iff_hessian_le`: equivalent characterizations of relative
  smoothness (and dual statements for relative convexity).
* `Papers.«arxiv-2406.08938».gateauxBregmanDiv_three_point_ineq`,
  `Papers.«arxiv-2406.08938».gateauxBregmanDiv_three_point_ineq_segment`: the three-point
  inequality under global convexity and under segment convexity.
* `Papers.«arxiv-2406.08938».inGamma0_of_convexOn_gateaux`: automatic lower semicontinuity and
  $\Gamma_0(H)$ membership for everywhere Gâteaux-differentiable convex real functionals.

## Source correspondence

Read against `arXiv:2406.08938`:
* `main.tex` (`\label{def:bregman_div}`): `gateauxBregmanDiv`,
  `gateauxBregmanDiv_eq_bregmanDivergence`.
* `main.tex` (`\label{def:smoothness_convexity}`): `IsRelSmoothOn`, `IsRelConvexOn`.
* `appendix/background_l2.tex` (L7–28, L32–38): `gateauxGrad`, `gateauxGrad_eq_gradient`,
  `convexOn_iff_gateauxBregmanDiv_nonneg`, `convexOn_iff_gateauxGrad_mono`.
* `appendix/background_l2.tex` (`\label{equivalence:a1}`–`\label{equivalence:a4}`,
  `\label{equivalence:b1}`–`\label{equivalence:b4}`): `relSmooth_iff_convexOn`,
  `relSmooth_iff_grad_le`, `relSmooth_iff_hessian_le`, `relConvex_iff_convexOn`,
  `relConvex_iff_grad_le`, `relConvex_iff_hessian_le`.
* `appendix/add_results.tex` (`\label{lemma:3pt_id}`): `gateauxBregmanDiv_three_point`.
* `appendix/add_results.tex` (`\label{lemma:3pt_ineq}`, `\label{rk:3pt_ineq}`):
  `gateauxBregmanDiv_three_point_ineq`, `gateauxBregmanDiv_three_point_ineq_ereal`,
  `gateauxBregmanDiv_three_point_ineq_segment`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section GateauxGradient

section GateauxConstMul

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma gateauxDifferentiableAt_const_mul {φ : H → ℝ} {x : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ x) :
    GateauxDifferentiableAt ℝ (fun y ↦ c * φ y) x := by
  simpa only [smul_eq_mul] using hφ.const_smul c

private lemma gateauxDeriv_const_mul {φ : H → ℝ} {x : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ x) :
    gateauxDeriv ℝ (fun y ↦ c * φ y) x = c • gateauxDeriv ℝ φ x := by
  simpa only [smul_eq_mul] using gateauxDeriv_const_smul hφ c

end GateauxConstMul

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz representation `∇ φ x ∈ H` of the Gâteaux derivative of `φ : H → ℝ` at `x`. When `φ` is
Fréchet differentiable at `x`, this coincides with `gradient φ x`. -/
def gateauxGrad (φ : H → ℝ) (x : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (gateauxDeriv ℝ φ x)

/-- Definitional formula for `gateauxGrad`. -/
theorem gateauxGrad_def (φ : H → ℝ) (x : H) :
    gateauxGrad φ x = (InnerProductSpace.toDual ℝ H).symm (gateauxDeriv ℝ φ x) :=
  rfl

/-- Inner product with `gateauxGrad φ x` evaluates `gateauxDeriv ℝ φ x`. -/
@[simp]
theorem inner_gateauxGrad_left (φ : H → ℝ) (x v : H) :
    ⟪gateauxGrad φ x, v⟫_ℝ = gateauxDeriv ℝ φ x v := by
  rw [gateauxGrad_def, InnerProductSpace.toDual_symm_apply]

/-- Swapped inner product with `gateauxGrad φ x` evaluates `gateauxDeriv ℝ φ x`. -/
@[simp]
theorem inner_gateauxGrad_right (φ : H → ℝ) (x v : H) :
    ⟪v, gateauxGrad φ x⟫_ℝ = gateauxDeriv ℝ φ x v := by
  rw [real_inner_comm, inner_gateauxGrad_left]

/-- If `φ` has Gâteaux derivative `innerSL ℝ g` at `x`, then `gateauxGrad φ x = g`. -/
theorem gateauxGrad_eq_of_hasGateauxDerivAt {φ : H → ℝ} {g x : H}
    (hφ : HasGateauxDerivAt φ (innerSL ℝ g) x) :
    gateauxGrad φ x = g := by
  rw [gateauxGrad_def, hφ.gateauxDeriv]
  exact (InnerProductSpace.toDual ℝ H).symm_apply_apply g

/-- If `φ` is Gâteaux differentiable at `x`, then `φ` has Gâteaux derivative
`innerSL ℝ (gateauxGrad φ x)` at `x`. -/
theorem hasGateauxDerivAt_innerSL_gateauxGrad {φ : H → ℝ} {x : H}
    (hφ : GateauxDifferentiableAt ℝ φ x) :
    HasGateauxDerivAt φ (innerSL ℝ (gateauxGrad φ x)) x := by
  convert hφ.hasGateauxDerivAt using 1
  ext v
  simp [inner_gateauxGrad_left]

/-- On Fréchet-differentiable points, `gateauxGrad` coincides with `gradient`. -/
theorem gateauxGrad_eq_gradient {φ : H → ℝ} {x : H}
    (hφ : DifferentiableAt ℝ φ x) : gateauxGrad φ x = gradient φ x := by
  rw [gateauxGrad_def, hφ.gateauxDeriv_eq_fderiv, gradient]

/-- Negation rule for `gateauxGrad`. -/
theorem gateauxGrad_neg (φ : H → ℝ) (x : H) :
    gateauxGrad (fun y ↦ -φ y) x = -gateauxGrad φ x := by
  rw [gateauxGrad_def, gateauxDeriv_neg, map_neg, gateauxGrad_def]

/-- Gâteaux gradient of a linear combination `c * φ - ψ`. -/
theorem gateauxGrad_sub_smul {φ ψ : H → ℝ} {x : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ x) (hψ : GateauxDifferentiableAt ℝ ψ x) :
    gateauxGrad (fun y ↦ c * φ y - ψ y) x = c • gateauxGrad φ x - gateauxGrad ψ x := by
  have h1 : GateauxDifferentiableAt ℝ (fun y ↦ c * φ y) x :=
    gateauxDifferentiableAt_const_mul c hφ
  rw [gateauxGrad_def, gateauxDeriv_sub h1 hψ, gateauxDeriv_const_mul c hφ,
    map_sub, map_smul, gateauxGrad_def, gateauxGrad_def]

/-- Gâteaux gradient of a linear combination `ψ - c * φ`. -/
theorem gateauxGrad_sub_mul {φ ψ : H → ℝ} {x : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ x) (hψ : GateauxDifferentiableAt ℝ ψ x) :
    gateauxGrad (fun y ↦ ψ y - c * φ y) x = gateauxGrad ψ x - c • gateauxGrad φ x := by
  have h1 : GateauxDifferentiableAt ℝ (fun y ↦ c * φ y) x :=
    gateauxDifferentiableAt_const_mul c hφ
  rw [gateauxGrad_def, gateauxDeriv_sub hψ h1, gateauxDeriv_const_mul c hφ,
    map_sub, map_smul, gateauxGrad_def, gateauxGrad_def]

/-- Sum rule for `gateauxGrad`. -/
theorem gateauxGrad_add {φ ψ : H → ℝ} {x : H}
    (hφ : GateauxDifferentiableAt ℝ φ x) (hψ : GateauxDifferentiableAt ℝ ψ x) :
    gateauxGrad (fun y ↦ φ y + ψ y) x = gateauxGrad φ x + gateauxGrad ψ x := by
  rw [gateauxGrad_def, gateauxDeriv_add hφ hψ, map_add, gateauxGrad_def, gateauxGrad_def]

/-- Scalar multiplication rule for `gateauxGrad`. -/
theorem gateauxGrad_const_mul {φ : H → ℝ} {x : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ x) :
    gateauxGrad (fun y ↦ c * φ y) x = c • gateauxGrad φ x := by
  rw [gateauxGrad_def, gateauxDeriv_const_mul c hφ, map_smul, gateauxGrad_def]

/-- Fermat's rule for Gâteaux gradients at a local extremum. -/
theorem gateauxGrad_eq_zero_of_isLocalExtr {φ : H → ℝ} {x : H} (h : IsLocalExtr φ x) :
    gateauxGrad φ x = 0 := by
  rw [gateauxGrad_def, h.gateauxDeriv_eq_zero, map_zero]

end GateauxGradient

section GateauxBregmanDiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gâteaux Bregman divergence `D_φ(T, S) = φ T - φ S - ⟪gateauxGrad φ S, T - S⟫_ℝ` on a real
Hilbert space (including `Lp E 2 μ`). When `φ` is Fréchet differentiable at `S`, this agrees with
`bregmanDivergence φ T S`. -/
def gateauxBregmanDiv (φ : H → ℝ) (T S : H) : ℝ :=
  φ T - φ S - ⟪gateauxGrad φ S, T - S⟫_ℝ

/-- Definitional formula of `gateauxBregmanDiv`. -/
theorem gateauxBregmanDiv_def (φ : H → ℝ) (T S : H) :
    gateauxBregmanDiv φ T S = φ T - φ S - ⟪gateauxGrad φ S, T - S⟫_ℝ :=
  rfl

/-- Evaluation of `gateauxBregmanDiv` via `gateauxDeriv`. -/
theorem gateauxBregmanDiv_eq_gateauxDeriv (φ : H → ℝ) (T S : H) :
    gateauxBregmanDiv φ T S = φ T - φ S - gateauxDeriv ℝ φ S (T - S) := by
  rw [gateauxBregmanDiv_def, inner_gateauxGrad_left]

/-- Vanishing on the diagonal for `gateauxBregmanDiv`. -/
@[simp, grind =]
theorem gateauxBregmanDiv_self (φ : H → ℝ) (T : H) : gateauxBregmanDiv φ T T = 0 := by
  simp [gateauxBregmanDiv_def]

/-- On Fréchet-differentiable points, `gateauxBregmanDiv` coincides with `bregmanDivergence`. -/
theorem gateauxBregmanDiv_eq_bregmanDivergence {φ : H → ℝ} {T S : H}
    (hφ : DifferentiableAt ℝ φ S) :
    gateauxBregmanDiv φ T S = bregmanDivergence φ T S := by
  rw [gateauxBregmanDiv_def, bregmanDivergence_def, gateauxGrad_eq_gradient hφ,
    gradient, InnerProductSpace.toDual_symm_apply]

/-- Gâteaux Bregman divergence under `HasGateauxDerivAt`. -/
theorem gateauxBregmanDiv_eq_of_hasGateauxDerivAt {φ : H → ℝ} {g S : H}
    (hφ : HasGateauxDerivAt φ (innerSL ℝ g) S) (T : H) :
    gateauxBregmanDiv φ T S = φ T - φ S - ⟪g, T - S⟫_ℝ := by
  rw [gateauxBregmanDiv_def, gateauxGrad_eq_of_hasGateauxDerivAt hφ]

/-- Additivity of `gateauxBregmanDiv` in the potential. -/
theorem gateauxBregmanDiv_add {φ ψ : H → ℝ} {S : H}
    (hφ : GateauxDifferentiableAt ℝ φ S) (hψ : GateauxDifferentiableAt ℝ ψ S) (T : H) :
    gateauxBregmanDiv (fun x ↦ φ x + ψ x) T S =
      gateauxBregmanDiv φ T S + gateauxBregmanDiv ψ T S := by
  simp only [gateauxBregmanDiv_def, gateauxGrad_add hφ hψ, inner_add_left]
  ring

/-- Scalar homogeneity of `gateauxBregmanDiv`. -/
theorem gateauxBregmanDiv_const_mul {φ : H → ℝ} {S : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ S) (T : H) :
    gateauxBregmanDiv (fun x ↦ c * φ x) T S = c * gateauxBregmanDiv φ T S := by
  simp only [gateauxBregmanDiv_def, gateauxGrad_const_mul c hφ, real_inner_smul_left]
  ring

/-- Difference `c * φ - ψ` for `gateauxBregmanDiv`. -/
theorem gateauxBregmanDiv_sub_mul {φ ψ : H → ℝ} {S : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ S) (hψ : GateauxDifferentiableAt ℝ ψ S) (T : H) :
    gateauxBregmanDiv (fun x ↦ c * φ x - ψ x) T S =
      c * gateauxBregmanDiv φ T S - gateauxBregmanDiv ψ T S := by
  simp only [gateauxBregmanDiv_def, gateauxGrad_sub_smul c hφ hψ, inner_sub_left,
    real_inner_smul_left]
  ring

/-- Difference `ψ - c * φ` for `gateauxBregmanDiv`. -/
theorem gateauxBregmanDiv_sub_mul_right {φ ψ : H → ℝ} {S : H} (c : ℝ)
    (hφ : GateauxDifferentiableAt ℝ φ S) (hψ : GateauxDifferentiableAt ℝ ψ S) (T : H) :
    gateauxBregmanDiv (fun x ↦ ψ x - c * φ x) T S =
      gateauxBregmanDiv ψ T S - c * gateauxBregmanDiv φ T S := by
  simp only [gateauxBregmanDiv_def, gateauxGrad_sub_mul c hφ hψ, inner_sub_left,
    real_inner_smul_left]
  ring

/-- **Three-Point Identity** (`lemma:3pt_id`): for any `φ : H → ℝ` and `S, T, U ∈ H`,
`D_φ(S, U) = D_φ(S, T) + D_φ(T, U) + ⟪∇ φ T - ∇ φ U, S - T⟫_ℝ`. -/
theorem gateauxBregmanDiv_three_point (φ : H → ℝ) (S T U : H) :
    gateauxBregmanDiv φ S U =
      gateauxBregmanDiv φ S T + gateauxBregmanDiv φ T U +
        ⟪gateauxGrad φ T - gateauxGrad φ U, S - T⟫_ℝ := by
  simp only [gateauxBregmanDiv_def, inner_sub_left, inner_sub_right]
  ring

/-- Paper display form of the three-point identity with split inner products. -/
theorem gateauxBregmanDiv_three_point_split (φ : H → ℝ) (S T U : H) :
    gateauxBregmanDiv φ S U =
      gateauxBregmanDiv φ S T + gateauxBregmanDiv φ T U +
        ⟪gateauxGrad φ T, S - T⟫_ℝ - ⟪gateauxGrad φ U, S - T⟫_ℝ := by
  rw [gateauxBregmanDiv_three_point φ S T U, inner_sub_left]
  ring

/-- Symmetrized sum of Bregman divergences. -/
theorem gateauxBregmanDiv_add_symm (φ : H → ℝ) (T S : H) :
    gateauxBregmanDiv φ T S + gateauxBregmanDiv φ S T =
      ⟪gateauxGrad φ T - gateauxGrad φ S, T - S⟫_ℝ := by
  have h := gateauxBregmanDiv_three_point φ T S T
  rw [gateauxBregmanDiv_self, ← neg_sub (gateauxGrad φ T) (gateauxGrad φ S), inner_neg_left] at h
  linarith

end GateauxBregmanDiv

section ConvexityCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- An everywhere Gâteaux-differentiable real functional on a Hilbert space is convex iff its
Gâteaux Bregman divergence is everywhere nonnegative. -/
theorem convexOn_iff_gateauxBregmanDiv_nonneg {φ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T) :
    ConvexOn ℝ Set.univ φ ↔ ∀ T S : H, 0 ≤ gateauxBregmanDiv φ T S := by
  have hg : ∀ T ∈ (Set.univ : Set H),
      HasGateauxDerivWithinAt φ (gateauxDeriv ℝ φ T) Set.univ T :=
    fun T _ ↦ (hφ T).hasGateauxDerivAt.hasGateauxDerivWithinAt Set.univ
  rw [convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_le hg]
  refine ⟨fun h T S ↦ ?_, fun h S _ T _ ↦ ?_⟩
  · have hle := h S (mem_univ S) T (mem_univ T)
    rw [gateauxBregmanDiv_eq_gateauxDeriv]
    linarith
  · have hle := h T S
    rw [gateauxBregmanDiv_eq_gateauxDeriv] at hle
    linarith

/-- An everywhere Gâteaux-differentiable real functional on a Hilbert space is convex iff its
Gâteaux gradient is monotone. -/
theorem convexOn_iff_gateauxGrad_mono {φ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T) :
    ConvexOn ℝ Set.univ φ ↔ ∀ T S : H, 0 ≤ ⟪gateauxGrad φ T - gateauxGrad φ S, T - S⟫_ℝ := by
  have hg : ∀ T ∈ (Set.univ : Set H),
      HasGateauxDerivWithinAt φ (gateauxDeriv ℝ φ T) Set.univ T :=
    fun T _ ↦ (hφ T).hasGateauxDerivAt.hasGateauxDerivWithinAt Set.univ
  rw [convex_univ.convexOn_iff_forall_hasGateauxDerivWithinAt_monotone hg]
  refine ⟨fun h T S ↦ ?_, fun h S _ T _ ↦ ?_⟩
  · have hm := h S (mem_univ S) T (mem_univ T)
    rw [sub_apply, ← inner_gateauxGrad_left, ← inner_gateauxGrad_left,
      ← inner_sub_left] at hm
    exact hm
  · rw [sub_apply, ← inner_gateauxGrad_left, ← inner_gateauxGrad_left,
      ← inner_sub_left]
    exact h T S

/-- Characterization of strict convexity via positive Gâteaux Bregman divergence outside the
diagonal. -/
theorem strictConvexOn_iff_gateauxBregmanDiv_pos {φ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T) :
    StrictConvexOn ℝ Set.univ φ ↔ ∀ T S : H, T ≠ S → 0 < gateauxBregmanDiv φ T S := by
  constructor
  · intro hsc T S hne
    have hconv : ConvexOn ℝ Set.univ φ := hsc.convexOn
    have hge : ∀ u v : H, 0 ≤ gateauxBregmanDiv φ u v :=
      (convexOn_iff_gateauxBregmanDiv_nonneg hφ).1 hconv
    by_contra hle
    have hzero : gateauxBregmanDiv φ T S = 0 := le_antisymm (not_lt.1 hle) (hge T S)
    set M : H := (1 / 2 : ℝ) • S + (1 / 2 : ℝ) • T
    have hlt := hsc.2 (mem_univ S) (mem_univ T) hne.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hsub : M - S = (1 / 2 : ℝ) • (T - S) := by
      simp only [M]; module
    have htan : φ S + (1 / 2 : ℝ) * ⟪gateauxGrad φ S, T - S⟫_ℝ ≤ φ M := by
      have hm := hge M S
      rw [gateauxBregmanDiv_def, hsub, real_inner_smul_right] at hm
      linarith
    rw [gateauxBregmanDiv_def] at hzero
    simp only [smul_eq_mul] at hlt
    linarith
  · intro hpos
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    set z : H := a • x + b • y
    have hzx : z ≠ x := by
      intro heq
      have : b • (y - x) = 0 := by
        calc b • (y - x) = z - (a + b) • x := by simp only [z]; module
          _ = z - x := by rw [hab, one_smul]
          _ = 0 := sub_eq_zero.2 heq
      rcases smul_eq_zero.1 this with hb0 | hyx
      · exact absurd hb0 hb.ne'
      · exact hxy (sub_eq_zero.1 hyx).symm
    have hzy : z ≠ y := by
      intro heq
      have : a • (x - y) = 0 := by
        calc a • (x - y) = z - (a + b) • y := by simp only [z]; module
          _ = z - y := by rw [hab, one_smul]
          _ = 0 := sub_eq_zero.2 heq
      rcases smul_eq_zero.1 this with ha0 | hxy'
      · exact absurd ha0 ha.ne'
      · exact hxy (sub_eq_zero.1 hxy')
    have h1 := hpos x z hzx.symm
    have h2 := hpos y z hzy.symm
    rw [gateauxBregmanDiv_def] at h1 h2
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      calc a • (x - z) + b • (y - z)
          = (a • x + b • y) - (a + b) • z := by module
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    have hlin : a * ⟪gateauxGrad φ z, x - z⟫_ℝ + b * ⟪gateauxGrad φ z, y - z⟫_ℝ = 0 := by
      calc a * ⟪gateauxGrad φ z, x - z⟫_ℝ + b * ⟪gateauxGrad φ z, y - z⟫_ℝ
          = ⟪gateauxGrad φ z, a • (x - z) + b • (y - z)⟫_ℝ := by
            simp only [inner_add_right, real_inner_smul_right]
        _ = 0 := by rw [hcomb, inner_zero_right]
    have h3 : a * φ z + b * φ z < a * φ x + b * φ y := by
      nlinarith [mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 hb]
    have hlhs : a * φ z + b * φ z = φ z := by linear_combination (φ z) * hab
    simpa only [smul_eq_mul, hlhs] using h3

/-- Every everywhere Gâteaux-differentiable convex functional `φ : H → ℝ` is lower
semicontinuous on `H` (as an envelope of continuous affine minorants). -/
theorem lowerSemicontinuous_of_convexOn_gateaux {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T) :
    LowerSemicontinuous φ := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_
  have hle : ∀ T S : H, φ S + ⟪gateauxGrad φ S, T - S⟫_ℝ ≤ φ T := fun T S ↦ by
    have hnn := (convexOn_iff_gateauxBregmanDiv_nonneg hφ).1 hconv T S
    rw [gateauxBregmanDiv_def] at hnn
    linarith
  have hpre : φ ⁻¹' Iic r = ⋂ S : H, {T : H | φ S + ⟪gateauxGrad φ S, T - S⟫_ℝ ≤ r} := by
    ext T
    simp only [mem_preimage, mem_Iic, mem_iInter, mem_ofPred_eq]
    refine ⟨fun hT S ↦ (hle T S).trans hT, fun h ↦ ?_⟩
    simpa only [sub_self, inner_zero_right, add_zero] using h T
  rw [hpre]
  refine isClosed_iInter fun S ↦ isClosed_le ?_ continuous_const
  exact continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))

/-- An everywhere Gâteaux-differentiable convex functional `φ : H → ℝ` belongs to
`VariationalAnalysis.InGamma0` when lifted to `EReal`. -/
theorem inGamma0_of_convexOn_gateaux {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T) :
    VariationalAnalysis.InGamma0 (fun T : H ↦ (φ T : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuous
      (lowerSemicontinuous_of_convexOn_gateaux hconv hφ) EReal.coe_strictMono.monotone
  · rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂
    simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, EReal.coe_le_coe_iff]
    have hc := hconv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith

end ConvexityCharacterization

section RelativeSmoothnessConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Relative `β`-smoothness (`def:smoothness_convexity`): `ψ` is `β`-smooth relative to `φ` on
`s ⊆ H` if `D_ψ(T, S) ≤ β * D_φ(T, S)` for all `T, S ∈ s`. -/
def IsRelSmoothOn (s : Set H) (β : ℝ) (φ ψ : H → ℝ) : Prop :=
  ∀ T ∈ s, ∀ S ∈ s, gateauxBregmanDiv ψ T S ≤ β * gateauxBregmanDiv φ T S

/-- Relative `α`-convexity (`def:smoothness_convexity`): `ψ` is `α`-convex relative to `φ` on
`s ⊆ H` if `α * D_φ(T, S) ≤ D_ψ(T, S)` for all `T, S ∈ s`. -/
def IsRelConvexOn (s : Set H) (α : ℝ) (φ ψ : H → ℝ) : Prop :=
  ∀ T ∈ s, ∀ S ∈ s, α * gateauxBregmanDiv φ T S ≤ gateauxBregmanDiv ψ T S

/-- Unfolding `simp` lemma for `IsRelSmoothOn`. -/
@[simp, grind =]
theorem isRelSmoothOn_iff {s : Set H} {β : ℝ} {φ ψ : H → ℝ} :
    IsRelSmoothOn s β φ ψ ↔
      ∀ T ∈ s, ∀ S ∈ s, gateauxBregmanDiv ψ T S ≤ β * gateauxBregmanDiv φ T S :=
  Iff.rfl

/-- Unfolding `simp` lemma for `IsRelConvexOn`. -/
@[simp, grind =]
theorem isRelConvexOn_iff {s : Set H} {α : ℝ} {φ ψ : H → ℝ} :
    IsRelConvexOn s α φ ψ ↔
      ∀ T ∈ s, ∀ S ∈ s, α * gateauxBregmanDiv φ T S ≤ gateauxBregmanDiv ψ T S :=
  Iff.rfl

/-- Global equivalence `(a1) ↔ (a2)` (`appendix/background_l2.tex`): `ψ` is `β`-smooth relative to
`φ` on `univ` iff `β * φ - ψ` is convex on `univ`. -/
theorem relSmooth_iff_convexOn {β : ℝ} {φ ψ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (hψ : ∀ T : H, GateauxDifferentiableAt ℝ ψ T) :
    IsRelSmoothOn Set.univ β φ ψ ↔ ConvexOn ℝ Set.univ (fun T ↦ β * φ T - ψ T) := by
  have hd : ∀ T : H, GateauxDifferentiableAt ℝ (fun x ↦ β * φ x - ψ x) T :=
    fun T ↦ (gateauxDifferentiableAt_const_mul β (hφ T)).sub (hψ T)
  rw [convexOn_iff_gateauxBregmanDiv_nonneg hd]
  simp only [isRelSmoothOn_iff, mem_univ, true_implies]
  refine ⟨fun h T S ↦ ?_, fun h T S ↦ ?_⟩
  · rw [gateauxBregmanDiv_sub_mul β (hφ S) (hψ S) T]
    linarith [h T S]
  · have h' := h T S
    rw [gateauxBregmanDiv_sub_mul β (hφ S) (hψ S) T] at h'
    linarith

/-- Global equivalence `(a1) ↔ (a4)` (`appendix/background_l2.tex`): `ψ` is `β`-smooth relative to
`φ` iff `⟪∇ ψ T - ∇ ψ S, T - S⟫ ≤ β * ⟪∇ φ T - ∇ φ S, T - S⟫`. -/
theorem relSmooth_iff_grad_le {β : ℝ} {φ ψ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (hψ : ∀ T : H, GateauxDifferentiableAt ℝ ψ T) :
    IsRelSmoothOn Set.univ β φ ψ ↔
      ∀ T S : H, ⟪gateauxGrad ψ T - gateauxGrad ψ S, T - S⟫_ℝ ≤
        β * ⟪gateauxGrad φ T - gateauxGrad φ S, T - S⟫_ℝ := by
  have hd : ∀ T : H, GateauxDifferentiableAt ℝ (fun x ↦ β * φ x - ψ x) T :=
    fun T ↦ (gateauxDifferentiableAt_const_mul β (hφ T)).sub (hψ T)
  rw [relSmooth_iff_convexOn hφ hψ, convexOn_iff_gateauxGrad_mono hd]
  refine ⟨fun h T S ↦ ?_, fun h T S ↦ ?_⟩
  · have h' := h T S
    rw [gateauxGrad_sub_smul β (hφ T) (hψ T), gateauxGrad_sub_smul β (hφ S) (hψ S)] at h'
    simp only [inner_sub_left, real_inner_smul_left] at h' ⊢
    linarith
  · have h' := h T S
    rw [gateauxGrad_sub_smul β (hφ T) (hψ T), gateauxGrad_sub_smul β (hφ S) (hψ S)]
    simp only [inner_sub_left, real_inner_smul_left] at h' ⊢
    linarith

/-- Global equivalence `(b1) ↔ (b2)` (`appendix/background_l2.tex`): `ψ` is `α`-convex relative to
`φ` on `univ` iff `ψ - α * φ` is convex on `univ`. -/
theorem relConvex_iff_convexOn {α : ℝ} {φ ψ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (hψ : ∀ T : H, GateauxDifferentiableAt ℝ ψ T) :
    IsRelConvexOn Set.univ α φ ψ ↔ ConvexOn ℝ Set.univ (fun T ↦ ψ T - α * φ T) := by
  have hd : ∀ T : H, GateauxDifferentiableAt ℝ (fun x ↦ ψ x - α * φ x) T :=
    fun T ↦ (hψ T).sub (gateauxDifferentiableAt_const_mul α (hφ T))
  rw [convexOn_iff_gateauxBregmanDiv_nonneg hd]
  simp only [isRelConvexOn_iff, mem_univ, true_implies]
  refine ⟨fun h T S ↦ ?_, fun h T S ↦ ?_⟩
  · rw [gateauxBregmanDiv_sub_mul_right α (hφ S) (hψ S) T]
    linarith [h T S]
  · have h' := h T S
    rw [gateauxBregmanDiv_sub_mul_right α (hφ S) (hψ S) T] at h'
    linarith

/-- Global equivalence `(b1) ↔ (b4)` (`appendix/background_l2.tex`): `ψ` is `α`-convex relative to
`φ` iff `α * ⟪∇ φ T - ∇ φ S, T - S⟫ ≤ ⟪∇ ψ T - ∇ ψ S, T - S⟫`. -/
theorem relConvex_iff_grad_le {α : ℝ} {φ ψ : H → ℝ}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (hψ : ∀ T : H, GateauxDifferentiableAt ℝ ψ T) :
    IsRelConvexOn Set.univ α φ ψ ↔
      ∀ T S : H, α * ⟪gateauxGrad φ T - gateauxGrad φ S, T - S⟫_ℝ ≤
        ⟪gateauxGrad ψ T - gateauxGrad ψ S, T - S⟫_ℝ := by
  have hd : ∀ T : H, GateauxDifferentiableAt ℝ (fun x ↦ ψ x - α * φ x) T :=
    fun T ↦ (hψ T).sub (gateauxDifferentiableAt_const_mul α (hφ T))
  rw [relConvex_iff_convexOn hφ hψ, convexOn_iff_gateauxGrad_mono hd]
  refine ⟨fun h T S ↦ ?_, fun h T S ↦ ?_⟩
  · have h' := h T S
    rw [gateauxGrad_sub_mul α (hφ T) (hψ T), gateauxGrad_sub_mul α (hφ S) (hψ S)] at h'
    simp only [inner_sub_left, real_inner_smul_left] at h' ⊢
    linarith
  · have h' := h T S
    rw [gateauxGrad_sub_mul α (hφ T) (hψ T), gateauxGrad_sub_mul α (hφ S) (hψ S)]
    simp only [inner_sub_left, real_inner_smul_left] at h' ⊢
    linarith

private lemma line_deriv_inner_gateauxGrad {f : H → ℝ} {Hf : H → H →L[ℝ] H}
    (hf2 : ∀ T : H, HasGateauxDerivAt (gateauxGrad f) (Hf T) T) (t : ℝ) (u v : H) :
    HasDerivAt (fun s : ℝ ↦ ⟪gateauxGrad f (u + s • v), v⟫_ℝ)
      ⟪Hf (u + t • v) v, v⟫_ℝ t := by
  have hline : HasLineDerivAt ℝ (gateauxGrad f) (Hf (u + t • v) v) (u + t • v) v :=
    hf2 (u + t • v) v
  have hshift : HasDerivAt (fun s : ℝ ↦ gateauxGrad f (u + t • v + s • v))
      (Hf (u + t • v) v) 0 := hline
  have hlin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hshift
  simp only [Function.comp_def, innerSL_apply_apply] at hlin
  let shift : ℝ → ℝ := fun x ↦ x - t
  have hsub : HasDerivAt shift 1 t := (hasDerivAt_id t).sub_const t
  have hlin' : HasDerivAt (fun s : ℝ ↦ ⟪v, gateauxGrad f (u + t • v + s • v)⟫_ℝ)
      ⟪v, Hf (u + t • v) v⟫_ℝ (shift t) := by
    rwa [show shift t = 0 by simp [shift]]
  have hdiff := hlin'.comp t hsub
  simp only [Function.comp_def, shift, mul_one] at hdiff
  convert hdiff using 1
  · ext s
    rw [real_inner_comm, show u + s • v = u + t • v + (s - t) • v by module]
  · rw [real_inner_comm]

/-- Second-order equivalence `(a1) ↔ (a3)` (`appendix/background_l2.tex`): if `∇ φ` and `∇ ψ` are
Gâteaux differentiable with operators `Hφ, Hψ : H → H →L[ℝ] H`, then `ψ` is `β`-smooth relative to
`φ` iff `⟪Hψ T S, S⟫ ≤ β * ⟪Hφ T S, S⟫` for all `T, S ∈ H`. -/
theorem relSmooth_iff_hessian_le {β : ℝ} {φ ψ : H → ℝ} {Hφ Hψ : H → H →L[ℝ] H}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (hψ : ∀ T : H, GateauxDifferentiableAt ℝ ψ T)
    (hφ2 : ∀ T : H, HasGateauxDerivAt (gateauxGrad φ) (Hφ T) T)
    (hψ2 : ∀ T : H, HasGateauxDerivAt (gateauxGrad ψ) (Hψ T) T) :
    IsRelSmoothOn Set.univ β φ ψ ↔
      ∀ T S : H, ⟪Hψ T S, S⟫_ℝ ≤ β * ⟪Hφ T S, S⟫_ℝ := by
  rw [relSmooth_iff_grad_le hφ hψ]
  constructor
  · intro hmono T S
    let g : ℝ → ℝ := fun s ↦
      β * ⟪gateauxGrad φ (T + s • S), S⟫_ℝ - ⟪gateauxGrad ψ (T + s • S), S⟫_ℝ
    have hg := ((line_deriv_inner_gateauxGrad hφ2 0 T S).const_mul β).sub
      (line_deriv_inner_gateauxGrad hψ2 0 T S)
    rw [zero_smul, add_zero] at hg
    have hnonneg : ∀ s > 0, 0 ≤ s⁻¹ * (g s - g 0) := fun s hs ↦ by
      have hm := hmono (T + s • S) T
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
        inner_sub_left] at hm
      have hdiff : 0 ≤ s * (g s - g 0) := by
        dsimp only [g]
        simp only [zero_smul, add_zero]
        linarith
      exact mul_nonneg (inv_nonneg.2 hs.le) (nonneg_of_mul_nonneg_right hdiff hs)
    have hslope := hg.tendsto_slope_zero_right
    have hlim : 0 ≤ β * ⟪Hφ T S, S⟫_ℝ - ⟪Hψ T S, S⟫_ℝ :=
      ge_of_tendsto hslope (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simpa only [slope_def_field, sub_zero, zero_add, div_eq_inv_mul, smul_eq_mul,
          g, Pi.sub_apply] using hnonneg s hs)
    linarith
  · intro hhess T S
    set v : H := T - S
    let g : ℝ → ℝ := fun s ↦
      β * ⟪gateauxGrad φ (S + s • v), v⟫_ℝ - ⟪gateauxGrad ψ (S + s • v), v⟫_ℝ
    have hg (s : ℝ) := ((line_deriv_inner_gateauxGrad hφ2 s S v).const_mul β).sub
      (line_deriv_inner_gateauxGrad hψ2 s S v)
    have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg s).hasDerivWithinAt)
      (fun s _ ↦ by linarith [hhess (S + s • v) v])
    have h01 := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    change g 0 ≤ g 1 at h01
    dsimp only [g] at h01
    simp only [zero_smul, add_zero, one_smul, v, add_sub_cancel, inner_sub_left] at h01 ⊢
    linarith

/-- Second-order equivalence `(b1) ↔ (b3)` (`appendix/background_l2.tex`): if `∇ φ` and `∇ ψ` are
Gâteaux differentiable with operators `Hφ, Hψ : H → H →L[ℝ] H`, then `ψ` is `α`-convex relative to
`φ` iff `α * ⟪Hφ T S, S⟫ ≤ ⟪Hψ T S, S⟫` for all `T, S ∈ H`. -/
theorem relConvex_iff_hessian_le {α : ℝ} {φ ψ : H → ℝ} {Hφ Hψ : H → H →L[ℝ] H}
    (hφ : ∀ T : H, GateauxDifferentiableAt ℝ φ T)
    (hψ : ∀ T : H, GateauxDifferentiableAt ℝ ψ T)
    (hφ2 : ∀ T : H, HasGateauxDerivAt (gateauxGrad φ) (Hφ T) T)
    (hψ2 : ∀ T : H, HasGateauxDerivAt (gateauxGrad ψ) (Hψ T) T) :
    IsRelConvexOn Set.univ α φ ψ ↔
      ∀ T S : H, α * ⟪Hφ T S, S⟫_ℝ ≤ ⟪Hψ T S, S⟫_ℝ := by
  have hneg : ∀ T : H, GateauxDifferentiableAt ℝ (-ψ) T := fun T ↦ (hψ T).neg
  have hneg_grad : gateauxGrad (-ψ) = -gateauxGrad ψ := by
    ext x
    change gateauxGrad (fun y ↦ -ψ y) x = -(gateauxGrad ψ x)
    exact gateauxGrad_neg ψ x
  have hneg2 : ∀ T : H, HasGateauxDerivAt (gateauxGrad (-ψ)) (-Hψ T) T := fun T v ↦ by
    rw [hneg_grad]
    exact (hψ2 T v).neg
  have hsym := relSmooth_iff_hessian_le (β := -α) hφ hneg hφ2 hneg2
  have hconv : IsRelConvexOn Set.univ α φ ψ ↔ IsRelSmoothOn Set.univ (-α) φ (-ψ) := by
    simp only [isRelConvexOn_iff, isRelSmoothOn_iff, gateauxBregmanDiv_def, Pi.neg_apply,
      hneg_grad]
    refine ⟨fun h T hT S hS ↦ ?_, fun h T hT S hS ↦ ?_⟩
    · rw [inner_neg_left]; linarith [h T hT S hS]
    · have h' := h T hT S hS; rw [inner_neg_left] at h'; linarith
  rw [hconv, hsym]
  simp only [neg_apply, inner_neg_left]
  refine ⟨fun h T S ↦ by linarith [h T S], fun h T S ↦ by linarith [h T S]⟩

end RelativeSmoothnessConvexity

section ThreePointInequality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_slope_gateauxBregmanDiv {φ : H → ℝ} {T₀ TStar T : H}
    (hφ : GateauxDifferentiableAt ℝ φ TStar) :
    Tendsto (fun t : ℝ ↦
      (gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ -
        gateauxBregmanDiv φ TStar T₀) / t) (𝓝[>] 0)
      (𝓝 ⟪gateauxGrad φ TStar - gateauxGrad φ T₀, T - TStar⟫_ℝ) := by
  have hline : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (TStar + t • (T - TStar)) - φ TStar))
      (𝓝[>] 0) (𝓝 ⟪gateauxGrad φ TStar, T - TStar⟫_ℝ) := by
    have ht := (hasLineDerivAt_iff_tendsto_slope_zero.mp
      (hφ.hasGateauxDerivAt (T - TStar))).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    simpa only [smul_eq_mul, inner_gateauxGrad_left] using ht
  have hsub := hline.sub_const ⟪gateauxGrad φ T₀, T - TStar⟫_ℝ
  rw [← inner_sub_left] at hsub
  refine hsub.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hin : ⟪gateauxGrad φ T₀, TStar + t • (T - TStar) - T₀⟫_ℝ -
      ⟪gateauxGrad φ T₀, TStar - T₀⟫_ℝ = t * ⟪gateauxGrad φ T₀, T - TStar⟫_ℝ := by
    rw [← inner_sub_right, show TStar + t • (T - TStar) - T₀ - (TStar - T₀) =
      t • (T - TStar) by module, real_inner_smul_right]
  have heq : gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ - gateauxBregmanDiv φ TStar T₀ =
      φ (TStar + t • (T - TStar)) - φ TStar - t * ⟪gateauxGrad φ T₀, T - TStar⟫_ℝ := by
    simp only [gateauxBregmanDiv_def]
    linarith
  dsimp only
  rw [heq]
  field_simp

/-- Directional-derivative optimality + Three-Point Inequality along a single segment
(`appendix/add_results.tex`, `\label{rk:3pt_ineq}`): if `φ` is Gâteaux differentiable at `TStar`,
`TStar` minimizes `T ↦ gateauxBregmanDiv φ T T₀ + ψ T` over `Set.univ`, and `ψ : H → ℝ` is convex
along `(1 - t) • TStar + t • T` (`t ∈ [0, 1]`), then
`ψ TStar + gateauxBregmanDiv φ TStar T₀ + gateauxBregmanDiv φ T TStar ≤
  ψ T + gateauxBregmanDiv φ T T₀`. -/
theorem gateauxBregmanDiv_three_point_ineq_segment {φ ψ : H → ℝ} {T₀ TStar T : H}
    (hφ : GateauxDifferentiableAt ℝ φ TStar)
    (hmin : IsMinOn (fun U ↦ gateauxBregmanDiv φ U T₀ + ψ U) Set.univ TStar)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ψ ((1 - t) • TStar + t • T) ≤ (1 - t) * ψ TStar + t * ψ T) :
    ψ TStar + gateauxBregmanDiv φ TStar T₀ + gateauxBregmanDiv φ T TStar ≤
      ψ T + gateauxBregmanDiv φ T T₀ := by
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ (gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ -
        gateauxBregmanDiv φ TStar T₀) / t + (ψ T - ψ TStar) := fun t ht ↦ by
    have hconv_eq : TStar + t • (T - TStar) = (1 - t) • TStar + t • T := by module
    have hopt : gateauxBregmanDiv φ TStar T₀ + ψ TStar ≤
        gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ + ψ (TStar + t • (T - TStar)) :=
      hmin (mem_univ _)
    have hψ_le := hseg t (Ioo_subset_Icc_self ht)
    rw [← hconv_eq] at hψ_le
    have hm : 0 ≤ (gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ -
        gateauxBregmanDiv φ TStar T₀) + t * (ψ T - ψ TStar) := by linarith
    have hdiv := div_nonneg hm ht.1.le
    simpa [add_div, mul_div_cancel_left₀ _ ht.1.ne'] using hdiv
  have hlim := (tendsto_slope_gateauxBregmanDiv (T₀ := T₀) (T := T) hφ).add
    (tendsto_const_nhds (x := ψ T - ψ TStar))
  have hineq : 0 ≤ ⟪gateauxGrad φ TStar - gateauxGrad φ T₀, T - TStar⟫_ℝ + (ψ T - ψ TStar) :=
    ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hnonneg)
  linarith [gateauxBregmanDiv_three_point φ T TStar T₀]

/-- **Three-Point Inequality** (`lemma:3pt_ineq`): for Gâteaux-differentiable `φ : H → ℝ`,
convex `ψ : H → ℝ`, and `TStar = argmin_T (D_φ(T, T₀) + ψ T)`,
`ψ TStar + D_φ(TStar, T₀) + D_φ(T, TStar) ≤ ψ T + D_φ(T, T₀)` for all `T ∈ H`. -/
theorem gateauxBregmanDiv_three_point_ineq {φ ψ : H → ℝ} {T₀ TStar : H}
    (hφ : GateauxDifferentiableAt ℝ φ TStar)
    (hψ : ConvexOn ℝ Set.univ ψ)
    (hmin : IsMinOn (fun U ↦ gateauxBregmanDiv φ U T₀ + ψ U) Set.univ TStar)
    (T : H) :
    ψ TStar + gateauxBregmanDiv φ TStar T₀ + gateauxBregmanDiv φ T TStar ≤
      ψ T + gateauxBregmanDiv φ T T₀ :=
  gateauxBregmanDiv_three_point_ineq_segment hφ hmin fun t ht ↦ by
    simpa [smul_eq_mul] using
      hψ.2 (mem_univ TStar) (mem_univ T) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- Three-Point Inequality for an extended-real-valued functional `ψ : H → EReal` (covering
e.g. negative entropy `H(T_# μ) ∈ ℝ ∪ {+∞}`), assuming only segment convexity of `ψ` from `TStar`
to `T`. -/
theorem gateauxBregmanDiv_three_point_ineq_ereal_segment {φ : H → ℝ} {ψ : H → EReal}
    {T₀ TStar T : H}
    (hφ : GateauxDifferentiableAt ℝ φ TStar)
    (hbot : ψ TStar ≠ ⊥) (htop : ψ TStar ≠ ⊤)
    (hmin : IsMinOn (fun U ↦ (gateauxBregmanDiv φ U T₀ : EReal) + ψ U) Set.univ TStar)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ψ ((1 - t) • TStar + t • T) ≤ ((1 - t : ℝ) : EReal) * ψ TStar + (t : EReal) * ψ T) :
    ψ TStar + (gateauxBregmanDiv φ TStar T₀ : EReal) + (gateauxBregmanDiv φ T TStar : EReal) ≤
      ψ T + (gateauxBregmanDiv φ T T₀ : EReal) := by
  rcases eq_or_ne (ψ T) ⊤ with hTtop | hTntop
  · rw [hTtop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  rcases eq_or_ne (ψ T) ⊥ with hTbot | hTnbot
  · have hminT : (gateauxBregmanDiv φ TStar T₀ : EReal) + ψ TStar ≤
        (gateauxBregmanDiv φ T T₀ : EReal) + ψ T := hmin (mem_univ T)
    rw [hTbot, EReal.add_bot, le_bot_iff,
      ← EReal.coe_toReal htop hbot, ← EReal.coe_add] at hminT
    exact absurd hminT (EReal.coe_ne_bot _)
  set a₀ : ℝ := (ψ TStar).toReal
  set a₁ : ℝ := (ψ T).toReal
  have ha₀ : ψ TStar = (a₀ : EReal) := (EReal.coe_toReal htop hbot).symm
  have ha₁ : ψ T = (a₁ : EReal) := (EReal.coe_toReal hTntop hTnbot).symm
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ (gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ -
        gateauxBregmanDiv φ TStar T₀) / t + (a₁ - a₀) := fun t ht ↦ by
    have hconv_eq : TStar + t • (T - TStar) = (1 - t) • TStar + t • T := by module
    have hopt : (gateauxBregmanDiv φ TStar T₀ : EReal) + ψ TStar ≤
        (gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ : EReal) +
          ψ (TStar + t • (T - TStar)) := hmin (mem_univ _)
    have hψ_le := hseg t (Ioo_subset_Icc_self ht)
    rw [← hconv_eq, ha₀, ha₁, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hψ_le
    have htot := hopt.trans (add_le_add le_rfl hψ_le)
    rw [ha₀, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at htot
    have hm : 0 ≤ (gateauxBregmanDiv φ (TStar + t • (T - TStar)) T₀ -
        gateauxBregmanDiv φ TStar T₀) + t * (a₁ - a₀) := by linarith
    have hdiv := div_nonneg hm ht.1.le
    simpa [add_div, mul_div_cancel_left₀ _ ht.1.ne'] using hdiv
  have hlim := (tendsto_slope_gateauxBregmanDiv (T₀ := T₀) (T := T) hφ).add
    (tendsto_const_nhds (x := a₁ - a₀))
  have hineq : 0 ≤ ⟪gateauxGrad φ TStar - gateauxGrad φ T₀, T - TStar⟫_ℝ + (a₁ - a₀) :=
    ge_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hnonneg)
  rw [ha₀, ha₁, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [gateauxBregmanDiv_three_point φ T TStar T₀]

end ThreePointInequality

end Papers.arxiv_2406_08938
