module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Ngoc Hai, Le Dung Muu, Nguyen Van
   Quy, "A bilevel optimization based algorithm for solving a class of price equilibrium models",
   arXiv:2412.18114, https://arxiv.org/abs/2412.18114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_18114/README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Preliminaries on Convexity, Cocoercivity, and Recursive Sequences

This module formalizes Section 2 of Nguyen Ngoc Hai, Le Dung Muu, and Nguyen Van Quy,
*A bilevel optimization based algorithm for solving a class of price equilibrium models*
(`arXiv:2412.18114`), establishing the convex-analytic, operator-theoretic, and
recursive-sequence foundations required for the bilevel equilibrium algorithm:

1. **Subdifferentials and first-order strong convexity**: definition of the convex subdifferential
   `subdifferential`, coincidence with `{∇f(x)}` for differentiable convex functions, and
   first-order quadratic tangent and strong-monotonicity characterizations on convex sets.
2. **Subset cocoercivity (inverse-strong monotonicity)**: `IsCocoerciveOn C β T`, Lipschitz
   continuity with constant `1 / β`, monotonicity, negation, and cocoercivity of operator
   differences `S - D` with modulus `(1 / 2) * min μ_c μ_t`.
3. **Convergence of perturbed contractive sequences (Xu's lemma)**: `xu_sequence_tendsto_zero`,
   showing `α k → 0` when `α (k + 1) ≤ (1 - λ k) * α k + λ k * δ k + σ k` with `0 < λ k < 1`,
   `∑ λ k = +∞`, `limsup δ k ≤ 0`, and `∑ |σ k| < +∞`.
4. **Demiclosedness of `I - T` for nonexpansive maps**: `demiclosed_sub_of_nonexpansive`, showing
   `x - T x = u` whenever `x k → x` in a closed subset `C` of a normed/Hilbert space and
   `x k - T (x k) → u`.
5. **Gradient-step contraction bound**: `norm_sub_inv_smul_grad_sq_le` and
   `norm_sub_smul_grad_sq_le` for `β`-strongly convex differentiable functions with `L`-Lipschitz
   gradients.

## Main declarations

- `Papers.arxiv_2412_18114.subdifferential`,
  `Papers.arxiv_2412_18114.subdifferential_eq_singleton_of_convexOn`.
- `Papers.arxiv_2412_18114.IsCocoerciveOn`,
  `Papers.arxiv_2412_18114.IsCocoerciveOn.isMonotoneOperatorOn`,
  `Papers.arxiv_2412_18114.IsCocoerciveOn.norm_sub_le`,
  `Papers.arxiv_2412_18114.IsCocoerciveOn.neg_norm_sub_le`,
  `Papers.arxiv_2412_18114.IsCocoerciveOn.sub`.
- `Papers.arxiv_2412_18114.strongConvexOn_tangent_le_of_hasGradientAt`,
  `Papers.arxiv_2412_18114.strongConvexOn_inner_sub_le_of_hasGradientAt`,
  `Papers.arxiv_2412_18114.convexOn_tangent_le_of_hasGradientAt`.
- `Papers.arxiv_2412_18114.xu_sequence_tendsto_zero`.
- `Papers.arxiv_2412_18114.demiclosed_sub_of_nonexpansive`.
- `Papers.arxiv_2412_18114.norm_sub_inv_smul_grad_sq_le`,
  `Papers.arxiv_2412_18114.norm_sub_smul_grad_sq_le`.

## Source correspondence

- `main.tex` (Section 2, lines 101–167):
  - Subdifferential (lines 113–115): `subdifferential`, `subdifferential_eq_singleton_of_convexOn`.
  - Cocoercivity (lines 137–138): `IsCocoerciveOn`, `IsCocoerciveOn.isMonotoneOperatorOn`,
    `IsCocoerciveOn.norm_sub_le`, `IsCocoerciveOn.neg_norm_sub_le`, `IsCocoerciveOn.sub`.
  - `\label{M1aa}` (Lemma 2.1, lines 145–156): `xu_sequence_tendsto_zero`.
  - `\label{M1a}` (Lemma 2.2, lines 158–161): `demiclosed_sub_of_nonexpansive`.
  - `\label{M1b}` (Lemma 2.3, lines 163–167): `norm_sub_inv_smul_grad_sq_le`,
    `norm_sub_smul_grad_sq_le`.

## Formalization Notes

- In `main.tex:110`, the definition of strong convexity omits the
  factor `λ * (1 - λ)` in front of `γ * ‖x - y‖ ^ 2`; we use Mathlib's `StrongConvexOn C β f`
  (with `(β / 2) * a * b * ‖x - y‖ ^ 2`), matching Lemma 2.3 and Section 4.
- In `main.tex:163`, Lemma 2.3 states "`L`-Lipschitz on `C`" for
  `φ` rather than its gradient `∇φ`; we require `L`-Lipschitz continuity of `∇φ` on `C`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2412_18114

section SubdifferentialAndConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The convex subdifferential `∂f(x)` of a function `f : E → ℝ` at `x : E`, consisting of all
vectors `u : E` satisfying `⟪u, y - x⟫_ℝ + f x ≤ f y` for every `y : E`. -/
def subdifferential (f : E → ℝ) (x : E) : Set E :=
  {u : E | ∀ y : E, inner ℝ u (y - x) + f x ≤ f y}

/-- Definitional unfolding of `subdifferential`. -/
lemma subdifferential_def (f : E → ℝ) (x : E) :
    subdifferential f x = {u : E | ∀ y : E, inner ℝ u (y - x) + f x ≤ f y} :=
  rfl

/-- Membership characterization for `subdifferential`. -/
@[simp]
lemma mem_subdifferential_iff {f : E → ℝ} {x u : E} :
    u ∈ subdifferential f x ↔ ∀ y : E, inner ℝ u (y - x) + f x ≤ f y :=
  Iff.rfl

/-- First-order quadratic tangent inequality for a `β`-strongly convex function `f` on a convex
set `C` with gradient `g x` at each `x ∈ C`. -/
theorem strongConvexOn_tangent_le_of_hasGradientAt [CompleteSpace E] {C : Set E} {β : ℝ}
    {f : E → ℝ} {g : E → E} (hf : StrongConvexOn C β f)
    (hg : ∀ x ∈ C, HasGradientAt f (g x) x) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f x + inner ℝ (g x) (y - x) + β / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hfd := hasGradientAt_iff_hasFDerivAt.mp (hg x hx)
  have hslope : Tendsto (slope (fun t : ℝ ↦ f (x + t • (y - x))) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (g x) (y - x))) := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hfd0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g x))
        (x + (0 : ℝ) • (y - x)) := by
      simpa using hfd
    have hd := (hfd0.comp 0 hpath.hasFDerivAt).hasDerivAt
    simp only [Function.comp_def, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      InnerProductSpace.toDual_apply_apply] at hd
    exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hrhs_lim : Tendsto (fun t : ℝ ↦ f y - f x - β / 2 * (1 - t) * ‖y - x‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (f y - f x - β / 2 * ‖y - x‖ ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦ f y - f x - β / 2 * (1 - t) * ‖y - x‖ ^ 2) := by
      fun_prop
    have hlim0 : Tendsto (fun t : ℝ ↦ f y - f x - β / 2 * (1 - t) * ‖y - x‖ ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (f y - f x - β / 2 * (1 - 0) * ‖y - x‖ ^ 2)) :=
      hcont.continuousAt.tendsto
    simpa using hlim0.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ ↦ f (x + s • (y - x))) 0 t ≤
        f y - f x - β / 2 * (1 - t) * ‖y - x‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht0 ht1
    have htpos : 0 < t := Set.mem_Ioi.mp ht0
    have htlt1 : t < 1 := Set.mem_Iio.mp ht1
    have hcomb : (1 - t) • x + t • y = x + t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hsc := hf.2 hx hy (sub_nonneg.mpr htlt1.le) htpos.le (sub_add_cancel 1 t)
    rw [hcomb, smul_eq_mul, smul_eq_mul, norm_sub_rev x y] at hsc
    rw [slope_def_field, sub_zero, zero_smul, add_zero, div_le_iff₀ htpos]
    linarith
  have hlim_le := le_of_tendsto_of_tendsto hslope hrhs_lim hle
  linarith

/-- First-order strong monotonicity of the gradient of a `β`-strongly convex function `f` on a
convex set `C`. -/
theorem strongConvexOn_inner_sub_le_of_hasGradientAt [CompleteSpace E] {C : Set E} {β : ℝ}
    {f : E → ℝ} {g : E → E} (hf : StrongConvexOn C β f)
    (hg : ∀ x ∈ C, HasGradientAt f (g x) x) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    β * ‖x - y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y) := by
  have h1 := strongConvexOn_tangent_le_of_hasGradientAt hf hg hx hy
  have h2 := strongConvexOn_tangent_le_of_hasGradientAt hf hg hy hx
  rw [norm_sub_rev y x] at h1
  rw [show y - x = -(x - y) by abel, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

/-- First-order supporting-hyperplane inequality for a convex function `f` on a convex set `C`
with gradient `g x` at each `x ∈ C`. -/
theorem convexOn_tangent_le_of_hasGradientAt [CompleteSpace E] {C : Set E}
    {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ C f)
    (hg : ∀ x ∈ C, HasGradientAt f (g x) x) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f x + inner ℝ (g x) (y - x) ≤ f y := by
  have h := strongConvexOn_tangent_le_of_hasGradientAt (strongConvexOn_zero.mpr hf) hg hx hy
  linarith

/-- If `f : E → ℝ` is convex on `Set.univ` and has gradient `g x` at `x`, then `∂f(x) = {g x}`. -/
theorem subdifferential_eq_singleton_of_convexOn [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x : E, HasGradientAt f (g x) x) (x : E) :
    subdifferential f x = {g x} := by
  ext u
  simp only [mem_subdifferential_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun hux y ↦ ?_⟩
  · have htan : ∀ z : E, inner ℝ (u - g x) (z - x) ≤ 0 := by
      intro z
      have hfd := hasGradientAt_iff_hasFDerivAt.mp (hg x)
      have hslope : Tendsto (slope (fun t : ℝ ↦ f (x + t • (z - x))) 0)
          (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (g x) (z - x))) := by
        have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (z - x)) (z - x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
        have hfd0 : HasFDerivAt f (InnerProductSpace.toDual ℝ E (g x))
            (x + (0 : ℝ) • (z - x)) := by
          simpa using hfd
        have hd := (hfd0.comp 0 hpath.hasFDerivAt).hasDerivAt
        simp only [Function.comp_def, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul,
          InnerProductSpace.toDual_apply_apply] at hd
        exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
          (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          inner ℝ u (z - x) ≤ slope (fun s : ℝ ↦ f (x + s • (z - x))) 0 t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        have hzt := hu (x + t • (z - x))
        rw [add_sub_cancel_left, real_inner_smul_right] at hzt
        rw [slope_def_field, sub_zero, zero_smul, add_zero, le_div_iff₀ htpos]
        linarith
      have hugh := ge_of_tendsto hslope hle
      rw [inner_sub_left]
      linarith
    have hself : inner ℝ (u - g x) (u - g x) ≤ 0 := by
      simpa using htan (x + (u - g x))
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hself)
  · subst hux
    have h := convexOn_tangent_le_of_hasGradientAt hf (fun z _ ↦ hg z)
      (Set.mem_univ x) (Set.mem_univ y)
    linarith

end SubdifferentialAndConvexity

section Cocoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `T : E → E` is `β`-cocoercive (inverse-strongly monotone with modulus `β`) on a
subset `C : Set E` if `β * ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ` for all `x, y ∈ C`. -/
def IsCocoerciveOn (C : Set E) (β : ℝ) (T : E → E) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, β * ‖T x - T y‖ ^ 2 ≤ inner ℝ (T x - T y) (x - y)

/-- Definitional unfolding of `IsCocoerciveOn`. -/
lemma isCocoerciveOn_def (C : Set E) (β : ℝ) (T : E → E) :
    IsCocoerciveOn C β T =
      (∀ x ∈ C, ∀ y ∈ C, β * ‖T x - T y‖ ^ 2 ≤ inner ℝ (T x - T y) (x - y)) :=
  rfl

/-- Logical equivalence unfolding `IsCocoerciveOn`. -/
@[simp]
lemma isCocoerciveOn_iff {C : Set E} {β : ℝ} {T : E → E} :
    IsCocoerciveOn C β T ↔
      ∀ x ∈ C, ∀ y ∈ C, β * ‖T x - T y‖ ^ 2 ≤ inner ℝ (T x - T y) (x - y) :=
  Iff.rfl

/-- Every `β`-cocoercive operator on `C` with `0 ≤ β` is monotone on `C`. -/
theorem IsCocoerciveOn.isMonotoneOperatorOn {C : Set E} {β : ℝ} {T : E → E}
    (hT : IsCocoerciveOn C β T) (hβ : 0 ≤ β) : GameTheory.IsMonotoneOperatorOn C T :=
  fun x hx y hy ↦ (mul_nonneg hβ (sq_nonneg _)).trans (hT x hx y hy)

/-- Every `β`-cocoercive operator on `C` with `0 < β` is `(1 / β)`-Lipschitz on `C`. -/
theorem IsCocoerciveOn.norm_sub_le {C : Set E} {β : ℝ} {T : E → E}
    (hT : IsCocoerciveOn C β T) (hβ : 0 < β) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖T x - T y‖ ≤ (1 / β) * ‖x - y‖ := by
  rcases eq_or_ne (T x) (T y) with hxy | hne
  · rw [hxy, sub_self, norm_zero]
    positivity
  · have hd : 0 < ‖T x - T y‖ := norm_sub_pos_iff.mpr hne
    have h1 : β * ‖T x - T y‖ ^ 2 ≤ ‖T x - T y‖ * ‖x - y‖ :=
      (hT x hx y hy).trans (real_inner_le_norm _ _)
    have h2 : β * ‖T x - T y‖ ≤ ‖x - y‖ := by
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ, mul_comm]
    exact h2

/-- If `-D` is `μ_t`-cocoercive on `C`, then `D` is `(1 / μ_t)`-Lipschitz on `C`. -/
theorem IsCocoerciveOn.neg_norm_sub_le {C : Set E} {μ_t : ℝ} {D : E → E}
    (hD : IsCocoerciveOn C μ_t (fun p ↦ -D p)) (hμ : 0 < μ_t) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : ‖D x - D y‖ ≤ (1 / μ_t) * ‖x - y‖ := by
  have h := hD.norm_sub_le hμ hx hy
  have heq : ‖-D x - -D y‖ = ‖D x - D y‖ := by
    rw [show -D x - -D y = -(D x - D y) by abel, norm_neg]
  rwa [heq] at h

/-- If `S` is `μ_c`-cocoercive and `-D` is `μ_t`-cocoercive on `C` (`0 ≤ μ_c`, `0 ≤ μ_t`), then
`F := S - D` is `(1 / 2) * min μ_c μ_t`-cocoercive on `C`. -/
theorem IsCocoerciveOn.sub {C : Set E} {μ_c μ_t : ℝ} {S D : E → E}
    (hS : IsCocoerciveOn C μ_c S) (hD : IsCocoerciveOn C μ_t (fun p ↦ -D p))
    (hμc : 0 ≤ μ_c) (hμt : 0 ≤ μ_t) :
    IsCocoerciveOn C ((1 / 2) * min μ_c μ_t) (fun p ↦ S p - D p) := by
  intro x hx y hy
  set μ := min μ_c μ_t
  have hμ : 0 ≤ μ := le_min hμc hμt
  have h1 : μ * ‖S x - S y‖ ^ 2 ≤ inner ℝ (S x - S y) (x - y) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hS x hx y hy)
  have h2 : μ * ‖D x - D y‖ ^ 2 ≤ inner ℝ (-D x - -D y) (x - y) := by
    have hDxy := hD x hx y hy
    have heq : ‖-D x - -D y‖ = ‖D x - D y‖ := by
      rw [show -D x - -D y = -(D x - D y) by abel, norm_neg]
    rw [heq] at hDxy
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hDxy
  have hnorm : ‖(S x - D x) - (S y - D y)‖ ^ 2 ≤
      2 * (‖S x - S y‖ ^ 2 + ‖D x - D y‖ ^ 2) := by
    have htri : ‖(S x - D x) - (S y - D y)‖ ≤ ‖S x - S y‖ + ‖D x - D y‖ := by
      rw [show (S x - D x) - (S y - D y) = (S x - S y) - (D x - D y) by abel]
      exact _root_.norm_sub_le (S x - S y) (D x - D y)
    have hsq1 : ‖(S x - D x) - (S y - D y)‖ ^ 2 ≤ (‖S x - S y‖ + ‖D x - D y‖) ^ 2 := by
      nlinarith [norm_nonneg ((S x - D x) - (S y - D y)), norm_nonneg (S x - S y),
        norm_nonneg (D x - D y)]
    have hsq2 : (‖S x - S y‖ + ‖D x - D y‖) ^ 2 ≤ 2 * (‖S x - S y‖ ^ 2 + ‖D x - D y‖ ^ 2) := by
      nlinarith [sq_nonneg (‖S x - S y‖ - ‖D x - D y‖)]
    exact hsq1.trans hsq2
  have hinner : inner ℝ ((S x - D x) - (S y - D y)) (x - y) =
      inner ℝ (S x - S y) (x - y) + inner ℝ (-D x - -D y) (x - y) := by
    rw [show (S x - D x) - (S y - D y) = (S x - S y) + (-D x - -D y) by abel, inner_add_left]
  calc (1 / 2) * min μ_c μ_t * ‖(S x - D x) - (S y - D y)‖ ^ 2
      ≤ (1 / 2) * μ * (2 * (‖S x - S y‖ ^ 2 + ‖D x - D y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = μ * ‖S x - S y‖ ^ 2 + μ * ‖D x - D y‖ ^ 2 := by ring
    _ ≤ inner ℝ ((S x - D x) - (S y - D y)) (x - y) := by rw [hinner]; linarith

end Cocoercivity

section XuLemma

private lemma prod_one_sub_le_exp_neg_sum {l : ℕ → ℝ} (hl1 : ∀ k, l k ≤ 1) (N m : ℕ) :
    ∏ j ∈ Finset.Ico N m, (1 - l j) ≤ Real.exp (-∑ j ∈ Finset.Ico N m, l j) := by
  classical
  induction Finset.Ico N m using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, Real.exp_add]
    exact mul_le_mul (Real.one_sub_le_exp_neg (l a)) ih
      (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hl1 j)) (Real.exp_nonneg _)

private lemma xu_induction_bound {α l δ σ : ℕ → ℝ} {eps : ℝ} {N : ℕ}
    (heps : 0 ≤ eps) (hl0 : ∀ k, 0 ≤ l k) (hl1 : ∀ k, l k ≤ 1)
    (hrec : ∀ k, α (k + 1) ≤ (1 - l k) * α k + l k * δ k + σ k)
    (hδ : ∀ k, N ≤ k → δ k ≤ eps) :
    ∀ m : ℕ, N ≤ m →
      α m ≤ (∏ j ∈ Finset.Ico N m, (1 - l j)) * α N + eps + ∑ j ∈ Finset.Ico N m, |σ j| := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp [heps]
  | succ k hk ih =>
    have hstep := hrec k
    have h1mk : 0 ≤ 1 - l k := sub_nonneg.mpr (hl1 k)
    have hmul : (1 - l k) * α k ≤
        (1 - l k) * ((∏ j ∈ Finset.Ico N k, (1 - l j)) * α N + eps +
          ∑ j ∈ Finset.Ico N k, |σ j|) :=
      mul_le_mul_of_nonneg_left ih h1mk
    have hδk : l k * δ k ≤ l k * eps := mul_le_mul_of_nonneg_left (hδ k hk) (hl0 k)
    have hsum_prod : (1 - l k) * (∏ j ∈ Finset.Ico N k, (1 - l j)) =
        ∏ j ∈ Finset.Ico N (k + 1), (1 - l j) := by
      rw [Finset.prod_Ico_succ_top hk, mul_comm]
    have hsum_sig : ∑ j ∈ Finset.Ico N k, |σ j| + |σ k| = ∑ j ∈ Finset.Ico N (k + 1), |σ j| := by
      rw [Finset.sum_Ico_succ_top hk]
    have hsig_prod : (1 - l k) * ∑ j ∈ Finset.Ico N k, |σ j| ≤ ∑ j ∈ Finset.Ico N k, |σ j| := by
      have hnonneg : 0 ≤ ∑ j ∈ Finset.Ico N k, |σ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [hl0 k]
    have h1 : α (k + 1) ≤
        (∏ j ∈ Finset.Ico N (k + 1), (1 - l j)) * α N + eps +
          (∑ j ∈ Finset.Ico N k, |σ j| + σ k) := by
      calc α (k + 1) ≤ (1 - l k) * α k + l k * δ k + σ k := hstep
        _ ≤ (1 - l k) * ((∏ j ∈ Finset.Ico N k, (1 - l j)) * α N + eps +
              ∑ j ∈ Finset.Ico N k, |σ j|) + l k * eps + σ k := by linarith
        _ = ((1 - l k) * (∏ j ∈ Finset.Ico N k, (1 - l j))) * α N + eps +
              (1 - l k) * ∑ j ∈ Finset.Ico N k, |σ j| + σ k := by ring
        _ = (∏ j ∈ Finset.Ico N (k + 1), (1 - l j)) * α N + eps +
              (1 - l k) * ∑ j ∈ Finset.Ico N k, |σ j| + σ k := by rw [hsum_prod]
        _ ≤ (∏ j ∈ Finset.Ico N (k + 1), (1 - l j)) * α N + eps +
              ∑ j ∈ Finset.Ico N k, |σ j| + σ k := by linarith [hsig_prod]
        _ = (∏ j ∈ Finset.Ico N (k + 1), (1 - l j)) * α N + eps +
              (∑ j ∈ Finset.Ico N k, |σ j| + σ k) := by ring
    linarith [le_abs_self (σ k), hsum_sig]

/-- **Xu's sequence convergence lemma** (`Lemma 2.1`): if `α k ≥ 0` satisfies
`α (k + 1) ≤ (1 - λ k) * α k + λ k * δ k + σ k` with `0 < λ k < 1`, `∑ λ k = +∞`,
`limsup δ k ≤ 0` (bounded above), and `∑ |σ k| < +∞`, then `α k → 0` as `k → ∞`. -/
theorem xu_sequence_tendsto_zero {α l δ σ : ℕ → ℝ}
    (hα : ∀ k, 0 ≤ α k)
    (hrec : ∀ k, α (k + 1) ≤ (1 - l k) * α k + l k * δ k + σ k)
    (hl_pos : ∀ k, 0 < l k)
    (hl_lt_one : ∀ k, l k < 1)
    (hl_not_summable : ¬ Summable l)
    (hδ_bdd : IsBoundedUnder (· ≤ ·) atTop δ := by isBoundedDefault)
    (hδ_limsup : Filter.limsup δ atTop ≤ 0)
    (hσ : Summable (fun k ↦ |σ k|)) :
    Tendsto α atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  have hδ_ev : ∀ᶠ k in atTop, δ k < ε / 2 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hδ_limsup hε2) hδ_bdd
  rw [Filter.eventually_atTop] at hδ_ev
  obtain ⟨N₁, hN₁⟩ := hδ_ev
  have hσ_cauchy : ∀ᶠ n in atTop, ∀ m ≥ n, ∑ j ∈ Finset.Ico n m, |σ j| < ε / 4 := by
    have hc := Metric.cauchySeq_iff.mp (summable_iff_cauchySeq_finset.mp hσ) (ε / 4)
      (by linarith)
    rw [Filter.eventually_atTop]
    obtain ⟨S₀, hS₀⟩ := hc
    refine ⟨S₀.sup id + 1, fun n hn m hnm ↦ ?_⟩
    have hsub_n : S₀ ⊆ Finset.range n := fun s hs ↦
      Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hs) hn)
    have hsub_m : S₀ ⊆ Finset.range m := hsub_n.trans (Finset.range_mono hnm)
    have hdiff := hS₀ (Finset.range m) hsub_m (Finset.range n) hsub_n
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hnm,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hdiff
    exact hdiff
  rw [Filter.eventually_atTop] at hσ_cauchy
  obtain ⟨N₂, hN₂⟩ := hσ_cauchy
  set N := max N₁ N₂
  have hdiv : Tendsto (fun m ↦ ∑ j ∈ Finset.Ico N m, l j) atTop atTop := by
    have hsum_top : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, l j) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (hl_pos k).le)).mp hl_not_summable
    have hshift : Tendsto (fun m ↦ ∑ j ∈ Finset.range m, l j - ∑ j ∈ Finset.range N, l j)
        atTop atTop :=
      tendsto_atTop_add_const_right atTop (-∑ j ∈ Finset.range N, l j) hsum_top
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    rw [← Finset.sum_Ico_eq_sub _ hm]
  have hexp_lim : Tendsto (fun m ↦ Real.exp (-∑ j ∈ Finset.Ico N m, l j) * α N) atTop (𝓝 0) := by
    have hneg : Tendsto (fun m ↦ -∑ j ∈ Finset.Ico N m, l j) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hdiv
    simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (α N)
  have hexp_ev : ∀ᶠ m in atTop, Real.exp (-∑ j ∈ Finset.Ico N m, l j) * α N < ε / 4 :=
    (tendsto_order.mp hexp_lim).2 (ε / 4) (by linarith)
  rw [Filter.eventually_atTop] at hexp_ev
  obtain ⟨N₃, hN₃⟩ := hexp_ev
  refine ⟨max N N₃, fun m hm ↦ ?_⟩
  have hmN : N ≤ m := (le_max_left N N₃).trans hm
  have hmN₃ : N₃ ≤ m := (le_max_right N N₃).trans hm
  have hind := xu_induction_bound hε2.le (fun k ↦ (hl_pos k).le) (fun k ↦ (hl_lt_one k).le) hrec
    (fun k hk ↦ (hN₁ k ((le_max_left N₁ N₂).trans hk)).le) m hmN
  have hprod : (∏ j ∈ Finset.Ico N m, (1 - l j)) * α N ≤
      Real.exp (-∑ j ∈ Finset.Ico N m, l j) * α N :=
    mul_le_mul_of_nonneg_right
      (prod_one_sub_le_exp_neg_sum (fun k ↦ (hl_lt_one k).le) N m) (hα N)
  have hsig : ∑ j ∈ Finset.Ico N m, |σ j| < ε / 4 := hN₂ N (le_max_right N₁ N₂) m hmN
  have hexp : Real.exp (-∑ j ∈ Finset.Ico N m, l j) * α N < ε / 4 := hN₃ m hmN₃
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα m)]
  linarith

end XuLemma

section Demiclosedness

variable {H : Type*} [NormedAddCommGroup H]

/-- **Demiclosedness / closed graph of `I - T` for nonexpansive maps** (`Lemma 2.2`):
if `C` is a closed subset of a normed/Hilbert space `H`, `T : H → H` is nonexpansive on `C`,
`{x k}` is a sequence in `C` converging to `xbar`, and `x k - T (x k) → u`, then `xbar ∈ C` and
`xbar - T xbar = u`. -/
theorem demiclosed_sub_of_nonexpansive {C : Set H} (hC : IsClosed C) {T : H → H}
    (hT : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖) {x : ℕ → H}
    (hxC : ∀ k, x k ∈ C) {xbar u : H}
    (hx_lim : Tendsto x atTop (𝓝 xbar))
    (hsub_lim : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 u)) :
    xbar ∈ C ∧ xbar - T xbar = u := by
  have hxbarC : xbar ∈ C := hC.mem_of_tendsto hx_lim (Filter.Eventually.of_forall hxC)
  have hT_lim : Tendsto (fun k ↦ T (x k)) atTop (𝓝 (T xbar)) := by
    rw [Metric.tendsto_atTop] at hx_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hx_lim ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    exact (hT (x k) (hxC k) xbar hxbarC).trans_lt (hN k hk)
  have hdiff_lim : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 (xbar - T xbar)) :=
    hx_lim.sub hT_lim
  exact ⟨hxbarC, tendsto_nhds_unique hdiff_lim hsub_lim⟩

end Demiclosedness

section GradientStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Gradient-step norm-squared contraction inequality** (`Lemma 2.3`, step-size
`1 / α` form): if `φ` is `β`-strongly convex on a convex set `C` with `L`-Lipschitz gradient
`gradφ` on `C`, then for every `α > 0` and all `x, y ∈ C`,
`‖(x - (1 / α) • gradφ x) - (y - (1 / α) • gradφ y)‖ ^ 2 ≤
(1 - 2 * β / α + L ^ 2 / α ^ 2) * ‖x - y‖ ^ 2`. -/
theorem norm_sub_inv_smul_grad_sq_le {C : Set H} {β L α : ℝ}
    {φ : H → ℝ} {gradφ : H → H}
    (hφ : StrongConvexOn C β φ)
    (hgrad : ∀ x ∈ C, HasGradientAt φ (gradφ x) x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖gradφ x - gradφ y‖ ≤ L * ‖x - y‖)
    (hα : 0 < α) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    ‖(x - (1 / α) • gradφ x) - (y - (1 / α) • gradφ y)‖ ^ 2 ≤
      (1 - 2 * β / α + L ^ 2 / α ^ 2) * ‖x - y‖ ^ 2 := by
  have hmono := strongConvexOn_inner_sub_le_of_hasGradientAt hφ hgrad hx hy
  have hlip := hL x hx y hy
  have hsplit : (x - (1 / α) • gradφ x) - (y - (1 / α) • gradφ y) =
      (x - y) - (1 / α) • (gradφ x - gradφ y) := by
    rw [smul_sub]; abel
  rw [hsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / α),
    real_inner_comm (gradφ x - gradφ y) (x - y)]
  have hlip_sq : ‖gradφ x - gradφ y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    have h0 : 0 ≤ L * ‖x - y‖ := (norm_nonneg _).trans hlip
    calc ‖gradφ x - gradφ y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
          nlinarith [norm_nonneg (gradφ x - gradφ y)]
      _ = L ^ 2 * ‖x - y‖ ^ 2 := by ring
  have hmul_lip : (1 / α) ^ 2 * ‖gradφ x - gradφ y‖ ^ 2 ≤
      (L ^ 2 / α ^ 2) * ‖x - y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg (1 / α))
    calc (1 / α) ^ 2 * ‖gradφ x - gradφ y‖ ^ 2
        ≤ (1 / α) ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) := this
      _ = (L ^ 2 / α ^ 2) * ‖x - y‖ ^ 2 := by ring
  have hmul_mono : (2 * β / α) * ‖x - y‖ ^ 2 ≤
      2 * ((1 / α) * inner ℝ (gradφ x - gradφ y) (x - y)) := by
    have := mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 / α by positivity)
    calc (2 * β / α) * ‖x - y‖ ^ 2 = (2 / α) * (β * ‖x - y‖ ^ 2) := by ring
      _ ≤ (2 / α) * inner ℝ (gradφ x - gradφ y) (x - y) := this
      _ = 2 * ((1 / α) * inner ℝ (gradφ x - gradφ y) (x - y)) := by ring
  linarith

/-- **Gradient-step norm-squared contraction inequality** (`Lemma 2.3`, direct step
`α` form as used in `main.tex:280`): for any `α ≥ 0` and `x, y ∈ C`,
`‖(x - α • gradφ x) - (y - α • gradφ y)‖ ^ 2 ≤ (1 - 2 * β * α + L ^ 2 * α ^ 2) * ‖x - y‖ ^ 2`. -/
theorem norm_sub_smul_grad_sq_le {C : Set H} {β L α : ℝ}
    {φ : H → ℝ} {gradφ : H → H}
    (hφ : StrongConvexOn C β φ)
    (hgrad : ∀ x ∈ C, HasGradientAt φ (gradφ x) x)
    (hL : ∀ x ∈ C, ∀ y ∈ C, ‖gradφ x - gradφ y‖ ≤ L * ‖x - y‖)
    (hα : 0 ≤ α) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    ‖(x - α • gradφ x) - (y - α • gradφ y)‖ ^ 2 ≤
      (1 - 2 * β * α + L ^ 2 * α ^ 2) * ‖x - y‖ ^ 2 := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp
  · have h := norm_sub_inv_smul_grad_sq_le hφ hgrad hL (inv_pos.mpr hpos) hx hy
    have hinv : 1 / α⁻¹ = α := by rw [one_div, inv_inv]
    rw [hinv] at h
    have hcoef : 1 - 2 * β / α⁻¹ + L ^ 2 / α⁻¹ ^ 2 = 1 - 2 * β * α + L ^ 2 * α ^ 2 := by
      field_simp
    rwa [hcoef] at h

/-- **Erratum witness 1** (`main.tex:110`): the unscaled inequality
`f (λ • x + (1 - λ) • y) ≤ λ * f x + (1 - λ) * f y - γ * ‖x - y‖ ^ 2` fails at `λ = 0` for
every `γ > 0` whenever `x ≠ y`. -/
theorem erratum_unscaled_strong_convex_false {f : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) :
    ¬ ∀ x y l : ℝ, f (l * x + (1 - l) * y) ≤ l * f x + (1 - l) * f y - γ * ‖x - y‖ ^ 2 := by
  intro h
  have h0 := h 1 0 0
  simp only [zero_mul, sub_zero, one_mul, zero_add, Real.norm_eq_abs, abs_one] at h0
  linarith

/-- **Erratum witness 2** (`main.tex:163`): `φ(x) = x ^ 2` on `ℝ` is `2`-strongly convex with
`2`-Lipschitz derivative, yet `φ` itself is not globally Lipschitz on `ℝ`. -/
theorem erratum_quadratic_not_lipschitz :
    ¬ ∃ L : ℝ, ∀ x y : ℝ, ‖x ^ 2 - y ^ 2‖ ≤ L * ‖x - y‖ := by
  rintro ⟨L, hL⟩
  have h := hL (|L| + 2) 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.norm_eq_abs] at h
  have hpos : 0 < |L| + 2 := by positivity
  rw [abs_of_pos (sq_pos_of_pos hpos), abs_of_pos hpos] at h
  nlinarith [le_abs_self L]

end GradientStep

end Papers.arxiv_2412_18114
