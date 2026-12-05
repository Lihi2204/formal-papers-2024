module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothness, Descent Lemma, Vector Identities, Critical Points, and KL Property

This module formalizes the smoothness, descent, algebraic, and nonsmooth variational analysis
preliminaries from Section II of arXiv:2403.10232v1 under standard Lean axioms:

1. **$L$-smoothness and monotonicity**: set-restricted (`IsLSmoothOn`, requiring both Fréchet
   differentiability with `innerSL ℝ (gradient f x)` and $L$-Lipschitz continuity of the gradient
   with `L > 0`) and global (`IsLSmooth`, defined directly via `TauCeti.HasLipschitzGrad`), Riesz
   isometry identity (`norm_gradient_sub_eq_norm_fderiv_sub`), monotonicity
   (`IsLSmoothOn.mono`, `IsLSmooth.isLSmoothOn`, `IsLSmooth.mono`), and a non-totalization witness
   (`not_isLSmooth_indicator_zero`).
2. **$L$-smoothness of $C^2$ functions on convex compact sets**: existence of a positive Lipschitz
   gradient constant on any convex compact subset (`exists_isLSmoothOn_of_contDiff_two`) together
   with its compact-parameter uniform counterpart (`exists_uniform_isLSmoothOn_of_contDiff_two`)
   for jointly $C^2$ objectives on compact parameter-variable product sets.
3. **Quadratic upper-bound Descent Lemma**: set-restricted (`descent_lemma_on`) and global
   (`descent_lemma`) quadratic upper bounds derived directly from `IsLSmoothOn` and `IsLSmooth`
   (`TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`).
4. **Three-point squared-norm identity and Young's inequality**: inner-product three-point
   identity (`norm_sub_sq_sub_norm_sub_sq`) and $\varepsilon$-weighted Young inequality
   (`young_ineq`).
5. **Limiting-subdifferential critical points and Fermat's rule**: critical point predicate
   (`IsCriticalPoint`) and Fermat optimality rules for local and global minimizers
   (`isCriticalPoint_of_isLocalMin`, `isCriticalPoint_of_isMinOn`,
   `isCriticalPoint_of_isMinOn_univ`).
6. **Power-type Kurdyka–Łojasiewicz property and bridges**: literal undifferentiated formula from
   the paper (`HasPowerKLAtLiteral`, together with counterexamples `not_hasPowerKLAtLiteral_coe_id`
   and `not_hasPowerKLAtLiteral_coe_sq`), repaired derivative power-type KL predicate
   (`HasPowerKLAt` using $g'(a) = c(1-\theta)a^{-\theta}$), subgradient norm bound
   (`infDist_zero_limitingSubdiff_le_norm`), bridges to standard desingularizing derivative KL
   predicates (`HasPowerKLAt.hasLocalSubdiffKLAt`, `isSubdiffKLFun_of_forall_hasPowerKLAt`), and
   positive witnesses (`hasPowerKLAt_coe_id_zero`, `hasPowerKLAt_coe_sq_zero`).

## Source correspondence

Read against `main.tex` (Section II, lines 232–290):
- Section II, Definition 3: `IsLSmoothOn`, `isLSmoothOn_def`,
  `isLSmoothOn_iff`, `IsLSmoothOn.pos`, `IsLSmoothOn.hasFDerivAt`,
  `IsLSmoothOn.differentiableAt`, `IsLSmoothOn.lipschitz`, `IsLSmoothOn.mono`,
  `IsLSmooth`, `isLSmooth_def`, `isLSmooth_iff`, `isLSmooth_iff_isLSmoothOn_univ`,
  `IsLSmooth.hasLipschitzGrad`, `IsLSmooth.pos`, `IsLSmooth.hasFDerivAt`,
  `IsLSmooth.differentiable`, `IsLSmooth.lipschitz`, `IsLSmooth.isLSmoothOn`, `IsLSmooth.mono`,
  `not_isLSmooth_indicator_zero`, `norm_gradient_sub_eq_norm_fderiv_sub`.
- Section II, Lemma 4: `exists_isLSmoothOn_of_contDiff_two`,
  `exists_uniform_isLSmoothOn_of_contDiff_two`.
- Section II, Lemma 5: `descent_lemma_on`, `descent_lemma`.
- Section II, Lemma 6: `norm_sub_sq_sub_norm_sub_sq`.
- Section II, Lemma 7: `young_ineq`.
- Section II, Definition 4: `IsCriticalPoint`, `isCriticalPoint_def`, `isCriticalPoint_iff`,
  `isCriticalPoint_of_isLocalMin`, `isCriticalPoint_of_isMinOn`,
  `isCriticalPoint_of_isMinOn_univ`.
- Section II, Definition 5: literal undifferentiated statement
  `HasPowerKLAtLiteral`, `hasPowerKLAtLiteral_def`, `hasPowerKLAtLiteral_iff`,
  `not_hasPowerKLAtLiteral_coe_id`, `not_hasPowerKLAtLiteral_coe_sq`; repaired derivative
  statement `HasPowerKLAt`, `hasPowerKLAt_def`, `hasPowerKLAt_iff`,
  `infDist_zero_limitingSubdiff_le_norm`, `HasPowerKLAt.hasLocalSubdiffKLAt`,
  `isSubdiffKLFun_of_forall_hasPowerKLAt`, `hasPowerKLAt_coe_id_zero`,
  `hasPowerKLAt_coe_sq_zero`.
-/

public section

namespace Papers.arxiv_2403_10232

open Set Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

/-! ### 1. $L$-Smoothness and Monotonicity -/

section SmoothnessDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A function `f : E → ℝ` is $L$-smooth on a set `C ⊆ E` if `0 < L`, `f` is Fréchet
differentiable at every `x ∈ C` with derivative `innerSL ℝ (gradient f x)`, and its gradient is
$L$-Lipschitz on `C`: `‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖` for all `x, y ∈ C`. -/
def IsLSmoothOn (L : ℝ) (C : Set E) (f : E → ℝ) : Prop :=
  0 < L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (gradient f x)) x) ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Definitional expansion of `IsLSmoothOn`. -/
theorem isLSmoothOn_def (L : ℝ) (C : Set E) (f : E → ℝ) :
    IsLSmoothOn L C f =
      (0 < L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (gradient f x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by rfl

/-- Simplification equivalence for `IsLSmoothOn`. -/
@[simp, grind =]
theorem isLSmoothOn_iff {L : ℝ} {C : Set E} {f : E → ℝ} :
    IsLSmoothOn L C f ↔
      0 < L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (gradient f x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by rfl

/-- Positivity of the smoothness constant `L` in `IsLSmoothOn L C f`. -/
theorem IsLSmoothOn.pos {L : ℝ} {C : Set E} {f : E → ℝ} (h : IsLSmoothOn L C f) : 0 < L :=
  h.1

/-- Fréchet differentiability with `innerSL ℝ (gradient f x)` at every `x ∈ C` from
`IsLSmoothOn L C f`. -/
theorem IsLSmoothOn.hasFDerivAt {L : ℝ} {C : Set E} {f : E → ℝ} (h : IsLSmoothOn L C f)
    {x : E} (hx : x ∈ C) : HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  h.2.1 x hx

/-- Pointwise differentiability at every `x ∈ C` from `IsLSmoothOn L C f`. -/
theorem IsLSmoothOn.differentiableAt {L : ℝ} {C : Set E} {f : E → ℝ} (h : IsLSmoothOn L C f)
    {x : E} (hx : x ∈ C) : DifferentiableAt ℝ f x :=
  (h.hasFDerivAt hx).differentiableAt

/-- Lipschitz bound on `gradient f` over `C` from `IsLSmoothOn L C f`. -/
theorem IsLSmoothOn.lipschitz {L : ℝ} {C : Set E} {f : E → ℝ} (h : IsLSmoothOn L C f)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) : ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  h.2.2 x hx y hy

/-- Because the Riesz dual map `InnerProductSpace.toDual ℝ E` is a linear isometry equivalence,
the norm of the gradient difference equals the operator norm of the Fréchet derivative
difference. -/
theorem norm_gradient_sub_eq_norm_fderiv_sub (f : E → ℝ) (x y : E) :
    ‖gradient f x - gradient f y‖ = ‖fderiv ℝ f x - fderiv ℝ f y‖ := by
  change ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) -
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)‖ = _
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- Monotonicity of `IsLSmoothOn` under shrinking the domain `C₁ ⊆ C₂` and enlarging the
Lipschitz constant `L₁ ≤ L₂`. -/
theorem IsLSmoothOn.mono {L₁ L₂ : ℝ} {C₁ C₂ : Set E} {f : E → ℝ}
    (hC : C₁ ⊆ C₂) (hL : L₁ ≤ L₂) (h : IsLSmoothOn L₁ C₂ f) :
    IsLSmoothOn L₂ C₁ f := by
  rw [isLSmoothOn_iff] at h ⊢
  refine ⟨h.1.trans_le hL, fun x hx ↦ h.2.1 x (hC hx), fun x hx y hy ↦ ?_⟩
  exact (h.2.2 x (hC hx) y (hC hy)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- A function `f : E → ℝ` is globally $L$-smooth on `E` if `0 < L` and
`TauCeti.HasLipschitzGrad L f (gradient f)` holds. -/
def IsLSmooth (L : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)

/-- Definitional expansion of `IsLSmooth`. -/
theorem isLSmooth_def (L : ℝ) (f : E → ℝ) :
    IsLSmooth L f = (0 < L ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := by rfl

/-- Simplification equivalence for `IsLSmooth`. -/
@[simp, grind =]
theorem isLSmooth_iff {L : ℝ} {f : E → ℝ} :
    IsLSmooth L f ↔
      0 < L ∧ (∀ x : E, HasFDerivAt f (innerSL ℝ (gradient f x)) x) ∧
        ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [isLSmooth_def, TauCeti.hasLipschitzGrad_iff]
  exact ⟨fun ⟨hpos, _, hfd, hlip⟩ ↦ ⟨hpos, hfd, hlip⟩,
    fun ⟨hpos, hfd, hlip⟩ ↦ ⟨hpos, hpos.le, hfd, hlip⟩⟩

/-- Equivalence between global `IsLSmooth L f` and set-restricted `IsLSmoothOn L Set.univ f`. -/
theorem isLSmooth_iff_isLSmoothOn_univ {L : ℝ} {f : E → ℝ} :
    IsLSmooth L f ↔ IsLSmoothOn L Set.univ f := by
  rw [isLSmooth_iff, isLSmoothOn_iff]
  simp

/-- Underlying `TauCeti.HasLipschitzGrad L f (gradient f)` witness from `IsLSmooth L f`. -/
theorem IsLSmooth.hasLipschitzGrad {L : ℝ} {f : E → ℝ} (h : IsLSmooth L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  h.2

/-- Positivity of the smoothness constant `L` in `IsLSmooth L f`. -/
theorem IsLSmooth.pos {L : ℝ} {f : E → ℝ} (h : IsLSmooth L f) : 0 < L :=
  h.1

/-- Fréchet differentiability with `innerSL ℝ (gradient f x)` at every `x : E` from
`IsLSmooth L f`. -/
theorem IsLSmooth.hasFDerivAt {L : ℝ} {f : E → ℝ} (h : IsLSmooth L f) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  h.hasLipschitzGrad.hasFDerivAt x

/-- Global differentiability of `f` from `IsLSmooth L f`. -/
theorem IsLSmooth.differentiable {L : ℝ} {f : E → ℝ} (h : IsLSmooth L f) :
    Differentiable ℝ f :=
  fun x ↦ (h.hasFDerivAt x).differentiableAt

/-- Global gradient Lipschitz bound from `IsLSmooth L f`. -/
theorem IsLSmooth.lipschitz {L : ℝ} {f : E → ℝ} (h : IsLSmooth L f) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  h.hasLipschitzGrad.lipschitz x y

/-- Restricting global $L$-smoothness `IsLSmooth L f` to any subset `C ⊆ E`. -/
theorem IsLSmooth.isLSmoothOn {L : ℝ} {f : E → ℝ} (h : IsLSmooth L f) (C : Set E) :
    IsLSmoothOn L C f :=
  (isLSmooth_iff_isLSmoothOn_univ.mp h).mono (subset_univ C) le_rfl

/-- Monotonicity of global $L$-smoothness `IsLSmooth` in the constant `L₁ ≤ L₂`. -/
theorem IsLSmooth.mono {L₁ L₂ : ℝ} {f : E → ℝ} (hL : L₁ ≤ L₂) (h : IsLSmooth L₁ f) :
    IsLSmooth L₂ f :=
  ⟨h.pos.trans_le hL, h.hasLipschitzGrad.mono hL⟩

/-- Non-totalization witness: the indicator of `{0}` on `ℝ` is discontinuous at `0`, so it
fails `IsLSmooth L` for every `L : ℝ`, ruling out spurious smoothness from Mathlib's totalized
`gradient`. -/
theorem not_isLSmooth_indicator_zero (L : ℝ) :
    ¬ IsLSmooth L (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) := by
  intro h
  have hcont : ContinuousAt (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 :=
    (h.hasFDerivAt 0).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  have hmem : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hne : δ / 2 ≠ 0 := (half_pos hδ_pos).ne'
  have hval := hδ hmem
  simp only [hne, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg, abs_one] at hval
  norm_num at hval

/-! ### 2. $L$-Smoothness of $C^2$ Functions on Convex Compact Sets -/

/-- Every twice continuously differentiable function `f : E → ℝ` (`ContDiff ℝ 2 f`) is $L$-smooth
on any convex compact set `C ⊆ E` for some `L > 0`. -/
theorem exists_isLSmoothOn_of_contDiff_two {f : E → ℝ} {C : Set E}
    (hf : ContDiff ℝ 2 f) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C) :
    ∃ L > 0, IsLSmoothOn L C f ∧
      ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := hC_comp.exists_bound_of_continuousOn hcont.continuousOn
  let L : ℝ := max M 0 + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  have hbound : ∀ x ∈ C, ∀ y ∈ C, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    refine hC_conv.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z) (fun z hz ↦ ?_) hy hx
    have hMz := hM z hz
    have hML : M ≤ L := by
      have : M ≤ max M 0 := le_max_left M 0
      linarith
    exact hMz.trans hML
  refine ⟨L, hL_pos, ⟨hL_pos, fun x _ ↦ ?_, fun x hx y hy ↦ ?_⟩, hbound⟩
  · exact hasGradientAt_iff_hasFDerivAt.mp (hf_diff x).hasGradientAt
  · rw [norm_gradient_sub_eq_norm_fderiv_sub]
    exact hbound x hx y hy

end SmoothnessDefs

section ParametricSmoothness

/-- Parametric uniform $L$-smoothness: if `F : P × E → ℝ` is twice continuously differentiable
(`ContDiff ℝ 2 F`), `K ⊆ P` is compact, and `C ⊆ E` is convex and compact, then there exists a
single `L > 0` such that `x ↦ F (p, x)` is $L$-smooth on `C` for every parameter `p ∈ K`. -/
theorem exists_uniform_isLSmoothOn_of_contDiff_two
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : P × E → ℝ} {K : Set P} {C : Set E}
    (hF : ContDiff ℝ 2 F) (hK : IsCompact K) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C) :
    ∃ L > (0 : ℝ), ∀ p ∈ K, IsLSmoothOn L C (fun x ↦ F (p, x)) ∧
      ∀ x ∈ C, ∀ y ∈ C,
        ‖fderiv ℝ (fun z ↦ F (p, z)) x - fderiv ℝ (fun z ↦ F (p, z)) y‖ ≤ L * ‖x - y‖ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff_F : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ F) := hf1.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ (fderiv ℝ F)) := hf1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (hK.prod hC_comp).exists_bound_of_continuousOn hcont.continuousOn
  let L : ℝ := max M 0 + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  have hML : M ≤ L := by
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  let J : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  have hemb : ∀ (p : P) (z : E), HasFDerivAt (fun w : E ↦ (p, w)) J z := fun p z ↦ by
    have h1 : HasFDerivAt (fun w : E ↦ (p, (0 : E)) + J w) J z :=
      (J.hasFDerivAt (x := z)).const_add (p, (0 : E))
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    exact Prod.ext (add_zero p).symm (zero_add w).symm
  have hdiff_slice : ∀ (p : P) (z : E), DifferentiableAt ℝ (fun w ↦ F (p, w)) z :=
    fun p z ↦ ((hdiff_F (p, z)).hasFDerivAt.comp z (hemb p z)).differentiableAt
  have hslice_fderiv : ∀ (p : P) (z : E),
      fderiv ℝ (fun w ↦ F (p, w)) z = (fderiv ℝ F (p, z)).comp J :=
    fun p z ↦ ((hdiff_F (p, z)).hasFDerivAt.comp z (hemb p z)).fderiv
  refine ⟨L, hL_pos, fun p hp ↦ ?_⟩
  have hbound : ∀ x ∈ C, ∀ y ∈ C,
      ‖fderiv ℝ (fun z ↦ F (p, z)) x - fderiv ℝ (fun z ↦ F (p, z)) y‖ ≤ L * ‖x - y‖ := by
    intro x hx y hy
    have hconv_p : Convex ℝ ({p} ×ˢ C) := (convex_singleton p).prod hC_conv
    have hjoint : ‖fderiv ℝ F (p, x) - fderiv ℝ F (p, y)‖ ≤ L * ‖(p, x) - (p, y)‖ := by
      refine hconv_p.norm_image_sub_le_of_norm_fderiv_le (fun q _ ↦ hdiff q)
        (fun q hq ↦ ?_) ⟨rfl, hy⟩ ⟨rfl, hx⟩
      have hq_mem : q ∈ K ×ˢ C := ⟨hq.1.symm ▸ hp, hq.2⟩
      exact (hM q hq_mem).trans hML
    have hp_norm : ‖(p, x) - (p, y)‖ = ‖x - y‖ := by
      change ‖(p - p, x - y)‖ = ‖x - y‖
      simp [Prod.norm_def]
    rw [hp_norm] at hjoint
    rw [hslice_fderiv p x, hslice_fderiv p y]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hL_pos.le (norm_nonneg _)) fun v ↦ ?_
    have hv_apply :
        ((fderiv ℝ F (p, x)).comp J - (fderiv ℝ F (p, y)).comp J) v =
          (fderiv ℝ F (p, x) - fderiv ℝ F (p, y)) ((0 : P), v) := rfl
    rw [hv_apply]
    have hv_norm : ‖((0 : P), v)‖ = ‖v‖ := by simp [Prod.norm_def]
    calc ‖(fderiv ℝ F (p, x) - fderiv ℝ F (p, y)) ((0 : P), v)‖
        ≤ ‖fderiv ℝ F (p, x) - fderiv ℝ F (p, y)‖ * ‖((0 : P), v)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ F (p, x) - fderiv ℝ F (p, y)‖ * ‖v‖ := by rw [hv_norm]
      _ ≤ (L * ‖x - y‖) * ‖v‖ := mul_le_mul_of_nonneg_right hjoint (norm_nonneg v)
  refine ⟨⟨hL_pos, fun x _ ↦ ?_, fun x hx y hy ↦ ?_⟩, hbound⟩
  · exact hasGradientAt_iff_hasFDerivAt.mp (hdiff_slice p x).hasGradientAt
  · rw [norm_gradient_sub_eq_norm_fderiv_sub]
    exact hbound x hx y hy

end ParametricSmoothness

/-! ### 3. Quadratic Upper-Bound Descent Lemma -/

section DescentLemma

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Descent Lemma on a convex set**: if `C ⊆ E` is convex and `IsLSmoothOn L C f` holds, then
for all `x ∈ C` and `y ∈ C`,
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_on {f : E → ℝ} {C : Set E} {L : ℝ}
    (hC : Convex ℝ C) (hL : IsLSmoothOn L C f) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦
    f (γ t) - f x - t * ⟪gradient f x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 * t ^ 2
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦
    hC.add_smul_sub_mem hx hy ⟨ht.1, ht.2⟩
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa only [γ, id, zero_add, one_smul] using
      ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ - L * t * ‖y - x‖ ^ 2) t := by
    intro t ht
    have hft : HasFDerivAt f (innerSL ℝ (gradient f (γ t))) (γ t) :=
      hL.hasFDerivAt (hγ_mem t ht)
    have hcomp : HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫_ℝ t :=
      hft.comp_hasDerivAt t (hγ_deriv t)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient f x, y - x⟫_ℝ)
        (1 * ⟪gradient f x, y - x⟫_ℝ) t := by
      simpa only [id] using (hasDerivAt_id t).mul_const _
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * ‖y - x‖ ^ 2 * s ^ 2)
        ((L / 2) * ‖y - x‖ ^ 2 * (2 * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖y - x‖ ^ 2))
    have htot := ((hcomp.sub_const (f x)).fun_sub hlin).fun_sub hquad
    exact htot.congr_deriv (by rw [inner_sub_left]; ring)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Icc 0 1)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hφ_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hφ_nonpos : ∀ t ∈ interior (Icc 0 1), deriv φ t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [(hφ_deriv t ht_cc).deriv]
    have hcs : ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ ≤
        ‖gradient f (γ t) - gradient f x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hlip : ‖gradient f (γ t) - gradient f x‖ ≤ L * ‖γ t - x‖ :=
      hL.lipschitz (hγ_mem t ht_cc) hx
    have hγ_sub : ‖γ t - x‖ = t * ‖y - x‖ := by
      dsimp only [γ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    rw [hγ_sub] at hlip
    have hmul : ‖gradient f (γ t) - gradient f x‖ * ‖y - x‖ ≤ L * t * ‖y - x‖ ^ 2 := by
      calc ‖gradient f (γ t) - gradient f x‖ * ‖y - x‖
          ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = L * t * ‖y - x‖ ^ 2 := by ring
    linarith
  have hanti : AntitoneOn φ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hφ_cont hφ_diff hφ_nonpos
  have h10 : φ 1 ≤ φ 0 :=
    hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, γ]
    simp
  have hφ1 : φ 1 = f y - f x - ⟪gradient f x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 := by
    dsimp only [φ, γ]
    rw [one_smul, add_sub_cancel, one_mul, one_pow, mul_one]
  linarith

/-- **Global Descent Lemma**: if `f : E → ℝ` is globally $L$-smooth (`IsLSmooth L f`), then for
all `x, y : E`, `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma {f : E → ℝ} {L : ℝ} (hL : IsLSmooth L f) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 :=
  hL.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

end DescentLemma

/-! ### 4. Three-Point Identity and Young's Inequality -/

section VectorAndScalarIdentities

/-- **Three-point squared-norm identity** in any real inner product space:
`‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 = 2 * ⟪x - y, y - z⟫_ℝ + ‖x - y‖ ^ 2`. -/
theorem norm_sub_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) :
    ‖x - z‖ ^ 2 - ‖y - z‖ ^ 2 = 2 * ⟪x - y, y - z⟫_ℝ + ‖x - y‖ ^ 2 := by
  have h : x - z = (x - y) + (y - z) := by abel
  rw [h, norm_add_sq_real]
  ring

/-- **Young's inequality** with parameter `0 < ε`:
`a * b ≤ a ^ 2 / (2 * ε) + ε * b ^ 2 / 2`. -/
theorem young_ineq {a b ε : ℝ} (hε : 0 < ε) :
    a * b ≤ a ^ 2 / (2 * ε) + ε * b ^ 2 / 2 := by
  have h2ε : 0 < 2 * ε := by positivity
  refine sub_nonneg.mp ?_
  have hid : a ^ 2 / (2 * ε) + ε * b ^ 2 / 2 - a * b = (a - ε * b) ^ 2 / (2 * ε) := by
    field_simp [hε.ne']
    ring
  rw [hid]
  exact div_nonneg (sq_nonneg _) h2ε.le

end VectorAndScalarIdentities

/-! ### 5. Critical Points and Fermat's Rule -/

section CriticalPoints

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point `x : E` is a critical point of `f : E → EReal` if the zero continuous linear
functional belongs to the Mordukhovich limiting subdifferential
`VariationalAnalysis.limitingSubdiff f x`. -/
def IsCriticalPoint (f : E → EReal) (x : E) : Prop :=
  (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff f x

/-- Definitional expansion of `IsCriticalPoint`. -/
theorem isCriticalPoint_def (f : E → EReal) (x : E) :
    IsCriticalPoint f x =
      ((0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff f x) := by rfl

/-- Simplification equivalence for `IsCriticalPoint`. -/
@[simp, grind =]
theorem isCriticalPoint_iff {f : E → EReal} {x : E} :
    IsCriticalPoint f x ↔
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff f x := by rfl

/-- **Fermat rule for local minimizers**: every local minimizer `x` of `f : E → EReal` where `f x`
is finite is a critical point (`IsCriticalPoint f x`). -/
theorem isCriticalPoint_of_isLocalMin {f : E → EReal} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmin : IsLocalMin f x) :
    IsCriticalPoint f x :=
  VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

/-- **Fermat rule on neighborhoods**: every minimizer `x` of `f : E → EReal` on a neighborhood
`S ∈ 𝓝 x` where `f x` is finite is a critical point (`IsCriticalPoint f x`). -/
theorem isCriticalPoint_of_isMinOn {f : E → EReal} {S : Set E} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hS : S ∈ 𝓝 x) (hmin : IsMinOn f S x) :
    IsCriticalPoint f x :=
  VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn hbot htop hS hmin

/-- **Fermat rule for global minimizers on `Set.univ`**: every global minimizer `x` of
`f : E → EReal` where `f x` is finite is a critical point (`IsCriticalPoint f x`). -/
theorem isCriticalPoint_of_isMinOn_univ {f : E → EReal} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmin : IsMinOn f Set.univ x) :
    IsCriticalPoint f x :=
  isCriticalPoint_of_isMinOn hbot htop Filter.univ_mem hmin

/-! ### 6. Power-Type Kurdyka–Łojasiewicz Property and Bridges -/

/-- Literal undifferentiated power-type Kurdyka–Łojasiewicz predicate using the profile
`g(a) = c * a ^ (1 - θ)` (`c > 0`, `θ ∈ Set.Ico 0 1`) directly in place of its derivative `g'(a)`.
As shown by `not_hasPowerKLAtLiteral_coe_id` and `not_hasPowerKLAtLiteral_coe_sq`, this literal
formula generally fails even for elementary smooth KL functions. -/
def HasPowerKLAtLiteral (f : E → EReal) (x_bar : E) : Prop :=
  (VariationalAnalysis.limitingSubdiff f x_bar).Nonempty ∧
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x ∈ Metric.ball x_bar ρ,
        (VariationalAnalysis.limitingSubdiff f x).Nonempty →
        (f x_bar).toReal < (f x).toReal →
        (f x).toReal < (f x_bar).toReal + η →
          1 ≤ c * |(f x).toReal - (f x_bar).toReal| ^ (1 - θ) *
            Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x)

/-- Definitional expansion of `HasPowerKLAtLiteral`. -/
theorem hasPowerKLAtLiteral_def (f : E → EReal) (x_bar : E) :
    HasPowerKLAtLiteral f x_bar =
      ((VariationalAnalysis.limitingSubdiff f x_bar).Nonempty ∧
        ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ x ∈ Metric.ball x_bar ρ,
            (VariationalAnalysis.limitingSubdiff f x).Nonempty →
            (f x_bar).toReal < (f x).toReal →
            (f x).toReal < (f x_bar).toReal + η →
              1 ≤ c * |(f x).toReal - (f x_bar).toReal| ^ (1 - θ) *
                Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x)) := by
  rfl

/-- Simplification equivalence for `HasPowerKLAtLiteral`. -/
@[simp, grind =]
theorem hasPowerKLAtLiteral_iff {f : E → EReal} {x_bar : E} :
    HasPowerKLAtLiteral f x_bar ↔
      (VariationalAnalysis.limitingSubdiff f x_bar).Nonempty ∧
        ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ x ∈ Metric.ball x_bar ρ,
            (VariationalAnalysis.limitingSubdiff f x).Nonempty →
            (f x_bar).toReal < (f x).toReal →
            (f x).toReal < (f x_bar).toReal + η →
              1 ≤ c * |(f x).toReal - (f x_bar).toReal| ^ (1 - θ) *
                Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x) := by
  rfl

/-- A functional `f : E → EReal` satisfies the power-type Kurdyka–Łojasiewicz property at
`x_bar` (`x_bar ∈ dom(∂f)`) if `(VariationalAnalysis.limitingSubdiff f x_bar).Nonempty` and there
exist `η > 0`, `ρ > 0`, `c > 0`, and `θ ∈ Set.Ico 0 1` such that for all `x ∈ Metric.ball x_bar ρ`
with `(VariationalAnalysis.limitingSubdiff f x).Nonempty` and
`(f x_bar).toReal < (f x).toReal < (f x_bar).toReal + η`, the derivative KL inequality holds with
`g'(a) = c * (1 - θ) * a ^ (-θ)` for `g(a) = c * a ^ (1 - θ)`:
`1 ≤ c * (1 - θ) * |(f x).toReal - (f x_bar).toReal| ^ (-θ) *
  Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x)`. -/
def HasPowerKLAt (f : E → EReal) (x_bar : E) : Prop :=
  (VariationalAnalysis.limitingSubdiff f x_bar).Nonempty ∧
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      ∀ x ∈ Metric.ball x_bar ρ,
        (VariationalAnalysis.limitingSubdiff f x).Nonempty →
        (f x_bar).toReal < (f x).toReal →
        (f x).toReal < (f x_bar).toReal + η →
          1 ≤ c * (1 - θ) * |(f x).toReal - (f x_bar).toReal| ^ (-θ) *
            Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x)

/-- Definitional expansion of `HasPowerKLAt`. -/
theorem hasPowerKLAt_def (f : E → EReal) (x_bar : E) :
    HasPowerKLAt f x_bar =
      ((VariationalAnalysis.limitingSubdiff f x_bar).Nonempty ∧
        ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ x ∈ Metric.ball x_bar ρ,
            (VariationalAnalysis.limitingSubdiff f x).Nonempty →
            (f x_bar).toReal < (f x).toReal →
            (f x).toReal < (f x_bar).toReal + η →
              1 ≤ c * (1 - θ) * |(f x).toReal - (f x_bar).toReal| ^ (-θ) *
                Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x)) := by
  rfl

/-- Simplification equivalence for `HasPowerKLAt`. -/
@[simp, grind =]
theorem hasPowerKLAt_iff {f : E → EReal} {x_bar : E} :
    HasPowerKLAt f x_bar ↔
      (VariationalAnalysis.limitingSubdiff f x_bar).Nonempty ∧
        ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ico (0 : ℝ) 1,
          ∀ x ∈ Metric.ball x_bar ρ,
            (VariationalAnalysis.limitingSubdiff f x).Nonempty →
            (f x_bar).toReal < (f x).toReal →
            (f x).toReal < (f x_bar).toReal + η →
              1 ≤ c * (1 - θ) * |(f x).toReal - (f x_bar).toReal| ^ (-θ) *
                Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x) := by
  rfl

/-- For any subgradient `ξ ∈ VariationalAnalysis.limitingSubdiff f x`, the distance from `0` to
`VariationalAnalysis.limitingSubdiff f x` is bounded above by `‖ξ‖`. -/
theorem infDist_zero_limitingSubdiff_le_norm {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ VariationalAnalysis.limitingSubdiff f x) :
    Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x) ≤ ‖ξ‖ :=
  (Metric.infDist_le_dist_of_mem hξ).trans_eq (dist_zero_left ξ)

end CriticalPoints

section KLBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bridge from `HasPowerKLAt` to `VariationalAnalysis.HasLocalSubdiffKLAt`: because
`deriv (TauCeti.lojasiewiczProfile (c * (1 - θ)) θ) a = c * (1 - θ) * a ^ (-θ)` for `0 < a` and
`θ ∈ Set.Ico 0 1`, `HasPowerKLAt f x_bar` directly implies
`VariationalAnalysis.HasLocalSubdiffKLAt f x_bar`. -/
theorem HasPowerKLAt.hasLocalSubdiffKLAt {f : E → EReal} {x_bar : E}
    (h : HasPowerKLAt f x_bar) :
    VariationalAnalysis.HasLocalSubdiffKLAt f x_bar := by
  rcases h with ⟨⟨ξ₀, hξ₀⟩, η, hη, ρ, hρ, c, hc, θ, hθ, hkl⟩
  have hbot : f x_bar ≠ ⊥ := VariationalAnalysis.ne_bot_of_mem_limitingSubdiff hξ₀
  have htop : f x_bar ≠ ⊤ := VariationalAnalysis.ne_top_of_mem_limitingSubdiff hξ₀
  have hc' : 0 < c * (1 - θ) := mul_pos hc (sub_pos.mpr hθ.2)
  rw [VariationalAnalysis.hasLocalSubdiffKLAt_iff]
  refine ⟨hbot, htop, Metric.ball x_bar ρ, Metric.ball_mem_nhds x_bar hρ,
    η, TauCeti.lojasiewiczProfile (c * (1 - θ)) θ, ?_⟩
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile hη hc' hθ,
    fun x hx _ _ hval ξ hξ ↦ ?_⟩
  set a : ℝ := (f x).toReal - (f x_bar).toReal
  have ha_pos : 0 < a := sub_pos.mpr hval.1
  have h1 := hkl x hx ⟨ξ, hξ⟩ hval.1 hval.2
  rw [abs_of_pos ha_pos] at h1
  have hdist : Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x) ≤ ‖ξ‖ :=
    infDist_zero_limitingSubdiff_le_norm hξ
  have hderiv :
      deriv (TauCeti.lojasiewiczProfile (c * (1 - θ)) θ) a = c * (1 - θ) * a ^ (-θ) :=
    TauCeti.deriv_lojasiewiczProfile hθ.2 ha_pos
  rw [hderiv]
  calc (1 : ℝ)
      ≤ c * (1 - θ) * a ^ (-θ) *
          Metric.infDist (0 : E →L[ℝ] ℝ) (VariationalAnalysis.limitingSubdiff f x) := h1
    _ ≤ c * (1 - θ) * a ^ (-θ) * ‖ξ‖ :=
        mul_le_mul_of_nonneg_left hdist (mul_nonneg hc'.le (Real.rpow_nonneg ha_pos.le _))

/-- If `HasPowerKLAt f x` holds at every point `x` in the domain of `limitingSubdiff f`, then `f`
is a subdifferential Kurdyka–Łojasiewicz function (`VariationalAnalysis.IsSubdiffKLFun f`). -/
theorem isSubdiffKLFun_of_forall_hasPowerKLAt {f : E → EReal}
    (h : ∀ x, (VariationalAnalysis.limitingSubdiff f x).Nonempty → HasPowerKLAt f x) :
    VariationalAnalysis.IsSubdiffKLFun f := by
  rw [VariationalAnalysis.isSubdiffKLFun_iff]
  exact fun x hne ↦ (h x hne).hasLocalSubdiffKLAt

end KLBridges

section KLWitnesses

private lemma limitingSubdiff_coe_id (x : ℝ) :
    VariationalAnalysis.limitingSubdiff (fun t : ℝ ↦ (t : EReal)) x =
      {ContinuousLinearMap.id ℝ ℝ} := by
  rw [VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
    (g := fun t : ℝ ↦ t) contDiffAt_id, fderiv_fun_id]

private lemma infDist_limitingSubdiff_coe_id (x : ℝ) :
    Metric.infDist (0 : ℝ →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (fun t : ℝ ↦ (t : EReal)) x) = 1 := by
  rw [limitingSubdiff_coe_id x, Metric.infDist_singleton, dist_zero_left,
    ContinuousLinearMap.norm_id]

private lemma limitingSubdiff_coe_sq (x : ℝ) :
    VariationalAnalysis.limitingSubdiff (fun t : ℝ ↦ ((t ^ 2 : ℝ) : EReal)) x =
      {fderiv ℝ (fun t : ℝ ↦ t ^ 2) x} :=
  VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt
    ((contDiff_id.pow 2).contDiffAt)

private lemma infDist_limitingSubdiff_coe_sq (x : ℝ) :
    Metric.infDist (0 : ℝ →L[ℝ] ℝ)
      (VariationalAnalysis.limitingSubdiff (fun t : ℝ ↦ ((t ^ 2 : ℝ) : EReal)) x) =
      2 * |x| := by
  rw [limitingSubdiff_coe_sq x, Metric.infDist_singleton, dist_zero_left]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- Counterexample to `HasPowerKLAtLiteral`: the smooth linear functional `x ↦ (x : EReal)` on
`ℝ` fails the literal undifferentiated inequality `HasPowerKLAtLiteral` at `0`. -/
theorem not_hasPowerKLAtLiteral_coe_id :
    ¬ HasPowerKLAtLiteral (fun x : ℝ ↦ (x : EReal)) 0 := by
  rintro ⟨_, η, hη, ρ, hρ, c, hc, θ, hθ, hkl⟩
  have hp : 0 < 1 - θ := sub_pos.mpr hθ.2
  let u : ℝ := (2 * c)⁻¹
  have hu : 0 < u := inv_pos.mpr (by positivity)
  let x : ℝ := min (ρ / 2) (min (η / 2) (u ^ (1 - θ)⁻¹))
  have hx_pos : 0 < x :=
    lt_min (half_pos hρ) (lt_min (half_pos hη) (Real.rpow_pos_of_pos hu _))
  have hx_ball : x ∈ Metric.ball (0 : ℝ) ρ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hx_ne : (VariationalAnalysis.limitingSubdiff (fun t : ℝ ↦ (t : EReal)) x).Nonempty := by
    rw [limitingSubdiff_coe_id x]
    exact Set.singleton_nonempty _
  have hx_gt : ((0 : ℝ) : EReal).toReal < (x : EReal).toReal := by
    simpa using hx_pos
  have hx_lt : (x : EReal).toReal < ((0 : ℝ) : EReal).toReal + η := by
    simp only [EReal.toReal_coe, zero_add]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have h1 := hkl x hx_ball hx_ne hx_gt hx_lt
  simp only [EReal.toReal_coe, sub_zero] at h1
  rw [abs_of_pos hx_pos, infDist_limitingSubdiff_coe_id x, mul_one] at h1
  have hx_le : x ≤ u ^ (1 - θ)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hrpow : x ^ (1 - θ) ≤ u := by
    calc x ^ (1 - θ)
        ≤ (u ^ (1 - θ)⁻¹) ^ (1 - θ) := Real.rpow_le_rpow hx_pos.le hx_le hp.le
      _ = u ^ ((1 - θ)⁻¹ * (1 - θ)) := (Real.rpow_mul hu.le _ _).symm
      _ = u ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hp.ne']
      _ = u := Real.rpow_one u
  have hlt : c * x ^ (1 - θ) < 1 := by
    calc c * x ^ (1 - θ) ≤ c * u := mul_le_mul_of_nonneg_left hrpow hc.le
      _ = 1 / 2 := by simp only [u]; field_simp [hc.ne']
      _ < 1 := by norm_num
  linarith

/-- Counterexample to `HasPowerKLAtLiteral`: the smooth quadratic functional
`x ↦ ((x ^ 2 : ℝ) : EReal)` on `ℝ` fails the literal undifferentiated inequality
`HasPowerKLAtLiteral` at `0`. -/
theorem not_hasPowerKLAtLiteral_coe_sq :
    ¬ HasPowerKLAtLiteral (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 := by
  rintro ⟨_, η, hη, ρ, hρ, c, hc, θ, hθ, hkl⟩
  have hp : 0 ≤ 1 - θ := (sub_pos.mpr hθ.2).le
  have hsqrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  let x : ℝ := min (ρ / 2) (min (Real.sqrt η / 2) (min 1 (1 / (4 * c))))
  have hx_pos : 0 < x :=
    lt_min (half_pos hρ) (lt_min (half_pos hsqrt_pos) (lt_min zero_lt_one (by positivity)))
  have hx_ball : x ∈ Metric.ball (0 : ℝ) ρ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hx_ne :
      (VariationalAnalysis.limitingSubdiff (fun t : ℝ ↦ ((t ^ 2 : ℝ) : EReal)) x).Nonempty := by
    rw [limitingSubdiff_coe_sq x]
    exact Set.singleton_nonempty _
  have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
  have hx_gt : (((0 : ℝ) ^ 2 : ℝ) : EReal).toReal < ((x ^ 2 : ℝ) : EReal).toReal := by
    simp only [zero_pow (by norm_num : 2 ≠ 0), EReal.toReal_coe]
    exact hx_sq_pos
  have hx_lt_sqrt : x < Real.sqrt η :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hsqrt_pos)
  have hx_lt : ((x ^ 2 : ℝ) : EReal).toReal < (((0 : ℝ) ^ 2 : ℝ) : EReal).toReal + η := by
    simp only [zero_pow (by norm_num : 2 ≠ 0), EReal.toReal_coe, zero_add]
    calc x ^ 2 < (Real.sqrt η) ^ 2 := by nlinarith
      _ = η := Real.sq_sqrt hη.le
  have h1 := hkl x hx_ball hx_ne hx_gt hx_lt
  simp only [zero_pow (by norm_num : 2 ≠ 0), EReal.toReal_coe, sub_zero] at h1
  rw [abs_of_pos hx_sq_pos, infDist_limitingSubdiff_coe_sq x, abs_of_pos hx_pos] at h1
  have hx_le_one : x ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx_sq_le_one : x ^ 2 ≤ 1 := by nlinarith
  have hrpow_le_one : (x ^ 2) ^ (1 - θ) ≤ 1 :=
    Real.rpow_le_one hx_sq_pos.le hx_sq_le_one hp
  have hx_le_inv : x ≤ 1 / (4 * c) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlt : c * (x ^ 2) ^ (1 - θ) * (2 * x) < 1 := by
    calc c * (x ^ 2) ^ (1 - θ) * (2 * x)
        ≤ c * 1 * (2 * x) := by gcongr
      _ = (2 * c) * x := by ring
      _ ≤ (2 * c) * (1 / (4 * c)) := by gcongr
      _ = 1 / 2 := by field_simp [hc.ne']; norm_num
      _ < 1 := by norm_num
  linarith

/-- Non-vacuous positive witness for `HasPowerKLAt`: the linear functional `x ↦ (x : EReal)` on
`ℝ` satisfies `HasPowerKLAt` at `0` with `c = 1` and `θ = 0`. -/
theorem hasPowerKLAt_coe_id_zero :
    HasPowerKLAt (fun x : ℝ ↦ (x : EReal)) 0 := by
  refine ⟨?_, 1, one_pos, 1, one_pos, 1, one_pos, 0, ⟨le_rfl, zero_lt_one⟩,
    fun x _ _ hgt _ ↦ ?_⟩
  · rw [limitingSubdiff_coe_id 0]
    exact Set.singleton_nonempty _
  · simp only [EReal.toReal_coe, sub_zero] at hgt ⊢
    rw [abs_of_pos hgt, infDist_limitingSubdiff_coe_id x]
    simp

/-- Non-vacuous positive witness for `HasPowerKLAt`: the quadratic functional
`x ↦ ((x ^ 2 : ℝ) : EReal)` on `ℝ` satisfies `HasPowerKLAt` at `0` with `c = 1` and `θ = 1 / 2`. -/
theorem hasPowerKLAt_coe_sq_zero :
    HasPowerKLAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0 := by
  refine ⟨?_, 1, one_pos, 1, one_pos, 1, one_pos, 1 / 2, ⟨by norm_num, by norm_num⟩,
    fun x _ _ hgt _ ↦ ?_⟩
  · rw [limitingSubdiff_coe_sq 0]
    exact Set.singleton_nonempty _
  · simp only [zero_pow (by norm_num : 2 ≠ 0), EReal.toReal_coe, sub_zero] at hgt ⊢
    rw [abs_of_pos hgt, infDist_limitingSubdiff_coe_sq x]
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0] at hgt
      norm_num at hgt
    have habs_pos : 0 < |x| := abs_pos.mpr hx_ne
    have hrpow : (x ^ 2) ^ (-(1 / 2 : ℝ)) = |x|⁻¹ := by
      rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul habs_pos.le]
      norm_num [Real.rpow_neg_one]
    rw [hrpow]
    have heq : 1 * (1 - (1 / 2 : ℝ)) * |x|⁻¹ * (2 * |x|) = 1 := by
      field_simp [habs_pos.ne']
      norm_num
    linarith

end KLWitnesses

end Papers.arxiv_2403_10232
