module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moduli, `ω`-Semiconvexity, `C^{1,ω}` Spaces, Cones, and Concave Moduli

Core definitions and elementary properties for functions on a convex set that are both
`ω`-semiconvex and `ω`-semiconcave:

1. **Moduli and subadditivity**: `IsModulus` (nonnegative, nondecreasing on `[0, ∞)`,
   tending to `0` from the right at `0`), scaling, power moduli `t ↦ t ^ α`, and subadditivity
   `Papers.arxiv_2403_14901.IsSubadditiveOnIci`.
2. **Uniform continuity with modulus and `C^{1,ω}` / `C^{1,α}` spaces**:
   `UniformContinuousWithModulusOn`, `MemC1Modulus`, and `MemC1Alpha`.
3. **`ω`-semiconvexity and `ω`-semiconcavity**: `Papers.arxiv_2403_14901.IsOmegaSemiconvexOn`,
   `IsOmegaSemiconcaveOn`, two-sided characterization, and closure under subsets,
   modulus domination, nonnegative scaling, and translation.
4. **Cones and the class `𝒢_n(ω)`**: `IsPosCone`, `ContainsTranslatedCone`,
   `Papers.arxiv_2403_14901.InCalG`, failure of `C^{1,ω}` membership, and translation invariance.
5. **Nonnegative concave functions and Stechkin's lemma**: monotonicity, secant-ratio
   antitonicity, dilation inequality for nonnegative concave functions on `(0, ∞)` and `[0, ∞)`,
   subadditivity of concave moduli, and Stechkin's concave majorant lemma for subadditive moduli.

## Main declarations

* `IsModulus`, `isModulus_def`, `isModulus_iff`,
  `IsModulus.nonneg`, `IsModulus.mono`, `IsModulus.tendsto_zero`,
  `IsModulus.map_zero`, `IsModulus.const_mul`, `IsModulus.rpow`,
  `IsModulus.concaveOn_rpow`, `IsSubadditiveOnIci`, `isSubadditiveOnIci_def`,
  `Papers.arxiv_2403_14901.isSubadditiveOnIci_iff`.
* `UniformContinuousWithModulusOn`, `uniformContinuousWithModulusOn_def`,
  `uniformContinuousWithModulusOn_iff`, `UniformContinuousWithModulusOn.mono_set`,
  `Papers.arxiv_2403_14901.UniformContinuousWithModulusOn.mono_modulus`,
  `Papers.arxiv_2403_14901.UniformContinuousWithModulusOn.uniformContinuousOn`,
  `MemC1Modulus`, `memC1Modulus_def`, `memC1Modulus_iff`,
  `MemC1Alpha`, `memC1Alpha_def`, `memC1Alpha_iff`.
* `Papers.arxiv_2403_14901.IsOmegaSemiconvexOn`, `Papers.arxiv_2403_14901.isOmegaSemiconvexOn_def`,
  `Papers.arxiv_2403_14901.isOmegaSemiconvexOn_iff`, `Papers.arxiv_2403_14901.IsOmegaSemiconcaveOn`,
  `isOmegaSemiconcaveOn_def`, `isOmegaSemiconcaveOn_iff`,
  `isOmegaSemiconcaveOn_iff_le`, `isOmegaSemiconvex_and_semiconcave_iff`,
  `IsOmegaSemiconvexOn.subset`, `IsOmegaSemiconvexOn.mono_modulus`,
  `IsOmegaSemiconvexOn.const_mul`, `IsOmegaSemiconvexOn.comp_add_right`,
  `IsOmegaSemiconcaveOn.subset`, `IsOmegaSemiconcaveOn.mono_modulus`,
  `IsOmegaSemiconcaveOn.const_mul`, `IsOmegaSemiconcaveOn.comp_add_right`.
* `IsPosCone`, `isPosCone_def`, `isPosCone_iff`,
  `ContainsTranslatedCone`, `containsTranslatedCone_def`,
  `containsTranslatedCone_iff`, `InCalG`, `inCalG_def`, `inCalG_iff`,
  `Papers.arxiv_2403_14901.InCalG.not_memC1Modulus`, `Papers.arxiv_2403_14901.InCalG.of_add_image`.
* `concaveOn_Ioi_monotoneOn`, `concaveOn_Ioi_div_antitoneOn`,
  `concaveOn_Ioi_mul_le`, `concaveOn_Ici_monotoneOn`,
  `concaveOn_Ici_div_antitoneOn`, `concaveOn_Ici_mul_le`.
* `Papers.arxiv_2403_14901.IsModulus.subadditive_of_concaveOn`,
  `Papers.arxiv_2403_14901.IsModulus.exists_concave_between_of_subadditive`.

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`):
* Section 2 (Preliminaries): `\label{de_modulus}`, `$C^{1,\omega}(G)$` / `$C^{1,\alpha}(G)$`,
  `\label{de_semiconvex}`, `\label{re_additive}`, `\label{re_concave}`, `\label{de_gn}`,
  and `\label{re_gn}` (ii)–(iii).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_14901

/-! ### Moduli and Subadditivity -/

section Modulus

/-- A function `ω : ℝ → ℝ` is a *modulus* if it is nonnegative and nondecreasing on `[0, ∞)` and
satisfies `lim_{h → 0+} ω(h) = 0`. -/
def IsModulus (ω : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧
    Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- Definitional unfolding of `IsModulus`. -/
theorem isModulus_def (ω : ℝ → ℝ) :
    IsModulus ω ↔ (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧
      Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

@[simp, grind =]
theorem isModulus_iff (ω : ℝ → ℝ) :
    IsModulus ω ↔ (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧
      Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  Iff.rfl

/-- A modulus is nonnegative on `[0, ∞)`. -/
theorem IsModulus.nonneg {ω : ℝ → ℝ} (hω : IsModulus ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t :=
  hω.1 t ht

/-- A modulus is monotone on `[0, ∞)`. -/
theorem IsModulus.mono {ω : ℝ → ℝ} (hω : IsModulus ω) : MonotoneOn ω (Set.Ici 0) :=
  hω.2.1

/-- A modulus tends to `0` as the argument tends to `0` from the right. -/
theorem IsModulus.tendsto_zero {ω : ℝ → ℝ} (hω : IsModulus ω) :
    Filter.Tendsto ω (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  hω.2.2

/-- Every modulus vanishes at `0`. -/
theorem IsModulus.map_zero {ω : ℝ → ℝ} (hω : IsModulus ω) : ω 0 = 0 := by
  have hge : 0 ≤ ω 0 := hω.nonneg le_rfl
  have hle : ω 0 ≤ 0 := by
    refine ge_of_tendsto hω.tendsto_zero ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hω.mono (le_refl (0 : ℝ)) (le_of_lt ht) (le_of_lt ht)
  exact le_antisymm hle hge

/-- A nonnegative scalar multiple of a modulus is a modulus. -/
theorem IsModulus.const_mul {ω : ℝ → ℝ} (hω : IsModulus ω) {C : ℝ} (hC : 0 ≤ C) :
    IsModulus (fun t ↦ C * ω t) := by
  refine ⟨fun t ht ↦ mul_nonneg hC (hω.nonneg ht), ?_, ?_⟩
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (hω.mono hx hy hxy) hC
  · simpa only [mul_zero] using hω.tendsto_zero.const_mul C

/-- For every `α > 0`, the power function `t ↦ t ^ α` is a modulus. -/
theorem IsModulus.rpow {α : ℝ} (hα : 0 < α) : IsModulus (fun t : ℝ ↦ t ^ α) := by
  refine ⟨fun t ht ↦ Real.rpow_nonneg ht α, ?_, ?_⟩
  · intro x hx y _ hxy
    exact Real.rpow_le_rpow hx hxy hα.le
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 :=
      Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
    have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
    exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- For `α ∈ (0, 1]`, the power modulus `t ↦ t ^ α` is concave on `[0, ∞)`. -/
theorem IsModulus.concaveOn_rpow {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    ConcaveOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ α) :=
  Real.concaveOn_rpow hα.1.le hα.2

/-- A function `ω : ℝ → ℝ` is *subadditive on `[0, ∞)`* if `ω(x + h) ≤ ω(x) + ω(h)` for all
`x, h ≥ 0`. -/
def IsSubadditiveOnIci (ω : ℝ → ℝ) : Prop :=
  ∀ x ≥ 0, ∀ h ≥ 0, ω (x + h) ≤ ω x + ω h

/-- Definitional unfolding of `IsSubadditiveOnIci`. -/
theorem isSubadditiveOnIci_def (ω : ℝ → ℝ) :
    IsSubadditiveOnIci ω ↔ ∀ x ≥ 0, ∀ h ≥ 0, ω (x + h) ≤ ω x + ω h :=
  Iff.rfl

@[simp, grind =]
theorem isSubadditiveOnIci_iff (ω : ℝ → ℝ) :
    IsSubadditiveOnIci ω ↔ ∀ x ≥ 0, ∀ h ≥ 0, ω (x + h) ≤ ω x + ω h :=
  Iff.rfl

end Modulus

/-! ### Uniform Continuity with Modulus and `C^{1,ω}` / `C^{1,α}` Spaces -/

section UniformModulus

/-- A map `g : E → F` is *uniformly continuous on `s` with modulus `ω`* if
`dist (g x) (g y) ≤ ω (dist x y)` for all `x, y ∈ s`. -/
def UniformContinuousWithModulusOn {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (g : E → F) (s : Set E) (ω : ℝ → ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ ω (dist x y)

/-- Definitional unfolding of `UniformContinuousWithModulusOn`. -/
theorem uniformContinuousWithModulusOn_def {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (g : E → F) (s : Set E) (ω : ℝ → ℝ) :
    UniformContinuousWithModulusOn g s ω ↔
      ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ ω (dist x y) :=
  Iff.rfl

@[simp, grind =]
theorem uniformContinuousWithModulusOn_iff {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (g : E → F) (s : Set E) (ω : ℝ → ℝ) :
    UniformContinuousWithModulusOn g s ω ↔
      ∀ x ∈ s, ∀ y ∈ s, dist (g x) (g y) ≤ ω (dist x y) :=
  Iff.rfl

/-- Uniform continuity with a modulus restricts to subsets. -/
theorem UniformContinuousWithModulusOn.mono_set {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {g : E → F} {s t : Set E} {ω : ℝ → ℝ}
    (hg : UniformContinuousWithModulusOn g t ω) (hst : s ⊆ t) :
    UniformContinuousWithModulusOn g s ω :=
  fun x hx y hy ↦ hg x (hst hx) y (hst hy)

/-- Uniform continuity with a modulus is preserved when enlarging the modulus on `[0, ∞)`. -/
theorem UniformContinuousWithModulusOn.mono_modulus {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {g : E → F} {s : Set E} {ω₁ ω₂ : ℝ → ℝ}
    (hg : UniformContinuousWithModulusOn g s ω₁) (hω : ∀ t ≥ 0, ω₁ t ≤ ω₂ t) :
    UniformContinuousWithModulusOn g s ω₂ :=
  fun x hx y hy ↦ (hg x hx y hy).trans (hω (dist x y) dist_nonneg)

/-- A map uniformly continuous on `s` with a modulus `ω` is uniformly continuous on `s`. -/
theorem UniformContinuousWithModulusOn.uniformContinuousOn {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {g : E → F} {s : Set E} {ω : ℝ → ℝ}
    (hg : UniformContinuousWithModulusOn g s ω) (hω : IsModulus ω) :
    UniformContinuousOn g s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ω t < ε :=
    hω.tendsto_zero (Iio_mem_nhds hε)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hδ_lt⟩ := hev
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hdist | hdist
  · exact (hg x hx y hy).trans_lt (by rw [← hdist, hω.map_zero]; exact hε)
  · exact (hg x hx y hy).trans_lt
      (hδ_lt ⟨by simpa [Real.dist_eq, abs_of_pos hdist] using hxy, hdist⟩)

/-- A real-valued function `f` belongs to `C^{1,ω}(G)` if it is Fréchet differentiable at every
point of `G` and `fderiv ℝ f` is uniformly continuous on `G` with modulus `C * ω` for some
`C > 0`. -/
def MemC1Modulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) : Prop :=
  (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
    ∃ C > 0, UniformContinuousWithModulusOn (fderiv ℝ f) G (fun t ↦ C * ω t)

/-- Definitional unfolding of `MemC1Modulus`. -/
theorem memC1Modulus_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    MemC1Modulus G ω f ↔
      (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
        ∃ C > 0, UniformContinuousWithModulusOn (fderiv ℝ f) G (fun t ↦ C * ω t) :=
  Iff.rfl

@[simp, grind =]
theorem memC1Modulus_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    MemC1Modulus G ω f ↔
      (∀ x ∈ G, DifferentiableAt ℝ f x) ∧
        ∃ C > 0, UniformContinuousWithModulusOn (fderiv ℝ f) G (fun t ↦ C * ω t) :=
  Iff.rfl

/-- A real-valued function `f` belongs to `C^{1,α}(G)` if it belongs to `C^{1,ω}(G)` for the power
modulus `ω(t) = t ^ α`. -/
def MemC1Alpha {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set E) (α : ℝ) (f : E → ℝ) : Prop :=
  MemC1Modulus G (fun t ↦ t ^ α) f

/-- Definitional unfolding of `MemC1Alpha`. -/
theorem memC1Alpha_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set E) (α : ℝ) (f : E → ℝ) :
    MemC1Alpha G α f ↔ MemC1Modulus G (fun t ↦ t ^ α) f :=
  Iff.rfl

@[simp, grind =]
theorem memC1Alpha_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Set E) (α : ℝ) (f : E → ℝ) :
    MemC1Alpha G α f ↔ MemC1Modulus G (fun t ↦ t ^ α) f :=
  Iff.rfl

end UniformModulus

/-! ### `ω`-Semiconvexity and `ω`-Semiconcavity -/

section Semiconvex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is *`ω`-semiconvex on `G`* if for all `x, y ∈ G` and `l ∈ [0, 1]`,
`f (l • x + (1 - l) • y) ≤ l * f x + (1 - l) * f y + l * (1 - l) * ‖x - y‖ * ω ‖x - y‖`. -/
def IsOmegaSemiconvexOn (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ l ∈ Set.Icc (0 : ℝ) 1,
    f (l • x + (1 - l) • y) ≤
      l * f x + (1 - l) * f y + l * (1 - l) * ‖x - y‖ * ω ‖x - y‖

/-- Definitional unfolding of `IsOmegaSemiconvexOn`. -/
theorem isOmegaSemiconvexOn_def (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    IsOmegaSemiconvexOn G ω f ↔
      ∀ x ∈ G, ∀ y ∈ G, ∀ l ∈ Set.Icc (0 : ℝ) 1,
        f (l • x + (1 - l) • y) ≤
          l * f x + (1 - l) * f y + l * (1 - l) * ‖x - y‖ * ω ‖x - y‖ :=
  Iff.rfl

@[simp, grind =]
theorem isOmegaSemiconvexOn_iff (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    IsOmegaSemiconvexOn G ω f ↔
      ∀ x ∈ G, ∀ y ∈ G, ∀ l ∈ Set.Icc (0 : ℝ) 1,
        f (l • x + (1 - l) • y) ≤
          l * f x + (1 - l) * f y + l * (1 - l) * ‖x - y‖ * ω ‖x - y‖ :=
  Iff.rfl

/-- A function `f : E → ℝ` is *`ω`-semiconcave on `G`* if `-f` is `ω`-semiconvex on `G`. -/
def IsOmegaSemiconcaveOn (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) : Prop :=
  IsOmegaSemiconvexOn G ω (-f)

/-- Definitional unfolding of `IsOmegaSemiconcaveOn`. -/
theorem isOmegaSemiconcaveOn_def (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    IsOmegaSemiconcaveOn G ω f ↔ IsOmegaSemiconvexOn G ω (-f) :=
  Iff.rfl

@[simp, grind =]
theorem isOmegaSemiconcaveOn_iff (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    IsOmegaSemiconcaveOn G ω f ↔ IsOmegaSemiconvexOn G ω (-f) :=
  Iff.rfl

/-- Expanded lower-bound characterization of `ω`-semiconcavity. -/
theorem isOmegaSemiconcaveOn_iff_le (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    IsOmegaSemiconcaveOn G ω f ↔
      ∀ x ∈ G, ∀ y ∈ G, ∀ l ∈ Set.Icc (0 : ℝ) 1,
        l * f x + (1 - l) * f y - l * (1 - l) * ‖x - y‖ * ω ‖x - y‖ ≤
          f (l • x + (1 - l) • y) := by
  simp only [isOmegaSemiconcaveOn_iff, isOmegaSemiconvexOn_iff, Pi.neg_apply]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦
    forall_congr' fun l ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- A function is both `ω`-semiconvex and `ω`-semiconcave on `G` if and only if its chord error
is bounded by `l * (1 - l) * ‖x - y‖ * ω ‖x - y‖` in absolute value. -/
theorem isOmegaSemiconvex_and_semiconcave_iff (G : Set E) (ω : ℝ → ℝ) (f : E → ℝ) :
    (IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f) ↔
      ∀ x ∈ G, ∀ y ∈ G, ∀ l ∈ Set.Icc (0 : ℝ) 1,
        |f (l • x + (1 - l) • y) - (l * f x + (1 - l) * f y)| ≤
          l * (1 - l) * ‖x - y‖ * ω ‖x - y‖ := by
  rw [isOmegaSemiconvexOn_iff, isOmegaSemiconcaveOn_iff_le]
  constructor
  · rintro ⟨hcvx, hcav⟩ x hx y hy l hl
    rw [abs_le]
    have h1 := hcvx x hx y hy l hl
    have h2 := hcav x hx y hy l hl
    constructor <;> linarith
  · intro h
    refine ⟨fun x hx y hy l hl ↦ ?_, fun x hx y hy l hl ↦ ?_⟩
    · have habs := (abs_le.mp (h x hx y hy l hl)).2
      linarith
    · have habs := (abs_le.mp (h x hx y hy l hl)).1
      linarith

/-- `ω`-semiconvexity restricts to subsets. -/
theorem IsOmegaSemiconvexOn.subset {G₁ G₂ : Set E} {ω : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconvexOn G₂ ω f) (hG : G₁ ⊆ G₂) :
    IsOmegaSemiconvexOn G₁ ω f :=
  fun x hx y hy l hl ↦ hf x (hG hx) y (hG hy) l hl

/-- `ω`-semiconvexity is preserved when enlarging the modulus on `[0, ∞)`. -/
theorem IsOmegaSemiconvexOn.mono_modulus {G : Set E} {ω₁ ω₂ : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconvexOn G ω₁ f) (hω : ∀ t ≥ 0, ω₁ t ≤ ω₂ t) :
    IsOmegaSemiconvexOn G ω₂ f := by
  intro x hx y hy l hl
  have h1 := hf x hx y hy l hl
  have hcoeff : 0 ≤ l * (1 - l) * ‖x - y‖ :=
    mul_nonneg (mul_nonneg hl.1 (sub_nonneg.mpr hl.2)) (norm_nonneg _)
  have h2 : l * (1 - l) * ‖x - y‖ * ω₁ ‖x - y‖ ≤ l * (1 - l) * ‖x - y‖ * ω₂ ‖x - y‖ :=
    mul_le_mul_of_nonneg_left (hω ‖x - y‖ (norm_nonneg _)) hcoeff
  linarith

/-- Nonnegative scaling of an `ω`-semiconvex function scales the modulus by the same factor. -/
theorem IsOmegaSemiconvexOn.const_mul {G : Set E} {ω : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconvexOn G ω f) {c : ℝ} (hc : 0 ≤ c) :
    IsOmegaSemiconvexOn G (fun t ↦ c * ω t) (fun x ↦ c * f x) := by
  intro x hx y hy l hl
  have h1 := mul_le_mul_of_nonneg_left (hf x hx y hy l hl) hc
  linarith

/-- Right translation preserves `ω`-semiconvexity on the translated domain. -/
theorem IsOmegaSemiconvexOn.comp_add_right {G : Set E} {ω : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconvexOn G ω f) (b : E) :
    IsOmegaSemiconvexOn ((fun x ↦ x + b) ⁻¹' G) ω (fun x ↦ f (x + b)) := by
  intro x hx y hy l hl
  have hcomb : (l • x + (1 - l) • y) + b = l • (x + b) + (1 - l) • (y + b) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, add_sub_cancel, one_smul]
  have hsub : (x + b) - (y + b) = x - y := add_sub_add_right_eq_sub x y b
  have h1 := hf (x + b) hx (y + b) hy l hl
  simpa only [hcomb, hsub] using h1

/-- `ω`-semiconcavity restricts to subsets. -/
theorem IsOmegaSemiconcaveOn.subset {G₁ G₂ : Set E} {ω : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconcaveOn G₂ ω f) (hG : G₁ ⊆ G₂) :
    IsOmegaSemiconcaveOn G₁ ω f :=
  IsOmegaSemiconvexOn.subset hf hG

/-- `ω`-semiconcavity is preserved when enlarging the modulus on `[0, ∞)`. -/
theorem IsOmegaSemiconcaveOn.mono_modulus {G : Set E} {ω₁ ω₂ : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconcaveOn G ω₁ f) (hω : ∀ t ≥ 0, ω₁ t ≤ ω₂ t) :
    IsOmegaSemiconcaveOn G ω₂ f :=
  IsOmegaSemiconvexOn.mono_modulus hf hω

/-- Nonnegative scaling of an `ω`-semiconcave function scales the modulus by the same factor. -/
theorem IsOmegaSemiconcaveOn.const_mul {G : Set E} {ω : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconcaveOn G ω f) {c : ℝ} (hc : 0 ≤ c) :
    IsOmegaSemiconcaveOn G (fun t ↦ c * ω t) (fun x ↦ c * f x) := by
  have hneg : (-(fun x ↦ c * f x)) = fun x ↦ c * (-f) x := by
    ext x
    simp
  rw [isOmegaSemiconcaveOn_iff, hneg]
  exact IsOmegaSemiconvexOn.const_mul hf hc

/-- Right translation preserves `ω`-semiconcavity on the translated domain. -/
theorem IsOmegaSemiconcaveOn.comp_add_right {G : Set E} {ω : ℝ → ℝ} {f : E → ℝ}
    (hf : IsOmegaSemiconcaveOn G ω f) (b : E) :
    IsOmegaSemiconcaveOn ((fun x ↦ x + b) ⁻¹' G) ω (fun x ↦ f (x + b)) :=
  IsOmegaSemiconvexOn.comp_add_right hf b

end Semiconvex

/-! ### Cones and the Class `𝒢_n(ω)` -/

section ConesAndCalG

/-- A set `C` is a *positive cone* if `l • x ∈ C` for all `x ∈ C` and `l > 0`. -/
def IsPosCone {E : Type*} [SMul ℝ E] (C : Set E) : Prop :=
  ∀ x ∈ C, ∀ l : ℝ, 0 < l → l • x ∈ C

/-- Definitional unfolding of `IsPosCone`. -/
theorem isPosCone_def {E : Type*} [SMul ℝ E] (C : Set E) :
    IsPosCone C ↔ ∀ x ∈ C, ∀ l : ℝ, 0 < l → l • x ∈ C :=
  Iff.rfl

@[simp, grind =]
theorem isPosCone_iff {E : Type*} [SMul ℝ E] (C : Set E) :
    IsPosCone C ↔ ∀ x ∈ C, ∀ l : ℝ, 0 < l → l • x ∈ C :=
  Iff.rfl

/-- A set `G` *contains a translated cone* if there exist a positive cone `C` with nonempty
interior and a translation vector `b` such that `b + x ∈ G` for all `x ∈ C`. -/
def ContainsTranslatedCone {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (G : Set E) : Prop :=
  ∃ (C : Set E) (b : E), IsPosCone C ∧ (interior C).Nonempty ∧ ∀ x ∈ C, b + x ∈ G

/-- Definitional unfolding of `ContainsTranslatedCone`. -/
theorem containsTranslatedCone_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (G : Set E) :
    ContainsTranslatedCone G ↔
      ∃ (C : Set E) (b : E), IsPosCone C ∧ (interior C).Nonempty ∧ ∀ x ∈ C, b + x ∈ G :=
  Iff.rfl

@[simp, grind =]
theorem containsTranslatedCone_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (G : Set E) :
    ContainsTranslatedCone G ↔
      ∃ (C : Set E) (b : E), IsPosCone C ∧ (interior C).Nonempty ∧ ∀ x ∈ C, b + x ∈ G :=
  Iff.rfl

/-- The auxiliary class `𝒢_n(ω)` of open convex sets `G ⊂ ℝ^n` admitting a ray
`M = {a + l • x | l ≥ 0} ⊂ G` (`x ≠ 0`) and a `C¹` function `f` on `G` that is both
`ω`-semiconvex and `ω`-semiconcave on `G`, yet whose Fréchet derivative fails to be uniformly
continuous on `M` with modulus `C * ω` for every `C > 0`. -/
def InCalG (n : ℕ) (ω : ℝ → ℝ) (G : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen G ∧ Convex ℝ G ∧
    ∃ (a x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
      a ∈ G ∧ x ≠ 0 ∧ ContDiffOn ℝ 1 f G ∧
        IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f ∧
        (∀ l : ℝ, 0 ≤ l → a + l • x ∈ G) ∧
        ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f)
          {y | ∃ l : ℝ, 0 ≤ l ∧ y = a + l • x} (fun t ↦ C * ω t)

/-- Definitional unfolding of `InCalG`. -/
theorem inCalG_def (n : ℕ) (ω : ℝ → ℝ) (G : Set (EuclideanSpace ℝ (Fin n))) :
    InCalG n ω G ↔
      IsOpen G ∧ Convex ℝ G ∧
        ∃ (a x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
          a ∈ G ∧ x ≠ 0 ∧ ContDiffOn ℝ 1 f G ∧
            IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f ∧
            (∀ l : ℝ, 0 ≤ l → a + l • x ∈ G) ∧
            ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f)
              {y | ∃ l : ℝ, 0 ≤ l ∧ y = a + l • x} (fun t ↦ C * ω t) :=
  Iff.rfl

@[simp, grind =]
theorem inCalG_iff (n : ℕ) (ω : ℝ → ℝ) (G : Set (EuclideanSpace ℝ (Fin n))) :
    InCalG n ω G ↔
      IsOpen G ∧ Convex ℝ G ∧
        ∃ (a x : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ),
          a ∈ G ∧ x ≠ 0 ∧ ContDiffOn ℝ 1 f G ∧
            IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f ∧
            (∀ l : ℝ, 0 ≤ l → a + l • x ∈ G) ∧
            ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f)
              {y | ∃ l : ℝ, 0 ≤ l ∧ y = a + l • x} (fun t ↦ C * ω t) :=
  Iff.rfl

/-- Every set in `𝒢_n(ω)` admits a function that is both `ω`-semiconvex and `ω`-semiconcave on `G`
but does not belong to `C^{1,ω}(G)`. -/
theorem InCalG.not_memC1Modulus {n : ℕ} {ω : ℝ → ℝ} {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : InCalG n ω G) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOmegaSemiconvexOn G ω f ∧ IsOmegaSemiconcaveOn G ω f ∧ ¬ MemC1Modulus G ω f := by
  obtain ⟨_, _, a, x, f, _, _, _, hcvx, hcav, hray, hnot⟩ := hG
  refine ⟨f, hcvx, hcav, fun hmem ↦ ?_⟩
  obtain ⟨_, C, hC, huc⟩ := hmem
  have hsub : {y | ∃ l : ℝ, 0 ≤ l ∧ y = a + l • x} ⊆ G := by
    rintro y ⟨l, hl, rfl⟩
    exact hray l hl
  exact hnot C hC (huc.mono_set hsub)

/-- The class `𝒢_n(ω)` is invariant under translations: if `G + b ∈ 𝒢_n(ω)`, then `G ∈ 𝒢_n(ω)`. -/
theorem InCalG.of_add_image {n : ℕ} {ω : ℝ → ℝ} {G : Set (EuclideanSpace ℝ (Fin n))}
    {b : EuclideanSpace ℝ (Fin n)} (hGb : InCalG n ω ((fun y ↦ y + b) '' G)) :
    InCalG n ω G := by
  obtain ⟨hopen, hconv, a, x, f, ha, hx, hcd, hcvx, hcav, hray, hnot⟩ := hGb
  have hpre : (fun y ↦ y + b) ⁻¹' ((fun y ↦ y + b) '' G) = G :=
    Set.preimage_image_eq G (add_left_injective b)
  have hopenG : IsOpen G := hpre ▸ hopen.preimage (continuous_id.add continuous_const)
  have hconvG : Convex ℝ G := by
    intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc
    rw [← hpre, Set.mem_preimage]
    have hcomb : (c₁ • y₁ + c₂ • y₂) + b = c₁ • (y₁ + b) + c₂ • (y₂ + b) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hc, one_smul]
    rw [hcomb]
    exact hconv ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ hc₁ hc₂ hc
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (y + b)
  have haG : a - b ∈ G := by rw [← hpre, Set.mem_preimage, sub_add_cancel]; exact ha
  have hcdG : ContDiffOn ℝ 1 g G :=
    hcd.comp (contDiffOn_id.add contDiffOn_const) (fun y hy ↦ ⟨y, hy, rfl⟩)
  have hcvxG : IsOmegaSemiconvexOn G ω g := by simpa only [hpre] using hcvx.comp_add_right b
  have hcavG : IsOmegaSemiconcaveOn G ω g := by simpa only [hpre] using hcav.comp_add_right b
  have hrayG : ∀ l : ℝ, 0 ≤ l → (a - b) + l • x ∈ G := fun l hl ↦ by
    rw [← hpre, Set.mem_preimage, show (a - b) + l • x + b = a + l • x by abel]
    exact hray l hl
  have hnotG : ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ g)
      {y | ∃ l : ℝ, 0 ≤ l ∧ y = (a - b) + l • x} (fun t ↦ C * ω t) := by
    intro C hC huc
    apply hnot C hC
    rintro u ⟨lu, hlu, rfl⟩ v ⟨lv, hlv, rfl⟩
    have hstep := huc _ ⟨lu, hlu, rfl⟩ _ ⟨lv, hlv, rfl⟩
    simp only [g, fderiv_comp_add_right b] at hstep
    have hequ : (a - b) + lu • x + b = a + lu • x := by abel
    have heqv : (a - b) + lv • x + b = a + lv • x := by abel
    have hdist : dist ((a - b) + lu • x) ((a - b) + lv • x) = dist (a + lu • x) (a + lv • x) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    rwa [hequ, heqv, hdist] at hstep
  exact ⟨hopenG, hconvG, a - b, x, g, haG, hx, hcdG, hcvxG, hcavG, hrayG, hnotG⟩

end ConesAndCalG

/-! ### Nonnegative Concave Functions on `(0, ∞)` and `[0, ∞)` -/

section ConcavePositive

/-- A nonnegative concave function on `(0, ∞)` is nondecreasing on `(0, ∞)`. -/
theorem concaveOn_Ioi_monotoneOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi 0) f)
    (hnonneg : ∀ t > 0, 0 ≤ f t) : MonotoneOn f (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    push Not at hgt
    let m : ℝ := (f y - f x) / (y - x)
    have hm : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) (sub_pos.mpr hlt)
    have hstep : 0 < (f y + 1) / (-m) := div_pos (by linarith [hnonneg y hy]) (neg_pos.mpr hm)
    let z : ℝ := y + (f y + 1) / (-m)
    have hyz : y < z := by dsimp only [z]; linarith
    have hz : 0 < z := lt_trans hy hyz
    have hmul : f z - f y ≤ m * (z - y) :=
      (div_le_iff₀ (sub_pos.mpr hyz)).mp (hf.slope_anti_adjacent hx hz hlt hyz)
    have hcalc : m * (z - y) = -(f y + 1) := by
      rw [show z - y = (f y + 1) / (-m) by dsimp only [z]; ring]
      field_simp [hm.ne]
    linarith [hnonneg z hz]

/-- For a nonnegative concave function `f` on `(0, ∞)`, the ratio `t ↦ f t / t` is nonincreasing
on `(0, ∞)`. -/
theorem concaveOn_Ioi_div_antitoneOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi 0) f)
    (hnonneg : ∀ t > 0, 0 ≤ f t) : AntitoneOn (fun t ↦ f t / t) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hxpos : 0 < x := hx
    have hypos : 0 < y := hy
    have hgoal : x * f y ≤ y * f x := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let s : ℝ := min (x / 2) (ε / (f y + 1))
      have hs_pos : 0 < s :=
        lt_min (half_pos hxpos) (div_pos hε (by linarith [hnonneg y hypos]))
      have hs_lt_x : s < x := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hxpos)
      have hys_pos : 0 < y - s := by linarith
      have hys_ne : y - s ≠ 0 := hys_pos.ne'
      have ha_s : 0 ≤ (y - x) / (y - s) := div_nonneg (by linarith) hys_pos.le
      have hb_s : 0 ≤ (x - s) / (y - s) := div_nonneg (by linarith) hys_pos.le
      have hconc_s := hf.2 hs_pos hypos ha_s hb_s (by field_simp [hys_ne]; ring)
      simp only [smul_eq_mul] at hconc_s
      rw [show (y - x) / (y - s) * s + (x - s) / (y - s) * y = x by field_simp [hys_ne]; ring]
        at hconc_s
      have hmul_s : (y - x) * f s + (x - s) * f y ≤ (y - s) * f x := by
        have h1 := mul_le_mul_of_nonneg_left hconc_s hys_pos.le
        have h2 : (y - s) * ((y - x) / (y - s) * f s + (x - s) / (y - s) * f y) =
            (y - x) * f s + (x - s) * f y := by field_simp [hys_ne]
        linarith
      have hstep_s : x * f y ≤ y * f x + s * (f y - f x) := by
        linarith [mul_nonneg (sub_nonneg.mpr hxy) (hnonneg s hs_pos)]
      have hs_mul : s * (f y - f x) ≤ ε := by
        have h1 : s * (f y + 1) ≤ ε :=
          (le_div_iff₀ (by linarith [hnonneg y hypos])).mp (min_le_right _ _)
        have h2 : f y - f x ≤ f y + 1 := by linarith [hnonneg x hxpos]
        nlinarith [mul_le_mul_of_nonneg_left h2 hs_pos.le]
      linarith
    rw [div_le_div_iff₀ hypos hxpos]
    linarith

/-- For a nonnegative concave function `f` on `(0, ∞)`, `f (c * t) ≤ c * f t` whenever `t > 0`
and `c ≥ 1`. -/
theorem concaveOn_Ioi_mul_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ioi 0) f)
    (hnonneg : ∀ t > 0, 0 ≤ f t) {t c : ℝ} (ht : 0 < t) (hc : 1 ≤ c) :
    f (c * t) ≤ c * f t := by
  have hct_pos : 0 < c * t := mul_pos (by linarith) ht
  have h1 := concaveOn_Ioi_div_antitoneOn hf hnonneg ht hct_pos (by nlinarith)
  have h2 := mul_le_mul_of_nonneg_right h1 hct_pos.le
  field_simp [ht.ne', hct_pos.ne'] at h2
  linarith

/-- A nonnegative concave function on `[0, ∞)` is nondecreasing on `[0, ∞)`. -/
theorem concaveOn_Ici_monotoneOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hnonneg : ∀ t ≥ 0, 0 ≤ f t) : MonotoneOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  have hmono_pos := concaveOn_Ioi_monotoneOn (hf.subset Ioi_subset_Ici_self (convex_Ioi 0))
    (fun t ht ↦ hnonneg t ht.le)
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hypos
    · exact le_rfl
    · have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hconc := hf.2 (le_refl (0 : ℝ)) hy ha ha (by norm_num)
      simp only [smul_eq_mul] at hconc
      rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * y = y / 2 by ring] at hconc
      linarith [hmono_pos (half_pos hypos) hypos (by linarith)]
  · exact hmono_pos hxpos (lt_of_lt_of_le hxpos hxy) hxy

/-- For a nonnegative concave function `f` on `[0, ∞)`, the ratio `t ↦ f t / t` is nonincreasing
on `(0, ∞)`. -/
theorem concaveOn_Ici_div_antitoneOn {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hnonneg : ∀ t ≥ 0, 0 ≤ f t) : AntitoneOn (fun t ↦ f t / t) (Set.Ioi 0) :=
  concaveOn_Ioi_div_antitoneOn (hf.subset Ioi_subset_Ici_self (convex_Ioi 0))
    (fun t ht ↦ hnonneg t ht.le)

/-- For a nonnegative concave function `f` on `[0, ∞)`, `f (c * t) ≤ c * f t` whenever `t > 0`
and `c ≥ 1`. -/
theorem concaveOn_Ici_mul_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f)
    (hnonneg : ∀ t ≥ 0, 0 ≤ f t) {t c : ℝ} (ht : 0 < t) (hc : 1 ≤ c) :
    f (c * t) ≤ c * f t :=
  concaveOn_Ioi_mul_le (hf.subset Ioi_subset_Ici_self (convex_Ioi 0))
    (fun s hs ↦ hnonneg s hs.le) ht hc

end ConcavePositive

/-! ### Concave and Subadditive Moduli (Stechkin's Lemma) -/

section SubadditiveStechkin

/-- Every concave modulus is subadditive on `[0, ∞)`. -/
theorem IsModulus.subadditive_of_concaveOn {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hconc : ConcaveOn ℝ (Set.Ici 0) ω) : IsSubadditiveOnIci ω := by
  intro x hx h hh
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [zero_add, hω.map_zero, zero_add]
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · rw [add_zero, hω.map_zero, add_zero]
  have hspos : 0 < x + h := add_pos hxpos hhpos
  have hanti := concaveOn_Ici_div_antitoneOn hconc (fun t ht ↦ hω.nonneg ht)
  have h1 := mul_le_mul_of_nonneg_left (hanti hxpos hspos (by linarith)) hxpos.le
  have h2 := mul_le_mul_of_nonneg_left (hanti hhpos hspos (by linarith)) hhpos.le
  field_simp [hxpos.ne'] at h1
  field_simp [hhpos.ne'] at h2
  nlinarith

private lemma subadditive_nat_mul_le {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hsub : IsSubadditiveOnIci ω) (t : ℝ) (ht : 0 ≤ t) :
    ∀ k : ℕ, ω ((k : ℝ) * t) ≤ (k : ℝ) * ω t
  | 0 => by simp [hω.map_zero]
  | k + 1 => by
      have hk : ω ((k : ℝ) * t) ≤ (k : ℝ) * ω t := subadditive_nat_mul_le hω hsub t ht k
      have h1 : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by push_cast; ring
      rw [h1]
      have h2 := hsub ((k : ℝ) * t) (mul_nonneg (Nat.cast_nonneg k) ht) t ht
      push_cast
      linarith

private lemma subadditive_le_one_add_div_mul {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hsub : IsSubadditiveOnIci ω) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    ω x ≤ (1 + x / t) * ω t := by
  let k : ℕ := Nat.floor (x / t)
  have hxt_nonneg : 0 ≤ x / t := div_nonneg hx ht.le
  have hk_le : (k : ℝ) ≤ x / t := Nat.floor_le hxt_nonneg
  have hlt : x / t < (k : ℝ) + 1 := Nat.lt_floor_add_one (x / t)
  have hx_le : x ≤ ((k + 1 : ℕ) : ℝ) * t := by
    have h1 := mul_le_mul_of_nonneg_right hlt.le ht.le
    have h2 : (x / t) * t = x := div_mul_cancel₀ x ht.ne'
    push_cast
    linarith
  have hmono : ω x ≤ ω (((k + 1 : ℕ) : ℝ) * t) :=
    hω.mono hx (mul_nonneg (Nat.cast_nonneg _) ht.le) hx_le
  have hnat : ω (((k + 1 : ℕ) : ℝ) * t) ≤ ((k + 1 : ℕ) : ℝ) * ω t :=
    subadditive_nat_mul_le hω hsub t ht.le (k + 1)
  have hcoeff : ((k + 1 : ℕ) : ℝ) ≤ 1 + x / t := by
    push_cast
    linarith
  exact hmono.trans (hnat.trans (mul_le_mul_of_nonneg_right hcoeff (hω.nonneg ht.le)))

/-- **Stechkin's lemma**: for every subadditive modulus `ω`, there exists a concave modulus `φ`
such that `ω t ≤ φ t ≤ 2 * ω t` for all `t ≥ 0`. -/
theorem IsModulus.exists_concave_between_of_subadditive {ω : ℝ → ℝ} (hω : IsModulus ω)
    (hsub : IsSubadditiveOnIci ω) :
    ∃ φ : ℝ → ℝ, IsModulus φ ∧ ConcaveOn ℝ (Set.Ici 0) φ ∧
      ∀ t ≥ 0, ω t ≤ φ t ∧ φ t ≤ 2 * ω t := by
  let φ : ℝ → ℝ := fun x ↦ ⨅ (t : {t : ℝ // 0 < t}), (1 + x / t.1) * ω t.1
  have hbdd : ∀ x ≥ 0, BddBelow (Set.range fun t : {t : ℝ // 0 < t} ↦ (1 + x / t.1) * ω t.1) := by
    intro x hx
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact mul_nonneg (by linarith [div_nonneg hx t.2.le]) (hω.nonneg t.2.le)
  have hlower : ∀ x ≥ 0, ω x ≤ φ x := by
    intro x hx
    exact le_ciInf fun t ↦ subadditive_le_one_add_div_mul hω hsub hx t.2
  have hupper : ∀ x ≥ 0, φ x ≤ 2 * ω x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have hle : φ 0 ≤ 0 := by
        refine ge_of_tendsto hω.tendsto_zero ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hstep : φ 0 ≤ (1 + 0 / t) * ω t :=
          ciInf_le (hbdd 0 le_rfl) ⟨t, ht⟩
        simpa only [zero_div, add_zero, one_mul] using hstep
      simpa only [hω.map_zero, mul_zero] using hle
    · have hstep : φ x ≤ (1 + x / x) * ω x :=
        ciInf_le (hbdd x hx) ⟨x, hxpos⟩
      have hxx : 1 + x / x = 2 := by
        rw [div_self hxpos.ne']
        norm_num
      rwa [hxx] at hstep
  have hnonneg : ∀ x ≥ 0, 0 ≤ φ x :=
    fun x hx ↦ (hω.nonneg hx).trans (hlower x hx)
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    intro x hx y hy hxy
    refine le_ciInf fun t ↦ ?_
    have h1 : φ x ≤ (1 + x / t.1) * ω t.1 := ciInf_le (hbdd x hx) t
    have h2 : (1 + x / t.1) * ω t.1 ≤ (1 + y / t.1) * ω t.1 := by
      refine mul_le_mul_of_nonneg_right ?_ (hω.nonneg t.2.le)
      linarith [div_le_div_of_nonneg_right hxy t.2.le]
    exact h1.trans h2
  have htendsto : Filter.Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hω.tendsto_zero.const_mul 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hnonneg t (le_of_lt ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hupper t (le_of_lt ht)
  have hconc : ConcaveOn ℝ (Set.Ici 0) φ := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    refine le_ciInf fun t ↦ ?_
    have hax : a * φ x ≤ a * ((1 + x / t.1) * ω t.1) :=
      mul_le_mul_of_nonneg_left (ciInf_le (hbdd x hx) t) ha
    have hby : b * φ y ≤ b * ((1 + y / t.1) * ω t.1) :=
      mul_le_mul_of_nonneg_left (ciInf_le (hbdd y hy) t) hb
    have hlin : a * ((1 + x / t.1) * ω t.1) + b * ((1 + y / t.1) * ω t.1) =
        (1 + (a * x + b * y) / t.1) * ω t.1 := by
      have ht_ne : t.1 ≠ 0 := t.2.ne'
      have h1 : a * (1 + x / t.1) + b * (1 + y / t.1) = 1 + (a * x + b * y) / t.1 := by
        calc
          a * (1 + x / t.1) + b * (1 + y / t.1)
              = (a + b) + (a * x + b * y) / t.1 := by field_simp [ht_ne]; ring
          _ = 1 + (a * x + b * y) / t.1 := by rw [hab]
      calc
        a * ((1 + x / t.1) * ω t.1) + b * ((1 + y / t.1) * ω t.1)
            = (a * (1 + x / t.1) + b * (1 + y / t.1)) * ω t.1 := by ring
        _ = (1 + (a * x + b * y) / t.1) * ω t.1 := by rw [h1]
    simp only [smul_eq_mul]
    linarith
  exact ⟨φ, ⟨hnonneg, hmono, htendsto⟩, hconc, fun t ht ↦ ⟨hlower t ht, hupper t ht⟩⟩

end SubadditiveStechkin

end Papers.arxiv_2403_14901
