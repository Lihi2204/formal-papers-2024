/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mita Dimpho Ramabulana, "On the Existence
   of an Extremal Function for the Delsarte Extremal Problem", arXiv:2407.04410,
   https://arxiv.org/abs/2407.04410v5. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.BochnerIntegralNonneg
import PaperLib.Analysis.HarmonicAnalysis.PositiveDefiniteGroup.SubgroupExtension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# The Delsarte Function Class and Delsarte Constant on Locally Compact Abelian Groups

This module formalizes the foundational definitions and preliminary properties from the
Introduction and Section 1 ("Notation and Preliminaries") of Mita Dimpho Ramabulana,
*On the Existence of an Extremal Function for the Delsarte Extremal Problem* (`arXiv:2407.04410`):

1. **Positive and negative parts (`posPart`, `negPart`)**: pointwise definitions and algebraic,
   continuity, and integrability properties.
2. **The Delsarte class (`delsarteClass`) and Delsarte constant (`delsarteConstant`)**:
   $\mathcal{G}_G(\Omega) = \{f \in P_1(G) \cap L^1(G) : \mathrm{supp}(f_+) \subseteq \Omega\}$ and
   $\mathcal{D}_G(\Omega) = \sup_{f \in \mathcal{G}_G(\Omega)} \int_G f \, \mathrm{d}\lambda_G$,
   together with extremal functions (`IsExtremalFunction`) and extremal sequences
   (`IsExtremalSequence`).
3. **Convexity, automatic $L^1$/$L^2$ bounds, and nonemptiness characterization**:
   - Convexity of `delsarteClass μ Ω` (`delsarteClass_convex`).
   - Nonnegativity and upper bound $0 \le \int_G f \, \mathrm{d}\mu \le \mu(\Omega)$
     (`zero_le_integral_of_mem_delsarteClass`, `integral_le_measureReal_of_mem_delsarteClass`),
     and uniform $L^2$ bound (`memLp_two_of_mem_delsarteClass`,
     `norm_toLp_le_of_mem_delsarteClass`).
   - Automatic $L^1$ membership from $f \in P_1(G)$ and $\mathrm{supp}(f_+) \subseteq \Omega$
     when $\mu(\Omega) < \infty$ (`mem_delsarteClass_of_tsupport_posPart_subset`).
   - Nonemptiness equivalence $\mathcal{G}_G(\Omega) \ne \emptyset \iff 0 \in \mathrm{int}(\Omega)$
     (`delsarteClass_nonempty_iff_zero_mem_interior`) and strict positivity
     $0 < \mathcal{D}_G(\Omega)$ when $0 \in \mathrm{int}(\Omega)$
     (`delsarteConstant_pos_of_zero_mem_interior`).

## Main declarations

* `Papers.arxiv_2407_04410.posPart`, `Papers.arxiv_2407_04410.negPart`.
* `Papers.arxiv_2407_04410.delsarteClass`, `Papers.arxiv_2407_04410.delsarteConstant`,
  `Papers.arxiv_2407_04410.IsExtremalFunction`, `Papers.arxiv_2407_04410.IsExtremalSequence`.
* `Papers.arxiv_2407_04410.delsarteClass_convex`,
  `Papers.arxiv_2407_04410.mem_delsarteClass_of_tsupport_posPart_subset`,
  `Papers.arxiv_2407_04410.delsarteClass_nonempty_iff_zero_mem_interior`,
  `Papers.arxiv_2407_04410.delsarteConstant_pos_of_zero_mem_interior`,
  `Papers.arxiv_2407_04410.exists_isExtremalSequence`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.04410`, lines 79–137):
* Equation (3) (`\mathcal{G}_G(\Omega)`): `delsarteClass`.
* Equation (4) (`\mathcal{D}_G(\Omega)`): `delsarteConstant`.
* Introduction nonemptiness equivalence (lines 107–108):
  `delsarteClass_nonempty_iff_zero_mem_interior`.
* Introduction automatic $L^1$ remark (line 109):
  `mem_delsarteClass_of_tsupport_posPart_subset`.
* Preliminaries integral nonnegativity (line 130):
  `zero_le_integral_of_mem_delsarteClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_04410

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

/-! ### 1. Positive and negative parts -/

section PosNegPart

variable {G : Type*}

/-- Pointwise positive part `f₊(g) = max (f g) 0` of a real-valued function `f : G → ℝ`. -/
@[expose]
def posPart (f : G → ℝ) (g : G) : ℝ := max (f g) 0

/-- Function-level unfolding of `posPart`. -/
theorem posPart_def (f : G → ℝ) : posPart f = fun g ↦ max (f g) 0 := rfl

/-- Pointwise evaluation of `posPart`. -/
@[simp, grind =]
theorem posPart_apply (f : G → ℝ) (g : G) : posPart f g = max (f g) 0 := rfl

/-- Pointwise negative part `f₋(g) = max (-f g) 0` of a real-valued function `f : G → ℝ`. -/
@[expose]
def negPart (f : G → ℝ) (g : G) : ℝ := max (-f g) 0

/-- Function-level unfolding of `negPart`. -/
theorem negPart_def (f : G → ℝ) : negPart f = fun g ↦ max (-f g) 0 := rfl

/-- Pointwise evaluation of `negPart`. -/
@[simp, grind =]
theorem negPart_apply (f : G → ℝ) (g : G) : negPart f g = max (-f g) 0 := rfl

theorem posPart_nonneg (f : G → ℝ) (g : G) : 0 ≤ posPart f g := le_max_right _ _

theorem negPart_nonneg (f : G → ℝ) (g : G) : 0 ≤ negPart f g := le_max_right _ _

theorem le_posPart (f : G → ℝ) (g : G) : f g ≤ posPart f g := le_max_left _ _

theorem posPart_sub_negPart (f : G → ℝ) (g : G) : posPart f g - negPart f g = f g := by
  dsimp only [posPart, negPart]
  rcases le_total 0 (f g) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]

theorem posPart_add_negPart (f : G → ℝ) (g : G) : posPart f g + negPart f g = |f g| := by
  dsimp only [posPart, negPart]
  rcases le_total 0 (f g) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]

theorem posPart_add_le (f₁ f₂ : G → ℝ) (g : G) :
    posPart (f₁ + f₂) g ≤ posPart f₁ g + posPart f₂ g := by
  dsimp only [posPart, Pi.add_apply]
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem posPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : G → ℝ) (g : G) :
    posPart (c • f) g = c * posPart f g := by
  dsimp only [posPart, Pi.smul_apply, smul_eq_mul]
  rcases le_total 0 (f g) with h | h
  · rw [max_eq_left (mul_nonneg hc h), max_eq_left h]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc h), max_eq_right h, mul_zero]

theorem continuous_posPart [TopologicalSpace G] {f : G → ℝ} (hf : Continuous f) :
    Continuous (posPart f) :=
  hf.max continuous_const

theorem continuous_negPart [TopologicalSpace G] {f : G → ℝ} (hf : Continuous f) :
    Continuous (negPart f) :=
  hf.neg.max continuous_const

theorem integrable_posPart_of_integrable [MeasurableSpace G] {μ : Measure G} {f : G → ℝ}
    (hf : Integrable f μ) : Integrable (posPart f) μ :=
  hf.sup (integrable_zero G ℝ μ)

theorem integrable_negPart_of_integrable [MeasurableSpace G] {μ : Measure G} {f : G → ℝ}
    (hf : Integrable f μ) : Integrable (negPart f) μ :=
  hf.neg.sup (integrable_zero G ℝ μ)

end PosNegPart

/-! ### 2. The Delsarte class and Delsarte constant -/

section Definitions

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Delsarte function class $\mathcal{G}_G(\Omega)$ of continuous real-valued
positive-definite functions $f \colon G \to \mathbb{R}$ with $f(0) = 1$, $f \in L^1(\mu)$, and
$\mathrm{tsupport}(f_+) \subseteq \Omega$. -/
@[expose]
def delsarteClass (μ : Measure G) (Ω : Set G) : Set (G → ℝ) :=
  {f : G → ℝ | Continuous f ∧ TauCeti.IsPositiveDefiniteSub (fun g ↦ (f g : ℂ)) ∧
    f 0 = 1 ∧ Integrable f μ ∧ tsupport (posPart f) ⊆ Ω}

/-- Membership characterization for `delsarteClass`. -/
@[simp, grind =]
theorem mem_delsarteClass_iff {μ : Measure G} {Ω : Set G} {f : G → ℝ} :
    f ∈ delsarteClass μ Ω ↔
      Continuous f ∧ TauCeti.IsPositiveDefiniteSub (fun g ↦ (f g : ℂ)) ∧
        f 0 = 1 ∧ Integrable f μ ∧ tsupport (posPart f) ⊆ Ω :=
  Iff.rfl

/-- The Delsarte extremal constant
$\mathcal{D}_G(\Omega) = \sup_{f \in \mathcal{G}_G(\Omega)} \int_G f(g)\,\mathrm{d}\mu(g)$. -/
@[expose]
noncomputable def delsarteConstant (μ : Measure G) (Ω : Set G) : ℝ :=
  sSup ((fun f : G → ℝ ↦ ∫ g, f g ∂μ) '' delsarteClass μ Ω)

/-- Definitional unfolding of `delsarteConstant`. -/
theorem delsarteConstant_def (μ : Measure G) (Ω : Set G) :
    delsarteConstant μ Ω = sSup ((fun f : G → ℝ ↦ ∫ g, f g ∂μ) '' delsarteClass μ Ω) :=
  rfl

/-- A function `f : G → ℝ` is an **extremal function** for $\mathcal{D}_G(\Omega)$ if
$f \in \mathcal{G}_G(\Omega)$ and $\int_G f \, \mathrm{d}\mu = \mathcal{D}_G(\Omega)$. -/
@[expose]
def IsExtremalFunction (μ : Measure G) (Ω : Set G) (f : G → ℝ) : Prop :=
  f ∈ delsarteClass μ Ω ∧ (∫ g, f g ∂μ) = delsarteConstant μ Ω

/-- Definitional unfolding of `IsExtremalFunction`. -/
theorem isExtremalFunction_iff {μ : Measure G} {Ω : Set G} {f : G → ℝ} :
    IsExtremalFunction μ Ω f ↔ f ∈ delsarteClass μ Ω ∧ (∫ g, f g ∂μ) = delsarteConstant μ Ω :=
  Iff.rfl

/-- A sequence `(f_n)_{n \in \mathbb{N}}` is a **$\mathcal{D}_G(\Omega)$-extremal sequence** if
each $f_n \in \mathcal{G}_G(\Omega)$ and $\int_G f_n \, \mathrm{d}\mu \to \mathcal{D}_G(\Omega)$. -/
@[expose]
def IsExtremalSequence (μ : Measure G) (Ω : Set G) (f : ℕ → G → ℝ) : Prop :=
  (∀ n, f n ∈ delsarteClass μ Ω) ∧ Tendsto (fun n ↦ ∫ g, f n g ∂μ) atTop (𝓝 (delsarteConstant μ Ω))

/-- Definitional unfolding of `IsExtremalSequence`. -/
theorem isExtremalSequence_iff {μ : Measure G} {Ω : Set G} {f : ℕ → G → ℝ} :
    IsExtremalSequence μ Ω f ↔
      (∀ n, f n ∈ delsarteClass μ Ω) ∧
        Tendsto (fun n ↦ ∫ g, f n g ∂μ) atTop (𝓝 (delsarteConstant μ Ω)) :=
  Iff.rfl

end Definitions

/-! ### 3. Convexity, integrability, and bounds -/

section Properties

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Delsarte class `delsarteClass μ Ω` is convex. -/
theorem delsarteClass_convex (μ : Measure G) (Ω : Set G) : Convex ℝ (delsarteClass μ Ω) := by
  rintro f₁ hf₁ f₂ hf₂ a b ha hb hab
  rcases mem_delsarteClass_iff.mp hf₁ with ⟨hf₁_cont, hf₁_pd, hf₁_zero, hf₁_int, hf₁_supp⟩
  rcases mem_delsarteClass_iff.mp hf₂ with ⟨hf₂_cont, hf₂_pd, hf₂_zero, hf₂_int, hf₂_supp⟩
  refine mem_delsarteClass_iff.mpr ⟨(hf₁_cont.const_smul a).add (hf₂_cont.const_smul b), ?_, ?_,
    (hf₁_int.smul a).add (hf₂_int.smul b), ?_⟩
  · have heq : (fun g ↦ (((a • f₁ + b • f₂) g : ℝ) : ℂ)) =
        fun g ↦ (a : ℂ) * (f₁ g : ℂ) + (b : ℂ) * (f₂ g : ℂ) := by ext g; simp
    rw [heq]
    exact (hf₁_pd.const_mul (Complex.zero_le_real.mpr ha)).add
      (hf₂_pd.const_mul (Complex.zero_le_real.mpr hb))
  · simp [hf₁_zero, hf₂_zero, hab]
  · refine (closure_minimal (fun g hg ↦ ?_)
      ((isClosed_tsupport (f := posPart f₁)).union (isClosed_tsupport (f := posPart f₂)))).trans
        (Set.union_subset hf₁_supp hf₂_supp)
    have hpos : 0 < posPart (a • f₁ + b • f₂) g :=
      lt_of_le_of_ne (posPart_nonneg _ g) (Ne.symm (Function.mem_support.mp hg))
    have hle : posPart (a • f₁ + b • f₂) g ≤ a * posPart f₁ g + b * posPart f₂ g :=
      (posPart_add_le (a • f₁) (b • f₂) g).trans_eq
        (by rw [posPart_smul_of_nonneg ha, posPart_smul_of_nonneg hb])
    have hor : 0 < a * posPart f₁ g ∨ 0 < b * posPart f₂ g := by
      by_contra hnot; push Not at hnot; linarith
    rcases hor with h1 | h2
    · have hne1 : posPart f₁ g ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
      exact Or.inl (subset_tsupport (posPart f₁) hne1)
    · have hne2 : posPart f₂ g ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2; exact lt_irrefl 0 h2
      exact Or.inr (subset_tsupport (posPart f₂) hne2)

/-- Every function `f ∈ delsarteClass μ Ω` satisfies `|f g| ≤ 1` for all `g : G`. -/
theorem abs_le_one_of_mem_delsarteClass {μ : Measure G} {Ω : Set G} {f : G → ℝ}
    (hf : f ∈ delsarteClass μ Ω) (g : G) : |f g| ≤ 1 := by
  rcases mem_delsarteClass_iff.mp hf with ⟨_, hf_pd, hf_zero, _, _⟩
  have h := hf_pd.norm_apply_le_map_zero_re g
  simpa [hf_zero] using h

/-- Every function `f ∈ delsarteClass μ Ω` satisfies `posPart f g ≤ Ω.indicator 1 g`. -/
theorem posPart_le_indicator_of_mem_delsarteClass {μ : Measure G} {Ω : Set G} {f : G → ℝ}
    (hf : f ∈ delsarteClass μ Ω) (g : G) : posPart f g ≤ Ω.indicator (1 : G → ℝ) g := by
  by_cases hg : g ∈ Ω
  · rw [Set.indicator_of_mem hg, Pi.one_apply]
    exact max_le ((le_abs_self _).trans (abs_le_one_of_mem_delsarteClass hf g)) zero_le_one
  · rw [Set.indicator_of_notMem hg]
    have hnot : g ∉ tsupport (posPart f) := fun hmem ↦
      hg ((mem_delsarteClass_iff.mp hf).2.2.2.2 hmem)
    exact (image_eq_zero_of_notMem_tsupport hnot).le

/-- Every function `f ∈ delsarteClass μ Ω` satisfies `f g ≤ Ω.indicator 1 g`. -/
theorem le_indicator_of_mem_delsarteClass {μ : Measure G} {Ω : Set G} {f : G → ℝ}
    (hf : f ∈ delsarteClass μ Ω) (g : G) : f g ≤ Ω.indicator (1 : G → ℝ) g :=
  (le_posPart f g).trans (posPart_le_indicator_of_mem_delsarteClass hf g)

/-- For any measurable `Ω` of finite measure, every `f ∈ delsarteClass μ Ω` satisfies
`∫ g, posPart f g ∂μ ≤ (μ Ω).toReal`. -/
theorem integral_posPart_le_measureReal_of_mem_delsarteClass {μ : Measure G} {Ω : Set G}
    (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞) {f : G → ℝ} (hf : f ∈ delsarteClass μ Ω) :
    ∫ g, posPart f g ∂μ ≤ (μ Ω).toReal := by
  have hint_ind : Integrable (Ω.indicator (1 : G → ℝ)) μ :=
    (integrableOn_const (C := (1 : ℝ)) (hs := hΩ_top.ne)).integrable_indicator hΩ
  refine (integral_mono (integrable_posPart_of_integrable (mem_delsarteClass_iff.mp hf).2.2.2.1)
    hint_ind (posPart_le_indicator_of_mem_delsarteClass hf)).trans_eq ?_
  rw [integral_indicator_one hΩ, Measure.real_def]

/-- For any measurable `Ω` of finite measure, every `f ∈ delsarteClass μ Ω` satisfies
`∫ g, f g ∂μ ≤ (μ Ω).toReal`. -/
theorem integral_le_measureReal_of_mem_delsarteClass {μ : Measure G} {Ω : Set G}
    (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞) {f : G → ℝ} (hf : f ∈ delsarteClass μ Ω) :
    ∫ g, f g ∂μ ≤ (μ Ω).toReal :=
  (integral_mono (mem_delsarteClass_iff.mp hf).2.2.2.1
    (integrable_posPart_of_integrable (mem_delsarteClass_iff.mp hf).2.2.2.1)
    (le_posPart f)).trans (integral_posPart_le_measureReal_of_mem_delsarteClass hΩ hΩ_top hf)

/-- Every `f ∈ delsarteClass μ Ω` belongs to `L²(μ)`. -/
theorem memLp_two_of_mem_delsarteClass [BorelSpace G] {μ : Measure G} {Ω : Set G} {f : G → ℝ}
    (hf : f ∈ delsarteClass μ Ω) : MemLp f 2 μ := by
  rcases mem_delsarteClass_iff.mp hf with ⟨hf_cont, _, _, hf_int, _⟩
  have hsq_int : Integrable (fun g ↦ ‖f g‖ ^ 2) μ := by
    refine hf_int.norm.mono' (hf_cont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_of_mem_delsarteClass hf g)
  exact (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr hsq_int

/-- If $0 \notin \mathrm{int}(\Omega)$, then `delsarteClass μ Ω = ∅`. -/
theorem delsarteClass_empty_of_zero_notMem_interior {μ : Measure G} {Ω : Set G}
    (h0 : (0 : G) ∉ interior Ω) : delsarteClass μ Ω = ∅ := by
  ext f; simp only [mem_empty_iff_false, iff_false]; intro hf
  rcases mem_delsarteClass_iff.mp hf with ⟨hf_cont, _, hf_zero, _, hf_supp⟩
  have hopen : IsOpen {g : G | (0 : ℝ) < f g} := isOpen_lt continuous_const hf_cont
  have hsub : {g : G | (0 : ℝ) < f g} ⊆ Ω := fun g hg ↦ by
    have hne : posPart f g ≠ 0 := by
      change max (f g) 0 ≠ 0; rw [max_eq_left (le_of_lt hg)]; exact ne_of_gt hg
    exact hf_supp (subset_tsupport (posPart f) hne)
  exact h0 (interior_maximal hsub hopen (by simp [hf_zero]))

/-- The image of `delsarteClass μ Ω` under `f ↦ ∫ g, f g ∂μ` is bounded above by `(μ Ω).toReal`
whenever `Ω` is measurable of finite measure. -/
theorem bddAbove_integral_image_delsarteClass {μ : Measure G} {Ω : Set G}
    (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞) :
    BddAbove ((fun f : G → ℝ ↦ ∫ g, f g ∂μ) '' delsarteClass μ Ω) :=
  ⟨(μ Ω).toReal, by
    rintro _ ⟨f, hf, rfl⟩; exact integral_le_measureReal_of_mem_delsarteClass hΩ hΩ_top hf⟩

/-- Every `f ∈ delsarteClass μ Ω` satisfies `∫ g, f g ∂μ ≤ delsarteConstant μ Ω` when `Ω` is
measurable of finite measure. -/
theorem integral_le_delsarteConstant {μ : Measure G} {Ω : Set G}
    (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞)
    {f : G → ℝ} (hf : f ∈ delsarteClass μ Ω) : ∫ g, f g ∂μ ≤ delsarteConstant μ Ω :=
  le_csSup (bddAbove_integral_image_delsarteClass hΩ hΩ_top) (Set.mem_image_of_mem _ hf)

/-- For a measurable set `Ω` of finite measure, `delsarteConstant μ Ω ≤ (μ Ω).toReal`. -/
theorem delsarteConstant_le_measureReal {μ : Measure G} {Ω : Set G}
    (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞) :
    delsarteConstant μ Ω ≤ (μ Ω).toReal := by
  by_cases hne : (delsarteClass μ Ω).Nonempty
  · exact csSup_le (hne.image _) (by
      rintro _ ⟨f, hf, rfl⟩; exact integral_le_measureReal_of_mem_delsarteClass hΩ hΩ_top hf)
  · simp [delsarteConstant, Set.not_nonempty_iff_eq_empty.mp hne]

section LCA

variable [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.Regular]

/-- On an LCA group with regular Haar measure `μ`, every `f ∈ delsarteClass μ Ω` has nonnegative
Bochner integral `0 ≤ ∫ g, f g ∂μ`. -/
theorem zero_le_integral_of_mem_delsarteClass {Ω : Set G} {f : G → ℝ}
    (hf : f ∈ delsarteClass μ Ω) : 0 ≤ ∫ g, f g ∂μ := by
  rcases mem_delsarteClass_iff.mp hf with ⟨hf_cont, hf_pd, _, hf_int, _⟩
  exact PaperLib.IsPositiveDefiniteSub.integral_real_nonneg_of_integrable hf_pd hf_cont hf_int

/-- For `f ∈ delsarteClass μ Ω`, `∫ g, negPart f g ∂μ ≤ ∫ g, posPart f g ∂μ`. -/
theorem integral_negPart_le_integral_posPart_of_mem_delsarteClass {Ω : Set G} {f : G → ℝ}
    (hf : f ∈ delsarteClass μ Ω) : ∫ g, negPart f g ∂μ ≤ ∫ g, posPart f g ∂μ := by
  have hf_int := (mem_delsarteClass_iff.mp hf).2.2.2.1
  have hpos_int := integrable_posPart_of_integrable hf_int
  have hneg_int := integrable_negPart_of_integrable hf_int
  have h0 := zero_le_integral_of_mem_delsarteClass hf
  have hsplit : (∫ g, f g ∂μ) = (∫ g, posPart f g ∂μ) - ∫ g, negPart f g ∂μ := by
    rw [← integral_sub hpos_int hneg_int]
    exact integral_congr_ae (ae_of_all _ fun g ↦ (posPart_sub_negPart f g).symm)
  linarith

/-- Uniform $L^2$ norm bound
`‖(memLp_two_of_mem_delsarteClass hf).toLp f‖ ≤ Real.sqrt (2 * (μ Ω).toReal)`
for any `f ∈ delsarteClass μ Ω` when `Ω` is measurable of finite measure. -/
theorem norm_toLp_le_of_mem_delsarteClass {Ω : Set G} (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞)
    {f : G → ℝ} (hf : f ∈ delsarteClass μ Ω) :
    ‖(memLp_two_of_mem_delsarteClass hf).toLp f‖ ≤ Real.sqrt (2 * (μ Ω).toReal) := by
  have hf_int := (mem_delsarteClass_iff.mp hf).2.2.2.1
  have hpos_int := integrable_posPart_of_integrable hf_int
  have hneg_int := integrable_negPart_of_integrable hf_int
  have hsq_le : (∫ g, ‖f g‖ ^ 2 ∂μ) ≤ 2 * (μ Ω).toReal := by
    have hpt (g : G) : ‖f g‖ ^ 2 ≤ posPart f g + negPart f g := by
      rw [posPart_add_negPart, sq, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_le_one_of_mem_delsarteClass hf g)
    have hsq_int : Integrable (fun g ↦ ‖f g‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm
        (mem_delsarteClass_iff.mp hf).1.aestronglyMeasurable).mp (memLp_two_of_mem_delsarteClass hf)
    calc ∫ g, ‖f g‖ ^ 2 ∂μ ≤ ∫ g, (posPart f g + negPart f g) ∂μ :=
          integral_mono hsq_int (hpos_int.add hneg_int) hpt
      _ = (∫ g, posPart f g ∂μ) + ∫ g, negPart f g ∂μ := integral_add hpos_int hneg_int
      _ ≤ 2 * (μ Ω).toReal := by
          linarith [integral_negPart_le_integral_posPart_of_mem_delsarteClass hf,
            integral_posPart_le_measureReal_of_mem_delsarteClass hΩ hΩ_top hf]
  let u : Lp ℝ 2 μ := (memLp_two_of_mem_delsarteClass hf).toLp f
  have hnorm_sq : ‖u‖ ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ((memLp_two_of_mem_delsarteClass hf).coeFn_toLp.mono fun g hg ↦ ?_)
    dsimp only [u]; rw [hg, real_inner_self_eq_norm_sq]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [hnorm_sq, Real.sq_sqrt (by positivity)]
  exact hsq_le

/-- **Automatic $L^1$ membership (Introduction remark).** When $\Omega \subseteq G$ is measurable
with $\mu(\Omega) < \infty$, any continuous real-valued positive-definite function $f$ with
$f(0) = 1$ and $\mathrm{tsupport}(f_+) \subseteq \Omega$ is automatically $\mu$-integrable and
hence belongs to `delsarteClass μ Ω`. -/
theorem mem_delsarteClass_of_tsupport_posPart_subset {Ω : Set G} (hΩ : MeasurableSet Ω)
    (hΩ_top : μ Ω < ∞) {f : G → ℝ} (hf_cont : Continuous f)
    (hf_pd : TauCeti.IsPositiveDefiniteSub fun g ↦ (f g : ℂ)) (hf_zero : f 0 = 1)
    (hf_supp : tsupport (posPart f) ⊆ Ω) : f ∈ delsarteClass μ Ω := by
  have hpos_le (g : G) : posPart f g ≤ Ω.indicator (1 : G → ℝ) g := by
    by_cases hg : g ∈ Ω
    · rw [Set.indicator_of_mem hg, Pi.one_apply]
      have h1 : |f g| ≤ 1 := by simpa [hf_zero] using hf_pd.norm_apply_le_map_zero_re g
      exact max_le ((le_abs_self _).trans h1) zero_le_one
    · rw [Set.indicator_of_notMem hg]
      have hnot : g ∉ tsupport (posPart f) := fun hmem ↦ hg (hf_supp hmem)
      exact (image_eq_zero_of_notMem_tsupport hnot).le
  have hpos_int : Integrable (posPart f) μ :=
    ((integrableOn_const (C := (1 : ℝ)) (hs := hΩ_top.ne)).integrable_indicator hΩ).mono'
      (continuous_posPart hf_cont).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg f g)]
        exact hpos_le g)
  have hf_int : Integrable f μ :=
    (PaperLib.IsPositiveDefiniteSub.integrable_of_integrable_posPart hf_pd hf_cont hpos_int).1
  exact mem_delsarteClass_iff.mpr ⟨hf_cont, hf_pd, hf_zero, hf_int, hf_supp⟩

/-- If $0 \in \mathrm{int}(\Omega)$, then `delsarteClass μ Ω` is nonempty and contains a function
with strictly positive integral. -/
theorem exists_mem_delsarteClass_pos_integral_of_zero_mem_interior {Ω : Set G}
    (h0 : (0 : G) ∈ interior Ω) : ∃ f ∈ delsarteClass μ Ω, 0 < ∫ g, f g ∂μ := by
  obtain ⟨W₀, hW₀_cpt, hW₀_nhds⟩ := exists_compact_mem_nhds (0 : G)
  have hsub_nhds : {p : G × G | p.1 - p.2 ∈ interior Ω} ∈ 𝓝 (0 : G) ×ˢ 𝓝 (0 : G) := by
    rw [← nhds_prod_eq]
    exact (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_interior.mem_nhds h0)
  obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hU_sub⟩ := Filter.mem_prod_iff.mp hsub_nhds
  obtain ⟨K₁, hK₁_nhds, hK₁_sub, hK₁_cpt⟩ :=
    LocallyCompactSpace.local_compact_nhds (0 : G) U₁ hU₁_nhds
  obtain ⟨K₂, hK₂_nhds, hK₂_sub, hK₂_cpt⟩ :=
    LocallyCompactSpace.local_compact_nhds (0 : G) U₂ hU₂_nhds
  let V : Set G := interior (W₀ ∩ K₁ ∩ K₂)
  let U : Set G := V ∩ (-V)
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior.neg
  have hV_nhds : V ∈ 𝓝 (0 : G) := interior_mem_nhds.mpr
    (Filter.inter_mem (Filter.inter_mem hW₀_nhds hK₁_nhds) hK₂_nhds)
  have h0U : (0 : G) ∈ U := ⟨mem_of_mem_nhds hV_nhds, mem_of_mem_nhds (neg_mem_nhds_zero G hV_nhds)⟩
  have hU_sub_W₀ : U ⊆ W₀ :=
    Set.inter_subset_left.trans (interior_subset.trans
      (Set.inter_subset_left.trans Set.inter_subset_left))
  have hU_sub_K₁ : U ⊆ K₁ :=
    Set.inter_subset_left.trans (interior_subset.trans
      (Set.inter_subset_left.trans Set.inter_subset_right))
  have hU_sub_K₂ : U ⊆ K₂ :=
    Set.inter_subset_left.trans (interior_subset.trans Set.inter_subset_right)
  have hclU_K₁ : closure U ⊆ K₁ := hK₁_cpt.isClosed.closure_subset_iff.mpr hU_sub_K₁
  have hclU_K₂ : closure U ⊆ K₂ := hK₂_cpt.isClosed.closure_subset_iff.mpr hU_sub_K₂
  have hclU_cpt : IsCompact (closure U) := hK₁_cpt.of_isClosed_subset isClosed_closure hclU_K₁
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨0, h0U⟩
  have hU_top : μ U < ∞ := (measure_mono hU_sub_W₀).trans_lt hW₀_cpt.measure_lt_top
  have hclUU_sub : closure U - closure U ⊆ Ω := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact interior_subset (hU_sub (Set.mk_mem_prod (hK₁_sub (hclU_K₁ hx)) (hK₂_sub (hclU_K₂ hy))))
  let φ : G → ℝ := PaperLib.MeasureTheory.normIndicatorSelfConv μ U
  have hφ_cont : Continuous φ :=
    PaperLib.MeasureTheory.continuous_normIndicatorSelfConv μ hU_open.measurableSet hU_top
  have hφ_pd : TauCeti.IsPositiveDefiniteSub fun g ↦ (φ g : ℂ) :=
    PaperLib.MeasureTheory.isPositiveDefiniteSub_normIndicatorSelfConv
      μ hU_open.measurableSet hU_top
  have hφ_zero : φ 0 = 1 :=
    PaperLib.MeasureTheory.normIndicatorSelfConv_zero μ hU_open.measurableSet hU_pos hU_top
  have hφ_int : Integrable φ μ :=
    PaperLib.MeasureTheory.integrable_normIndicatorSelfConv μ hU_open.measurableSet hU_top
  have hφ_supp : tsupport (posPart φ) ⊆ Ω := by
    have hpos_eq : posPart φ = φ := funext fun g ↦
      max_eq_left (PaperLib.MeasureTheory.normIndicatorSelfConv_nonneg μ U g)
    rw [hpos_eq]
    have hUU_sub_cl : U - U ⊆ closure U - closure U :=
      Set.sub_subset_sub subset_closure subset_closure
    have hclUU_cpt : IsCompact (closure U - closure U) := by
      rw [sub_eq_add_neg]; exact hclU_cpt.add hclU_cpt.neg
    exact (PaperLib.MeasureTheory.tsupport_normIndicatorSelfConv_subset μ U).trans
      ((closure_minimal hUU_sub_cl hclUU_cpt.isClosed).trans hclUU_sub)
  refine ⟨φ, mem_delsarteClass_iff.mpr ⟨hφ_cont, hφ_pd, hφ_zero, hφ_int, hφ_supp⟩, ?_⟩
  rw [PaperLib.MeasureTheory.integral_normIndicatorSelfConv μ hU_open.measurableSet hU_pos hU_top]
  exact ENNReal.toReal_pos hU_pos.ne' hU_top.ne

/-- If $0 \in \mathrm{int}(\Omega)$, then `delsarteClass μ Ω` is nonempty. -/
theorem delsarteClass_nonempty_of_zero_mem_interior {Ω : Set G} (h0 : (0 : G) ∈ interior Ω) :
    (delsarteClass μ Ω).Nonempty :=
  let ⟨f, hf, _⟩ := exists_mem_delsarteClass_pos_integral_of_zero_mem_interior h0
  ⟨f, hf⟩

/-- **Nonemptiness characterization (Introduction).** For any subset $\Omega \subseteq G$, the
Delsarte class $\mathcal{G}_G(\Omega)$ is nonempty if and only if $0 \in \mathrm{int}(\Omega)$. -/
theorem delsarteClass_nonempty_iff_zero_mem_interior (Ω : Set G) :
    (delsarteClass μ Ω).Nonempty ↔ (0 : G) ∈ interior Ω :=
  ⟨fun hne ↦ by
      by_contra h0
      rw [delsarteClass_empty_of_zero_notMem_interior h0] at hne
      exact Set.not_nonempty_empty hne,
    delsarteClass_nonempty_of_zero_mem_interior⟩

/-- The Delsarte constant satisfies `0 ≤ delsarteConstant μ Ω`. -/
theorem delsarteConstant_nonneg (Ω : Set G) : 0 ≤ delsarteConstant μ Ω := by
  by_cases h0 : (0 : G) ∈ interior Ω
  · by_cases hne : (delsarteClass μ Ω).Nonempty
    · obtain ⟨f, hf⟩ := hne
      by_cases hbdd : BddAbove ((fun f : G → ℝ ↦ ∫ g, f g ∂μ) '' delsarteClass μ Ω)
      · exact (zero_le_integral_of_mem_delsarteClass hf).trans
          (le_csSup hbdd (Set.mem_image_of_mem _ hf))
      · simp [delsarteConstant, Real.sSup_of_not_bddAbove hbdd]
    · simp [delsarteConstant, Set.not_nonempty_iff_eq_empty.mp hne]
  · simp [delsarteConstant, delsarteClass_empty_of_zero_notMem_interior h0]

/-- If $0 \in \mathrm{int}(\Omega)$ and $\Omega$ is measurable with $\mu(\Omega) < \infty$, then
$0 < \mathcal{D}_G(\Omega)$. -/
theorem delsarteConstant_pos_of_zero_mem_interior {Ω : Set G} (hΩ : MeasurableSet Ω)
    (hΩ_top : μ Ω < ∞) (h0 : (0 : G) ∈ interior Ω) : 0 < delsarteConstant μ Ω := by
  obtain ⟨f, hf, hpos⟩ := exists_mem_delsarteClass_pos_integral_of_zero_mem_interior (μ := μ) h0
  exact hpos.trans_le (integral_le_delsarteConstant hΩ hΩ_top hf)

/-- Existence of a $\mathcal{D}_G(\Omega)$-extremal sequence whenever $0 \in \mathrm{int}(\Omega)$
and $\Omega$ is measurable with $\mu(\Omega) < \infty$. -/
theorem exists_isExtremalSequence {Ω : Set G} (hΩ : MeasurableSet Ω) (hΩ_top : μ Ω < ∞)
    (h0 : (0 : G) ∈ interior Ω) : ∃ f : ℕ → G → ℝ, IsExtremalSequence μ Ω f := by
  have hne : ((fun f : G → ℝ ↦ ∫ g, f g ∂μ) '' delsarteClass μ Ω).Nonempty :=
    (delsarteClass_nonempty_of_zero_mem_interior h0).image _
  have hbdd := bddAbove_integral_image_delsarteClass hΩ hΩ_top
  have hex (n : ℕ) : ∃ f ∈ delsarteClass μ Ω,
      delsarteConstant μ Ω - 1 / (n + 1 : ℝ) < ∫ g, f g ∂μ := by
    obtain ⟨_, ⟨f, hf, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hne
        (sub_lt_self (delsarteConstant μ Ω) (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))
    exact ⟨f, hf, hlt⟩
  choose f hf_mem hf_gt using hex
  refine ⟨f, hf_mem, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (integral_le_delsarteConstant hΩ hΩ_top (hf_mem n)))]
  have h1 : delsarteConstant μ Ω - ∫ g, f n g ∂μ < 1 / (n + 1 : ℝ) := by linarith [hf_gt n]
  refine h1.trans ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hN' : 1 < ε * N := (div_lt_iff₀' hε).mp hN
  nlinarith

end LCA

end Properties

end Papers.arxiv_2407_04410
